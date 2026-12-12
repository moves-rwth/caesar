//! Pretty-printing an SMT model.

use std::{collections::BTreeMap, rc::Rc};

use itertools::Itertools;
use z3rro::model::{InstrumentedModel, ModelConsistency, SmtEval, SmtEvalError};

use crate::{
    ast::{
        Expr, ExprBuilder, Files, Ident, Span, VarKind,
        decl::{DeclKind, DeclKindName},
    },
    driver::quant_proof::QuantVcProveTask,
    pretty::Doc,
    resource_limits::LimitsRef,
    slicing::model::{SliceModel, SliceResult},
    smt::translate_exprs::TranslateExprs,
    vc::subst::apply_subst,
};

#[derive(Debug, PartialEq, Eq)]
pub enum PrettyModelDetail {
    /// Pretty-print everything in the model.
    Full,
    /// Exclude things that have a span (i.e. slice lines, user-declared
    /// variables).
    ExcludeSpanned,
}

/// Pretty-print a model.
pub fn pretty_model<'smt, 'ctx>(
    files: &Files,
    slice_model: &SliceModel,
    vc_expr: &QuantVcProveTask,
    translate: &mut TranslateExprs<'smt, 'ctx>,
    model: &InstrumentedModel<'ctx>,
    detail: PrettyModelDetail,
) -> Doc {
    let mut res: Vec<Doc> = vec![];

    let slice_lines = if detail == PrettyModelDetail::Full {
        // Print the values of the global variables in the model.
        pretty_globals(translate, model, files, &mut res);

        pretty_slice(files, slice_model)
    } else {
        None
    };

    // Print the unaccessed definitions. We need to do this *after* accessing
    // globals and slice variables, otherwise they would be included.
    if let Some(unaccessed) = pretty_unaccessed(model) {
        res.push(unaccessed);
    }

    if let Some(slice_lines) = slice_lines {
        res.push(slice_lines);
    }

    res.push(pretty_vc_value(vc_expr, translate, model, slice_model));

    let two_newlines = Doc::line_().append(Doc::line_());
    Doc::intersperse(res, two_newlines)
}

pub fn pretty_vc_value<'smt, 'ctx>(
    vc_expr: &QuantVcProveTask,
    translate: &mut TranslateExprs<'smt, 'ctx>,
    model: &InstrumentedModel<'ctx>,
    slice_model: &SliceModel,
) -> Doc {
    // Substitute the slice choices before Z3 can complete an omitted Boolean flag to false.
    let mut pre_quantity = |force_enabled: &[Ident]| {
        let mut expr = vc_expr.expr.clone();
        if !force_enabled.is_empty() {
            let builder = ExprBuilder::new(Span::dummy_span());
            let enabled = builder.bool_lit(true);
            expr = builder.subst_by(expr, force_enabled.iter().copied(), |_| enabled.clone());
            apply_subst(translate.ctx.tcx(), &mut expr, &LimitsRef::new(None, None)).unwrap();
        }
        pretty_eval_result(eval_expr_for_display(translate, &expr, model))
    };
    let num_sliced_stmts = slice_model.count_sliced_stmts();
    let pre = if num_sliced_stmts == 0 {
        pre_quantity(&slice_model.unassigned_flags)
    } else {
        let original_flags = slice_model
            .iter_variables()
            .chain(slice_model.unassigned_flags.iter().copied())
            .unique()
            .collect_vec();
        pre_quantity(&original_flags)
    };
    let mut lines = vec![
        Doc::text("the pre-quantity evaluated to:").append(Doc::hardline().append(pre).nest(4)),
    ];

    if num_sliced_stmts > 0 {
        let slice_pre = pre_quantity(&slice_model.unassigned_flags)
            .append(Doc::line_())
            .append(Doc::text(format!(
                "(slicing removed {}/{} assertions)",
                num_sliced_stmts,
                slice_model.len()
            )));
        lines.push(Doc::nil());
        lines.push(
            Doc::text("in the sliced program, the pre-quantity evaluated to:")
                .append(Doc::hardline().append(slice_pre).nest(4)),
        );
    }

    Doc::intersperse(lines, Doc::line())
}

pub fn pretty_globals<'smt, 'ctx>(
    translate: &mut TranslateExprs<'smt, 'ctx>,
    model: &InstrumentedModel<'ctx>,
    files: &Files,
    res: &mut Vec<Doc>,
) {
    // display free HeyVL variables in source order.
    // TODO: also display generated symbols, such as the witnesses for infima and suprema.
    let global_decls = translate
        .free_variables()
        .idents()
        .sorted_by_key(|ident| ident.span.start())
        .map(|ident| translate.ctx.tcx.get(ident).unwrap())
        .filter(|decl| decl.kind_name() != DeclKindName::Var(VarKind::Slice));

    // now group the declarations by their DeclKindName
    let mut decls_by_kind: BTreeMap<DeclKindName, Vec<Rc<DeclKind>>> = BTreeMap::new();
    for decl in global_decls {
        decls_by_kind
            .entry(decl.kind_name())
            .or_default()
            .push(decl);
    }

    for (kind_name, decls) in decls_by_kind {
        let mut lines: Vec<Doc> = vec![Doc::text(format!("{kind_name}s:"))];

        for decl_kind in decls {
            if let DeclKind::VarDecl(decl_ref) = &*decl_kind {
                let var_decl = decl_ref.borrow();
                let ident = var_decl.name;

                // pretty print the value of this variable
                let value = pretty_var_value(translate, ident, model);

                // pretty print the span of this variable declaration
                let span = pretty_span(files, ident.span);

                lines.push(
                    Doc::text(format!("{}: ", var_decl.original_name()))
                        .append(model_value_doc(&value))
                        .append(span),
                );
            }
        }

        res.push(Doc::intersperse(lines, Doc::hardline()).nest(4));
    }
}

/// Display the value of an expression whose free variables are interpreted by `model`.
pub fn eval_expr_for_display<'ctx>(
    translate: &mut TranslateExprs<'_, 'ctx>,
    expr: &Expr,
    model: &InstrumentedModel<'ctx>,
) -> Result<String, SmtEvalError> {
    let value = translate.translate_symbolic(expr);
    if value.locals.is_empty() {
        value.term.eval_for_display(translate.ctx, model)
    } else {
        // model completion would assign arbitrary values to these freshly translated locals.
        Ok(format!("{expr} (symbolic HeyVL expression)"))
    }
}

pub fn pretty_var_value<'smt, 'ctx>(
    translate: &mut TranslateExprs<'smt, 'ctx>,
    ident: Ident,
    model: &InstrumentedModel<'ctx>,
) -> String {
    let symbolic = translate.variable(ident);

    // atomically evaluate the value in the model, so that if an error occurs
    // the accessed variables will still show up in the "unaccessed" block later
    // on.
    model
        .atomically(|| symbolic.eval_for_display(translate.ctx, model))
        .unwrap_or_else(|err| format!("({err})"))
}

fn model_value_doc(value: &str) -> Doc {
    Doc::intersperse(
        value.lines().map(|line| Doc::text(line.to_owned())),
        Doc::hardline(),
    )
}

fn pretty_eval_result(res: Result<String, SmtEvalError>) -> Doc {
    match res {
        Ok(value) => model_value_doc(&value),
        Err(err) => Doc::text(format!("({err})")),
    }
}

fn pretty_span(files: &Files, span: Span) -> Doc {
    if let Some(text) = files.format_span_start(span) {
        let text = format!("({text})");
        let note_len = text.chars().count();

        // add padding to align the text to the right
        let padding = Doc::column(move |col| {
            let rest_space = 80_usize
                .saturating_sub(4)
                .saturating_sub(col)
                .saturating_sub(note_len)
                .max(4);
            Doc::text(" ".repeat(rest_space))
        });

        padding.append(Doc::text(text))
    } else {
        Doc::nil()
    }
}

pub fn pretty_slice(files: &Files, slice_model: &SliceModel) -> Option<Doc> {
    let mut lines: Vec<Doc> = vec![];
    for (stmt_span, result) in slice_model.iter_results() {
        if let Some((_file, line_number, _col_number)) = files.get_human_span_start(stmt_span) {
            let line = match result {
                SliceResult::PartOfError(msg) => {
                    let msg = msg.map(|msg| msg.to_string()).unwrap_or_else(|| {
                        format!("statement in line {line_number} is part of the error")
                    });
                    Doc::text("❌ ").append(Doc::text(msg))
                }
                SliceResult::NotNecessary(msg) => {
                    let msg = msg.map(|msg| msg.to_string()).unwrap_or_else(|| {
                        format!("statement in line {line_number} is not necessary")
                    });
                    Doc::text("🤷 ").append(Doc::text(msg))
                }
                SliceResult::Error(err) => Doc::text(format!("({err}):")),
            };
            let line = line.append(pretty_span(files, stmt_span));
            lines.push(line);
        }
    }

    if lines.is_empty() {
        return None;
    }

    let title = match slice_model.consistency() {
        ModelConsistency::Consistent => "program slice:",
        ModelConsistency::Unknown => "program slice (based on unknown solver state):",
    };
    lines.insert(0, Doc::text(title));

    Some(Doc::intersperse(lines, Doc::line_()).nest(4))
}

pub fn pretty_unaccessed(model: &InstrumentedModel<'_>) -> Option<Doc> {
    let unaccessed: Vec<_> = model.iter_unaccessed().collect();
    if unaccessed.is_empty() {
        return None;
    }

    let mut lines: Vec<Doc> = vec![Doc::text("extra definitions:")];
    for decl in unaccessed {
        let line = if decl.arity() == 0 {
            Doc::text(format!("{}: ", decl.name()))
                .append(pretty_eval_result(decl.apply(&[]).eval(model)))
        } else {
            let interp = model.get_func_interp(&decl).unwrap();
            Doc::text(format!("{}: {}", decl.name(), interp))
        };
        lines.push(line);
    }
    Some(Doc::intersperse(lines, Doc::hardline()).nest(4))
}

#[cfg(test)]
mod tests {
    use crate::driver::commands::verify::verify_test;

    #[test]
    fn renders_quantified_counterexample() {
        let (result, server) = verify_test(
            "proc witness(x: UReal, k: UInt) -> ()
                 pre 2 * [x * x == 2 && k == 4]
                 post ite((forall n: UInt. n * n != k), 2, 0.5)
             {}",
        );
        assert!(!result.unwrap());
        let files = server.files.lock().unwrap();
        assert!(server.diagnostics.into_iter().any(|diagnostic| {
            let report = diagnostic.into_string(&files);
            report.contains("variable x is (root-obj")
                && report.contains("(forall")
                && report.contains("(symbolic SMT expression)")
        }));
    }
}
