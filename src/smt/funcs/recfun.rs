use std::{cell::RefCell, collections::HashMap};

use itertools::Itertools;
use z3::{
    RecFuncDecl,
    ast::{Ast, Bool},
};

use crate::{
    ast::{DeclRef, FuncDecl, Ident},
    smt::{
        SmtCtx,
        funcs::{
            FunctionEncoder, FunctionSignature,
            axiomatic::{AxiomInstantiation, AxiomaticFunctionEncoder, PartialEncoding},
            util::{parameter_values, translate_func_domain, translate_return_invariant},
        },
        symbolic::Symbolic,
        translate_exprs::{TranslationError, VariableBindings, translate_in},
        ty_to_sort,
    },
};

/// An encoder that uses SMT-LIB's (define-fun-rec) to encode recursive
/// functions (or rather Z3's bindings for it).
pub struct RecFunFunctionEncoder<'ctx> {
    pub(crate) decls: RefCell<HashMap<Ident, RecFuncDecl<'ctx>>>,
    pub(crate) default_encoding: AxiomaticFunctionEncoder,
}

impl<'ctx> RecFunFunctionEncoder<'ctx> {
    pub fn new() -> Self {
        RecFunFunctionEncoder {
            decls: RefCell::new(HashMap::new()),
            default_encoding: AxiomaticFunctionEncoder::new(
                AxiomInstantiation::Decreasing,
                PartialEncoding::Partial,
            ),
        }
    }

    /// Install the translated body in the native Z3 function declaration and return its side conditions.
    /// Suppose `func` declares `f(n: UInt)` and its translated body has `body.term = 2 · v`, `body.locals.bounds = [v]`, and `body.locals.constraints = [v = n + 1]`.
    /// With fresh Skolem function `k` for `v`, `add_def` installs `f(n) = 2 · k(n)` and `definitions` contains `∀ n. n ≥ 0 ⇒ k(n) = n + 1`.
    fn add_func_def_to_decl(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        parameters: &VariableBindings<'ctx>,
    ) -> Result<Vec<Bool<'ctx>>, TranslationError> {
        let decls_ref = self.decls.borrow();
        let decl = decls_ref.get(&func.name).expect("function is not declared");

        let args = parameter_values(ctx, func, parameters)?
            .into_iter()
            .map(|value| value.into_dynamic(ctx))
            .collect_vec();
        let args = args.iter().map(|arg| arg as &dyn Ast<'ctx>).collect_vec();
        let body = translate_in(ctx, parameters, |t| {
            t.translate_symbolic(func.body.borrow().as_ref().unwrap())
        })?;
        // for a UInt parameter, the HeyVL definition requires `∀ x: Int. x ≥ 0 ⇒ f(x) = body(x)`.
        // add_def takes no guard and defines f on all integers, including negative ones.
        // well-typed HeyVL calls supply only nonnegative arguments.
        let (term, definitions) = body
            .locals
            .skolemize_term(body.term.into_dynamic(ctx), &parameters.smt_scope(ctx));
        decl.add_def(&args, &term);
        Ok(definitions)
    }
}

impl<'ctx> FunctionEncoder<'ctx> for RecFunFunctionEncoder<'ctx> {
    fn into_boxed(self) -> Box<dyn FunctionEncoder<'ctx>> {
        Box::new(self)
    }

    fn translate_signature(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
    ) -> Vec<FunctionSignature<'ctx>> {
        if func.body.borrow().is_none() {
            return self.default_encoding.translate_signature(ctx, func);
        }

        let domain = translate_func_domain(ctx, func, false);
        let domain: Vec<_> = domain.iter().collect();
        let decl = RecFuncDecl::new(
            ctx.ctx,
            func.name.name.to_owned(),
            &domain,
            &ty_to_sort(ctx, &func.output),
        );
        let previous = self.decls.borrow_mut().insert(func.name, decl);
        assert!(previous.is_none());
        vec![]
    }

    fn translate_axioms(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        parameters: VariableBindings<'ctx>,
    ) -> Result<Vec<Bool<'ctx>>, TranslationError> {
        if func.body.borrow().is_none() {
            return self
                .default_encoding
                .translate_axioms(ctx, func, parameters);
        }

        let mut axioms = self.add_func_def_to_decl(ctx, func, &parameters)?;
        axioms.extend(translate_return_invariant(
            AxiomInstantiation::Decreasing,
            &parameters,
            ctx,
            func,
            &format!("{}(return_invariant)", func.name),
        )?);
        Ok(axioms)
    }

    fn translate_call(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        args: Vec<Symbolic<'ctx>>,
    ) -> Symbolic<'ctx> {
        if func.body.borrow().is_none() {
            return self.default_encoding.translate_call(ctx, func, args);
        }

        let args = args.into_iter().map(|s| s.into_dynamic(ctx)).collect_vec();
        let args = args.iter().map(|d| d as &dyn Ast<'ctx>).collect_vec();
        let res_dynamic = self
            .decls
            .borrow()
            .get(&func.name)
            .map(|decl| decl.apply(&args))
            .expect("function is not declared");
        Symbolic::from_dynamic(ctx, &func.output, &res_dynamic)
    }

    fn func_uses_lit_wrap(&self, _func: &DeclRef<FuncDecl>) -> bool {
        false
    }
}
