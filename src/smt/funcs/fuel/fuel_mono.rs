use std::cell::Cell;

use z3::ast::Bool;

use crate::{
    ast::{DeclRef, FuncDecl, Ident, SpanVariant, Symbol},
    smt::{
        SmtCtx,
        funcs::{
            FunctionEncoder, FunctionSignature,
            axiomatic::{AxiomInstantiation, AxiomaticFunctionEncoder},
            fuel::{
                FuelEncoder, FuelEncodingOptions, FuelType, fuel_computation_axiom,
                fuel_definitional_axiom, fuel_return_invariant, fuel_synonym_axiom,
            },
            util::{translate_func_domain, translate_plain_call},
        },
        symbolic::Symbolic,
        translate_exprs::{TranslationError, VariableBindings},
        ty_to_sort,
    },
};

/// # Fuel Monomorphic Function Encoder
/// Encode funcs with fuel, but *monomorphize* them, i.e. generate one variant
/// of the function for each fuel value up to `max_fuel`.
///
/// ## Definitional Axiom
/// It has the form:
/// ```txt
/// func_name$n+1(<args...>) = <body>
/// ```
/// where `n` ranges from 0 to `max_fuel-1`. For recursive calls inside `<body>`
/// the function variant `func_name$n` is used, i.e. the fuel value is decremented.
///
/// # Fuel Synonym Axiom
/// It states that the result of the function is independent of the fuel parameter. It has the form:
/// ```txt
/// func_name$n+1(<args...>) = func_name$n(<args...>)
/// ```
/// where `n` ranges from 0 to `max_fuel-1`.
///
/// ## Computation Axiom
/// It allows instantiation with literal arguments without consuming fuel. It is very similar to
/// the definitional axiom. The only differences are that
///  - all arguments must be known literal values (marked with [z3rro::LitDecl]),
///  - the fuel value is not decreased in the body
///  - and the literal information is also propagated in the body.
///
/// It has the form:
/// ```txt
/// func_name$n(Lit(<args...>)) = <body>
/// ```
/// where `n` ranges from 1 to `max_fuel` and `<body>` is translated using
/// `func_name$n` again (i.e. the fuel value is *not* decremented).`
pub struct FuelMonoFunctionEncoder {
    options: FuelEncodingOptions,
    default_encoding: AxiomaticFunctionEncoder,
    /// The current fuel value used in the translation.
    current_fuel: Cell<usize>,
}

impl FuelMonoFunctionEncoder {
    pub fn new(options: FuelEncodingOptions) -> Self {
        let current_fuel = Cell::new(options.max_fuel);
        let partial_encoding = options.partial_encoding;
        Self {
            options,
            default_encoding: AxiomaticFunctionEncoder::new(
                AxiomInstantiation::Decreasing,
                partial_encoding,
            ),
            current_fuel,
        }
    }
}

impl FuelType for usize {
    fn succ(&self) -> Self {
        self + 1
    }
}

impl<'ctx> FuelEncoder<'ctx> for FuelMonoFunctionEncoder {
    type Fuel = usize;

    fn set_fuel(&self, ctx: &SmtCtx<'ctx>, fuel: Self::Fuel) -> Self::Fuel {
        Self::assert_current_encoder(self, ctx);
        assert!(fuel <= self.options.max_fuel);
        self.current_fuel.replace(fuel)
    }
}

impl<'ctx> FunctionEncoder<'ctx> for FuelMonoFunctionEncoder {
    fn into_boxed(self) -> Box<dyn FunctionEncoder<'ctx>> {
        Box::new(self)
    }

    fn translate_signature(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
    ) -> Vec<FunctionSignature<'ctx>> {
        if !self.options.fuel_functions.contains(&func.name) {
            return self.default_encoding.translate_signature(ctx, func);
        }

        let range = ty_to_sort(ctx, &func.output);
        let domain = translate_func_domain(ctx, func, false);
        (0..=self.options.max_fuel)
            .map(|fuel| {
                (
                    Self::ident_with_fuel(func, fuel),
                    domain.clone(),
                    range.clone(),
                )
            })
            .collect()
    }

    fn translate_axioms(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        parameters: VariableBindings<'ctx>,
    ) -> Result<Vec<Bool<'ctx>>, TranslationError> {
        if !self.options.fuel_functions.contains(&func.name) {
            return self
                .default_encoding
                .translate_axioms(ctx, func, parameters);
        }

        let mut axioms = vec![];

        // the definitional axiom for fuel n defines level n + 1 in terms of level n (e.g. f$2 calls f$1).
        for fuel in 0..self.options.max_fuel {
            axioms.extend(fuel_definitional_axiom(
                self,
                self.options.partial_encoding,
                &fuel,
                ctx,
                func,
                &parameters,
            )?);
        }

        // the return invariant applies at every declared fuel level, including zero.
        for fuel in 0..=self.options.max_fuel {
            axioms.extend(fuel_return_invariant(self, &fuel, ctx, func, &parameters)?);
        }

        // synonym axioms equate adjacent levels, so the last pair is max_fuel - 1 and max_fuel.
        if self.options.synonym_axiom {
            for fuel in 0..self.options.max_fuel {
                axioms.extend(fuel_synonym_axiom(self, &fuel, ctx, func, &parameters)?);
            }
        }

        // computation axioms allow unbounded unfolding on literal arguments at the same positive fuel level.
        if self.options.computation {
            for fuel in 1..=self.options.max_fuel {
                axioms.extend(fuel_computation_axiom(self, &fuel, ctx, func, &parameters)?);
            }
        }
        Ok(axioms)
    }

    fn translate_call(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        args: Vec<Symbolic<'ctx>>,
    ) -> Symbolic<'ctx> {
        if !self.options.fuel_functions.contains(&func.name) {
            return self.default_encoding.translate_call(ctx, func, args);
        }
        translate_plain_call(
            ctx,
            Self::ident_with_fuel(func, self.current_fuel.get()),
            &func.output,
            args.into_iter().collect(),
        )
    }

    fn func_uses_lit_wrap(&self, func: &DeclRef<FuncDecl>) -> bool {
        self.options.computation && self.options.fuel_functions.contains(&func.borrow().name)
    }
}

impl FuelMonoFunctionEncoder {
    fn ident_with_fuel(func: &FuncDecl, fuel: usize) -> Ident {
        Ident {
            name: Symbol::intern(&format!("{}${}", func.name.name, fuel)),
            span: func.name.span.variant(SpanVariant::Encoding),
        }
    }
}
