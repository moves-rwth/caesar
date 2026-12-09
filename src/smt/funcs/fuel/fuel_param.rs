use std::cell::RefCell;

use z3::ast::Bool;
use z3rro::{Fuel, scope::SmtFresh};

use crate::{
    ast::{DeclRef, FuncDecl},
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

/// # Fuel Parameter Function Encoder
///
/// ## Definitional Axiom
/// It has the form:
/// ```txt
/// forall fuel: Fuel, <args...> @trigger(func_name(Succ(fuel), <args...>)) . func_name(Succ(fuel), <args...>) = <body>
/// ```
/// The trigger requires a non-zero fuel value to match. For recursive calls inside `<body>`
/// `fuel` is used, i.e. the fuel value is decremented.
///
/// # Fuel Synonym Axiom
/// It states that the result of the function is independent of the fuel parameter. It has the form:
/// ```txt
/// forall fuel: Fuel, <args...> @trigger(func_name(Succ(fuel), <args...>)) . func_name(Succ(fuel), <args...>) = func_name(fuel, <args...>)
/// ```
/// It can only be instantiated with non-zero fuel values and must decrease the fuel value in the body.
///
/// ## Computation Axiom
/// It allows instantiation with literal arguments without consuming fuel. It is very similar to
/// the definitional axiom. The only differences are that
///  - all arguments must be known literal values (marked with [z3rro::LitDecl]),
///  - the fuel value can be zero,
///  - the fuel value is not decreased in the body
///  - and the literal information is also propagated in the body.
///
/// It has the form:
/// ```txt
/// forall fuel: Fuel, <args...> @trigger(func_name(fuel, Lit(<args...>))) . func_name(fuel, Lit(<args...>)) = <body>
/// ```
pub struct FuelParamFunctionEncoder<'ctx> {
    options: FuelEncodingOptions,
    default_encoding: AxiomaticFunctionEncoder,
    /// The current fuel value used in the translation.
    /// It is wrapped in a `RefCell` to allow for mutable access during the translation
    /// process. The value is `None` if the fuel is not initialized yet.
    current_fuel: RefCell<Option<Fuel<'ctx>>>,
}

impl<'ctx> FuelParamFunctionEncoder<'ctx> {
    pub fn new(options: FuelEncodingOptions) -> Self {
        let partial_encoding = options.partial_encoding;
        FuelParamFunctionEncoder {
            options,
            default_encoding: AxiomaticFunctionEncoder::new(
                AxiomInstantiation::Decreasing,
                partial_encoding,
            ),
            current_fuel: RefCell::new(None),
        }
    }

    fn get_fuel(&self, ctx: &SmtCtx<'ctx>) -> Fuel<'ctx> {
        self.current_fuel
            .borrow_mut()
            .get_or_insert_with(|| Fuel::from_constant(ctx.fuel_factory(), self.options.max_fuel))
            .clone()
    }
}

impl<'ctx> FuelType for Fuel<'ctx> {
    fn succ(&self) -> Self {
        Fuel::succ(self.clone())
    }
}

impl<'ctx> FuelEncoder<'ctx> for FuelParamFunctionEncoder<'ctx> {
    type Fuel = Fuel<'ctx>;

    fn set_fuel(&self, ctx: &SmtCtx<'ctx>, fuel: Self::Fuel) -> Self::Fuel {
        Self::assert_current_encoder(self, ctx);

        let old_fuel = self.get_fuel(ctx);
        *self.current_fuel.borrow_mut() = Some(fuel);
        old_fuel
    }
}

impl<'ctx> FunctionEncoder<'ctx> for FuelParamFunctionEncoder<'ctx> {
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
        let domain = translate_func_domain(ctx, func, true);
        vec![(func.name, domain, range)]
    }

    fn translate_axioms(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        mut parameters: VariableBindings<'ctx>,
    ) -> Result<Vec<Bool<'ctx>>, TranslationError> {
        if !self.options.fuel_functions.contains(&func.name) {
            return self
                .default_encoding
                .translate_axioms(ctx, func, parameters);
        }

        // extrema in recursive calls depend on the symbolic fuel as well as the HeyVL parameters.
        let fuel = Fuel::fresh(ctx.fuel_factory(), &mut parameters.auxiliary_scope, "$f");
        let mut axioms = fuel_definitional_axiom(
            self,
            self.options.partial_encoding,
            &fuel,
            ctx,
            func,
            &parameters,
        )?;
        if self.options.synonym_axiom {
            axioms.extend(fuel_synonym_axiom(self, &fuel, ctx, func, &parameters)?);
        }
        axioms.extend(fuel_return_invariant(self, &fuel, ctx, func, &parameters)?);
        if self.options.computation {
            axioms.extend(fuel_computation_axiom(self, &fuel, ctx, func, &parameters)?);
        }
        Ok(axioms)
    }

    fn translate_call(
        &self,
        ctx: &SmtCtx<'ctx>,
        func: &FuncDecl,
        mut args: Vec<Symbolic<'ctx>>,
    ) -> Symbolic<'ctx> {
        if !self.options.fuel_functions.contains(&func.name) {
            return self.default_encoding.translate_call(ctx, func, args);
        }
        args.insert(0, Symbolic::Fuel(self.get_fuel(ctx)));
        translate_plain_call(ctx, func.name, &func.output, args)
    }

    fn func_uses_lit_wrap(&self, func: &DeclRef<FuncDecl>) -> bool {
        self.options.computation && self.options.fuel_functions.contains(&func.borrow().name)
    }
}
