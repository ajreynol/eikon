//! Port of src/theory/strings/strings_fmf.{h,cpp}.
//!
//! A finite model finding decision strategy for strings.
//!
//! The nested class `StringsFmf::StringSumLengthDecisionStrategy` sits beside
//! its outer class. Its object is shared (`Rc`), as the decision manager keeps
//! a `Weak` to it; the term registry, which cvc5 holds by reference, is a
//! `Weak`. `StringSumLengthDecisionStrategy::isInitialized`, which nothing
//! calls, is left out (docs/cvc5-changes.md, "Code that nothing reaches").
//! Tracing is not built.
//!
//! `presolve` sums the lengths of the input variables in the order of the
//! term registry's `CDHashSet`, which is not cvc5's (docs/porting.md, "Hash
//! tables iterate in their own order"); the literals are rewritten before
//! they are used, which sorts the sum.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdo::CDO;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::decision_strategy::{
    DecisionStrategy, DecisionStrategyFmf, DecisionStrategyFmf_data,
    DecisionStrategyFmf_getNextDecisionRequest, DecisionStrategyFmf_initialize,
};
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::valuation::Valuation;
use crate::{Kind, Rational};

/// Strings finite model finding
///
/// This class manages the creation of a decision strategy that bounds the
/// sum of lengths of terms of type string.
pub struct StringsFmf {
    base: EnvObj,
    /// an instance of the above class
    d_sslds: RefCell<Option<Rc<StringSumLengthDecisionStrategy>>>,
    /// The valuation object of theory of strings
    d_valuation: Valuation,
    /// The term registry of theory of strings
    d_termReg: Weak<TermRegistry>,
}

impl StringsFmf {
    pub fn new(env: &Rc<Env>, valuation: &Valuation, tr: &Weak<TermRegistry>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_sslds: RefCell::new(None),
            d_valuation: valuation.clone(),
            d_termReg: tr.clone(),
        }
    }

    /// presolve
    ///
    /// This initializes a (new copy) of the decision strategy d_sslds.
    pub fn presolve(&self) {
        let env = self.base.env();
        let sslds = Rc::new(StringSumLengthDecisionStrategy::new(
            &env,
            &self.d_valuation,
        ));
        *self.d_sslds.borrow_mut() = Some(sslds.clone());
        let termReg = self.d_termReg.get();
        let ivars = termReg.getInputVars();
        let mut inputVars: Vec<Node> = Vec::new();
        let tlsm = env.getTopLevelSubstitutions();
        let tls = tlsm.get();
        for var in ivars.begin().keys() {
            // ensure we haven't solved for it?
            if *var == tls.apply(&TNode::from(var), None) {
                inputVars.push(var.clone());
            }
        }
        sslds.initialize(&inputVars);
    }

    /// Get the decision strategy, valid after a call to presolve in the duration
    /// of a check-sat call.
    pub fn getDecisionStrategy(&self) -> Option<Rc<dyn DecisionStrategy>> {
        self.d_sslds
            .borrow()
            .as_ref()
            .map(|ds| ds.clone() as Rc<dyn DecisionStrategy>)
    }
}

/// String sum of lengths decision strategy
///
/// This decision strategy enforces that len(x_1) + ... + len(x_k) <= n
/// for a minimal natural number n, where x_1, ..., x_n is the list of
/// input variables of the problem of type String.
///
/// This decision strategy is enabled by option::stringsFmf().
struct StringSumLengthDecisionStrategy {
    base: DecisionStrategyFmf_data,
    /// User-context-dependent node corresponding to the sum of the lengths of
    /// input variables of type string
    d_inputVarLsum: CDO<Node>,
}

impl StringSumLengthDecisionStrategy {
    fn new(env: &Rc<Env>, valuation: &Valuation) -> Self {
        let base = DecisionStrategyFmf_data::new(env, valuation);
        let d_inputVarLsum = CDO::new(&base.base.userContext(), None);
        Self {
            base,
            d_inputVarLsum,
        }
    }

    /// initialize
    ///
    /// eikon: beside DecisionStrategy's `initialize()`, as in cvc5.
    fn initialize(&self, vars: &[Node]) {
        if self.d_inputVarLsum.get().isNull() && !vars.is_empty() {
            let nm = self.base.base.nodeManager();
            let mut sum: Vec<Node> = Vec::new();
            for v in vars {
                sum.push(nm.mkNode(Kind::STRING_LENGTH, v));
            }
            let sumn = if sum.len() == 1 {
                sum[0].clone()
            } else {
                nm.mkNode(Kind::ADD, &sum)
            };
            self.d_inputVarLsum.set(&sumn);
        }
    }
}

impl DecisionStrategy for StringSumLengthDecisionStrategy {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }

    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }

    /// identify
    fn identify(&self) -> String {
        String::from("string_sum_len")
    }
}

impl DecisionStrategyFmf for StringSumLengthDecisionStrategy {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// make literal
    fn mkLiteral(&self, i: u32) -> Node {
        let inputVarLsum = self.d_inputVarLsum.get().clone();
        if inputVarLsum.isNull() {
            return Node::null();
        }
        let nm = self.base.base.nodeManager();
        nm.mkNode(
            Kind::LEQ,
            (&inputVarLsum, &nm.mkConstInt(&Rational::from(i))),
        )
    }
}
