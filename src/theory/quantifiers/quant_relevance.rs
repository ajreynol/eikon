//! Port of src/theory/quantifiers/quant_relevance.{h,cpp}.
//!
//! quantifier relevance
//!
//! eikon: `registerQuantifier` also records, for each symbol, the quantified
//! formulas it occurs in (`d_syms_quants`), which cvc5 reads but never writes,
//! so that `--relevant-triggers` has no effect there (docs/cvc5-changes.md,
//! "`--relevant-triggers` has no effect"). The relevance map `d_relevance`,
//! which nothing reads or writes, is left out. The maps are in `RefCell`s, as
//! the instantiation engine registers quantified formulas through a shared
//! reference.

use std::cell::RefCell;
use std::collections::BTreeMap;

use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::theory::Effort;

/// QuantRelevance
///
/// This class is used for implementing SinE-style heuristics
/// (e.g. see Hoder et al. CADE 2011)
/// This is enabled by the option --relevant-triggers.
pub struct QuantRelevance {
    #[allow(dead_code)]
    base: EnvObj,
    /// map from quantifiers to symbols they contain
    d_syms: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// map from symbols to quantifiers
    d_syms_quants: RefCell<BTreeMap<Node, Vec<Node>>>,
}

impl QuantRelevance {
    /// constructor
    /// cr is whether relevance is computed by this class.
    /// if this is false, then all calls to getRelevance
    /// return -1.
    pub fn new(env: &std::rc::Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_syms: RefCell::new(BTreeMap::new()),
            d_syms_quants: RefCell::new(BTreeMap::new()),
        }
    }

    /// get number of quantifiers for symbol s
    pub fn getNumQuantifiersForSymbol(&self, s: &Node) -> usize {
        match self.d_syms_quants.borrow().get(s) {
            None => 0,
            Some(qs) => qs.len(),
        }
    }

    /// compute symbols
    fn computeSymbols(n: &Node, syms: &mut Vec<Node>) {
        if n.getKind() == Kind::APPLY_UF {
            let op = n.getOperator();
            if !syms.contains(&op) {
                syms.push(op);
            }
        }
        if n.getKind() != Kind::FORALL {
            for i in 0..n.getNumChildren() {
                Self::computeSymbols(&Node::from(&n[i]), syms);
            }
        }
    }
}

impl QuantifiersUtil for QuantRelevance {
    /// reset
    fn reset(&self, _e: Effort) -> bool {
        true
    }

    /// register quantifier
    fn registerQuantifier(&self, f: &Node) {
        // compute symbols in f
        let mut syms: Vec<Node> = Vec::new();
        Self::computeSymbols(&Node::from(&f[1]), &mut syms);
        // eikon: cvc5 does not record the quantified formula for its symbols
        // (see the header).
        {
            let mut sq = self.d_syms_quants.borrow_mut();
            for s in &syms {
                sq.entry(s.clone()).or_default().push(f.clone());
            }
        }
        self.d_syms
            .borrow_mut()
            .entry(f.clone())
            .or_default()
            .splice(0..0, syms);
    }

    /// identify
    fn identify(&self) -> String {
        "QuantRelevance".to_string()
    }
}
