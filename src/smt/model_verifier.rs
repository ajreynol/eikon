//! Port of src/smt/model_verifier.{h,cpp}.
//!
//! Utility for verifying that a candidate model satisfies the input
//! assertions.
//!
//! eikon: the check for a separation logic heap, which only the separation
//! logic theory sets and safe mode disables, is left out with the heap model
//! (src/theory/theory_model.rs). Tracing is not built (docs/porting.md, "Not
//! built").

use std::rc::Rc;

use crate::context::cdlist::CDList;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::{getSymbols, hasFreeVar};
use crate::expr::subs::Subs;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::expand_definitions::ExpandDefs;
use crate::theory::theory_model::TheoryModel;
use crate::util::hash::{HashMap, HashSet};
use crate::util::statistics_stats::{CodeTimer, TimerStat};

/// A utility for verifying that a candidate model satisfies the input
/// assertions. It is used to strengthen an "unknown" result to "sat" when
/// the candidate model can be shown to satisfy the assertions
/// (`--model-verify`).
pub struct ModelVerifier {
    base: EnvObj,
    /// Time spent verifying models
    d_verifyTime: TimerStat,
}

impl ModelVerifier {
    pub fn new(e: &Rc<Env>) -> Self {
        let base = EnvObj::new(e);
        let d_verifyTime = base
            .statisticsRegistry()
            .registerTimer("smt::ModelVerifier::verifyTime", None);
        Self { base, d_verifyTime }
    }

    /// Verify that the model m satisfies all assertions in al.
    ///
    /// @param m The candidate model
    /// @param al The input assertions
    /// @return true if each assertion rewrites to true after replacing its
    /// symbols by their (closed) model values.
    pub fn verify(&self, m: &dyn TheoryModel, al: &CDList<Node>) -> bool {
        let _verifyTimer = CodeTimer::new(&self.d_verifyTime, None);
        // expand definitions module and substitutions
        let expDef = ExpandDefs::new(&self.base.env());
        let mut cache: HashMap<Node, Node> = HashMap::default();
        let tls = self.base.env().getTopLevelSubstitutions();
        let sm = tls.get();
        // the substitution mapping symbols to their model values
        let mvs = Subs::default();
        let mut processed: HashSet<Node> = HashSet::default();
        // eikon: the list is copied, so that no borrow of it is held while
        // rewriting.
        let al: Vec<Node> = al.begin().map(|n| n.clone()).collect();
        for assertion in &al {
            // Apply the top-level substitutions, which includes the
            // definitions introduced by define-fun, as well as the
            // substitutions learned during preprocessing. Note that the model
            // values we use below are computed modulo these substitutions as
            // well.
            let mut n = sm.apply(&TNode::from(assertion), None);
            // Expand definitions, which is required for being accurate for
            // operators that expand involving skolems during preprocessing.
            n = expDef.expandDefinitions_cache(&TNode::from(&n), &mut cache);
            n = self.base.rewrite(&n);
            if n.isConst() && *n.getConst::<bool>() {
                // trivially satisfied
                continue;
            }
            // get the model values of the symbols of n
            if !self.addModelValues(m, &n, &mvs, &mut processed) {
                return false;
            }
            // The assertion is satisfied if replacing its symbols by their
            // model values results in a formula that rewrites to true.
            let nv = self.base.rewrite(&mvs.apply(&n));
            if !nv.isConst() || !*nv.getConst::<bool>() {
                return false;
            }
        }
        true
    }

    /// Add the model values of the free symbols of n to mvs, for those not
    /// already in processed. Return false if a symbol has no closed model
    /// value.
    fn addModelValues(
        &self,
        m: &dyn TheoryModel,
        n: &Node,
        mvs: &Subs,
        processed: &mut HashSet<Node>,
    ) -> bool {
        let mut syms: HashSet<Node> = HashSet::default();
        getSymbols(&TNode::from(n), &mut syms);
        for s in &syms {
            if !processed.insert(s.clone()) {
                // already computed the model value of this symbol
                continue;
            }
            let v = m.getValue(&TNode::from(s));
            // The value must be a model value, e.g. a constant or a lambda.
            // Otherwise we do not know how to interpret the symbol.
            if v.isNull() || !m.isValue(&TNode::from(&v)) {
                return false;
            }
            // It furthermore must be closed, so that the substitution below
            // is guaranteed to eliminate all symbols, and so that the value
            // does not depend on the context it is substituted into.
            let mut vsyms: HashSet<Node> = HashSet::default();
            getSymbols(&TNode::from(&v), &mut vsyms);
            if !vsyms.is_empty() || hasFreeVar(&TNode::from(&v)) {
                return false;
            }
            mvs.add(s, Some(&v));
        }
        true
    }
}
