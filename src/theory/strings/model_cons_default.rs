//! Port of src/theory/strings/model_cons_default.{h,cpp}.
//!
//! Default model construction for strings.
//!
//! The solver state and core solver, which cvc5 holds by reference, are
//! `Weak`s. ModelConsDefault implements the ModelCons trait and holds the
//! EnvObj that ModelCons derives from, which nothing reads.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::strings::core_solver::CoreSolver;
use crate::theory::strings::model_cons::ModelCons;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::EqClassIterator;
use crate::util::hash::HashSet;

/// Default model construction for strings
pub struct ModelConsDefault {
    #[allow(dead_code)]
    base: EnvObj,
    /// The solver state object
    d_state: Weak<SolverState>,
    /// The core solver
    d_csolver: Weak<CoreSolver>,
}

impl ModelConsDefault {
    pub fn new(env: &Rc<Env>, state: &Weak<SolverState>, csolver: &Weak<CoreSolver>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_state: state.clone(),
            d_csolver: csolver.clone(),
        }
    }
}

impl ModelCons for ModelConsDefault {
    /// Get string representatives from, which simply takes the
    /// representatives of all terms in termSet.
    fn getStringRepresentativesFrom(
        &self,
        termSet: &BTreeSet<Node>,
        repTypes: &mut HashSet<TypeNode>,
        repSet: &mut BTreeMap<TypeNode, HashSet<Node>>,
        _auxEq: &mut Vec<Node>,
    ) {
        let state = self.d_state.get();
        for s in termSet {
            let tn = s.getType(None);
            if tn.isStringLike() {
                let r = Node::from(&state.getRepresentative(s));
                repSet.entry(tn.clone()).or_default().insert(r);
                repTypes.insert(tn);
            }
        }
    }

    /// Separate by length, which separates the equivalence classes in ns
    /// based on the arrangement of their length terms in the equality
    /// engine. It furthermore computes the model value for each of these
    /// length terms based on the valuation class.
    fn separateByLength(
        &self,
        m: &dyn TheoryModel,
        ns: &[Node],
        cols: &mut Vec<Vec<Node>>,
        lts: &mut Vec<Node>,
    ) {
        let state = self.d_state.get();
        state.separateByLength(ns, cols, lts);
        // look up the values of each length term
        for ll in lts.iter_mut() {
            if ll.isNull() || ll.isConst() {
                continue;
            }
            // Previously we called Valuation::getCandidateModelValue for this
            // purpose, which relied on the arithmetic theory solver to confirm
            // the value of ll. However, it is better to simply ask the model
            // object (which the arithmetic solver has already populated for
            // us). Moreover this avoids assertion failures when using
            // ee-mode=central.
            if m.hasTerm(ll) {
                *ll = m.getRepresentative(ll);
                continue;
            }
            // Note that ll is the representative of the length in the
            // equality engine of this theory, which the model may not know.
            // This is possible when using ee-mode=central, where the
            // representative may e.g. be a polynomial
            // (+ (str.len x) (str.len y)) that the arithmetic solver treats as
            // an auxiliary term and thus does not assign a value to. In this
            // case, we look for a term in the equivalence class of ll whose
            // value is known to the model, e.g. the length term (str.len z)
            // itself.
            let ee = state.getEqualityEngine().expect("an equality engine");
            let mut found = Node::null();
            for n in EqClassIterator::new(ll, &ee) {
                if m.hasTerm(&n) {
                    let nv = m.getRepresentative(&n);
                    if nv.isConst() {
                        found = nv;
                        break;
                    }
                }
            }
            if !found.isNull() {
                *ll = found;
            }
        }
    }

    /// Get the normal form for n from the core solver
    fn getNormalForm(&self, n: &Node) -> Vec<Node> {
        self.d_csolver.get().getNormalForm(n).d_nf.clone()
    }
}
