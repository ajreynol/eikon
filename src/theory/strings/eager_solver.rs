//! Port of src/theory/strings/eager_solver.{h,cpp}.
//!
//! The eager solver.
//!
//! The solver state, which cvc5 holds by reference, is a `Weak`. The
//! equivalence class information that cvc5 passes by pointer, never null
//! (its callers make it first), is passed by reference.
//!
//! `--strings-eager-len-re` does not support proofs, so safe mode refuses it,
//! and nothing sets it: it is always false (docs/porting.md, "Safe mode
//! decides the scope"). So `notifyFact` never goes on to infer length
//! constraints from a regular expression membership, and what only that part
//! reaches is left out: no membership becomes a bound of an integer
//! equivalence class, so `getBoundForLength` is only asked about lengths,
//! and its case for memberships goes, with the regular expression entailment
//! (`d_rent`) that only that case uses. Tracing is not built.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::skolem_manager::SkolemManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::strings::arith_entail::ArithEntail;
use crate::theory::strings::eqc_info::EqcInfo;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, AssertEqual, Kind, Rational};

/// Eager solver, which is responsible for tracking of eager information and
/// reporting conflicts to the solver state.
pub struct EagerSolver {
    // eikon: read only by the part of notifyFact that safe mode never runs
    // (see the header).
    #[allow(dead_code)]
    base: EnvObj,
    /// Reference to the solver state
    d_state: Weak<SolverState>,
    /// Arithmetic entailment
    d_aent: ArithEntail,
}

impl EagerSolver {
    pub fn new(env: &Rc<Env>, state: &Weak<SolverState>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let rr = env.getRewriter();
        Self {
            d_state: state.clone(),
            d_aent: ArithEntail::new(&nm, Some(&rr), None),
            base,
        }
    }

    /// called when a new equivalence class is created
    pub fn eqNotifyNewClass(&self, t: &TNode) {
        let k = t.getKind();
        if k == Kind::STRING_LENGTH {
            // also assume it as upper/lower bound as applicable for the equivalence
            // class info of t.
            let tn = Node::from(t);
            let mut eil: Option<Rc<EqcInfo>> = None;
            for i in 0..2 {
                let b = self.getBoundForLength(&tn, i == 0);
                if b.isNull() {
                    continue;
                }
                if eil.is_none() {
                    eil = self.d_state.get().getOrMakeEqcInfo(&tn, None);
                }
                let e = eil.as_ref().expect("equivalence class information");
                if i == 0 {
                    e.d_firstBound.set(&tn);
                } else if i == 1 {
                    e.d_secondBound.set(&tn);
                }
            }
        } else if t.isConst() {
            let tn = t.getType(None);
            if tn.isStringLike() || tn.isInteger() {
                let tt = Node::from(t);
                let ei = self
                    .d_state
                    .get()
                    .getOrMakeEqcInfo(&tt, None)
                    .expect("equivalence class information");
                ei.d_firstBound.set(&tt);
                ei.d_secondBound.set(&tt);
            }
        } else if k == Kind::STRING_CONCAT {
            let tt = Node::from(t);
            self.addEndpointsToEqcInfo(&tt, &tt, &tt);
        }
    }

    /// called when two equivalence classes merge
    pub fn eqNotifyMerge(&self, e1: &EqcInfo, t1: &TNode, e2: &EqcInfo, t2: &TNode) {
        // check for conflict; if there is one, we are done
        self.checkForMergeConflict(&Node::from(t1), &Node::from(t2), e1, e2);
    }

    /// add endpoints to eqc info
    ///
    /// This method is called when term t is the explanation for why equivalence
    /// class eqc may have a constant endpoint due to a concatenation term concat.
    /// For example, we may call this method on:
    ///   t := (str.++ x y), concat := (str.++ x y), eqc
    /// for some eqc that is currently equal to t. Another example is:
    ///   t := (str.in.re z (re.++ r s)), concat := (re.++ r s), eqc
    /// for some eqc that is currently equal to z.
    ///
    /// Returns true if we are in conflict, that is, a conflict was sent via the
    /// inference manager.
    fn addEndpointsToEqcInfo(&self, t: &Node, concat: &Node, eqc: &Node) -> bool {
        Assert!(concat.getKind() == Kind::STRING_CONCAT || concat.getKind() == Kind::REGEXP_CONCAT);
        let mut ei: Option<Rc<EqcInfo>> = None;
        // check each side
        for r in 0..2 {
            let index = if r == 0 {
                0
            } else {
                concat.getNumChildren() - 1
            };
            let c = utils::getConstantComponent(&concat[index]);
            if !c.isNull() {
                if ei.is_none() {
                    ei = self.d_state.get().getOrMakeEqcInfo(eqc, None);
                }
                let e = ei.as_ref().expect("equivalence class information");
                if self.addEndpointConst(e, t, &c, r == 1) {
                    return true;
                }
            }
        }
        false
    }

    /// Check for conflict when merging equivalence classes with the given info,
    /// return true if we are in conflict.
    fn checkForMergeConflict(&self, a: &Node, b: &Node, ea: &EqcInfo, eb: &EqcInfo) -> bool {
        AssertEqual!(a.getType(None), b.getType(None));
        // usages of isRealOrInt are only due to subtyping, where seq.nth for
        // sequences of Real are merged to integer equivalence classes
        Assert!(a.getType(None).isStringLike() || a.getType(None).isRealOrInt());
        // check prefix, suffix
        for i in 0..2 {
            let n = if i == 0 {
                eb.d_firstBound.get().clone()
            } else {
                eb.d_secondBound.get().clone()
            };
            if !n.isNull() {
                let isConflict = if a.getType(None).isStringLike() {
                    self.addEndpointConst(ea, &n, &Node::null(), i == 1)
                } else {
                    self.addArithmeticBound(ea, &n, i == 0)
                };
                if isConflict {
                    return true;
                }
            }
        }
        false
    }

    /// notify fact, called when a fact is asserted to theory of strings
    pub fn notifyFact(&self, atom: &TNode, polarity: bool, _fact: &TNode, _isInternal: bool) {
        if atom.getKind() == Kind::STRING_IN_REGEXP
            && polarity
            && atom[1].getKind() == Kind::REGEXP_CONCAT
        {
            let ee = self
                .d_state
                .get()
                .getEqualityEngine()
                .expect("an equality engine");
            let eqc = Node::from(&ee.getRepresentative(&atom[0]));
            // add prefix constraints; if in conflict, we are done
            self.addEndpointsToEqcInfo(&Node::from(atom), &Node::from(&atom[1]), &eqc);
            // eikon: cvc5 goes on to infer length constraints only when
            // --strings-eager-len-re is on, which it never is in safe mode
            // (see the header).
        }
    }

    /// add endpoint constant, return true if in conflict
    fn addEndpointConst(&self, e: &EqcInfo, t: &Node, c: &Node, isSuf: bool) -> bool {
        Assert!(!t.isNull());
        let conf = e.addEndpointConst(t, c, isSuf);
        if !conf.isNull() {
            self.d_state.get().setPendingMergeConflict(
                &conf,
                InferenceId::STRINGS_PREFIX_CONFLICT,
                Some(isSuf),
            );
            return true;
        }
        false
    }

    /// add arithmetic bound, return true if in conflict
    fn addArithmeticBound(&self, e: &EqcInfo, t: &Node, isLower: bool) -> bool {
        Assert!(!t.isNull());
        let tb = if t.isConst() {
            t.clone()
        } else {
            self.getBoundForLength(t, isLower)
        };
        Assert!(
            !tb.isNull() && tb.isConst() && tb.getType(None).isRealOrInt(),
            "Unexpected bound {:?} from {:?}",
            tb,
            t
        );
        let br = tb.getConst::<Rational>().clone();
        let prev = if isLower {
            e.d_firstBound.get().clone()
        } else {
            e.d_secondBound.get().clone()
        };
        // check if subsumed
        if !prev.isNull() {
            // convert to bound
            let prevb = if prev.isConst() {
                prev.clone()
            } else {
                self.getBoundForLength(&prev, isLower)
            };
            Assert!(!prevb.isNull() && prevb.isConst() && prevb.getType(None).isRealOrInt());
            let prevbr = prevb.getConst::<Rational>().clone();
            if prevbr == br || (br < prevbr) == isLower {
                // subsumed
                return false;
            }
        }
        let prevo = if isLower {
            e.d_secondBound.get().clone()
        } else {
            e.d_firstBound.get().clone()
        };
        if !prevo.isNull() {
            // are we in conflict?
            let prevob = if prevo.isConst() {
                prevo.clone()
            } else {
                self.getBoundForLength(&prevo, !isLower)
            };
            Assert!(!prevob.isNull() && prevob.isConst() && prevob.getType(None).isRealOrInt());
            let prevobr = prevob.getConst::<Rational>().clone();
            if prevobr != br && (prevobr < br) == isLower {
                // conflict
                let ret = EqcInfo::mkMergeConflict(t, &prevo, true);
                self.d_state.get().setPendingMergeConflict(
                    &ret,
                    InferenceId::STRINGS_ARITH_BOUND_CONFLICT,
                    None,
                );
                return true;
            }
        }
        if isLower {
            e.d_firstBound.set(t);
        } else {
            e.d_secondBound.set(t);
        }
        false
    }

    /// get bound for length term or regular expression membership
    ///
    /// eikon: for a length term only (see the header).
    fn getBoundForLength(&self, t: &Node, isLower: bool) -> Node {
        Assert!(t.getKind() == Kind::STRING_LENGTH);
        // it is prohibitively expensive to convert to original form and rewrite,
        // since this may invoke the rewriter on lengths of complex terms. Instead,
        // we convert to original term the argument, then call the utility method
        // for computing the length of the argument, implicitly under an application
        // of length (ArithEntail::getConstantBoundLength).
        // convert to original form
        let olent = SkolemManager::getOriginalForm(&Node::from(&t[0]));
        // get the bound
        self.d_aent.getConstantBoundLength(&olent, Some(isLower))
    }
}
