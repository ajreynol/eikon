//! Port of src/theory/strings/code_point_solver.{h,cpp}.
//!
//! Sub-solver for the theory of strings that reasons about the injectivity of
//! `str.to_code`.
//!
//! The solvers, state, inference manager and term registry, which cvc5 holds
//! by reference, are `Weak`s. The lists read from the base and core solvers
//! are copied before inferences are sent, so that no borrow of them is held
//! across the call. The tracing is left out.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::strings::base_solver::BaseSolver;
use crate::theory::strings::core_solver::CoreSolver;
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::word::Word;
use crate::theory::theory_state::TheoryState;
use crate::{Kind, Rational};

pub struct CodePointSolver {
    base: EnvObj,
    /// The solver state object
    d_state: Weak<SolverState>,
    /// The (custom) output channel of the theory of strings
    d_im: Weak<InferenceManager>,
    /// Reference to the term registry of theory of strings
    d_termReg: Weak<TermRegistry>,
    /// reference to the base solver, used for certain queries
    d_bsolver: Weak<BaseSolver>,
    /// The core solver
    d_csolver: Weak<CoreSolver>,
    /// Commonly used constants
    d_negOne: Node,
}

impl CodePointSolver {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<SolverState>,
        im: &Weak<InferenceManager>,
        tr: &Weak<TermRegistry>,
        bs: &Weak<BaseSolver>,
        cs: &Weak<CoreSolver>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_negOne = base.nodeManager().mkConstInt(&Rational::from(-1i64));
        Self {
            base,
            d_state: s.clone(),
            d_im: im.clone(),
            d_termReg: tr.clone(),
            d_bsolver: bs.clone(),
            d_csolver: cs.clone(),
            d_negOne,
        }
    }

    /// check codes
    ///
    /// This inference schema ensures that constraints between str.code terms
    /// are satisfied by models that correspond to extensions of the current
    /// assignment. In particular, this method ensures that str.code can be
    /// given an interpretation that is injective for string arguments with
    /// length one. It may add lemmas of the form:
    ///   str.code(x) == -1 V str.code(x) != str.code(y) V x == y
    pub fn checkCodes(&self) {
        let termReg = self.d_termReg.get();
        // ensure that lemmas regarding str.code been added for each constant
        // string of length one
        if !termReg.hasStringCode() {
            return;
        }
        let state = self.d_state.get();
        let im = self.d_im.get();
        let nm = self.base.nodeManager();
        // We construct a mapping from string equivalent classes to code point
        // applications. This mapping contains entries:
        // (1) r -> (str.to_code t) where r is the representative of t and the
        // term (str.to_code t) occurs in the equality engine.
        // (2) c -> (str.to_code k) where c is a string constant of length one
        // and c occurs in the equality engine (as a representative).
        // This mapping omits str.to_code terms that are already equal to -1.
        let mut codes: BTreeMap<Node, Node> = BTreeMap::new();
        let seqc: Vec<Node> = self.d_bsolver.get().getStringLikeEqc().clone();
        for eqc in &seqc {
            if !eqc.getType(None).isString() {
                continue;
            }
            let codeArg;
            if eqc.isConst() {
                // only relevant for injectivity if length is 1 (e.g. it has a
                // valid code point)
                if Word::getLength(eqc) != 1 {
                    continue;
                }
                codeArg = termReg.ensureProxyVariableFor(eqc);
            } else {
                let ei = state.getOrMakeEqcInfo(eqc, Some(false));
                match ei {
                    Some(ei) if !ei.d_codeTerm.get().isNull() => {
                        codeArg = ei.d_codeTerm.get().clone();
                    }
                    _ => continue,
                }
            }
            let vc = nm.mkNode(Kind::STRING_TO_CODE, &codeArg);
            // only relevant for injectivity if not already equal to negative
            // one
            if state.areEqual(&vc, &self.d_negOne) {
                continue;
            }
            codes.insert(eqc.clone(), vc);
        }
        if im.hasProcessed() || codes.len() <= 1 {
            return;
        }
        // Now, ensure that str.code is injective. We only apply injectivity
        // for pairs of terms that are disequal. We check pairs of disequal
        // terms by iterating over the disequalities in getRelevantDeq.
        let ee = state.getEqualityEngine().expect("an equality engine");
        let rlvDeq: Vec<Node> = self.d_csolver.get().getRelevantDeq().clone();
        for eq in &rlvDeq {
            let mut foundCodePair = true;
            let mut r: [Node; 2] = [Node::null(), Node::null()];
            let mut c: [Node; 2] = [Node::null(), Node::null()];
            for i in 0..2 {
                r[i] = Node::from(&ee.getRepresentative(&eq[i]));
                match codes.get(&r[i]) {
                    None => {
                        foundCodePair = false;
                        break;
                    }
                    Some(ci) => c[i] = ci.clone(),
                }
            }
            if !foundCodePair {
                continue;
            }
            if state.areDisequal(&c[0], &c[1]) {
                // code already disequal
                continue;
            }
            let eq_no = c[0].eqNode(&self.d_negOne);
            let mut deq = c[0].eqNode(&c[1]).negate();
            let eqn = Node::from(&c[0][0]).eqNode(&c[1][0]);
            // str.code(x)==-1 V str.code(x)!=str.code(y) V x==y
            let inj_lem = nm.mkNode(Kind::OR, (&eq_no, &deq, &eqn));
            deq = self.base.rewrite(&deq);
            im.addPendingPhaseRequirement(&deq, false);
            let emptyVec: Vec<Node> = Vec::new();
            im.sendInference(
                &emptyVec,
                &inj_lem,
                InferenceId::STRINGS_CODE_INJ,
                None,
                None,
            );
        }
    }
}
