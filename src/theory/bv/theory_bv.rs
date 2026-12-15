//! Port of src/theory/bv/theory_bv.{h,cpp}.
//!
//! Theory of bit-vectors.
//!
//! TheoryBV owns its internal solver, theory state, inference manager and
//! notification class, as in cvc5; the state and the inference manager are
//! in `Rc`s so that Theory and the internal solver can point to them
//! (docs/porting.md, "Inheritance and virtual methods").
//!
//! Safe mode leaves one internal solver: it always sets
//! `--bv-solver=bitblast-internal` and refuses the option, so the
//! `BVSolverBitblast` branch of the constructor is left out. The branches on
//! the expert options `bitwiseEq` and `rwExtendEq` in `ppStaticRewrite` are
//! left out, as safe mode refuses expert options and both default to false.
//! `solveBVAsInt` is always off in safe mode, so `ppRewrite` always
//! eliminates overflow operators. Trace output is omitted, as in the safe
//! build.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use crate::context::cdo::CDO;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::bv::bv_pp_assert::BvPpAssert;
use crate::theory::bv::bv_solver::BVSolver;
use crate::theory::bv::bv_solver_bitblast_internal::BVSolverBitblastInternal;
use crate::theory::bv::proof_checker::BVProofRuleChecker;
use crate::theory::bv::theory_bv_rewrite_rules::{
    RewriteRule, RewriteRuleId::SolveEq, RewriteRuleId::UltAddOne,
};
use crate::theory::bv::theory_bv_rewriter::TheoryBVRewriter;
use crate::theory::bv::utils;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::output_channel::OutputChannel;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{Effort, Theory, Theory_data, Theory_ppAssert};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_eq_notify::TheoryEqNotifyClass;
use crate::theory::theory_id::THEORY_BV;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::{EqualityStatus, Valuation};
use crate::util::hash::HashMap;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, Kind};

struct Statistics {
    #[allow(dead_code)]
    d_solveSubstitutions: IntStat,
}

pub struct TheoryBV {
    base: Theory_data,
    /// Internal BV solver.
    d_internal: Box<dyn BVSolver>,
    /// The preprocess assertion utility.
    d_ppAssert: Rc<BvPpAssert>,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<TheoryBVRewriter>,
    /// A (default) theory state object
    #[allow(dead_code)]
    d_state: Rc<TheoryState_data>,
    /// A (default) theory inference manager.
    #[allow(dead_code)]
    d_im: Rc<TheoryInferenceManager_data>,
    /// The notify class for equality engine.
    d_notify: Rc<TheoryEqNotifyClass>,
    /// Flag indicating whether `d_modelCache` should be invalidated.
    d_invalidateModelCache: CDO<bool>,
    /// Indicates whether getValue() is called during postCheck().
    d_inPostCheck: Cell<bool>,
    /// Model cache for getValue().
    d_modelCache: RefCell<HashMap<Node, Node>>,
    #[allow(dead_code)]
    d_stats: Statistics,
    /// Proof rule checker
    d_checker: Rc<BVProofRuleChecker>,
}

impl TheoryBV {
    pub fn new(
        env: &Rc<Env>,
        out: &Rc<dyn OutputChannel>,
        valuation: Valuation,
        name: Option<&str>,
    ) -> Rc<Self> {
        let name = name.unwrap_or("");
        Rc::new_cyclic(|this: &Weak<TheoryBV>| {
            let base = Theory_data::new(THEORY_BV, env, out, &valuation, Some(name));
            let nm = env.getNodeManager();
            let d_ppAssert = BvPpAssert::new(env, &valuation);
            let d_rewriter = Rc::new(TheoryBVRewriter::new(&nm));
            let d_state = Rc::new(TheoryState_data::new(env, &valuation));
            let theory: Weak<dyn Theory> = this.clone();
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_state) as Weak<dyn TheoryState>;
            let d_im = Rc::new(TheoryInferenceManager_data::new(
                env,
                &theory,
                &state,
                "theory::bv::",
                None,
            ));
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>;
            let d_notify = Rc::new(TheoryEqNotifyClass::new(&im));
            let d_invalidateModelCache = CDO::new(&base.base.context(), Some(&true));
            let d_stats = Statistics {
                d_solveSubstitutions: base
                    .base
                    .statisticsRegistry()
                    .registerInt("theory::bv::NumSolveSubstitutions", None),
            };
            let d_checker = Rc::new(BVProofRuleChecker::new(&nm));
            // eikon: safe mode always uses the bitblast-internal solver
            // (see the header).
            let d_internal: Box<dyn BVSolver> =
                Box::new(BVSolverBitblastInternal::new(env, &state, &im));
            base.setTheoryState(state);
            base.setInferenceManager(im);
            Self {
                base,
                d_internal,
                d_ppAssert,
                d_rewriter,
                d_state,
                d_im,
                d_notify,
                d_invalidateModelCache,
                d_inPostCheck: Cell::new(false),
                d_modelCache: RefCell::new(HashMap::default()),
                d_stats,
                d_checker,
            }
        })
    }

    /// Get the current value of `node`.
    fn getValue(&self, node: &TNode) -> Node {
        Assert!(self.d_inPostCheck.get() || self.d_internal.isModelConsistent());

        if *self.d_invalidateModelCache.get() {
            self.d_modelCache.borrow_mut().clear();
        }
        self.d_invalidateModelCache.set(&false);

        let mut visit: Vec<TNode> = Vec::new();

        visit.push(node.clone());
        while let Some(cur) = visit.pop() {
            let it = self.d_modelCache.borrow().get(&cur).cloned();
            if it.as_ref().is_some_and(|v| !v.isNull()) {
                continue;
            }

            if cur.isConst() {
                self.d_modelCache
                    .borrow_mut()
                    .insert(Node::from(&cur), Node::from(&cur));
                continue;
            }

            let mut value = self.d_internal.getValue(&cur, false);
            if value.isConst() {
                self.d_modelCache
                    .borrow_mut()
                    .insert(Node::from(&cur), value);
                continue;
            }

            if <dyn Theory>::isLeafOf(&cur, THEORY_BV, None) {
                value = self.d_internal.getValue(&cur, true);
                self.d_modelCache
                    .borrow_mut()
                    .insert(Node::from(&cur), value);
                continue;
            }

            if it.is_none() {
                visit.push(cur.clone());
                self.d_modelCache
                    .borrow_mut()
                    .insert(Node::from(&cur), Node::null());
                visit.extend(cur.begin().cloned());
            } else {
                // it->second.isNull()
                let mut nb = NodeBuilder::new(&self.base.base.nodeManager(), Some(cur.getKind()));
                if cur.getMetaKind() == crate::expr::metakind::metakind::PARAMETERIZED {
                    nb.append(cur.getOperator());
                }

                for child in cur.begin() {
                    let v = self
                        .d_modelCache
                        .borrow()
                        .get(child)
                        .cloned()
                        .expect("a value for each child");
                    Assert!(v.isConst());
                    nb.append(&v);
                }
                let r = self.base.base.rewrite(&nb.constructNode());
                self.d_modelCache.borrow_mut().insert(Node::from(&cur), r);
            }
        }

        self.d_modelCache
            .borrow()
            .get(node)
            .cloned()
            .expect("a value for the node")
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryBV {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryBV::new(env, out, valuation, None)
    }
}

impl Theory for TheoryBV {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    /// get the official theory rewriter of this theory
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    /// get the proof checker of this theory
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    /// Returns true if we need an equality engine. If so, we initialize the
    /// information regarding how it should be setup. For details, see the
    /// documentation in Theory::needsEqualityEngine.
    fn needsEqualityEngine(&self, esi: &mut EeSetupInfo) -> bool {
        let need_ee = self.d_internal.needsEqualityEngine(esi);

        // Set up default notify class for equality engine.
        if need_ee && esi.d_notify.is_none() {
            esi.d_notify = Some(self.d_notify.clone());
            esi.d_name = "theory::bv::ee".to_owned();
        }

        need_ee
    }

    /// finish initialization
    fn finishInit(&self) {
        // eikon: cvc5 first marks BITVECTOR_ACKERMANNIZE_UDIV and
        // BITVECTOR_ACKERMANNIZE_UREM semi-evaluated in getModelValue;
        // nothing builds those kinds, and eikon does not have them
        // (theory/bv/theory_bv_type_rules).
        self.d_internal.finishInit();

        if let Some(ee) = self.getEqualityEngine() {
            let eagerEval = self.base.base.options().borrow().bv().bvEagerEval;
            // The kinds we are treating as function application in congruence
            ee.addFunctionKind(Kind::BITVECTOR_CONCAT, eagerEval, false);
            ee.addFunctionKind(Kind::BITVECTOR_MULT, eagerEval, false);
            ee.addFunctionKind(Kind::BITVECTOR_ADD, eagerEval, false);
            ee.addFunctionKind(Kind::BITVECTOR_EXTRACT, eagerEval, false);
        }
    }

    fn preRegisterTerm(&self, node: &TNode) {
        self.d_internal.preRegisterTerm(node);

        if let Some(ee) = self.getEqualityEngine() {
            if node.getKind() == Kind::EQUAL {
                self.d_state.addEqualityEngineTriggerPredicate(node);
            } else {
                ee.addTerm(node);
            }
        }
    }

    fn preCheck(&self, e: Effort) -> bool {
        self.d_internal.preCheck(e)
    }

    fn postCheck(&self, e: Effort) {
        self.d_inPostCheck.set(true);
        self.d_invalidateModelCache.set(&true);
        self.d_internal.postCheck(e);
        self.d_inPostCheck.set(false);
    }

    fn preNotifyFact(
        &self,
        atom: &TNode,
        pol: bool,
        fact: &TNode,
        isPrereg: bool,
        isInternal: bool,
    ) -> bool {
        self.d_internal
            .preNotifyFact(atom, pol, fact, isPrereg, isInternal)
    }

    fn notifyFact(&self, atom: &TNode, pol: bool, fact: &TNode, isInternal: bool) {
        self.d_internal.notifyFact(atom, pol, fact, isInternal);
    }

    fn needsCheckLastEffort(&self) -> bool {
        self.d_internal.needsCheckLastEffort()
    }

    fn propagate(&self, e: Effort) {
        self.d_internal.propagate(e);
    }

    fn explain(&self, node: &TNode) -> TrustNode {
        self.d_internal.explain(node)
    }

    /// Collect model values in m based on the relevant terms given by termSet.
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        self.d_internal.collectModelValues(m, termSet)
    }

    fn computeRelevantTerms(&self, termSet: &mut BTreeSet<Node>) {
        self.d_internal.computeRelevantTerms(termSet);
    }

    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        let status = self.d_internal.getEqualityStatus(a, b);

        if status == EqualityStatus::EQUALITY_UNKNOWN {
            let value_a = self.getValue(a);
            let value_b = self.getValue(b);

            if value_a.isNull() || value_b.isNull() {
                return status;
            }

            if value_a == value_b {
                return EqualityStatus::EQUALITY_TRUE_IN_MODEL;
            }
            return EqualityStatus::EQUALITY_FALSE_IN_MODEL;
        }
        status
    }

    fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        let k = tin.getNode().getKind();
        if k == Kind::EQUAL {
            let status = Theory_ppAssert(self, tin, outSubstitutions);
            if status {
                return status;
            }
            if self.d_ppAssert.ppAssert(tin, outSubstitutions) {
                return true;
            }
        }
        false
    }

    fn ppRewrite(&self, t: &TNode, _lems: &mut Vec<SkolemLemma>) -> TrustNode {
        let mut res = Node::from(t);
        // useful on QF_BV/space/ndist
        if RewriteRule::<{ UltAddOne as u32 }>::applies(t) {
            res = RewriteRule::<{ UltAddOne as u32 }>::run::<false>(t);
        }
        // When int-blasting, it is better to handle most overflow operators
        // natively, rather than to eliminate them eagerly.
        // eikon: solveBVAsInt is always off in safe mode (see the header).
        res = TheoryBVRewriter::eliminateOverflows(&res);

        if res != *t {
            return TrustNode::mkTrustRewrite(&Node::from(t), &res, None);
        }

        self.d_internal.ppRewrite(t)
    }

    fn ppStaticRewrite(&self, atom: &TNode) -> TrustNode {
        let k = atom.getKind();
        if k == Kind::EQUAL && RewriteRule::<{ SolveEq as u32 }>::applies(atom) {
            let res = RewriteRule::<{ SolveEq as u32 }>::run::<false>(atom);
            if res != *atom {
                return TrustNode::mkTrustRewrite(&Node::from(atom), &res, None);
            }
        }
        // eikon: the bitwiseEq and rwExtendEq branches are left out (see the
        // header).
        TrustNode::null()
    }

    fn presolve(&self) {
        self.d_internal.presolve();
    }

    fn notifySharedTerm(&self, t: &TNode) {
        self.d_internal.notifySharedTerm(t);
    }

    fn identify(&self) -> String {
        String::from("TheoryBV")
    }

    fn ppStaticLearn(&self, in_: &TNode, learned: &mut Vec<TrustNode>) {
        if in_.getKind() == Kind::EQUAL {
            // Only useful in combination with --bv-intro-pow2 on
            // QF_BV/pspace/power2sum benchmarks.
            //
            // Matches for equality:
            //
            // (= (bvadd (bvshl 1 x) (bvshl 1 y)) (bvshl 1 z))
            //
            // and does case analysis on the sum of two power of twos.
            if (in_[0].getKind() == Kind::BITVECTOR_ADD && in_[1].getKind() == Kind::BITVECTOR_SHL)
                || (in_[1].getKind() == Kind::BITVECTOR_ADD
                    && in_[0].getKind() == Kind::BITVECTOR_SHL)
            {
                let p = if in_[0].getKind() == Kind::BITVECTOR_ADD {
                    in_[0].clone()
                } else {
                    in_[1].clone()
                };
                let s = if in_[0].getKind() == Kind::BITVECTOR_ADD {
                    in_[1].clone()
                } else {
                    in_[0].clone()
                };

                if p.getNumChildren() == 2
                    && p[0].getKind() == Kind::BITVECTOR_SHL
                    && p[1].getKind() == Kind::BITVECTOR_SHL
                    && utils::isOne(&s[0])
                    && utils::isOne(&p[0][0])
                    && utils::isOne(&p[1][0])
                {
                    let nm = self.base.base.nodeManager();
                    let zero = utils::mkZero(&nm, utils::getSize(&s));
                    let b = p[0].clone();
                    let c = p[1].clone();
                    // (s : 1 << S) = (b : 1 << B) + (c : 1 << C)
                    let b_eq_0 = b.eqNode(&zero);
                    let c_eq_0 = c.eqNode(&zero);
                    let b_eq_c = b.eqNode(&c);

                    let dis = nm.mkNode(Kind::OR, (&b_eq_0, &c_eq_0, &b_eq_c));
                    let imp = in_.impNode(&dis);
                    let trn = TrustNode::mkTrustLemma(&imp, None);
                    learned.push(trn);
                }
            }
        }

        self.d_internal.ppStaticLearn(in_, learned);
    }
}
