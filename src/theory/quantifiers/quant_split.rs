//! Port of src/theory/quantifiers/quant_split.{h,cpp}.
//!
//! Dynamic quantifiers splitting.
//!
//! eikon: QuantDSplit is a QuantifiersModule, so it implements that trait,
//! holding `QuantifiersModule_data` as `base` (docs/porting.md,
//! "Inheritance and virtual methods"). It is made by `Rc::new_cyclic`, so
//! that it can give the quantifiers registry a `Weak` to itself as owner
//! (`d_this`). The proof generator, which cvc5 defines in the .cpp file, is
//! private to this file; the module holds it in an `Rc`, as an inference
//! keeps it.
//!
//! Left out, for what safe mode excludes: codatatypes, so the test that a
//! datatype with one constructor is not a codatatype is always true
//! (src/expr/dtype.rs).

use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::options::QuantDSplitMode;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::utils;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::quantifiers::quant_module::{
    QEFFORT_CONFLICT, QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_attributes::{QAttributes, QuantAttributes};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::theory::{EFFORT_FULL, Effort};
use crate::{Assert, DebugUnhandled, Kind, ProofRewriteRule, ProofRule};

/// A proof generator for quantifiers splitting inferences
struct QuantDSplitProofGenerator {
    base: EnvObj,
    /// Mapping from lemmas to their notified index
    d_index: CDHashMap<Node, usize>,
}

impl QuantDSplitProofGenerator {
    fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_index = CDHashMap::new(&base.userContext());
        Self { base, d_index }
    }

    /// Notify that the given lemma used the given variable index to split. We
    /// store this in d_index and use it to guide proof reconstruction above.
    fn notifyLemma(&self, lem: &Node, index: usize) {
        self.d_index.insert(lem, &index);
    }
}

impl ProofGenerator for QuantDSplitProofGenerator {
    /// Get proof for fact. This expects facts of the form
    ///    q = QuantDSplit::split(nm, q, n)
    /// We prove this by:
    ///    ------ QUANT_VAR_REORDERING ---------------------------- QUANT_DT_SPLIT
    ///    q = q'                      q' = QuantDSplit::split(nm, q', 0)
    ///    --------------------------------------------------------------- TRANS
    ///    q = QuantDSplit::split(nm, q, n)
    ///
    /// where the variables in q' is reordered from q such that the variable to
    /// split comes first.
    ///
    /// Note that this elaboration relies on the fact that the variables
    /// introduced for QuantDSplit::split(nm, q', 0) are the same as those for
    /// QuantDSplit::split(nm, q, n), since q and q' have the same body
    /// and these two splits refer to the same variables, which is the basis
    /// for the bound variables introduced (QDSplitVarAttribute).
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let pnm = self.base.env().getProofNodeManager()?;
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        // find the index of the variable that was split for this lemma
        let Some(it) = self.d_index.find(fact) else {
            DebugUnhandled!("QuantDSplitProofGenerator failed to get proof");
            return None;
        };
        let index = *it.get();
        Assert!(fact.getKind() == Kind::EQUAL && fact[0].getKind() == Kind::FORALL);
        let mut q = Node::from(&fact[0]);
        let mut transEq: Vec<Node> = Vec::new();
        if index != 0 {
            // must reorder variables
            let mut newVars: Vec<Node> = vec![Node::from(&q[0][index])];
            for i in 0..q[0].getNumChildren() {
                if i != index {
                    newVars.push(Node::from(&q[0][i]));
                }
            }
            let mut qc: Vec<Node> = q.begin().map(Node::from).collect();
            let nm = self.base.nodeManager();
            qc[0] = nm.mkNode(Kind::BOUND_VAR_LIST, &newVars);
            let qn = nm.mkNode(Kind::FORALL, &qc);
            let eqq = q.eqNode(&qn);
            cdp.addStep(
                &eqq,
                ProofRule::QUANT_VAR_REORDERING,
                &[],
                std::slice::from_ref(&eqq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            transEq.push(eqq);
            q = qn;
        }
        let eqq2 = q.eqNode(&fact[1]);
        cdp.addTheoryRewriteStep(
            &eqq2,
            ProofRewriteRule::QUANT_DT_SPLIT,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        if !transEq.is_empty() {
            transEq.push(eqq2);
            cdp.addStep(
                fact,
                ProofRule::TRANS,
                &transEq,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        "QuantDSplitProofGenerator".to_owned()
    }
}

/// Quantifiers dynamic splitting
///
/// This module identifies quantified formulas that should be "split", e.g.
/// based on datatype constructor case splitting.
///
/// An example of a quantified formula that we may split is the following. Let:
///   optionPair := mkPair( U, U ) | none
/// where U is an uninterpreted sort. The quantified formula:
///   forall x : optionPair. P( x )
/// may be "split" via the lemma:
///   forall x : optionPair. P( x ) <=>
///   ( forall xy : U. P( mkPair( x, y ) ) OR P( none ) )
///
/// Notice that such splitting may lead to exponential behavior, say if we
/// quantify over 32 variables of type optionPair above gives 2^32 disjuncts.
/// This class is used to compute this splitting dynamically, by splitting
/// one variable per quantified formula at a time.
pub struct QuantDSplit {
    base: QuantifiersModule_data,
    /// eikon: this module, for the registry (see the header).
    d_this: Weak<QuantDSplit>,
    /// list of relevant quantifiers asserted in the current context
    d_quant_to_reduce: CDHashMap<Node, usize>,
    /// whether we have instantiated quantified formulas
    d_added_split: CDHashSet<Node>,
    /// Proof generator
    d_pfgen: Option<Rc<QuantDSplitProofGenerator>>,
}

impl QuantDSplit {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
        let d_quant_to_reduce = CDHashMap::new(&base.base.userContext());
        let d_added_split = CDHashSet::new(&base.base.userContext());
        let d_pfgen = if base.base.options().borrow().smt().produceProofs {
            Some(Rc::new(QuantDSplitProofGenerator::new(env)))
        } else {
            None
        };
        Rc::new_cyclic(|w: &Weak<QuantDSplit>| Self {
            base,
            d_this: w.clone(),
            d_quant_to_reduce,
            d_added_split,
            d_pfgen,
        })
    }

    /// Split the index^th variable of quantified formula q based on its possible
    /// constructors. This variable should have datatype type. This method is
    /// used for ProofRewriteRule::QUANT_DT_SPLIT.
    pub fn split(nm: &NodeManager, q: &Node, index: usize) -> Node {
        let mut bvs: Vec<Node> = Vec::new();
        for i in 0..q[0].getNumChildren() {
            if i != index {
                bvs.push(Node::from(&q[0][i]));
            }
        }
        let svar = &q[0][index];
        let tn = svar.getType(None);
        Assert!(tn.isDatatype());
        let mut cons = Vec::new();
        let dt = tn.getDType();
        let bvm = nm.getBoundVarManager();
        let mut varCount = 0;
        for j in 0..dt.getNumConstructors() {
            let mut vars = Vec::new();
            let dtjtn = dt.index(j).getInstantiatedConstructorType(&tn);
            Assert!(dtjtn.getNumChildren() == dt.index(j).getNumArgs() + 1);
            for k in 0..dt.index(j).getNumArgs() {
                let tns = dtjtn.index(k);
                let cacheVal =
                    BoundVarManager::getCacheValue_pair_index(&q[1], &q[0][index], varCount);
                varCount += 1;
                let v = bvm.mkBoundVar(BoundVarId::QUANT_DT_SPLIT, &cacheVal, &tns);
                vars.push(v);
            }
            let mut bvs_cmb = bvs.clone();
            bvs_cmb.extend(vars.iter().cloned());
            let c = utils::mkApplyCons(&tn, &dt, j, &vars);
            let mut body = q[1].substitute(svar, &c, None);
            if !bvs_cmb.is_empty() {
                let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &bvs_cmb);
                let mut children = vec![bvl, body];
                if q.getNumChildren() == 3 {
                    children.push(q[2].substitute(svar, &c, None));
                }
                body = nm.mkNode(Kind::FORALL, children);
            }
            cons.push(body);
        }
        nm.mkAnd(&cons)
    }

    /// Get proof for q = split(nm, q, index).
    pub fn getQuantDtSplitProof(env: &Rc<Env>, q: &Node, index: usize) -> Option<Pf> {
        let qs = Self::split(&env.getNodeManager(), q, index);
        if qs.isNull() {
            return None;
        }
        let eq = q.eqNode(&qs);
        let pg = QuantDSplitProofGenerator::new(env);
        pg.notifyLemma(&eq, index);
        pg.getProofFor(&eq)
    }
}

impl QuantifiersModule for QuantDSplit {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    /// determine whether this quantified formula will be reduced
    fn checkOwnership(&self, q: &Node) {
        // If q is non-standard (marked as sygus, quantifier elimination, etc.),
        // then do no split it.
        let mut qa = QAttributes::default();
        QuantAttributes::computeQuantAttributes(q, &mut qa);
        if !qa.isStandard() {
            return;
        }
        // do not split if there is a trigger
        if qa.d_hasPattern {
            return;
        }
        let mut takeOwnership = false;
        let mut doSplit = false;
        let qreg = self.getQuantifiersRegistry();
        let qbi = qreg.getQuantifiersBoundInference().clone();
        let mode = self
            .base
            .base
            .options()
            .borrow()
            .quantifiers()
            .quantDynamicSplit;
        for i in 0..q[0].getNumChildren() {
            let tn = q[0][i].getType(None);
            if tn.isDatatype() {
                let isFinite = self.base.base.env().isFiniteType(&tn);
                let dt = tn.getDType();
                if !dt.isRecursiveSingleton(&tn) {
                    if mode == QuantDSplitMode::AGG {
                        // split if it is a finite datatype
                        doSplit = isFinite;
                    } else if mode == QuantDSplitMode::DEFAULT
                        && !qbi.isFiniteBound(q, &Node::from(&q[0][i]))
                    {
                        if isFinite {
                            // split if goes from being unhandled -> handled by
                            // finite instantiation. An example is datatypes
                            // with uninterpreted sort fields which are
                            // "interpreted finite" but not "finite".
                            doSplit = true;
                            // we additionally take ownership of this formula,
                            // in other words, we mark it reduced.
                            takeOwnership = true;
                        } else if dt.getNumConstructors() == 1 {
                            // split if only one constructor
                            // eikon: no datatype is a codatatype (see the
                            // header).
                            doSplit = true;
                        }
                    }
                    if doSplit {
                        // store the index to split
                        self.d_quant_to_reduce.insert(q, &i);
                        break;
                    }
                }
            }
        }

        if takeOwnership {
            let m: Weak<dyn QuantifiersModule> = self.d_this.clone();
            qreg.setOwner(q, &m, None);
        }
        // Notice we may not take ownership in some cases, meaning that both the
        // original quantified formula and the split one are generated. This may
        // increase our ability to answer "unsat", since quantifier instantiation
        // heuristics may be more effective for one or the other (see issues #993
        // and 3481).
    }

    /// whether this module needs to check this round
    fn needsCheck(&self, e: Effort) -> bool {
        e >= EFFORT_FULL && !self.d_quant_to_reduce.empty()
    }

    /// Call during quantifier engine's check
    fn check(&self, _e: Effort, quant_e: QEffort) {
        // add lemmas ASAP (they are a reduction)
        if quant_e != QEFFORT_CONFLICT {
            return;
        }
        let m = self.getTermRegistry().getModel();
        let qim = self.getInferenceManager();
        let nm = self.base.base.nodeManager();
        let pg: Option<Rc<dyn ProofGenerator>> =
            self.d_pfgen.clone().map(|p| p as Rc<dyn ProofGenerator>);
        for it in &self.d_quant_to_reduce {
            let q = it.getKey().clone();
            if self.d_added_split.contains(&q) {
                continue;
            }
            if m.isQuantifierAsserted(&q) && m.isQuantifierActive(&q) {
                self.d_added_split.insert(&q);
                let index = *it.get();
                let qsplit = Self::split(&nm, &q, index);
                let lem = q.eqNode(&qsplit);
                // must remember the variable index if proofs are enabled
                if let Some(pfgen) = &self.d_pfgen {
                    pfgen.notifyLemma(&lem, index);
                }
                qim.addPendingLemma(
                    &lem,
                    InferenceId::QUANTIFIERS_DSPLIT,
                    Some(LemmaProperty::NONE),
                    pg.as_ref(),
                    None,
                );
            }
        }
    }

    /// check complete for
    fn checkCompleteFor(&self, q: &Node) -> bool {
        // true if we split q
        self.d_added_split.contains(q)
    }

    /// Identify this module (for debugging, dynamic configuration, etc..)
    fn identify(&self) -> String {
        "QuantDSplit".to_owned()
    }
}
