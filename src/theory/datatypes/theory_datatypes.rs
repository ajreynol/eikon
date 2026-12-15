//! Port of src/theory/datatypes/theory_datatypes.{h,cpp}.
//!
//! Theory of algebraic datatypes.
//!
//! TheoryDatatypes owns its theory state, inference manager and notification
//! class, as in cvc5; they are in `Rc`s so that Theory, the equality engine
//! and the inferences can point to them (docs/porting.md, "Inheritance and
//! virtual methods"). The information of an equivalence class, which cvc5
//! allocates and keeps for the life of the theory, is an `Rc<EqcInfo>`, and
//! cvc5's `EqcInfo*` is an `Option<Rc<EqcInfo>>`. What cvc5 keeps in
//! `std::map`s is in `BTreeMap`s, which iterate in the same order. Methods
//! that call out (to the inference manager, the equality engine or the
//! rewriter) hold no borrow of these maps, since those calls can come back:
//! a lemma preregisters its terms, and a sent inference marks its class as
//! instantiated.
//!
//! The rewriter is made with an evaluator made as Env makes its own, as
//! cvc5 passes the environment's evaluator, which eikon's Env does not share
//! (`Env::getEvaluator`).
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"):
//! - codatatypes, which eikon does not have (src/expr/dtype.rs; docs/
//!   cvc5-changes.md, "Codatatypes get past safe mode"): `separateBisimilar`,
//!   `getCodatatypesValue`, the codatatype branches of `checkCycles`,
//!   `searchForCycle`, `collectModelValues` and `preRegisterTerm`, and,
//!   since only a codatatype is a recursive singleton, the recursive
//!   singleton case of `checkSplit` with `getSingletonLemma`,
//!   `d_singleton_lemma` and `d_singleton_eq`;
//! - nullables and `match`, which the IllegalChecker refuses: the eager
//!   proof generator `d_epg` of `NULLABLE_LIFT` in `ppRewrite`, and the case
//!   MATCH of `preRegisterTerm`;
//! - the branches of the expert options `dtBinarySplit`, `dtBlastSplits`
//!   and `dtCyclic`, `dtNestedRec` and `dtPoliteOptimize`, which keep their
//!   defaults (false, false and true, false and true); and `dtSharedSelectors`,
//!   which SetDefaults sets only for SyGuS, and which is read here as cvc5
//!   reads it.
//!
//! `d_sygusExtension` is made in `finishInit`, which takes `&self`, so it is
//! in a `RefCell`. `printModelDebug` prints only to trace tags, and is left
//! out with the Trace statements, as tracing is not built.
//!
//! cvc5's members `d_conflictNode` and `d_uc_to_fresh_var`, which nothing
//! uses, the methods `assertFact` and `addCarePairs`, which it declares but
//! never defines, and the unused locals `typ_enum_map` and `typ_enum` of
//! `collectModelValues` and `fconsIndex` of `checkSplit`, are left out
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::dtype::DType;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_trie::TNodeTrie;
use crate::expr::node_trie_algorithm::nodeTriePathPairProcess;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::logic_exception::LogicException;
use crate::theory::care_pair_argument_callback::CarePairArgumentCallback;
use crate::theory::datatypes::datatypes_rewriter::DatatypesRewriter;
use crate::theory::datatypes::inference_manager::InferenceManager;
use crate::theory::datatypes::proof_checker::DatatypesProofRuleChecker;
use crate::theory::datatypes::sygus_extension::SygusExtension;
use crate::theory::datatypes::utils;
use crate::theory::ee_setup_info::EeSetupInfo;
use crate::theory::evaluator::Evaluator;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::output_channel::OutputChannel;
use crate::theory::skolem_lemma::SkolemLemma;
use crate::theory::theory::{EFFORT_FULL, EFFORT_LAST_CALL, Effort, Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_eq_notify::TheoryEqNotifyClass;
use crate::theory::theory_id::{THEORY_DATATYPES, TheoryId};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::theory::uf::equality_engine_notify::EqualityEngineNotify;
use crate::theory::valuation::{EqualityStatus, Valuation};
use crate::util::rational::Rational;
use crate::{Assert, Kind, throw};

type NodeUIntMap = CDHashMap<Node, usize>;
type BoolMap = CDHashMap<Node, bool>;
type NodeMap = CDHashMap<Node, Node>;

/// notification class for equality engine
pub struct NotifyClass {
    base: TheoryEqNotifyClass,
    d_dt: Weak<TheoryDatatypes>,
}

impl NotifyClass {
    pub fn new(im: &Weak<dyn TheoryInferenceManager>, dt: &Weak<TheoryDatatypes>) -> Self {
        Self {
            base: TheoryEqNotifyClass::new(im),
            d_dt: dt.clone(),
        }
    }
}

impl EqualityEngineNotify for NotifyClass {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.base.eqNotifyTriggerPredicate(predicate, value)
    }

    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        self.base.eqNotifyTriggerTermEquality(tag, t1, t2, value)
    }

    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        self.base.eqNotifyConstantTermMerge(t1, t2);
    }

    fn eqNotifyNewClass(&self, t: &TNode) {
        self.d_dt.get().eqNotifyNewClass(t);
    }

    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        self.d_dt.get().eqNotifyMerge(t1, t2);
    }

    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        self.base.eqNotifyDisequal(t1, t2, reason);
    }
}

/// equivalence class info
/// d_inst is whether the instantiate rule has been applied,
/// d_constructor is a node of kind APPLY_CONSTRUCTOR (if any) in this
/// equivalence class, d_selectors is whether a selector has been applied to
/// this equivalence class.
pub struct EqcInfo {
    /// Whether we have instantiated this eqc, that is, whether the inference
    /// computed by the instantiate rule for this eqc was sent. Note this is
    /// set when that inference is sent (see
    /// TheoryDatatypes::notifyInstantiate) and not when it is computed, since
    /// the latter may be discarded before being sent, which would leave this
    /// field set for an eqc that never receives a constructor.
    pub d_inst: CDO<bool>,
    /// constructor equal to this eqc
    pub d_constructor: CDO<Node>,
    /// all selectors whose argument is this eqc
    pub d_selectors: CDO<bool>,
}

impl EqcInfo {
    pub fn new(c: &Context) -> Self {
        Self {
            d_inst: CDO::new(c, Some(&false)),
            d_constructor: CDO::new(c, Some(&Node::null())),
            d_selectors: CDO::new(c, Some(&false)),
        }
    }

    fn constructor(&self) -> Node {
        self.d_constructor.get().clone()
    }
}

type EqcInfoP = Option<Rc<EqcInfo>>;

/// Does the (possibly null) eqc have a recorded constructor?
fn hasConstructor(eqc: &EqcInfoP) -> bool {
    eqc.as_ref()
        .is_some_and(|e| !e.d_constructor.get().isNull())
}

pub struct TheoryDatatypes {
    base: Theory_data,
    /// skolems for terms
    d_term_sk: NodeMap,
    /// information necessary for equivalence classes
    d_eqc_info: RefCell<BTreeMap<Node, Rc<EqcInfo>>>,
    //---------------------------------labels
    /// labels for each equivalence class
    ///
    /// For each eqc r, d_labels[r] is testers that hold for this equivalence
    /// class, either:
    /// a list of equations of the form
    ///   NOT is_[constructor_1]( t1 )...NOT is_[constructor_n]( tn ), each of
    ///   which are unique testers, n is less than the number of possible
    ///   constructors for t minus one,
    /// or a list of equations of the form
    ///   NOT is_[constructor_1]( t1 )...NOT is_[constructor_n]( tn ) followed
    ///   by is_[constructor_(n+1)]( t{n+1} ), each of which is a unique
    ///   tester.
    /// In both cases, t1, ..., tn, t{n+1} are terms in the equivalence class
    /// of r.
    ///
    /// We store this list in a context-dependent way, using the four data
    /// structures below. The three vectors d_labels_data, d_labels_args, and
    /// d_labels_tindex store the tester applications, their arguments and the
    /// tester index of the application. The map d_labels stores the number of
    /// values in these vectors that is valid in the current context (this is
    /// an optimization that ensures we don't need to pop data when changing
    /// SAT contexts).
    d_labels: NodeUIntMap,
    /// the tester applications
    d_labels_data: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// the argument of each node in d_labels_data
    d_labels_args: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// the tester index of each node in d_labels_data
    d_labels_tindex: RefCell<BTreeMap<Node, Vec<u32>>>,
    //---------------------------------end labels
    /// selector apps for eqch equivalence class
    d_selector_apps: NodeUIntMap,
    d_selector_apps_data: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// User-context dependent cache for which terms we have called
    /// registerInitialLemmas(...) on.
    d_initialLemmaCache: BoolMap,
    /// All the function terms that the theory has seen
    d_functionTerms: CDList<TNode>,
    /// Commonly used terms
    d_true: Node,
    d_zero: Node,
    /// sygus symmetry breaking utility
    d_sygusExtension: RefCell<Option<Rc<SygusExtension>>>,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<DatatypesRewriter>,
    /// A (default) theory state object
    d_state: Rc<TheoryState_data>,
    /// The inference manager
    d_im: Rc<InferenceManager>,
    /// The notify class
    d_notify: Rc<NotifyClass>,
    /// Proof checker for datatypes
    d_checker: Rc<DatatypesProofRuleChecker>,
    /// The care pair argument callback, used for theory combination
    d_cpacb: CarePairArgumentCallback,
}

impl TheoryDatatypes {
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheoryDatatypes>| {
            let base = Theory_data::new(THEORY_DATATYPES, env, out, &valuation, None);
            let nm = env.getNodeManager();
            let d_term_sk = CDHashMap::new(&base.base.userContext());
            let d_labels = CDHashMap::new(&base.base.context());
            let d_selector_apps = CDHashMap::new(&base.base.context());
            let d_initialLemmaCache = CDHashMap::new(&base.base.userContext());
            let d_functionTerms = CDList::new(&base.base.context(), None, None);
            // cvc5 passes the environment's evaluator, which uses the
            // rewriter; an evaluator made as Env makes it stands for it
            // (see the header).
            let alphaCard = env.getOptions().borrow().strings().stringsAlphaCard as u32;
            let eval = Rc::new(Evaluator::new(Some(&env.getRewriter()), Some(alphaCard)));
            let d_rewriter = Rc::new(DatatypesRewriter::new(&nm, Some(&eval), &env.getOptions()));
            let d_state = Rc::new(TheoryState_data::new(env, &valuation));
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_state) as Weak<dyn TheoryState>;
            let d_im = InferenceManager::new(env, this, &state);
            let im: Weak<dyn TheoryInferenceManager> =
                Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>;
            let d_notify = Rc::new(NotifyClass::new(&im, this));
            let d_checker = Rc::new(DatatypesProofRuleChecker::new(&nm));
            let theory: Weak<dyn Theory> = this.clone();
            let d_cpacb = CarePairArgumentCallback::new(&theory);
            let d_true = nm.mkConst(&true);
            let d_zero = nm.mkConstInt(&Rational::from(0));

            // indicate we are using the default theory state object
            base.setTheoryState(state);
            base.setInferenceManager(im);

            // This theory queues pending inferences based on equality engine
            // notifications which are processed at the beginning of
            // postCheck. If we are using the central equality engine, we may
            // receive such notifications even when no facts are asserted
            // explicitly to this theory. Thus, we should always check at
            // STANDARD effort. We set d_checkEarlyExit to false to disable an
            // optimization in the base Theory class which would otherwise
            // skip these checks.
            if base.base.options().borrow().theory().eeMode
                == crate::options::theory_options::EqEngineMode::CENTRAL
            {
                base.d_checkEarlyExit.set(false);
            }
            Self {
                base,
                d_term_sk,
                d_eqc_info: RefCell::new(BTreeMap::new()),
                d_labels,
                d_labels_data: RefCell::new(BTreeMap::new()),
                d_labels_args: RefCell::new(BTreeMap::new()),
                d_labels_tindex: RefCell::new(BTreeMap::new()),
                d_selector_apps,
                d_selector_apps_data: RefCell::new(BTreeMap::new()),
                d_initialLemmaCache,
                d_functionTerms,
                d_true,
                d_zero,
                d_sygusExtension: RefCell::new(None),
                d_rewriter,
                d_state,
                d_im,
                d_notify,
                d_checker,
                d_cpacb,
            }
        })
    }

    /// does eqc of n have a label (do we know its constructor)?
    fn hasLabel(&self, eqc: &EqcInfoP, n: &Node) -> bool {
        hasConstructor(eqc) || !self.getLabel(n).isNull()
    }

    /// get the label associated to n
    fn getLabel(&self, n: &Node) -> Node {
        if let Some(lbl_i) = self.d_labels.find(n) {
            let n_lbl = *lbl_i.get();
            if n_lbl > 0 {
                let data = self.d_labels_data.borrow();
                let lbl = &data[n][n_lbl - 1];
                if lbl.getKind() != Kind::NOT {
                    return lbl.clone();
                }
            }
        }
        Node::null()
    }

    /// get the index of the label associated to n
    fn getLabelIndex(&self, eqc: &EqcInfoP, n: &Node) -> i32 {
        if let Some(e) = eqc.as_ref().filter(|e| !e.d_constructor.get().isNull()) {
            utils::indexOf(&e.constructor().getOperator()) as i32
        } else {
            let lbl = self.getLabel(n);
            if lbl.isNull() {
                -1
            } else {
                let tindex = utils::isTester_node(&lbl);
                Assert!(tindex != -1);
                tindex
            }
        }
    }

    /// does eqc of n have any testers?
    fn hasTester(&self, n: &Node) -> bool {
        match self.d_labels.find(n) {
            Some(lbl_i) => *lbl_i.get() > 0,
            None => false,
        }
    }

    /// get the possible constructors for n
    fn getPossibleCons(&self, eqc: &EqcInfoP, n: &Node, pcons: &mut Vec<bool>) {
        let tn = n.getType(None);
        let dt = tn.getDType();
        let lindex = self.getLabelIndex(eqc, n);
        pcons.resize(dt.getNumConstructors(), lindex == -1);
        if lindex != -1 {
            pcons[lindex as usize] = true;
        } else if let Some(lbl_i) = self.d_labels.find(n) {
            let n_lbl = *lbl_i.get();
            let data = self.d_labels_data.borrow();
            let tindices = self.d_labels_tindex.borrow();
            for i in 0..n_lbl {
                Assert!(data[n][i].getKind() == Kind::NOT);
                let tindex = tindices[n][i];
                pcons[tindex as usize] = false;
            }
        }
    }

    fn getTermSkolemFor(&self, n: &Node) -> Node {
        if n.getKind() == Kind::APPLY_CONSTRUCTOR {
            match self.d_term_sk.find(n) {
                None => {
                    // add purification unit lemma ( k = n )
                    let k = SkolemManager::mkPurifySkolem(n);
                    self.d_term_sk.insert(n, &k);
                    let eq = k.eqNode(n);
                    self.d_im.addPendingInference(
                        &eq,
                        InferenceId::DATATYPES_PURIFY,
                        &self.d_true,
                        Some(true),
                    );
                    k
                }
                Some(it) => it.get().clone(),
            }
        } else {
            n.clone()
        }
    }

    /// get or make eqc info
    fn getOrMakeEqcInfo(&self, n: &TNode, doMake: bool) -> EqcInfoP {
        let nn = Node::from(n);
        if !self.hasEqcInfo(n) {
            if doMake {
                // add to labels
                self.d_labels.insert(&nn, &0);

                let existing = self.d_eqc_info.borrow().get(&nn).cloned();
                let ei = match existing {
                    Some(ei) => ei,
                    None => {
                        let ei = Rc::new(EqcInfo::new(&self.base.base.context()));
                        self.d_eqc_info.borrow_mut().insert(nn.clone(), ei.clone());
                        ei
                    }
                };
                if n.getKind() == Kind::APPLY_CONSTRUCTOR {
                    ei.d_constructor.set(&nn);
                }

                // add to selectors
                self.d_selector_apps.insert(&nn, &0);

                Some(ei)
            } else {
                None
            }
        } else {
            self.d_eqc_info.borrow().get(&nn).cloned()
        }
    }

    /// has eqc info
    fn hasEqcInfo(&self, n: &TNode) -> bool {
        self.d_labels.find(&Node::from(n)).is_some()
    }

    /// get eqc constructor
    fn getEqcConstructor(&self, r: &TNode) -> TNode {
        if r.getKind() == Kind::APPLY_CONSTRUCTOR {
            r.clone()
        } else {
            let ei = self.getOrMakeEqcInfo(r, false);
            match ei {
                Some(ei) if !ei.d_constructor.get().isNull() => TNode::from(&ei.constructor()),
                _ => r.clone(),
            }
        }
    }

    /// Called when the inference computed by the instantiate rule for the
    /// equivalence class containing t is sent, which marks that equivalence
    /// class as instantiated. This is called by our inference manager, and
    /// *not* by instantiate below, so that an equivalence class is never
    /// marked as instantiated based on an inference that was discarded before
    /// being sent.
    pub fn notifyInstantiate(&self, t: &TNode) {
        // Note we use the current representative of t, which may have changed
        // since the inference for the instantiate rule was computed.
        let ei = self
            .getOrMakeEqcInfo(&self.getRepresentative(t), true)
            .expect("an eqc info");
        ei.d_inst.set(&true);
    }

    /// called when a new equivalance class is created
    pub fn eqNotifyNewClass(&self, n: &TNode) {
        let nk = n.getKind();
        if nk == Kind::APPLY_CONSTRUCTOR {
            self.getOrMakeEqcInfo(n, true);
            if n.getNumChildren() > 0 {
                self.d_functionTerms.push_back(n);
            }
        }
        if nk == Kind::APPLY_SELECTOR || nk == Kind::DT_HEIGHT_BOUND {
            self.d_functionTerms.push_back(n);
            // we must also record which selectors exist
            let rep = self.getRepresentative(&n[0]);
            // record it in the selectors
            let eqc = self.getOrMakeEqcInfo(&rep, true);
            // add it to the eqc info
            self.addSelector(&Node::from(n), &eqc, &Node::from(&rep), true);
        }
    }

    /// called when two equivalance classes have merged
    pub fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        if t1.getType(None).isDatatype() {
            self.merge(&Node::from(t1), &Node::from(t2));
        }
    }

    /// add tester to equivalence class info
    fn addTester(&self, ttindex: u32, t: &Node, eqc: &EqcInfoP, n: &Node, t_arg: &Node) {
        let tpolarity = t.getKind() != Kind::NOT;
        Assert!(
            (if tpolarity {
                t.clone()
            } else {
                Node::from(&t[0])
            })
            .getKind()
                == Kind::APPLY_TESTER
        );
        let mut j = Node::null();
        let mut jt = Node::null();
        let mut makeConflict = false;
        let prevTIndex = self.getLabelIndex(eqc, n);
        if prevTIndex >= 0 {
            let ptu = prevTIndex as u32;
            // if we already know the constructor type, check whether it is in
            // conflict or redundant
            if (ptu == ttindex) != tpolarity {
                if hasConstructor(eqc) {
                    let cons = eqc.as_ref().expect("an eqc info").constructor();
                    // conflict because equivalence class contains a
                    // constructor
                    let conf = vec![t.clone(), t_arg.eqNode(&cons)];
                    self.d_im
                        .sendDtConflict(&conf, InferenceId::DATATYPES_TESTER_CONFLICT);
                    return;
                } else {
                    makeConflict = true;
                    // conflict because the existing label is contradictory
                    j = self.getLabel(n);
                    jt = j.clone();
                }
            } else {
                return;
            }
        } else {
            // otherwise, scan list of labels
            let lbl_i = self.d_labels.find(n);
            Assert!(lbl_i.is_some());
            let mut n_lbl = *lbl_i.expect("labels for the eqc").get();
            {
                let data = self.d_labels_data.borrow();
                let tindices = self.d_labels_tindex.borrow();
                for i in 0..n_lbl {
                    Assert!(data[n][i].getKind() == Kind::NOT);
                    let jtindex = tindices[n][i];
                    if jtindex == ttindex {
                        if tpolarity {
                            // we are in conflict
                            j = data[n][i].clone();
                            jt = Node::from(&j[0]);
                            makeConflict = true;
                            break;
                        } else {
                            // it is redundant
                            return;
                        }
                    }
                }
            }
            if !makeConflict {
                self.d_labels.insert(n, &(n_lbl + 1));
                {
                    let mut data = self.d_labels_data.borrow_mut();
                    let mut args = self.d_labels_args.borrow_mut();
                    let mut tindices = self.d_labels_tindex.borrow_mut();
                    let data_n = data.entry(n.clone()).or_default();
                    let args_n = args.entry(n.clone()).or_default();
                    let tindex_n = tindices.entry(n.clone()).or_default();
                    if n_lbl < data_n.len() {
                        // reuse spot in the vector
                        data_n[n_lbl] = t.clone();
                        args_n[n_lbl] = t_arg.clone();
                        tindex_n[n_lbl] = ttindex;
                    } else {
                        data_n.push(t.clone());
                        args_n.push(t_arg.clone());
                        tindex_n.push(ttindex);
                    }
                }
                n_lbl += 1;

                let dt = t_arg.getType(None).getDType();
                if tpolarity {
                    self.instantiate(eqc, n);
                    // We could propagate is-C1(x) => not is-C2(x) here for
                    // all other constructors, but empirically this hurts
                    // performance.
                } else {
                    // check if we have reached the maximum number of testers
                    //  in this case, add the positive tester
                    if n_lbl == dt.getNumConstructors() - 1 {
                        let mut pcons: Vec<bool> = Vec::new();
                        self.getPossibleCons(eqc, n, &mut pcons);
                        let mut testerIndex: i32 = -1;
                        for (i, &p) in pcons.iter().enumerate() {
                            if p {
                                testerIndex = i as i32;
                                break;
                            }
                        }
                        Assert!(testerIndex != -1);
                        // we must explain why each term in the set of testers
                        // for this equivalence class is equal
                        let mut eq_terms: Vec<Node> = Vec::new();
                        let mut nb =
                            NodeBuilder::new(&self.base.base.nodeManager(), Some(Kind::AND));
                        {
                            let data = self.d_labels_data.borrow();
                            let args = self.d_labels_args.borrow();
                            for i in 0..n_lbl {
                                let ti = data[n][i].clone();
                                nb.append(&ti);
                                Assert!(ti.getKind() == Kind::NOT);
                                let t_arg2 = args[n][i].clone();
                                if !eq_terms.contains(&t_arg2) {
                                    eq_terms.push(t_arg2.clone());
                                    if t_arg2 != *t_arg {
                                        nb.append(t_arg2.eqNode(t_arg));
                                    }
                                }
                            }
                        }
                        let t_concl = if testerIndex == -1 {
                            self.base.base.nodeManager().mkConst(&false)
                        } else {
                            utils::mkTester(t_arg, testerIndex, &dt)
                        };
                        let t_concl_exp = if nb.getNumChildren() == 1 {
                            nb.getChild(0)
                        } else {
                            nb.constructNode()
                        };
                        self.d_im.addPendingInference(
                            &t_concl,
                            InferenceId::DATATYPES_LABEL_EXH,
                            &t_concl_exp,
                            None,
                        );
                        return;
                    }
                }
            }
        }
        if makeConflict {
            let mut conf: Vec<Node> = vec![j, t.clone()];
            if jt[0] != *t_arg {
                conf.push(jt[0].eqNode(t_arg));
            }
            self.d_im
                .sendDtConflict(&conf, InferenceId::DATATYPES_TESTER_MERGE_CONFLICT);
        }
    }

    /// add selector to equivalence class info
    fn addSelector(&self, s: &Node, eqc: &EqcInfoP, n: &Node, assertFacts: bool) {
        let eqc = eqc.as_ref().expect("an eqc info");
        // check to see if it is redundant
        let sel_i = self.d_selector_apps.find(n);
        Assert!(sel_i.is_some());
        if let Some(sel_i) = sel_i {
            let n_sel = *sel_i.get();
            {
                let data = self.d_selector_apps_data.borrow();
                for ss in data.get(n).map_or(&[][..], |d| &d[..n_sel]) {
                    if s.getOperator() == ss.getOperator()
                        && (s.getKind() != Kind::DT_HEIGHT_BOUND || s[1] == ss[1])
                    {
                        return;
                    }
                }
            }
            self.d_selector_apps.insert(n, &(n_sel + 1));
            {
                let mut data = self.d_selector_apps_data.borrow_mut();
                let data_n = data.entry(n.clone()).or_default();
                if n_sel < data_n.len() {
                    data_n[n_sel] = s.clone();
                } else {
                    data_n.push(s.clone());
                }
            }

            eqc.d_selectors.set(&true);
        }
        if assertFacts && !eqc.d_constructor.get().isNull() {
            // conclude the collapsed merge
            self.collapseSelector(s, &eqc.constructor());
        }
    }

    /// add constructor
    fn addConstructor(&self, c: &Node, eqc: &Rc<EqcInfo>, n: &Node) {
        Assert!(eqc.d_constructor.get().isNull());
        // check labels
        if let Some(lbl_i) = self.d_labels.find(n) {
            let constructorIndex = utils::indexOf(&c.getOperator());
            let n_lbl = *lbl_i.get();
            let mut conflict: Option<Node> = None;
            {
                let data = self.d_labels_data.borrow();
                let tindices = self.d_labels_tindex.borrow();
                for i in 0..n_lbl {
                    let t = &data[n][i];
                    if t.getKind() == Kind::NOT {
                        let tindex = tindices[n][i];
                        if tindex as usize == constructorIndex {
                            conflict = Some(t.clone());
                            break;
                        }
                    }
                }
            }
            if let Some(t) = conflict {
                let conf = vec![t.clone(), t[0][0].eqNode(c)];
                self.d_im
                    .sendDtConflict(&conf, InferenceId::DATATYPES_TESTER_CONFLICT);
                return;
            }
        }
        // check selectors
        if let Some(sel_i) = self.d_selector_apps.find(n) {
            let n_sel = *sel_i.get();
            for j in 0..n_sel {
                let s = self.d_selector_apps_data.borrow()[n][j].clone();
                // collapse the selector
                self.collapseSelector(&s, c);
            }
        }
        eqc.d_constructor.set(c);
    }

    /// merge the equivalence class info of t1 and t2
    fn merge(&self, t1: &Node, t2: &Node) {
        if self.d_state.isInConflict() {
            return;
        }
        let ee = self.base.ee();
        Assert!(ee.areEqual(&TNode::from(t1), &TNode::from(t2)));
        let Some(eqc2) = self.getOrMakeEqcInfo(&TNode::from(t2), false) else {
            return;
        };
        let mut checkInst = false;
        let eqc1: Rc<EqcInfo> = match self.getOrMakeEqcInfo(&TNode::from(t1), false) {
            Some(eqc1) => {
                // check for clash
                let cons1 = eqc1.constructor();
                let cons2 = eqc2.constructor();
                // if both have constructor, then either clash or unification
                if !cons1.isNull() && !cons2.isNull() {
                    let unifEq = cons1.eqNode(&cons2);
                    let mut rew: Vec<Node> = Vec::new();
                    if utils::checkClash(&cons1, &cons2, &mut rew, None) {
                        let conf = vec![unifEq];
                        self.d_im
                            .sendDtConflict(&conf, InferenceId::DATATYPES_CLASH_CONFLICT);
                        return;
                    } else {
                        Assert!(ee.areEqual(&TNode::from(&cons1), &TNode::from(&cons2)));
                        // do unification
                        for i in 0..cons1.getNumChildren() {
                            if !ee.areEqual(&cons1[i], &cons2[i]) {
                                let eq = cons1[i].eqNode(&cons2[i]);
                                self.d_im.addPendingInference(
                                    &eq,
                                    InferenceId::DATATYPES_UNIF,
                                    &unifEq,
                                    None,
                                );
                            }
                        }
                    }
                }
                let inst = *eqc1.d_inst.get() || *eqc2.d_inst.get();
                eqc1.d_inst.set(&inst);
                if !cons2.isNull() && cons1.isNull() {
                    checkInst = true;
                    self.addConstructor(&eqc2.constructor(), &eqc1, t1);
                    if self.d_state.isInConflict() {
                        return;
                    }
                }
                eqc1
            }
            None => {
                // just copy the equivalence class information
                let eqc1 = self
                    .getOrMakeEqcInfo(&TNode::from(t1), true)
                    .expect("an eqc info");
                eqc1.d_inst.set(&eqc2.d_inst.get());
                eqc1.d_constructor.set(&eqc2.d_constructor.get());
                eqc1.d_selectors.set(&eqc2.d_selectors.get());
                eqc1
            }
        };
        let eqc1p: EqcInfoP = Some(eqc1.clone());

        // merge labels
        if let Some(lbl_i) = self.d_labels.find(t2) {
            let n_label = *lbl_i.get();
            for i in 0..n_label {
                let (t, t_arg, tindex) = {
                    let data = self.d_labels_data.borrow();
                    Assert!(i < data[t2].len());
                    (
                        data[t2][i].clone(),
                        self.d_labels_args.borrow()[t2][i].clone(),
                        self.d_labels_tindex.borrow()[t2][i],
                    )
                };
                self.addTester(tindex, &t, &eqc1p, t1, &t_arg);
                if self.d_state.isInConflict() {
                    return;
                }
            }
        }
        // merge selectors
        if !*eqc1.d_selectors.get() && *eqc2.d_selectors.get() {
            eqc1.d_selectors.set(&true);
            checkInst = true;
        }
        if let Some(sel_i) = self.d_selector_apps.find(t2) {
            let n_sel = *sel_i.get();
            for j in 0..n_sel {
                let s = self.d_selector_apps_data.borrow()[t2][j].clone();
                self.addSelector(&s, &eqc1p, t1, eqc2.d_constructor.get().isNull());
            }
        }
        if checkInst {
            self.instantiate(&eqc1p, t1);
        }
    }

    /// collapse selector, s is of the form sel( n ) where n = c
    fn collapseSelector(&self, s: &Node, c: &Node) {
        Assert!(c.getKind() == Kind::APPLY_CONSTRUCTOR);
        let mut r = Node::null();
        let mut wrong = false;
        let eq_exp = s[0].eqNode(c);
        if s.getKind() == Kind::APPLY_SELECTOR {
            let selector = s.getOperator();
            let constructorIndex = utils::indexOf(&c.getOperator());
            let dt = utils::datatypeOf(&selector);
            let dtc = dt.index(constructorIndex);
            let selectorIndex = dtc.getSelectorIndexInternal(&selector);
            wrong = selectorIndex < 0;
            r = self
                .base
                .base
                .nodeManager()
                .mkNode(Kind::APPLY_SELECTOR, (&s.getOperator(), c));
        }
        if !r.isNull() {
            if wrong {
                // If the selector application was wrong, we do nothing. The
                // selector term in this context will be unevaluated, and
                // treated via congruence.
                return;
            }
            let rrs = self.base.base.rewrite(&r);
            if *s != rrs {
                let eq = s.eqNode(&rrs);
                // Since collapsing selectors may generate new terms, we must
                // send this out as a lemma if it is of an external type, or
                // otherwise we may ask for the equality status of terms that
                // only datatypes knows about, see issue #5344.
                let forceLemma = !s.getType(None).isDatatype();
                self.d_im.addPendingInference(
                    &eq,
                    InferenceId::DATATYPES_COLLAPSE_SEL,
                    &eq_exp,
                    Some(forceLemma),
                );
            }
        }
    }

    /// Register initial lemmas. This adds pending lemmas on the inference
    /// manager corresponding to unit lemmas for e.g. dt.size.
    fn registerInitialLemmas(&self, n: &Node) {
        if self.d_initialLemmaCache.find(n).is_some() {
            return;
        }
        self.d_initialLemmaCache.insert(n, &true);

        let nm = self.base.base.nodeManager();
        let nk = n.getKind();
        if nk == Kind::DT_HEIGHT_BOUND && n[1].getConst::<Rational>().isZero() {
            let mut children: Vec<Node> = Vec::new();
            let dt = n[0].getType(None).getDType();
            for i in 0..dt.getNumConstructors() {
                if utils::isNullaryConstructor(&dt.index(i)) {
                    let test = utils::mkTester(&Node::from(&n[0]), i as i32, &dt);
                    children.push(test);
                }
            }
            let lem = if children.is_empty() {
                n.negate()
            } else {
                let rhs = if children.len() == 1 {
                    children[0].clone()
                } else {
                    nm.mkNode(Kind::OR, &children)
                };
                n.eqNode(&rhs)
            };
            self.d_im
                .addPendingLemma(&lem, InferenceId::DATATYPES_HEIGHT_ZERO, None, None, None);
        }
    }

    /// for checking if cycles exist
    fn checkCycles(&self) {
        let ee = self.base.ee();
        let eqcs: Vec<Node> = EqClassesIterator::new(&ee).collect();
        let mut visited: BTreeMap<TNode, bool> = BTreeMap::new();
        let mut proc: BTreeMap<TNode, bool> = BTreeMap::new();
        let mut expl: Vec<Node> = Vec::new();
        for eqc in &eqcs {
            let tn = eqc.getType(None);
            if tn.isDatatype() {
                // eikon: no datatype is a codatatype (see the header), and
                // dtCyclic is true
                // do cycle checks
                let eqcn = TNode::from(eqc);
                let mut cn =
                    self.searchForCycle(&eqcn, &eqcn, &mut visited, &mut proc, &mut expl, true);
                // if we discovered a different cycle while searching this one
                if !cn.isNull() && cn != *eqc {
                    visited.clear();
                    proc.clear();
                    expl.clear();
                    let prev = cn.clone();
                    let cnt = TNode::from(&cn);
                    cn = self.searchForCycle(&cnt, &cnt, &mut visited, &mut proc, &mut expl, true);
                    Assert!(prev == cn);
                }

                if !cn.isNull() {
                    Assert!(!expl.is_empty());
                    self.d_im
                        .sendDtConflict(&expl, InferenceId::DATATYPES_CYCLE);
                    return;
                }
            }
        }
    }

    fn searchForCycle(
        &self,
        n: &TNode,
        on: &TNode,
        visited: &mut BTreeMap<TNode, bool>,
        proc: &mut BTreeMap<TNode, bool>,
        explanation: &mut Vec<Node>,
        firstTime: bool,
    ) -> Node {
        let nn: TNode;
        if !firstTime {
            nn = self.getRepresentative(n);
            if nn == *on {
                if *n != nn {
                    explanation.push(n.eqNode(&nn));
                }
                return Node::from(on);
            }
        } else {
            nn = self.getRepresentative(n);
        }
        if proc.contains_key(&nn) {
            return Node::null();
        }
        if !visited.contains_key(&nn) {
            visited.insert(nn.clone(), true);
            let nncons = self.getEqcConstructor(&nn);
            if nncons.getKind() == Kind::APPLY_CONSTRUCTOR {
                for i in 0..nncons.getNumChildren() {
                    let cn = self.searchForCycle(&nncons[i], on, visited, proc, explanation, false);
                    if cn == *on {
                        // add explanation for why the constructor is
                        // connected
                        if *n != nncons {
                            explanation.push(n.eqNode(&nncons));
                        }
                        return Node::from(on);
                    } else if !cn.isNull() {
                        return cn;
                    }
                }
            }
            proc.insert(nn.clone(), true);
            visited.remove(&nn);
            Node::null()
        } else {
            let tn = nn.getType(None);
            if tn.isDatatype() {
                // eikon: no datatype is a codatatype (see the header)
                return Node::from(&nn);
            }
            Node::null()
        }
    }

    /// Applying splitting.
    ///
    /// This checks if we should add a splitting inference for datatype terms
    /// currently in the equality engine. If so, we add pending lemmas on the
    /// inference manager.
    fn checkSplit(&self) {
        // get the relevant term set, currently all datatype equivalence
        // classes in the equality engine
        let ee = self.base.ee();
        let termSetReps: BTreeSet<Node> = EqClassesIterator::new(&ee)
            .filter(|eqc| eqc.getType(None).isDatatype())
            .collect();
        for n in &termSetReps {
            let eqc = self.getOrMakeEqcInfo(&TNode::from(n), false);
            // if there are more than 1 possible constructors for eqc
            if self.hasLabel(&eqc, n) {
                continue;
            }
            let tn = n.getType(None);
            let dt = tn.getDType();
            // eikon: no datatype is a recursive singleton (see the header)
            // all other cases
            let mut pcons: Vec<bool> = Vec::new();
            self.getPossibleCons(&eqc, n, &mut pcons);
            // check if we do not need to resolve the constructor type for
            // this equivalence class.
            // this is if there are no selectors for this equivalence class,
            // and its possible values are infinite,
            //  then do not split.
            let mut consIndex: i32 = -1;
            let mut needSplit = true;
            for (j, &p) in pcons.iter().enumerate() {
                if !p {
                    continue;
                }
                if consIndex == -1 {
                    consIndex = j as i32;
                }
                // Notice that whether there exists infinitely many datatype
                // values for a given constructor depends on whether finite
                // model finding is enabled (which interprets uninterpreted
                // sorts as finite). Thus we require asking the Env class
                // whether the cardinality class of the datatype constructor
                // is finite or not. For example, a datatype constructor leaf
                // : U -> Tree where U is an uninterpreted sort is finite iff
                // finite model finding is enabled.
                let ifin = self
                    .base
                    .base
                    .env()
                    .isFiniteCardinalityClass(dt.index(j).getCardinalityClass(&tn));
                if !ifin && !eqc.as_ref().is_some_and(|e| *e.d_selectors.get()) {
                    needSplit = false;
                    break;
                }
            }
            if !needSplit {
                continue;
            }
            if dt.getNumConstructors() == 1 {
                // this may not be necessary?
                // if only one constructor, then this term must be this
                // constructor
                let t = utils::mkTester(n, 0, &dt);
                self.d_im
                    .addPendingInference(&t, InferenceId::DATATYPES_SPLIT, &self.d_true, None);
            } else {
                Assert!(consIndex != -1 || dt.isSygus());
                // eikon: dtBinarySplit is false (see the header)
                let lemma = utils::mkSplit(n, &dt);
                let sentLemma = self.d_im.sendDtLemma(
                    &lemma,
                    InferenceId::DATATYPES_SPLIT,
                    Some(LemmaProperty::SEND_ATOMS),
                );
                // eikon: dtBlastSplits is false (see the header)
                if sentLemma {
                    return;
                }
            }
        }
    }

    /// get instantiate cons
    fn getInstantiateCons(&self, n: &Node, dt: &DType, index: usize) -> Node {
        if n.getKind() == Kind::APPLY_CONSTRUCTOR && n.getNumChildren() == 0 {
            return n.clone();
        }
        // add constructor to equivalence class
        let k = self.getTermSkolemFor(n);
        // generally n_ic is in rewritten form but this is not the case if
        // n is not in rewritten form, e.g. if another theory added an
        // unrewritten term to the equality engine.
        let shareSel = self
            .base
            .base
            .options()
            .borrow()
            .datatypes()
            .dtSharedSelectors;
        utils::getInstCons(&k, dt, index, shareSel)
    }

    /// check instantiate, return true if an inference was generated.
    fn instantiate(&self, eqc: &EqcInfoP, n: &Node) -> bool {
        // add constructor to equivalence class if not done so already
        let index = self.getLabelIndex(eqc, n);
        let Some(eqci) = eqc.as_ref() else {
            return false;
        };
        if index == -1 || *eqci.d_inst.get() {
            return false;
        }
        let exp: Node;
        let tt: Node;
        if !eqci.d_constructor.get().isNull() {
            exp = self.d_true.clone();
            tt = eqci.constructor();
        } else {
            let lbl = self.getLabel(n);
            tt = Node::from(&lbl[0]);
            // Tuples do not use testers, see ProofRule::DT_INST.
            exp = if tt.getType(None).isTuple() {
                self.d_true.clone()
            } else {
                lbl
            };
        }
        let ttn = tt.getType(None);
        let dt = ttn.getDType();
        // instantiate this equivalence class
        let tt_cons = self.getInstantiateCons(&tt, &dt, index as usize);
        if tt == tt_cons {
            // Not necessary, tt is already the (nullary) constructor
            // application for this equivalence class. We mark the
            // equivalence class as instantiated here, since no inference is
            // computed below.
            eqci.d_inst.set(&true);
            return false;
        }
        let eq = tt.eqNode(&tt_cons);
        // Determine if the equality must be sent out as a lemma. Notice that
        // we  keep new equalities from the instantiate rule internal
        // as long as they are for datatype constructors that have no
        // arguments that have finite external type, which corresponds to:
        //   forceLemma = dt[index].hasFiniteExternalArgType(ttn);
        // Such equalities must be sent because they introduce selector terms
        // that may contribute to conflicts due to cardinality (good examples
        // of this are regress0/datatypes/dt-param-card4-bool-sat.smt2 and
        // regress0/datatypes/list-bool.smt2).
        // eikon: dtPoliteOptimize is true (see the header)
        let forceLemma = dt.index(index as usize).hasFiniteExternalArgType(&ttn);
        // Notice that we do *not* mark eqc as instantiated here. Instead,
        // this is done when the inference below is sent, via
        // notifyInstantiate. This is required for correctness: the inference
        // may be discarded before it is sent, e.g. if it is still pending
        // when a conflict is raised, in which case the pending inferences are
        // cleared. Since d_inst is context-dependent whereas the pending
        // inference vectors are not, marking eqc as instantiated here may lie
        // if we subsequently backtrack to the level at which d_inst was set,
        // leaving the equivalence class permanently without a constructor.
        // This in turn is unsound, since the model builder is then free to
        // assign an arbitrary value to it (see issue #12794).
        self.d_im
            .addPendingInference(&eq, InferenceId::DATATYPES_INST, &exp, Some(forceLemma));
        true
    }

    // equality queries
    fn getRepresentative(&self, a: &TNode) -> TNode {
        let ee = self.base.ee();
        if ee.hasTerm(a) {
            return ee.getRepresentative(a);
        }
        a.clone()
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryDatatypes {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryDatatypes::new(env, out, valuation)
    }
}

impl Theory for TheoryDatatypes {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    //--------------------------------- initialization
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
        esi.d_notify = Some(self.d_notify.clone());
        esi.d_name = "theory::datatypes::ee".to_owned();
        // need notifications on new constructors, merging datatype eqcs
        esi.d_notifyNewClass = true;
        esi.d_notifyMerge = true;
        true
    }

    /// finish initialization
    fn finishInit(&self) {
        let ee = self.base.ee();
        // The kinds we are treating as function application in congruence
        ee.addFunctionKind(Kind::APPLY_CONSTRUCTOR, false, false);
        ee.addFunctionKind(Kind::APPLY_SELECTOR, false, false);
        ee.addFunctionKind(Kind::APPLY_TESTER, false, false);
        // We could but don't do congruence for DT_SIZE and DT_HEIGHT_BOUND
        // here. It also could make sense in practice to do congruence for
        // APPLY_UF, but this is not done.
        // Enable the sygus extension if we will introduce sygus datatypes.
        // This is the case for sygus problems and when using sygus-inst.
        if let Some(qe) = self.getQuantifiersEngine()
            && {
                let opts = self.base.base.options();
                let opts = opts.borrow();
                opts.quantifiers().sygus || opts.quantifiers().sygusInst
            }
        {
            let tds = qe.getTermDatabaseSygus().expect("a sygus term database");
            let state: Weak<dyn TheoryState> =
                Rc::downgrade(&self.d_state) as Weak<dyn TheoryState>;
            *self.d_sygusExtension.borrow_mut() = Some(Rc::new(SygusExtension::new(
                &self.base.base.env(),
                &state,
                &Rc::downgrade(&self.d_im),
                &tds,
            )));
            // do congruence on evaluation functions
            ee.addFunctionKind(Kind::DT_SYGUS_EVAL, false, false);
        }
        let valuation = self.getValuation();
        // testers are not relevant for model building
        valuation.setIrrelevantKind(Kind::APPLY_TESTER);
        valuation.setIrrelevantKind(Kind::DT_SYGUS_BOUND);
        // evaluation functions are not relevant to model construction.
        valuation.setIrrelevantKind(Kind::DT_SYGUS_EVAL);
        // selectors don't always evaluate
        valuation.setSemiEvaluatedKind(Kind::APPLY_SELECTOR);
    }
    //--------------------------------- end initialization

    /// explain
    fn explain(&self, literal: &TNode) -> TrustNode {
        self.d_im.explainLit(literal)
    }

    //--------------------------------- standard check
    /// Do we need a check call at last call effort?
    fn needsCheckLastEffort(&self) -> bool {
        self.d_sygusExtension.borrow().is_some()
    }

    /// Pre-check, called before the fact queue of the theory is processed.
    fn preCheck(&self, _level: Effort) -> bool {
        self.d_im.process();
        self.d_im.reset();
        false
    }

    /// Post-check, called after the fact queue of the theory is processed.
    fn postCheck(&self, level: Effort) {
        // Apply any last pending inferences, which may occur if the last
        // processed fact was an internal one and triggered further internal
        // inferences.
        self.d_im.process();
        if level == EFFORT_LAST_CALL {
            let sygusExtension = self.d_sygusExtension.borrow().clone();
            Assert!(sygusExtension.is_some());
            if let Some(sygusExtension) = sygusExtension {
                sygusExtension.check();
            }
        } else if level == EFFORT_FULL
            && !self.d_state.isInConflict()
            && !self.d_im.hasSentLemma()
            && !self.getValuation().needCheck()
        {
            // check for cycles
            Assert!(!self.d_im.hasPendingFact());
            loop {
                self.d_im.reset();
                self.checkCycles();
                self.d_im.process();
                if self.d_state.isInConflict() || self.d_im.hasSentLemma() {
                    return;
                } else if self.d_im.hasSentFact() {
                    continue;
                }
                self.d_im.reset();
                // check for splits
                self.checkSplit();
                if self.d_im.hasSentLemma() {
                    // clear pending facts: we added a lemma, so internal
                    // inferences are no longer necessary
                    self.d_im.clearPendingFacts();
                } else {
                    // we did not add a lemma, process internal inferences.
                    // This loop will repeat.
                    self.d_im.process();
                }
                if self.d_state.isInConflict()
                    || self.d_im.hasSentLemma()
                    || !self.d_im.hasSentFact()
                {
                    break;
                }
            }
        }
    }

    /// Notify fact
    fn notifyFact(&self, atom: &TNode, polarity: bool, fact: &TNode, isInternal: bool) {
        // could be sygus-specific
        let sygusExtension = self.d_sygusExtension.borrow().clone();
        if let Some(sygusExtension) = &sygusExtension {
            sygusExtension.assertFact(&Node::from(atom), polarity);
        }
        // add to tester if applicable
        let mut t_arg = Node::null();
        let tindex = utils::isTester(&Node::from(atom), &mut t_arg);
        if tindex >= 0 {
            let rep = Node::from(&self.getRepresentative(&TNode::from(&t_arg)));
            let eqc = self.getOrMakeEqcInfo(&TNode::from(&rep), true);
            let tst = if isInternal {
                if polarity {
                    Node::from(atom)
                } else {
                    atom.notNode()
                }
            } else {
                Node::from(fact)
            };
            self.addTester(tindex as u32, &tst, &eqc, &rep, &t_arg);
            if !self.d_state.isInConflict()
                && polarity
                && let Some(sygusExtension) = &sygusExtension
            {
                sygusExtension.assertTester(tindex, &TNode::from(&t_arg), &Node::from(atom));
            }
        }
        // now, flush pending facts if this wasn't an internal call
        if !isInternal {
            self.d_im.process();
        }
    }
    //--------------------------------- end standard check

    fn preRegisterTerm(&self, n: &TNode) {
        // must ensure the type is well founded, is regular, and has no nested
        // recursion if the option dtNestedRec is not set to true.
        let tn = n.getType(None);
        if tn.isDatatype() {
            let dt = tn.getDType();
            if !dt.isWellFounded() {
                throw!(LogicException::new(format!(
                    "Cannot handle non-well-founded datatype {}",
                    dt.getName()
                )));
            }
            if !dt.isRegular() {
                throw!(LogicException::new(format!(
                    "Cannot handle datatype {} that is not regular",
                    dt.getName()
                )));
            }
            // eikon: dtNestedRec is false (see the header); and eikon refuses
            // a nested-recursive datatype when its sort is made
            // (TermManager::mkDatatypeSorts), so this is not reached.
            if dt.hasNestedRecursion() {
                throw!(LogicException::new(format!(
                    "Cannot handle nested-recursive datatype {}",
                    dt.getName()
                )));
            }
            // eikon: no datatype is a codatatype (see the header)
        }
        match n.getKind() {
            Kind::EQUAL | Kind::APPLY_TESTER => {
                // add predicate trigger for testers and equalities
                // Get triggered for both equal and dis-equal
                self.d_state.addEqualityEngineTriggerPredicate(n);
            }
            _ => {
                // do initial lemmas (e.g. for dt.size)
                self.registerInitialLemmas(&Node::from(n));
                // Function applications/predicates
                self.base.ee().addTerm(n);
                let sygusExtension = self.d_sygusExtension.borrow().clone();
                if let Some(sygusExtension) = sygusExtension {
                    sygusExtension.preRegisterTerm(n);
                }
            }
        }
        self.d_im.process();
    }

    fn ppRewrite(&self, in_: &TNode, lems: &mut Vec<SkolemLemma>) -> TrustNode {
        // Eliminate DT_SIZE, which is only used for enforcing fairness in
        // sygus. We only assume that DT_SIZE terms are greater than or equal
        // to zero. Note that this ensures that spurious check-model failures
        // are not generated.
        if in_.getKind() == Kind::DT_SIZE {
            let nm = self.base.base.nodeManager();
            let k = SkolemManager::mkPurifySkolem(&Node::from(in_));
            let lem = nm.mkNode(Kind::LEQ, (&self.d_zero, &k));
            let tlem = TrustNode::mkTrustLemma(&lem, None);
            lems.push(SkolemLemma::new(tlem, k.clone()));
            return TrustNode::mkTrustRewrite(&Node::from(in_), &k, None);
        }
        // first, see if we need to expand definitions
        let texp = self.d_rewriter.expandDefinition(&Node::from(in_));
        if !texp.isNull() {
            // eikon: the eager proof generator of NULLABLE_LIFT is left out
            // (see the header)
            return TrustNode::mkTrustRewrite(&Node::from(in_), &texp, None);
        }
        // nothing to do
        TrustNode::null()
    }

    fn ppStaticRewrite(&self, in_: &TNode) -> TrustNode {
        if in_.getKind() == Kind::EQUAL {
            let nn = self
                .d_rewriter
                .rewriteViaRule(crate::ProofRewriteRule::MACRO_DT_CONS_EQ, &Node::from(in_));
            if !nn.isNull() && *in_ != nn {
                return TrustNode::mkTrustRewrite(&Node::from(in_), &nn, None);
            }
        }
        TrustNode::null()
    }

    fn getEqualityStatus(&self, a: &TNode, b: &TNode) -> EqualityStatus {
        let ee = self.base.ee();
        Assert!(ee.hasTerm(a) && ee.hasTerm(b));
        if ee.areEqual(a, b) {
            // The terms are implied to be equal
            return EqualityStatus::EQUALITY_TRUE;
        }
        if ee.areDisequal(a, b, false) {
            // The terms are implied to be dis-equal
            return EqualityStatus::EQUALITY_FALSE;
        }
        EqualityStatus::EQUALITY_FALSE_IN_MODEL
    }

    fn identify(&self) -> String {
        "TheoryDatatypes".to_owned()
    }

    /// entailment check
    fn entailmentCheck(&self, lit: &TNode) -> (bool, Node) {
        let atom = if lit.getKind() == Kind::NOT {
            Node::from(&lit[0])
        } else {
            Node::from(lit)
        };
        let pol = lit.getKind() != Kind::NOT;
        if atom.getKind() == Kind::APPLY_TESTER {
            let n = Node::from(&atom[0]);
            let ee = self.base.ee();
            if ee.hasTerm(&TNode::from(&n)) {
                let r = Node::from(&ee.getRepresentative(&TNode::from(&n)));
                let ei = self.getOrMakeEqcInfo(&TNode::from(&r), false);
                let l_index = self.getLabelIndex(&ei, &r);
                let t_index = utils::indexOf(&atom.getOperator()) as i32;
                if l_index != -1 && (l_index == t_index) == pol {
                    let mut exp_c: Vec<TNode> = Vec::new();
                    let eqToExplain = if hasConstructor(&ei) {
                        n.eqNode(&ei.as_ref().expect("an eqc info").constructor())
                    } else {
                        let lbl = self.getLabel(&n);
                        Assert!(!lbl.isNull());
                        exp_c.push(TNode::from(&lbl));
                        Assert!(ee.areEqual(&TNode::from(&n), &lbl[0]));
                        n.eqNode(&lbl[0])
                    };
                    ee.explainLit(&TNode::from(&eqToExplain), &mut exp_c);
                    let exp_n: Vec<Node> = exp_c.iter().map(Node::from).collect();
                    let exp = self.base.base.nodeManager().mkAnd(&exp_n);
                    return (true, exp);
                }
            }
        }
        (false, Node::null())
    }

    /// compute care graph
    fn computeCareGraph(&self) {
        let ee = self.base.ee();
        let mut index: BTreeMap<TypeNode, BTreeMap<Node, TNodeTrie>> = BTreeMap::new();
        let mut arity: BTreeMap<Node, usize> = BTreeMap::new();
        // populate indices
        let functionTerms: Vec<TNode> = self.d_functionTerms.begin().map(|t| t.clone()).collect();
        for f1 in &functionTerms {
            Assert!(ee.hasTerm(f1));
            // Break into index based on operator.
            // To handle parameteric datatypes, we also indexed based on the
            // overall type if a constructor, or the type of the argument
            // (e.g. if a selector) otherwise
            let op = f1.getOperator();
            let tn = if f1.getKind() == Kind::APPLY_CONSTRUCTOR {
                f1.getType(None)
            } else {
                f1[0].getType(None)
            };
            let mut reps: Vec<TNode> = Vec::new();
            let mut has_trigger_arg = false;
            for j in f1.begin() {
                reps.push(ee.getRepresentative(j));
                if ee.isTriggerTerm(j, THEORY_DATATYPES) {
                    has_trigger_arg = true;
                }
            }
            // only may contribute to care pairs if has at least one trigger
            // argument
            if has_trigger_arg {
                index
                    .entry(tn)
                    .or_default()
                    .entry(op.clone())
                    .or_default()
                    .addTerm(f1, &reps);
                arity.insert(op, reps.len());
            }
        }
        // for each index
        for tt in index.values() {
            for (op, t) in tt {
                nodeTriePathPairProcess(t, arity[op], &self.d_cpacb);
            }
        }
    }

    /// Collect model values in m based on the relevant terms given by
    /// termSet
    fn collectModelValues(&self, m: &dyn TheoryModel, termSet: &BTreeSet<Node>) -> bool {
        let ee = self.base.ee();
        // get all constructors
        let mut nodes: Vec<Node> = Vec::new();
        let mut eqc_cons: BTreeMap<Node, Node> = BTreeMap::new();
        let eqcs: Vec<Node> = EqClassesIterator::new(&ee).collect();
        for eqc in &eqcs {
            if eqc.getType(None).isDatatype() {
                let ei = self.getOrMakeEqcInfo(&TNode::from(eqc), false);
                if hasConstructor(&ei) {
                    let c = ei.as_ref().expect("an eqc info").constructor();
                    eqc_cons.insert(eqc.clone(), c);
                } else {
                    // If eqc contains a symbol known to datatypes (a
                    // selector), then we must assign should assign
                    // constructors to EQC if they have a selector or a
                    // tester.
                    let shouldConsider =
                        ei.as_ref().is_some_and(|e| *e.d_selectors.get()) || self.hasTester(eqc);
                    // We only consider this term additionally if it is
                    // relevant.
                    if shouldConsider && termSet.contains(eqc) {
                        nodes.push(eqc.clone());
                    }
                }
            }
        }

        let shareSel = self
            .base
            .base
            .options()
            .borrow()
            .datatypes()
            .dtSharedSelectors;
        for eqc in &nodes {
            let mut neqc = Node::null();
            let tt = eqc.getType(None);
            let dt = tt.getDType();
            Assert!(ee.hasTerm(&TNode::from(eqc)));
            let ei = self.getOrMakeEqcInfo(&TNode::from(eqc), false);
            let mut pcons: Vec<bool> = Vec::new();
            self.getPossibleCons(&ei, eqc, &mut pcons);
            for r in 0..2 {
                if neqc.isNull() {
                    for (i, &p) in pcons.iter().enumerate() {
                        // must try the infinite ones first
                        let cfinite = self
                            .base
                            .base
                            .env()
                            .isFiniteType(&dt.index(i).getInstantiatedConstructorType(&tt));
                        if p && (r == 1) == cfinite {
                            neqc = utils::getInstCons(eqc, &dt, i, shareSel);
                            break;
                        }
                    }
                }
            }
            if !neqc.isNull() {
                if !m.assertEquality(&TNode::from(eqc), &TNode::from(&neqc), true) {
                    return false;
                }
                eqc_cons.insert(eqc.clone(), neqc);
            }
        }

        for c in eqc_cons.values() {
            // eikon: no datatype is a codatatype (see the header)
            m.assertSkeleton(&TNode::from(c));
        }
        true
    }

    /// Compute relevant terms. This includes datatypes in non-singleton
    /// equivalence classes.
    fn computeRelevantTerms(&self, termSet: &mut BTreeSet<Node>) {
        // Also must include certain constructor terms recorded for each
        // equivalence class (via EqcInfo). These constructor terms may be
        // introduced local to datatypes, are included in the model
        // (collectModelValues), and thus must be included in addition to
        // what termSet would otherwise contain. We furthermore try to change
        // the recorded constructor to be a relevant one from termSet. This
        // avoids model construction errors where the subfields of equated
        // relevant and irrelevant constructor terms may not agree in the
        // model (see issue #9042). In other words, this method ensures that
        // all datatype equivalence classes either:
        // (1) have no (recorded) constructor,
        // (2) have a single recorded constructor term that is not relevant,
        // which we add to termSet below,
        // (3) have (possibly multiple) relevant constructor terms. We ensure
        // the recorded constructor is one of these.
        let ee = self.base.ee();
        let eqcs: Vec<Node> = EqClassesIterator::new(&ee).collect();
        for r in &eqcs {
            if !r.getType(None).isDatatype() {
                continue;
            }
            let Some(ei) = self.getOrMakeEqcInfo(&TNode::from(r), false) else {
                // no constructor
                continue;
            };
            if ei.d_constructor.get().isNull() {
                // no constructor
                continue;
            }
            if termSet.contains(&ei.constructor()) {
                // the constructor is already relevant
                continue;
            }
            // scan the equivalence class
            let mut foundCons = false;
            let mut hasRlv = false;
            for n in EqClassIterator::new(&TNode::from(r), &ee) {
                if !termSet.contains(&n) {
                    continue;
                }
                hasRlv = true;
                if n.getKind() == Kind::APPLY_CONSTRUCTOR {
                    // change the recorded constructor to be a relevant one
                    ei.d_constructor.set(&n);
                    foundCons = true;
                    break;
                }
            }
            // if no relevant terms whatsoever, we skip
            if !hasRlv {
                continue;
            }
            // If there are no constructors that are relevant, we consider the
            // recorded constructor to be relevant.
            if !foundCons {
                let cons = ei.constructor();
                termSet.insert(cons.clone());
                // its arguments are also relevant
                for nc in cons.begin() {
                    termSet.insert(Node::from(nc));
                }
            }
        }
    }
}
