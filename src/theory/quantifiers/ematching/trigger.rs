//! Port of src/theory/quantifiers/ematching/trigger.{h,cpp}.
//!
//! trigger class
//!
//! eikon: Trigger is derived from only by the higher-order trigger, which
//! safe mode excludes (ematching/ho_trigger is not ported), so it is a struct,
//! and `addInstantiations` is not virtual. Its match generators point back to
//! it, so `new` makes it in an `Rc` and then its match generator
//! (`d_mg`, in a `RefCell`), which cvc5 makes at the end of the constructor.
//! The match generator calls `sendInstantiation` while it adds
//! instantiations, so the inference id that `sendInstantiation` asks the
//! generator for, which depends only on the generator's class, is asked for
//! once, when the generator is made, and kept (`d_mgInferenceId`). The state,
//! inference manager and registries are `Weak`s, and the instantiation match,
//! which `addInstantiations` lends the generator, is in a `RefCell`.
//! `debugPrint` only traces, and is left out, and so is `getActiveScore`,
//! which only `--trigger-active-sel` other than `all` (expert) asks for.

use std::cell::{Cell, RefCell};
use std::rc::{Rc, Weak};

use crate::base::ostream::endl;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::expr::skolem_manager::SkolemManager;
use crate::options::base_options::OutputTag;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::ematching::im_generator::IMGenerator;
use crate::theory::quantifiers::ematching::inst_match_generator::InstMatchGenerator_data;
use crate::theory::quantifiers::ematching::inst_match_generator_multi::InstMatchGeneratorMulti;
use crate::theory::quantifiers::ematching::inst_match_generator_simple::InstMatchGeneratorSimple;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::ieval::term_evaluator::TermEvaluatorMode;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory_state::TheoryState;
use crate::theory::valuation::Valuation;
use crate::util::hash::HashMap;
use crate::{Assert, stream};

/// A collection of nodes representing a trigger.
///
/// Its primary use is as a utility of the quantifiers module InstantiationEngine
/// (see theory/quantifiers/ematching/instantiation_engine.h) which uses Trigger
/// to make appropriate calls to Instantiate::addInstantiation(...) (see
/// theory/instantiate.h) for the instantiate utility of the quantifiers engine
/// (d_quantEngine) associated with this trigger.  These calls queue
/// instantiation lemmas to the output channel of TheoryQuantifiers during a full
/// effort check.
///
/// Concretely, a Trigger* t is used in the following way during a full effort
/// check. Assume that t is associated with quantified formula q (see field d_f).
///
/// // setup initial information
/// t->resetInstantiationRound();
/// // will produce instantiations based on matching with all terms
/// t->reset( Node::null() );
/// // add all instantiations based on E-matching with this trigger and the
/// // current context
/// t->addInstantiations();
///
/// This will result in (a set of) calls to
/// Instantiate::addInstantiation(q, m1)...Instantiate::addInstantiation(q, mn),
/// where m1...mn are InstMatch objects. These calls add the corresponding
/// instantiation lemma for (q,mi) on the output channel associated with
/// d_quantEngine.
///
/// The Trigger class is wrapper around an underlying IMGenerator class, which
/// implements various forms of E-matching for its set of nodes (d_nodes), which
/// is refered to in the literature as a "trigger". A trigger is a set of terms
/// whose free variables are the bound variables of a quantified formula q,
/// and that is used to guide instantiations for q (for example, see "Efficient
/// E-Matching for SMT Solvers" by de Moura et al).
///
/// For example of an instantiation lemma produced by E-matching :
///
/// quantified formula : forall x. P( x )
///            trigger : P( x )
///     ground context : ~P( a )
///
/// Then E-matching matches P( x ) and P( a ), resulting in the match { x -> a }
/// which is used to generate the instantiation lemma :
///   (forall x. P( x )) => P( a )
///
/// Terms that are provided as input to a Trigger class via mkTrigger
/// should be in "instantiation constant form", see
/// TermUtil::getInstConstantNode. Say we have quantified formula q whose AST is
/// the Node (FORALL (BOUND_VAR_LIST x) (NOT (P x)) (INST_PATTERN_LIST
/// (INST_PATTERN (P x)))) then TermUtil::getInstConstantNode( q, (P x) ) = (P
/// IC) where IC = TermUtil::getInstantiationConstant( q, i ). Trigger expects as
/// input (P IC) to represent the Trigger (P x). This form ensures that
/// references to bound variables are unique to quantified formulas, which is
/// required to ensure the correctness of instantiation lemmas we generate.
pub struct Trigger {
    base: EnvObj,
    /// The nodes comprising this trigger.
    d_nodes: Vec<Node>,
    /// The nodes comprising this trigger, as a single SEXPR, in which the
    /// instantiation constants are replaced by the bound variables of the
    /// quantified formula.
    d_trNode: Node,
    /// The preprocessed ground terms in the nodes of the trigger, which as an
    /// optimization omits variables and constant subterms. These terms are
    /// important since we must ensure that the quantifier-free solvers are
    /// aware of these terms. In particular, when adding instantiations for
    /// a trigger P(f(a), x), we first check if f(a) is a term in the master
    /// equality engine. If it is not, then we add the lemma k = f(a) where k
    /// is the purification skolem for f(a). This ensures that f(a) will be
    /// registered as a term in the master equality engine on the next
    /// instantiation round. This is particularly important for cases where
    /// P(f(a), x) is matched with P(f(b), c), where a=b in the current context.
    /// This example would fail to match when f(a) is not registered.
    d_groundTerms: Vec<Node>,
    /// Reference to the quantifiers state
    pub(crate) d_qstate: Weak<QuantifiersState>,
    /// Reference to the quantifiers inference manager
    d_qim: Weak<QuantifiersInferenceManager>,
    /// The quantifiers registry
    #[allow(dead_code)]
    d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    pub(crate) d_treg: Weak<TermRegistry>,
    /// The quantified formula this trigger is for.
    d_quant: Node,
    /// match generator
    ///
    /// This is the back-end utility that implements the underlying matching
    /// algorithm associated with this trigger.
    d_mg: RefCell<Option<Rc<RefCell<dyn IMGenerator>>>>,
    /// eikon: the inference id of d_mg (see the header).
    d_mgInferenceId: Cell<InferenceId>,
    /// An instantiation match, for building instantiation terms and doing
    /// incremental entailment checking.
    d_instMatch: RefCell<InstMatch>,
}

impl Trigger {
    /// trigger constructor
    ///
    /// @param env Reference to the environment.
    /// @param qs Reference to quantifiers state.
    /// @param qr Reference to quantifiers registry.
    /// @param tr Reference to term registry.
    /// @param q The quantified formula this is a trigger for.
    /// @param node The nodes comprising the trigger.
    /// @param isUser Whether this was a user trigger (for output trace).
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        q: &Node,
        nodes: &[Node],
        isUser: Option<bool>,
    ) -> Rc<Trigger> {
        let isUser = isUser.unwrap_or(false);
        let base = EnvObj::new(env);
        let mut d_instMatch = InstMatch::new(env, qs, tr, &TNode::from(q));
        // set evaluator mode to "no entail"
        d_instMatch.setEvaluatorMode(TermEvaluatorMode::NO_ENTAIL);
        // We must ensure that the ground subterms of the trigger have been
        // preprocessed.
        let qstate = qs.get();
        let mut d_groundTerms: Vec<Node> = Vec::new();
        let mut d_nodes: Vec<Node> = Vec::new();
        {
            let val = qstate.getValuation();
            for n in nodes {
                let np = Self::ensureGroundTermPreprocessed(val, n, &mut d_groundTerms);
                d_nodes.push(np);
            }
        }
        let qreg = qr.get();
        let mut extNodes: Vec<Node> = Vec::new();
        for nt in &d_nodes {
            // note we must display the original form, so we go back to bound vars
            let ns = qreg.substituteInstConstantsToBoundVariables(nt, q);
            extNodes.push(ns);
        }
        let d_trNode = base.nodeManager().mkNode(Kind::SEXPR, &extNodes);
        if base.isOutputOn(OutputTag::TRIGGER) {
            let out = base.output(OutputTag::TRIGGER);
            let out = &mut *out.borrow_mut();
            stream!(
                out,
                if isUser {
                    "(user-trigger "
                } else {
                    "(trigger "
                }
            );
            let qa = qreg.getQuantAttributes();
            stream!(out, qa.quantToString(q), " ", &d_trNode);
        }
        let t = Rc::new(Trigger {
            base,
            d_nodes,
            d_trNode,
            d_groundTerms,
            d_qstate: qs.clone(),
            d_qim: qim.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_quant: q.clone(),
            d_mg: RefCell::new(None),
            d_mgInferenceId: Cell::new(InferenceId::UNKNOWN),
            d_instMatch: RefCell::new(d_instMatch),
        });
        let stats = qstate.getStats();
        let outputOn = t.base.isOutputOn(OutputTag::TRIGGER);
        let mg: Rc<RefCell<dyn IMGenerator>>;
        if t.d_nodes.len() == 1 {
            if TriggerTermInfo::isSimpleTrigger(&t.d_nodes[0]) {
                mg = Rc::new(RefCell::new(InstMatchGeneratorSimple::new(
                    env,
                    &t,
                    q,
                    &t.d_nodes[0],
                )));
                stats.d_simple_triggers.inc();
                if outputOn {
                    Self::outputTrigger(&t, " :simple");
                }
            } else {
                mg = InstMatchGenerator_data::mkInstMatchGenerator(env, &t, q, &t.d_nodes[0]);
                stats.d_triggers.inc();
            }
        } else {
            if t.base.options().borrow().quantifiers().multiTriggerCache {
                mg = Rc::new(RefCell::new(InstMatchGeneratorMulti::new(
                    env, &t, q, &t.d_nodes,
                )));
                if outputOn {
                    Self::outputTrigger(&t, " :multi-cache");
                }
            } else {
                mg = InstMatchGenerator_data::mkInstMatchGeneratorMulti(env, &t, q, &t.d_nodes);
                if outputOn {
                    Self::outputTrigger(&t, " :multi");
                }
            }
            stats.d_multi_triggers.inc();
        }
        if outputOn {
            let out = t.base.output(OutputTag::TRIGGER);
            let out = &mut *out.borrow_mut();
            stream!(out, ")", endl);
        }
        t.d_mgInferenceId.set(mg.borrow().getInferenceId());
        *t.d_mg.borrow_mut() = Some(mg);
        t
    }

    /// eikon: writes `s` to the `trigger` output (for the constructor).
    fn outputTrigger(t: &Trigger, s: &str) {
        let out = t.base.output(OutputTag::TRIGGER);
        let out = &mut *out.borrow_mut();
        stream!(out, s);
    }

    fn mg(&self) -> Rc<RefCell<dyn IMGenerator>> {
        self.d_mg.borrow().clone().expect("a match generator")
    }

    /// get the generator associated with this trigger
    pub fn getGenerator(&self) -> Rc<RefCell<dyn IMGenerator>> {
        self.mg()
    }

    /// Reset instantiation round.
    ///
    /// Called once at beginning of an instantiation round.
    pub fn resetInstantiationRound(&self) {
        self.mg().borrow_mut().resetInstantiationRound();
    }

    /// Reset the trigger.
    ///
    /// eqc is the equivalence class from which to match ground terms. If eqc is
    /// Node::null(), then we match ground terms from all equivalence classes.
    pub fn reset(&self, eqc: &Node) {
        self.mg().borrow_mut().reset(eqc);
    }

    /// add all available instantiations, based on the current context
    ///
    /// This function makes the appropriate calls to d_qe->addInstantiation(...)
    /// based on the current ground terms and equalities in the current context,
    /// via queries to functions in d_qe. This calls the addInstantiations function
    /// of the underlying match generator. It can be extended to
    /// produce instantiations beyond what is produced by the match generator
    /// (for example, see theory/quantifiers/ematching/ho_trigger.h).
    pub fn addInstantiations(&self) -> u64 {
        let mut gtAddedLemmas: u64 = 0;
        if !self.d_groundTerms.is_empty() {
            // for each ground term t that does not exist in the equality engine, we
            // add a purification lemma of the form (k = t).
            let ee = self
                .d_qstate
                .get()
                .getEqualityEngine()
                .expect("an equality engine");
            let qim = self.d_qim.get();
            for gt in &self.d_groundTerms {
                if !ee.hasTerm(&TNode::from(gt)) && !gt.getType(None).isBoolean() {
                    let k = SkolemManager::mkPurifySkolem(gt);
                    let eq = k.eqNode(&TNode::from(gt));
                    qim.addPendingLemma(&eq, InferenceId::QUANTIFIERS_GT_PURIFY, None, None, None);
                    gtAddedLemmas += 1;
                }
            }
        }
        let mg = self.mg();
        let addedLemmas = mg
            .borrow_mut()
            .addInstantiations(&mut self.d_instMatch.borrow_mut());
        gtAddedLemmas + addedLemmas
    }

    /// Return whether this is a multi-trigger.
    pub fn isMultiTrigger(&self) -> bool {
        self.d_nodes.len() > 1
    }

    /// Get instantiation pattern list associated with this trigger.
    ///
    /// An instantiation pattern list is the node representation of a trigger, in
    /// particular, it is the third argument of quantified formulas which have user
    /// (! ... :pattern) attributes.
    pub fn getInstPattern(&self) -> Node {
        self.base
            .nodeManager()
            .mkNode(Kind::INST_PATTERN, &self.d_nodes)
    }

    /// Get the nodes of this trigger as a single s-expression, in which the
    /// instantiation constants are replaced by the bound variables of the
    /// quantified formula.
    pub fn getTriggerNode(&self) -> &Node {
        &self.d_trNode
    }

    /// add an instantiation (called by InstMatchGenerator)
    ///
    /// This calls Instantiate::addInstantiation(...) for instantiations
    /// associated with m. Typically, m is associated with a single instantiation,
    /// but in some cases (e.g. higher-order) we may modify m before calling
    /// Instantiate::addInstantiation(...).
    pub(crate) fn sendInstantiation(&self, m: &mut [Node]) -> bool {
        let id = self.d_mgInferenceId.get();
        self.d_qim.get().getInstantiate().addInstantiation(
            &self.d_quant,
            m,
            id,
            Some(&self.d_trNode),
            None,
        )
    }

    /// Ensure that all ground subterms of n have been preprocessed. This makes
    /// calls to the provided valuation to obtain the preprocessed form of these
    /// terms. The preprocessed form of each ground term is added to gts.
    ///
    /// As an optimization, this method does not preprocess terms with no
    /// arguments, e.g. variables and constants are not preprocessed (as they
    /// should not change after preprocessing), nor are they added to gts.
    ///
    /// @param val The valuation to use for looking up preprocessed terms.
    /// @param n The node to process, which is in inst-constant form (free
    /// variables have been substituted by corresponding INST_CONSTANT).
    /// @param gts The set of preprocessed ground subterms of n.
    /// @return The converted form of n where all ground subterms have been
    /// replaced by their preprocessed form.
    fn ensureGroundTermPreprocessed(val: &Valuation, n: &Node, gts: &mut Vec<Node>) -> Node {
        let nm = n.getNodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        loop {
            let cur = visit.pop().expect("a node to visit");
            match visited.get(&cur).cloned() {
                None => {
                    if cur.getNumChildren() == 0 || cur.getKind() == Kind::BOUND_VAR_LIST {
                        visited.insert(cur.clone(), Node::from(&cur));
                    } else if !TermUtil::hasInstConstAttr(&Node::from(&cur)) {
                        // cur has no INST_CONSTANT, thus is ground.
                        let vcur = val.getPreprocessedTerm(&cur, None, None);
                        gts.push(vcur.clone());
                        visited.insert(cur.clone(), vcur);
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        visit.extend(cur.begin().cloned());
                    }
                }
                Some(v) if v.isNull() => {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == MetaKind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in cur.begin() {
                        let it = visited.get(cn);
                        Assert!(it.is_some());
                        let it = it.expect("a visited child");
                        Assert!(!it.isNull());
                        childChanged = childChanged || *cn != *it;
                        children.push(it.clone());
                    }
                    if childChanged {
                        ret = nm.mkNode(cur.getKind(), &children);
                    }
                    visited.insert(cur.clone(), ret);
                }
                Some(_) => {}
            }
            if visit.is_empty() {
                break;
            }
        }
        Assert!(visited.contains_key(&TNode::from(n)));
        Assert!(!visited[&TNode::from(n)].isNull());
        visited[&TNode::from(n)].clone()
    }
}
