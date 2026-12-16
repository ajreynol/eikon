//! Port of src/theory/relevance_manager.{h,cpp}.
//!
//! Relevance manager.
//!
//! eikon: the manager lives in an `Rc`, which the theory engine owns and
//! keeps a `Weak` to among its modules; its difficulty manager points back
//! to it, so it is made with `Rc::new_cyclic` (docs/porting.md, "Mutual
//! references"). Its flags are `Cell`s. The lists of `d_atomMap` are
//! `Option<Rc<NodeList>>`s (cvc5's `std::shared_ptr`), and
//! `getInputListFor` returns one, `None` for null.
//!
//! Left out, for option values that safe mode never has:
//! `--relevance-filter` is expert and off, and SetDefaults sets it only for
//! `--nl-rlv`, expert and `none`, so the theory engine makes this manager
//! only for `--produce-difficulty`, and the constructor always takes the
//! branch of that option. So the difficulty manager always exists, and
//! `d_dman` is a plain member, without the checks for null; the reasons for
//! relevance are always tracked and top-level conjunctions are never split
//! (`d_trackRSetExp` is always true and `d_miniscopeTopLevel` false, and
//! both members go, with `addAssertionsInternal`, which would only be given
//! an empty list); and `notifyLemma` does not add the lemmas that need
//! justification to the input, so `notifyPreprocessedAssertion`, which only
//! it calls, goes. `isRelevant`, which only the nonlinear extension asks,
//! under `--nl-rlv`, goes with TheoryEngine's and Valuation's. The
//! difficulty mode, expert, is `lemma-literal-all`, so this module never
//! needs a candidate model, and `needsCandidateModel` and
//! `notifyCandidateModel` keep TheoryEngineModule's defaults (see
//! src/theory/difficulty_manager.rs). Trace output is omitted, as in the
//! safe build.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::expr::node_algorithm::isBooleanConnective;
use crate::expr::term_context::{PolarityTermContext, TermContext};
use crate::expr::term_context_stack::TCtxStack;
use crate::smt::env::Env;
use crate::theory::difficulty_manager::DifficultyManager;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory::{Effort, Theory};
use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_engine_module::{TheoryEngineModule, TheoryEngineModule_data};
use crate::theory::valuation::Valuation;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, DebugUnhandled, Kind, Node, TNode};

type RlvPair = (Node, u32);
type NodeList = CDList<Node>;
type NodeMap = CDHashMap<Node, Node>;
type NodeListMap = CDHashMap<Node, Option<Rc<NodeList>>>;
type NodeSet = CDHashSet<Node>;
type RlvPairIntMap = CDHashMap<RlvPair, i32>;

/// This class manages queries related to relevance of asserted literals.
/// In particular, note the following definition:
///
/// Let F be a formula, and let L = { l_1, ..., l_n } be a set of
/// literals that propositionally entail it. A "relevant selection of L with
/// respect to F" is a subset of L that also propositionally entails F.
///
/// This class computes a relevant selection of the current assertion stack
/// at FULL effort with respect to the input formula + theory lemmas that are
/// critical to justify (see LemmaProperty::NEEDS_JUSTIFY). By default,
/// theory lemmas are not critical to justify; in fact, all T-valid theory
/// lemmas are not critical to justify, since they are guaranteed to be
/// satisfied in all inputs. However, some theory lemmas that introduce
/// skolems need justification.
///
/// As an example of such a lemma, take the example input formula:
///   (and (exists ((x Int)) (P x)) (not (P 0)))
/// A skolemization lemma like the following needs justification:
///   (=> (exists ((x Int)) (P x)) (P k))
/// Intuitively, this is because the satisfiability of the existential above
/// is being deferred to the satisfiability of (P k) where k is fresh. Thus,
/// a relevant selection must include both (exists ((x Int)) (P x)) and
/// (P k) in this example.
///
/// Theories are responsible for marking such lemmas using the NEEDS_JUSTIFY
/// property when calling OutputChannel::lemma.
///
/// Notice that this class has some relation to the justification decision
/// heuristic (--decision=justification), which constructs a relevant
/// selection of the input formula by construction. This class is orthogonal
/// to this method, since it computes relevant selection *after* a full
/// assignment. Thus its main advantage with respect to
/// decision=justification is that it can be used in combination with any
/// SAT decision heuristic.
///
/// Internally, this class stores the input assertions and can be asked if
/// an asserted literal is part of the current relevant selection. The
/// relevant selection is computed lazily, i.e. only when someone asks if a
/// literal is relevant, and only at most once per FULL effort check.
pub struct RelevanceManager {
    base: TheoryEngineModule_data,
    /// The valuation object, used to query current value of theory literals
    d_val: Valuation,
    /// The input assertions
    d_input: NodeList,
    /// Map from atoms to the list of input assertions that are contained in
    d_atomMap: NodeListMap,
    /// The current relevant selection, SAT-context dependent, includes
    /// literals that are definitely relevant in this context.
    d_rset: NodeSet,
    /// Are we in a full effort check?
    d_inFullEffortCheck: Cell<bool>,
    /// Have we failed to justify a formula in a full effort check?
    d_fullEffortCheckFail: Cell<bool>,
    /// Did we succeed in computing the relevant selection? If this is false,
    /// there was a syncronization issue between the input formula and the
    /// satisfying assignment since this class found that the input formula
    /// was not satisfied by the assignment. This should never happen, but if
    /// it does, this class aborts and indicates that all literals are
    /// relevant.
    ///
    /// This flag is only valid at FULL effort.
    d_success: Cell<bool>,
    /// Map from the domain of d_rset to the assertion in d_input that is the
    /// reason why that literal is currently relevant.
    d_rsetExp: NodeMap,
    /// For computing polarity on terms
    d_ptctx: PolarityTermContext,
    /// Set of nodes that we have justified (SAT context dependent). This is
    /// SAT context dependent to avoid repeated calls to justify for uses of
    /// the relevance manager at standard effort. Notice that we pair each
    /// node with its polarity. We take into account the polarity of the node
    /// when computing relevance, where a node is only relevant if it is
    /// asserted and either does not have a polarity in the overall formula,
    /// or if its asserted value matches its polarity.
    d_jcache: RlvPairIntMap,
    /// Difficulty module
    d_dman: DifficultyManager,
}

impl RelevanceManager {
    /// @param env The environment
    /// @param engine The parent theory engine
    pub fn new(env: &Rc<Env>, engine: &Rc<TheoryEngine>) -> Rc<Self> {
        Rc::new_cyclic(|this| {
            let base = TheoryEngineModule_data::new(env, engine, "RelevanceManager");
            let context = base.base.context();
            let userContext = base.base.userContext();
            Self {
                d_val: Valuation::new(Some(engine)),
                d_input: CDList::new(&userContext, None, None),
                d_atomMap: CDHashMap::new(&userContext),
                d_rset: CDHashSet::new(&context),
                d_inFullEffortCheck: Cell::new(false),
                d_fullEffortCheckFail: Cell::new(false),
                d_success: Cell::new(false),
                d_rsetExp: CDHashMap::new(&context),
                d_ptctx: PolarityTermContext::new(),
                d_jcache: CDHashMap::new(&context),
                // eikon: --produce-difficulty is on (see the header), and
                // the reasons for relevance are tracked; top-level AND is
                // not miniscoped, since we need to preserve the exact form
                // of preprocessed assertions so the dependencies are
                // tracked.
                d_dman: DifficultyManager::new(env, this),
                base,
            }
        })
    }

    /// Notify (preprocessed) assertions. This is called for input formulas
    /// or lemmas that need justification that have been fully processed,
    /// just before adding them to the PropEngine.
    ///
    /// @param assertions The assertions
    /// @param isInput Whether the assertions are preprocessed input
    /// assertions; this flag is false for lemmas.
    pub fn notifyPreprocessedAssertions(&self, assertions: &[Node], isInput: bool) {
        // add to input list, which is user-context dependent
        //
        // eikon: top-level AND is not split (see the header), so there is
        // nothing more to process.
        for a in assertions {
            self.d_input.push_back(a);
            // add to atoms map
            self.addInputToAtomsMap(a);
        }
        // notify the difficulty manager if these are input assertions
        if isInput {
            self.d_dman.notifyInputAssertions(assertions);
        }
    }

    /// Called when an input assertion is added, this populates d_atomMap.
    fn addInputToAtomsMap(&self, input: &TNode) {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        let mut cur: TNode;
        visit.push(input.clone());
        // eikon: cvc5's `do { ... } while (!visit.empty());`, as a `while`,
        // since `visit` is not empty here; a `continue` goes to the
        // condition in both.
        while !visit.is_empty() {
            cur = visit.pop().expect("a node to visit");
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if isBooleanConnective(&cur) {
                    visit.extend(cur.begin().cloned());
                    continue;
                }
                let ilist = self
                    .getInputListFor(&cur, None)
                    .expect("the list that getInputListFor makes");
                ilist.push_back(&Node::from(input));
            }
        }
    }

    /// compute the relevant selection
    fn computeRelevance(&self) {
        // if not at full effort, should be tracking something else, e.g.
        // explanation for why literals are relevant.
        //
        // eikon: the reasons are always tracked (see the header).
        // if we already failed
        if self.d_fullEffortCheckFail.get() {
            self.d_success.set(false);
            return;
        }
        // eikon: by index, as computeRelevanceFor calls out; it does not
        // change d_input.
        let mut i = 0;
        while i < self.d_input.size() {
            let node = self.d_input.index(i).clone();
            if !self.computeRelevanceFor(&node) {
                self.d_success.set(false);
                return;
            }
            i += 1;
        }
        self.d_success.set(!self.d_fullEffortCheckFail.get());
    }

    /// Compute relevance for input assertion input. This returns false and
    /// sets d_fullEffortCheckFail to true if we are at full effort and input
    /// fails to be computed.
    fn computeRelevanceFor(&self, input: &TNode) -> bool {
        let val = self.justify(input);
        // if we are in full effort check and fail to justify, then we should
        // give a failure and set success to false, or otherwise calls to
        // isRelevant cannot be trusted. It might also be the case that the
        // assertion has no value (val == 0), since it may correspond to an
        // irrelevant Skolem definition, in this case we don't throw a
        // warning.
        if val == -1 && self.d_inFullEffortCheck.get() {
            DebugUnhandled!(
                "RelevanceManager::computeRelevance: WARNING: failed to justify {}",
                input.toString()
            );
            self.d_fullEffortCheckFail.set(true);
            return false;
        }
        true
    }

    /// Update justify last child. This method is a helper function for
    /// justify, which is called at the moment that Boolean connective
    /// formula cur has a new child that has been computed in the justify
    /// cache maintained by this class.
    ///
    /// @param cur The Boolean connective formula
    /// @param childrenJustify The values of the previous children (not
    /// including the current one)
    /// @return True if we wish to visit the next child. If this is the case,
    /// then the justify value of the current child is added to
    /// childrenJustify.
    fn updateJustifyLastChild(&self, cur: &RlvPair, childrenJustify: &mut Vec<i32>) -> bool {
        // This method is run when we are informed that child index of cur
        // has justify status lastChildJustify. We return true if we would
        // like to compute the next child, in this case we push the status of
        // the current child to childrenJustify.
        let nchildren = cur.0.getNumChildren();
        Assert!(isBooleanConnective(&cur.0));
        let index = childrenJustify.len();
        Assert!(index < nchildren);
        let k = cur.0.getKind();
        // Lookup the last child's value in the overall cache, we may choose
        // to add this to childrenJustify if we return true.
        let cp: RlvPair = (
            Node::from(&cur.0[index]),
            self.d_ptctx.computeValue(&cur.0, cur.1, index),
        );
        Assert!(self.d_jcache.find(&cp).is_some());
        let lastChildJustify = *self.d_jcache.index(&cp).get();
        if k == Kind::NOT {
            self.d_jcache.index(cur).set(&-lastChildJustify);
        } else if k == Kind::IMPLIES || k == Kind::AND || k == Kind::OR {
            // See if we short circuited? The value for short circuiting is
            // false if we are AND or the first child of IMPLIES.
            if lastChildJustify != 0
                && lastChildJustify
                    == (if k == Kind::AND || (k == Kind::IMPLIES && index == 0) {
                        -1
                    } else {
                        1
                    })
            {
                self.d_jcache
                    .index(cur)
                    .set(&(if k == Kind::AND { -1 } else { 1 }));
                return false;
            }
            // add current child to list first before (possibly) computing
            // result
            childrenJustify.push(lastChildJustify);
            if index + 1 == nchildren {
                // finished all children, compute the overall value
                let mut ret = if k == Kind::AND { 1 } else { -1 };
                for &cv in childrenJustify.iter() {
                    if cv == 0 {
                        ret = 0;
                        break;
                    }
                }
                self.d_jcache.index(cur).set(&ret);
            } else {
                // continue
                return true;
            }
        } else if lastChildJustify == 0 {
            // all other cases, an unknown child implies we are unknown
            self.d_jcache.index(cur).set(&0);
        } else if k == Kind::ITE {
            if index == 0 {
                Assert!(lastChildJustify != 0);
                // continue with branch
                childrenJustify.push(lastChildJustify);
                if lastChildJustify == -1 {
                    // also mark first branch as don't care
                    childrenJustify.push(0);
                }
                return true;
            } else {
                // should be in proper branch
                Assert!(childrenJustify[0] == (if index == 1 { 1 } else { -1 }));
                // we are the value of the branch
                self.d_jcache.index(cur).set(&lastChildJustify);
            }
        } else {
            Assert!(k == Kind::XOR || k == Kind::EQUAL);
            Assert!(nchildren == 2);
            Assert!(lastChildJustify != 0);
            if index == 0 {
                // must compute the other child
                childrenJustify.push(lastChildJustify);
                return true;
            } else {
                // both children known, compute value
                Assert!(childrenJustify.len() == 1 && childrenJustify[0] != 0);
                self.d_jcache.index(cur).set(
                    &(if (if k == Kind::XOR { -1 } else { 1 }) * lastChildJustify
                        == childrenJustify[0]
                    {
                        1
                    } else {
                        -1
                    }),
                );
            }
        }
        false
    }

    /// Justify formula n. To "justify" means we have added literals to our
    /// relevant selection set (d_rset) whose current values ensure that n
    /// evaluates to true or false.
    ///
    /// This method returns 1 if we justified n to be true, -1 means
    /// justified n to be false, 0 means n could not be justified.
    fn justify(&self, n: &TNode) -> i32 {
        // The set of nodes that we have computed currently have no value.
        // Those that are marked as having no value in d_jcache must be
        // recomputed, since the values for SAT literals may have changed.
        let mut noJustify: HashSet<RlvPair> = HashSet::default();
        // the vector of values of children
        let mut childJustify: HashMap<RlvPair, Vec<i32>> = HashMap::default();
        let mut cur: RlvPair;
        let mut visit = TCtxStack::new(&self.d_ptctx);
        visit.pushInitial(&Node::from(n));
        // eikon: cvc5's `do { ... } while (!visit.empty());`, as a `while`,
        // since `visit` is not empty here; a `continue` goes to the
        // condition in both.
        while !visit.empty() {
            cur = visit.getCurrent();
            // should always have Boolean type
            Assert!(cur.0.getType(None).isBoolean());
            if let Some(it) = self.d_jcache.find(&cur)
                && (*it.get() != 0 || noJustify.contains(&cur))
            {
                visit.pop();
                // already computed value
                continue;
            }
            // have we traversed to children yet?
            match childJustify.get_mut(&cur) {
                None => {
                    // are we not a Boolean connective (including NOT)?
                    if isBooleanConnective(&cur.0) {
                        // initialize its children justify vector as empty
                        childJustify.entry(cur.clone()).or_default().clear();
                        // start with the first child
                        visit.pushChild(&cur.0, cur.1, 0);
                    } else {
                        visit.pop();
                        // The atom case, lookup the value in the valuation
                        // class to see its current value in the SAT solver,
                        // if it has one.
                        let mut ret = 0;
                        // otherwise we look up the value
                        let mut value = false;
                        if self.d_val.hasSatValue(&cur.0, Some(&mut value)) {
                            ret = if value { 1 } else { -1 };
                            let mut hasPol = false;
                            let mut pol = false;
                            PolarityTermContext::getFlags(cur.1, &mut hasPol, &mut pol);
                            // relevant if weakly matches polarity
                            if !hasPol || pol == value {
                                self.d_rset.insert(&cur.0);
                                // eikon: the reasons are always tracked (see
                                // the header).
                                self.d_rsetExp.index(&cur.0).set(&Node::from(n));
                            }
                        }
                        self.d_jcache.index(&cur).set(&ret);
                        if ret == 0 {
                            noJustify.insert(cur.clone());
                        }
                    }
                }
                Some(itc) => {
                    // this processes the impact of the current child on the
                    // value of cur, and possibly requests that a new child
                    // is computed.
                    if self.updateJustifyLastChild(&cur, itc) {
                        Assert!(itc.len() < cur.0.getNumChildren());
                        visit.pushChild(&cur.0, cur.1, itc.len());
                    } else {
                        visit.pop();
                        Assert!(self.d_jcache.find(&cur).is_some());
                        if *self.d_jcache.index(&cur).get() == 0 {
                            noJustify.insert(cur.clone());
                        }
                    }
                }
            }
        }
        let ci: RlvPair = (Node::from(n), self.d_ptctx.initialValue());
        Assert!(self.d_jcache.find(&ci).is_some());
        *self.d_jcache.index(&ci).get()
    }

    /// Get the explanation for literal lit is relevant. This returns the
    /// preprocessed assertion that was the reason why the literal was
    /// relevant in the current context. It returns null if the literal is
    /// not relevant.
    pub fn getExplanationForRelevant(&self, lit: &TNode) -> TNode {
        // agnostic to negation
        let mut lit = lit.clone();
        while lit.getKind() == Kind::NOT {
            lit = lit[0].clone();
        }
        let mut ilist: Option<Rc<NodeList>> = None;
        let mut nextInput: TNode;
        let mut ninputs = 0;
        let mut index = 0;
        loop {
            // check if it has an explanation yet
            let exp = self.getExplanationForRelevantInternal(&lit);
            if !exp.isNull() {
                return exp;
            }
            // if the first time, we get the list of input formulas the atom
            // occurs in
            if index == 0 {
                ilist = self.getInputListFor(&lit, Some(false));
                if let Some(ilist) = &ilist {
                    ninputs = ilist.size();
                }
            }
            if index < ninputs {
                // justify the next
                nextInput = TNode::from(&*ilist.as_ref().expect("the list of inputs").index(index));
                index += 1;
                // justify the next input that the atom occurs in
                self.computeRelevanceFor(&nextInput);
            } else {
                nextInput = TNode::null();
            }
            if nextInput.isNull() {
                break;
            }
        }

        TNode::null()
    }

    /// Return the explanation for why atom is relevant, if it exists
    fn getExplanationForRelevantInternal(&self, atom: &TNode) -> TNode {
        if let Some(it) = self.d_rsetExp.find(&Node::from(atom)) {
            return TNode::from(&*it.get());
        }
        TNode::null()
    }

    /// Get the list of assertions that contain atom
    fn getInputListFor(&self, atom: &TNode, doMake: Option<bool>) -> Option<Rc<NodeList>> {
        let doMake = doMake.unwrap_or(true);
        let atom = Node::from(atom);
        let mut it = self.d_atomMap.find(&atom);
        if it.is_none() {
            if !doMake {
                return None;
            }
            self.d_atomMap.index(&atom).set(&Some(Rc::new(CDList::new(
                &self.base.base.userContext(),
                None,
                None,
            ))));
            it = self.d_atomMap.find(&atom);
        }
        it.and_then(|it| it.get().clone())
    }

    /// Get the current relevant selection (see above). This computes this
    /// set if not already done so. This call is valid during a full effort
    /// check in TheoryEngine, or after TheoryEngine has terminated with
    /// "sat". This method sets the flag success to false if we failed to
    /// compute relevant assertions, which occurs if the values from the SAT
    /// solver do not satisfy the assertions we are notified of. This should
    /// never happen.
    ///
    /// The value of this return is only valid if success was not updated to
    /// false.
    ///
    /// Note that this returns a context-independent set to the user, which
    /// copies the assertions.
    pub fn getRelevantAssertions(&self, success: &mut bool) -> HashSet<TNode> {
        // set in full effort check temporarily
        self.d_inFullEffortCheck.set(true);
        self.d_fullEffortCheckFail.set(false);
        self.computeRelevance();
        // update success flag
        *success = self.d_success.get();
        let mut rset: HashSet<TNode> = HashSet::default();
        if *success {
            for a in self.d_rset.key_begin().iter() {
                rset.insert(TNode::from(a));
            }
        }
        // reset in full effort check
        self.d_inFullEffortCheck.set(false);
        rset
    }

    /// Get difficulty map
    ///
    /// @param dmap The difficulty map to populate.
    /// @param includeLemmas Whether to include difficulty of lemmas in the
    /// domain of dmap.
    pub fn getDifficultyMap(&self, dmap: &mut BTreeMap<Node, Node>, includeLemmas: bool) {
        self.d_dman.getDifficultyMap(dmap, Some(includeLemmas));
    }
}

impl TheoryEngineModule for RelevanceManager {
    fn TheoryEngineModule_data(&self) -> &TheoryEngineModule_data {
        &self.base
    }

    /// Begin round, called at the beginning of a full effort check in
    /// TheoryEngine.
    fn check(&self, effort: Effort) {
        if <dyn Theory>::fullEffort(effort) {
            self.d_inFullEffortCheck.set(true);
            self.d_fullEffortCheckFail.set(false);
        }
    }

    /// End round, called at the end of a full effort check in TheoryEngine.
    fn postCheck(&self, _effort: Effort) {
        self.d_inFullEffortCheck.set(false);
    }

    /// Notify lemma, for difficulty measurements
    fn notifyLemma(
        &self,
        n: &TNode,
        _id: InferenceId,
        _p: LemmaProperty,
        _skAsserts: &[Node],
        _sks: &[Node],
    ) {
        // add to assertions
        //
        // eikon: --relevance-filter is off (see the header), so no lemma is.
        // notice that we may be in FULL or STANDARD effort here.
        //
        // notice that we don't compute relevance here, instead it is
        // computed on demand based on the literals in n.
        self.d_dman
            .notifyLemma(&Node::from(n), self.d_inFullEffortCheck.get());
    }
}
