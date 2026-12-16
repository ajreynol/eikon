//! Port of src/theory/strings/term_registry.{h,cpp}.
//!
//! Term registry for the theory of strings.
//!
//! The theory, solver state and inference manager, which cvc5 holds by
//! reference or pointer, are `Weak`s; the inference manager is set by
//! `finishInit`, as in cvc5. The methods take `&self`, as sending a lemma can
//! come back here (its terms are preregistered), so what changes is behind
//! `Cell`s and `RefCell`s, and no borrow is held across a call out.
//!
//! The option `--strings-eager-reg` is expert and nothing sets it, so it is
//! always on (docs/porting.md, "Safe mode decides the scope"): preregistering
//! a term always registers it.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::ProofRewriteRule;
use crate::ProofRule;
use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::expr::kind::kindToTheoryId;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::inference_id::InferenceId;
use crate::theory::strings::arith_entail::ArithEntail;
use crate::theory::strings::infer_info::{
    LENGTH_GEQ_ONE, LENGTH_IGNORE, LENGTH_ONE, LENGTH_SPLIT, LengthStatus,
};
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::skolem_cache::{SkolemCache, StringSkolemId::SK_PURIFY};
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_STRINGS;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::string::String as CvcString;
use crate::{Assert, Kind, Rational, throw};

type NodeSet = CDHashSet<Node>;
type TypeNodeSet = CDHashSet<TypeNode>;
type NodeNodeMap = CDHashMap<Node, Node>;

/// This class manages all the (pre)registration tasks for terms. These tasks
/// include:
/// (1) Sending out preregistration lemmas for terms,
/// (2) Add terms to the equality engine,
/// (3) Maintaining a list of terms d_functionsTerms (for theory combination),
/// (4) Maintaining a list of input variables d_inputVars (for fmf).
/// (5) Maintaining a skolem cache. Notice that this skolem cache is the
/// official skolem cache that should be used by all modules in TheoryStrings.
pub struct TermRegistry {
    base: EnvObj,
    /// Reference to theory of strings, for computing relevant terms
    d_theory: Weak<dyn Theory>,
    /// Common constants
    d_zero: Node,
    d_one: Node,
    #[allow(dead_code)]
    d_negOne: Node,
    /// the cardinality of the alphabet
    d_alphaCard: u32,
    /// Reference to the solver state of the theory of strings.
    d_state: Weak<SolverState>,
    /// Pointer to the inference manager of the theory of strings.
    d_im: RefCell<Option<Weak<InferenceManager>>>,
    /// have we asserted any str.code terms?
    d_hasStrCode: Cell<bool>,
    /// have we asserted any seq.update/seq.nth terms?
    d_hasSeqUpdate: Cell<bool>,
    /// The cache of all skolems, which is owned by this class.
    d_skCache: Rc<SkolemCache>,
    /// arithmetic entailment
    d_aent: ArithEntail,
    /// All function terms that the theory has seen in the current SAT context
    d_functionsTerms: CDList<TNode>,
    /// The set of terms of type string that are abstracted as leaf nodes.
    d_inputVars: NodeSet,
    /// The user-context dependent cache of terms that have been preregistered
    d_preregisteredTerms: NodeSet,
    /// The user-context dependent cache of terms that have been registered
    d_registeredTerms: NodeSet,
    /// The types that we have preregistered
    d_registeredTypes: TypeNodeSet,
    /// Map string terms to their "proxy variables". Proxy variables are used
    /// are intermediate variables so that length information can be
    /// communicated for constants. For example, to communicate that "ABC" has
    /// length 3, we introduce a proxy variable v_{"ABC"} for "ABC", and
    /// assert:
    ///   v_{"ABC"} = "ABC" ^ len( v_{"ABC"} ) = 3
    /// Notice this is required since we cannot directly write
    /// len( "ABC" ) = 3, which rewrites to 3 = 3.
    /// In the above example, we store "ABC" -> v_{"ABC"} in this map.
    d_proxyVar: NodeNodeMap,
    /// Map from proxy variables to their normalized length. In the above
    /// example, we store "ABC" -> 3.
    d_proxyVarToLength: NodeNodeMap,
    /// List of terms that we have register length for
    d_lengthLemmaTermsCache: NodeSet,
    /// Proof generator, manages proofs for lemmas generated by this class
    d_epg: Option<Rc<EagerProofGenerator>>,
    /// Are we currently in a full effort check?
    d_inFullEffortCheck: Cell<bool>,
    /// Set of terms that appear in the current assertions
    d_relevantTerms: RefCell<BTreeSet<Node>>,
}

impl TermRegistry {
    pub fn new(env: &Rc<Env>, t: &Weak<dyn Theory>, s: &Weak<SolverState>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let rr = env.getRewriter();
        let d_epg = if env.isTheoryProofProducing() {
            let pnm = env.getProofNodeManager().expect("proof node manager");
            Some(Rc::new(EagerProofGenerator::new(
                &pnm,
                Some(&base.userContext()),
                "strings::TermRegistry::EagerProofGenerator",
            )))
        } else {
            None
        };
        let alphaCard = base.options().borrow().strings().stringsAlphaCard as u32;
        Assert!(alphaCard <= CvcString::num_codes());
        Self {
            d_theory: t.clone(),
            d_zero: nm.mkConstInt(&Rational::from(0)),
            d_one: nm.mkConstInt(&Rational::from(1)),
            d_negOne: nm.mkConstInt(&Rational::from(-1)),
            d_alphaCard: alphaCard,
            d_state: s.clone(),
            d_im: RefCell::new(None),
            d_hasStrCode: Cell::new(false),
            d_hasSeqUpdate: Cell::new(false),
            d_skCache: Rc::new(SkolemCache::new(&nm, Some(&rr))),
            d_aent: ArithEntail::new(&nm, Some(&rr), None),
            d_functionsTerms: CDList::new(&base.context(), None, None),
            d_inputVars: CDHashSet::new(&base.userContext()),
            d_preregisteredTerms: CDHashSet::new(&base.context()),
            d_registeredTerms: CDHashSet::new(&base.userContext()),
            d_registeredTypes: CDHashSet::new(&base.userContext()),
            d_proxyVar: CDHashMap::new(&base.userContext()),
            d_proxyVarToLength: CDHashMap::new(&base.userContext()),
            d_lengthLemmaTermsCache: CDHashSet::new(&base.userContext()),
            d_epg,
            d_inFullEffortCheck: Cell::new(false),
            d_relevantTerms: RefCell::new(BTreeSet::new()),
            base,
        }
    }

    fn state(&self) -> Rc<SolverState> {
        self.d_state.get()
    }

    fn im(&self) -> Rc<InferenceManager> {
        self.d_im
            .borrow()
            .as_ref()
            .expect("strings term registry without an inference manager")
            .get()
    }

    /// get the cardinality of the alphabet used, based on the options
    pub fn getAlphabetCardinality(&self) -> u32 {
        self.d_alphaCard
    }

    /// Finish initialize, which sets the inference manager
    pub fn finishInit(&self, im: &Weak<InferenceManager>) {
        *self.d_im.borrow_mut() = Some(im.clone());
    }

    /// Preregister term, called when TheoryStrings::preRegisterTerm(n) is
    /// called. This does the following:
    /// - Checks for illegal terms and throws a LogicException if any term is
    ///   not handled.
    /// - Adds the appropriate terms and triggers to the equality engine.
    /// - Updates information about which terms exist, including
    ///   d_functionsTerms and d_hasStrCode. If we are using strings finite
    ///   model finding (options::stringsFmf), we determine if the term n
    ///   should be added to d_inputVars, the set of terms of type string
    ///   whose length we are minimizing with its decision strategy.
    /// - Setting phase requirements on n if it is a formula and we prefer
    ///   decisions with a particular polarity (e.g. positive regular
    ///   expression memberships).
    pub fn preRegisterTerm(&self, n: &TNode) {
        let nn = Node::from(n);
        if self.d_preregisteredTerms.contains(&nn) {
            return;
        }
        let state = self.state();
        let ee = state.getEqualityEngine().expect("strings equality engine");
        self.d_preregisteredTerms.insert(&nn);
        let nm = self.base.nodeManager();
        // check for logic exceptions
        let k = n.getKind();
        if k == Kind::EQUAL && n[0].getType(None).isRegExp() {
            // if an equality between regular expressions was introduced
            // during solving, e.g. by theory combination, we send the
            // equivalance for its quantified reduction here, e.g.
            // (R1 = R2) = (forall s. (s in R1) = (s in R2)).
            let res = self
                .base
                .env()
                .getRewriter()
                .rewriteViaRule(ProofRewriteRule::RE_EQ_ELIM, &nn);
            let lem = nm.mkNode(Kind::EQUAL, (&nn, &res));
            self.im().lemma(
                &TNode::from(&lem),
                InferenceId::STRINGS_RE_EQ_ELIM_EQUIV,
                None,
            );
        }
        if k == Kind::STRING_IN_REGEXP {
            self.im().preferPhase(n, true);
        } else if k == Kind::STRING_TO_CODE {
            self.d_hasStrCode.set(true);
        } else if k == Kind::SEQ_NTH || k == Kind::STRING_UPDATE {
            self.d_hasSeqUpdate.set(true);
        } else if k == Kind::CONST_SEQUENCE {
            // If we are a constant sequence that has "nested" constant
            // sequences implicitly, e.g. for sequences of sequences, then we
            // must ensure that all subterms of this constant are also
            // considered as terms by the solver. Otherwise, these terms would
            // be hidden inside of the sequence constant. To do so, we ensure a
            // purify skolem is introduced for each subterm. For example, for
            // the sequence constant t:
            //   (str.++ (as seq.empty (Seq Int)) (seq.unit (str.++ 0 1)))
            // We add the lemma:
            //   k1 = (as seq.empty (Seq Int)) ^ k2 = (seq.unit (str.++ 0 1)) ^
            //   t = (str.++ k1 k2).
            // The right hand sides of the first two equalties will lead to
            // preregistering these sequence constants in the same way.
            // These lemmas can be justified trivially by MACRO_SR_PRED_INTRO.
            let nc = utils::mkConcatForConstSequence(&nn);
            let nck = nc.getKind();
            if nck != Kind::CONST_SEQUENCE {
                let mut eqs: Vec<Node> = Vec::new();
                let mut children: Vec<Node> = Vec::new();
                for ncc in nc.begin() {
                    let ncc = Node::from(ncc);
                    if ncc.getKind() == Kind::CONST_SEQUENCE {
                        let skolem = SkolemManager::mkPurifySkolem(&ncc);
                        eqs.push(skolem.eqNode(&ncc));
                        children.push(skolem);
                    } else {
                        children.push(ncc);
                    }
                }
                let ret = nm.mkNode(nck, &children);
                eqs.push(nn.eqNode(&ret));
                let lem = nm.mkAnd(&eqs);
                self.im().lemma(
                    &TNode::from(&lem),
                    InferenceId::STRINGS_CONST_SEQ_PURIFY,
                    None,
                );
            }
        }
        // eikon: --strings-eager-reg is always on (see the header)
        self.registerTerm(&nn);
        let tn = n.getType(None);
        self.registerType(&tn);
        if tn.isRegExp() && n.isVar() {
            throw!(LogicException::new(
                "Regular expression variables are not supported.".to_owned()
            ));
        }
        if tn.isBoolean() {
            // All kinds that we do congruence over that may return a Boolean
            // go here
            if k == Kind::STRING_CONTAINS
                || k == Kind::STRING_LEQ
                || k == Kind::SEQ_NTH
                || k == Kind::EQUAL
            {
                // Get triggered for both equal and dis-equal
                state.addEqualityEngineTriggerPredicate(n);
            }
        } else {
            // Function applications/predicates
            ee.addTerm(n);
        }
        // Set d_functionsTerms stores all function applications that are
        // relevant to theory combination. Notice that this is a subset of
        // the applications whose kinds are function kinds in the equality
        // engine. This means it does not include applications of operators
        // like re.++, which is not a function kind in the equality engine.
        // Concatenation terms do not need to be considered here because
        // their arguments have string type and do not introduce any shared
        // terms.
        if n.hasOperator()
            && ee.isFunctionKind(k)
            && kindToTheoryId(k) == THEORY_STRINGS
            && k != Kind::STRING_CONCAT
            && k != Kind::STRING_IN_REGEXP
        {
            self.d_functionsTerms.push_back(n);
        }
    }

    /// Preregister input variable
    pub fn preRegisterInputVar(&self, n: &TNode) {
        self.d_inputVars.insert(&Node::from(n));
    }

    /// Register term
    ///
    /// This performs user-context-dependent registration for a term n, which
    /// may cause lemmas to be sent on the output channel that involve
    /// "initial refinement lemmas" for n. This includes introducing proxy
    /// variables for string terms and asserting that str.code terms are
    /// within proper bounds.
    ///
    /// Based on the strategy, we may choose to add these initial refinement
    /// lemmas at one of the following efforts, where if it is not the given
    /// effort, the call to this method does nothing.
    pub fn registerTerm(&self, n: &Node) {
        if self.d_registeredTerms.contains(n) {
            return;
        }
        self.registerTermInternal(n);
    }

    /// Call `registerTerm` for each subterm of n
    pub fn registerSubterms(&self, n: &Node) {
        let mut visit: Vec<TNode> = Vec::new();
        visit.push(TNode::from(n));
        loop {
            let cur = visit.pop().expect("non-empty");
            let curn = Node::from(&cur);
            if !self.d_registeredTerms.contains(&curn) {
                self.registerTermInternal(&curn);
                let k = cur.getKind();
                // only traverse beneath operators belonging to strings
                if k == Kind::EQUAL || kindToTheoryId(k) == THEORY_STRINGS {
                    // strings does not have any closure kinds
                    Assert!(!cur.isClosure());
                    visit.extend(cur.begin().cloned());
                }
            }
            if visit.is_empty() {
                break;
            }
        }
    }

    /// register term n, called when it is known n is not already registered
    fn registerTermInternal(&self, n: &Node) {
        Assert!(!self.d_registeredTerms.contains(n));
        self.d_registeredTerms.insert(n);
        // ensure the type is registered
        let tn = n.getType(None);
        let mut regTermLem = TrustNode::null();
        if tn.isStringLike() {
            // register length information:
            //  for variables, split on empty vs positive length
            //  for concat/const/replace, introduce proxy var and state length
            //  relation
            regTermLem = self.getRegisterTermLemma(n);
        } else {
            // we don't send out eager reduction lemma for str.contains
            // currently
            let mut doEagerReduce = true;
            let k = n.getKind();
            if k == Kind::STRING_CONTAINS {
                doEagerReduce = false;
            } else if k == Kind::STRING_TO_CODE {
                // code for proxy are implied
                let c = SkolemManager::getOriginalForm(&Node::from(&n[0]));
                doEagerReduce = !c.isConst();
            }
            if doEagerReduce {
                regTermLem = self.eagerReduceTrusted(n);
            }
        }
        if !regTermLem.isNull() {
            self.im()
                .trustedLemma(&regTermLem, InferenceId::STRINGS_REGISTER_TERM, None);
        }
    }

    /// Return a TrustNode of kind LEMMA that provides the eager reduction
    /// lemma for t, or the null trust node if it does not exist.
    pub fn eagerReduceTrusted(&self, n: &Node) -> TrustNode {
        let mut regTermLem = TrustNode::null();
        let eagerRedLemma = utils::eagerReduce(n, &self.d_skCache, self.d_alphaCard);
        if !eagerRedLemma.isNull() {
            if let Some(epg) = &self.d_epg {
                regTermLem = epg.mkTrustNode_step(
                    &eagerRedLemma,
                    ProofRule::STRING_EAGER_REDUCTION,
                    &[],
                    std::slice::from_ref(n),
                    false,
                );
            } else {
                regTermLem = TrustNode::mkTrustLemma(&eagerRedLemma, None);
            }
        }
        regTermLem
    }

    /// Register type
    ///
    /// Ensures the theory solver is setup to handle string-like type tn. In
    /// particular, this includes:
    /// - Calling preRegisterTerm on the empty word for tn
    fn registerType(&self, tn: &TypeNode) {
        if self.d_registeredTypes.contains(tn) {
            return;
        }
        self.d_registeredTypes.insert(tn);
        if tn.isStringLike() {
            // preregister the empty word for the type
            let emp = Word::mkEmptyWord(tn);
            // always preregister and register unconditionally eagerly
            self.preRegisterTerm(&TNode::from(&emp));
            self.registerTerm(&emp);
        }
    }

    /// register term
    ///
    /// This method is called on non-constant string terms n. It returns a
    /// lemma that should be sent on the output channel of theory of strings
    /// upon registration of this term, or null if no lemma is necessary.
    ///
    /// If n is an atomic term, the method registerTermAtomic is called for n
    /// and s = LENGTH_SPLIT and no lemma is returned.
    fn getRegisterTermLemma(&self, n: &Node) -> TrustNode {
        Assert!(n.getType(None).isStringLike());
        let nm = self.base.nodeManager();
        // register length information:
        //  for variables, split on empty vs positive length
        //  for concat/const/replace, introduce proxy var and state length
        //  relation
        let mut lsum = Node::null();
        let nk = n.getKind();
        if nk != Kind::STRING_CONCAT && !n.isConst() {
            let lsumb = nm.mkNode(Kind::STRING_LENGTH, n);
            lsum = self.base.rewrite(&lsumb);
            // can register length term if it does not rewrite
            if lsum == lsumb {
                self.registerTermAtomic(n, LENGTH_SPLIT);
                return TrustNode::null();
            }
        }
        let sk = self.d_skCache.mkSkolemCached_single(n, SK_PURIFY, "lsym");
        let eq = self.base.rewrite(&sk.eqNode(n));
        self.d_proxyVar.insert(n, &sk);
        // If we are introducing a proxy for a constant or concat term, we do
        // not need to send lemmas about its length, since its length is
        // already implied.
        if n.isConst() || nk == Kind::STRING_CONCAT {
            // do not send length lemma for sk.
            self.registerTermAtomic(&sk, LENGTH_IGNORE);
        }
        let skl = nm.mkNode(Kind::STRING_LENGTH, &sk);
        if nk == Kind::STRING_CONCAT {
            let mut nodeVec: Vec<Node> = Vec::new();
            for nc in n.begin() {
                let nc = Node::from(nc);
                if let Some(itl) = self.d_proxyVarToLength.find(&nc) {
                    nodeVec.push(itl.get().clone());
                } else {
                    let lni = nm.mkNode(Kind::STRING_LENGTH, &nc);
                    nodeVec.push(lni);
                }
            }
            lsum = nm.mkNode(Kind::ADD, &nodeVec);
            lsum = self.base.rewrite(&lsum);
        } else if n.isConst() {
            lsum = nm.mkConstInt(&Rational::from(Word::getLength(n) as i64));
        }
        Assert!(!lsum.isNull());
        self.d_proxyVarToLength.insert(&sk, &lsum);
        let ceq = self.base.rewrite(&skl.eqNode(&lsum));

        let ret = nm.mkNode(Kind::AND, (&eq, &ceq));

        // it is a simple rewrite to justify this
        if let Some(epg) = &self.d_epg {
            return epg.mkTrustNode_step(
                &ret,
                ProofRule::MACRO_SR_PRED_INTRO,
                &[],
                std::slice::from_ref(&ret),
                false,
            );
        }
        TrustNode::mkTrustLemma(&ret, None)
    }

    /// register length
    ///
    /// This method is called on non-constant string terms n that are
    /// "atomic" with respect to length. That is, the rewritten form of len(n)
    /// is itself.
    ///
    /// It sends a lemma on the output channel that ensures that the length n
    /// satisfies its assigned status (given by argument s).
    ///
    /// If the status is LENGTH_ONE, we send the lemma len( n ) = 1.
    ///
    /// If the status is LENGTH_GEQ_ONE, we send a lemma n != "" ^ len( n ) > 0.
    ///
    /// If the status is LENGTH_SPLIT, we send a send a lemma of the form:
    ///   ( n = "" ^ len( n ) = 0 ) OR len( n ) > 0
    /// This method also ensures that, when applicable, the left branch is
    /// taken first via calls to preferPhase.
    ///
    /// If the status is LENGTH_IGNORE, then no lemma is sent. This status is
    /// used e.g. when the length of n is already implied by other
    /// constraints.
    ///
    /// In contrast to the above functions, it makes immediate calls to the
    /// output channel instead of adding them to pending lists.
    pub fn registerTermAtomic(&self, n: &Node, s: LengthStatus) {
        if self.d_lengthLemmaTermsCache.contains(n) {
            return;
        }
        self.d_lengthLemmaTermsCache.insert(n);

        if s == LENGTH_IGNORE {
            // ignore it
            return;
        }
        let mut reqPhase: BTreeMap<Node, bool> = BTreeMap::new();
        let lenLem = self.getRegisterTermAtomicLemma(n, s, &mut reqPhase);
        if !lenLem.isNull() {
            self.im()
                .trustedLemma(&lenLem, InferenceId::STRINGS_REGISTER_TERM_ATOMIC, None);
        }
        for (lit, pol) in &reqPhase {
            self.im().preferPhase(&TNode::from(lit), *pol);
        }
    }

    //---------------------------- queries
    /// Get the skolem cache of this object
    pub fn getSkolemCache(&self) -> &Rc<SkolemCache> {
        &self.d_skCache
    }

    /// Get all function terms that have been preregistered to this object
    pub fn getFunctionTerms(&self) -> &CDList<TNode> {
        &self.d_functionsTerms
    }

    /// Get the "input variables", corresponding to the set of leaf nodes of
    /// string-like type that have been preregistered as terms to this object.
    pub fn getInputVars(&self) -> &CDHashSet<Node> {
        &self.d_inputVars
    }

    /// Returns true if any str.code terms have been preregistered
    pub fn hasStringCode(&self) -> bool {
        self.d_hasStrCode.get()
    }

    /// @return true if any seq.nth or seq.update terms have been preregistered
    pub fn hasSeqUpdate(&self) -> bool {
        self.d_hasSeqUpdate.get()
    }

    /// is handled update or substring
    pub fn isHandledUpdateOrSubstr(&self, n: &Node) -> bool {
        Assert!(n.getKind() == Kind::STRING_UPDATE || n.getKind() == Kind::STRING_SUBSTR);
        let nm = self.base.nodeManager();
        let mut lenN = Node::from(&n[2]);
        if n.getKind() == Kind::STRING_UPDATE {
            lenN = nm.mkNode(Kind::STRING_LENGTH, &n[2]);
        }
        let one = nm.mkConstInt(&Rational::from(1));
        self.d_aent.checkEq(&lenN, &one)
    }

    /// get base
    pub fn getUpdateBase(&self, n: &Node) -> Node {
        let mut n = n.clone();
        while n.getKind() == Kind::STRING_UPDATE {
            n = Node::from(&n[0]);
        }
        n
    }
    //---------------------------- end queries

    /// Get the lemma required for registering the length information for
    /// atomic term n given length status s. For details, see
    /// registerTermAtomic.
    ///
    /// Additionally, this method may map literals to a required polarity in
    /// the argument reqPhase, which should be processed by a call to
    /// requiredPhase by the caller of this method.
    fn getRegisterTermAtomicLemma(
        &self,
        n: &Node,
        s: LengthStatus,
        reqPhase: &mut BTreeMap<Node, bool>,
    ) -> TrustNode {
        if n.isConst() {
            // No need to send length for constant terms. This case may be
            // triggered for cases where the skolem cache automatically
            // replaces a skolem by a constant.
            return TrustNode::null();
        }
        Assert!(n.getType(None).isStringLike());
        let nm = self.base.nodeManager();
        let n_len = nm.mkNode(Kind::STRING_LENGTH, n);
        let emp = Word::mkEmptyWord(&n.getType(None));
        if s == LENGTH_GEQ_ONE {
            let neq_empty = n.eqNode(&emp).negate();
            let len_n_gt_z = nm.mkNode(Kind::GT, (&n_len, &self.d_zero));
            let len_geq_one = nm.mkNode(Kind::AND, (&neq_empty, &len_n_gt_z));
            return TrustNode::mkTrustLemma(&len_geq_one, None);
        }

        if s == LENGTH_ONE {
            let len_one = n_len.eqNode(&self.d_one);
            return TrustNode::mkTrustLemma(&len_one, None);
        }
        Assert!(s == LENGTH_SPLIT);

        // get the positive length lemma
        let lenLemma = utils::lengthPositive(n);
        // split whether the string is empty
        let mut n_len_eq_z = n_len.eqNode(&self.d_zero);
        let mut n_len_eq_z_2 = n.eqNode(&emp);
        let case_empty = nm.mkNode(Kind::AND, (&n_len_eq_z, &n_len_eq_z_2));
        let case_emptyr = self.base.rewrite(&case_empty);
        if !case_emptyr.isConst() {
            // prefer trying the empty case first
            // notice that preferPhase must only be called on rewritten
            // literals that occur in the CNF stream.
            n_len_eq_z = self.base.rewrite(&n_len_eq_z);
            Assert!(!n_len_eq_z.isConst());
            reqPhase.insert(n_len_eq_z, true);
            n_len_eq_z_2 = self.base.rewrite(&n_len_eq_z_2);
            Assert!(!n_len_eq_z_2.isConst());
            reqPhase.insert(n_len_eq_z_2, true);
        } else {
            // If n = "" ---> true or len( n ) = 0 ----> true, then we expect
            // that n ---> "". Since this method is only called on
            // non-constants n, it must be that n = "" ^ len( n ) = 0 does not
            // rewrite to true.
            Assert!(!*case_emptyr.getConst::<bool>());
        }

        if let Some(epg) = &self.d_epg {
            return epg.mkTrustNode_step(
                &lenLemma,
                ProofRule::STRING_LENGTH_POS,
                &[],
                std::slice::from_ref(n),
                false,
            );
        }
        TrustNode::mkTrustLemma(&lenLemma, None)
    }

    //---------------------------- proxy variables
    /// Get symbolic definition
    ///
    /// This method returns the "symbolic definition" of n, call it n', and
    /// populates the vector exp with an explanation such that exp => n = n'.
    ///
    /// The symbolic definition of n is the term where (maximal) subterms of n
    /// are replaced by their proxy variables. For example, if we introduced
    /// proxy variable v for x ++ y, then given input x ++ y = w, this method
    /// returns v = w and adds v = x ++ y to exp.
    pub fn getSymbolicDefinition(&self, n: &Node, exp: &mut Vec<Node>) -> Node {
        if n.getNumChildren() == 0 {
            let pn = self.getProxyVariableFor(n);
            if pn.isNull() {
                return Node::null();
            }
            let mut eq = n.eqNode(&pn);
            eq = self.base.rewrite(&eq);
            if !exp.contains(&eq) {
                exp.push(eq);
            }
            return pn;
        }
        let mut children: Vec<Node> = Vec::new();
        if n.getMetaKind() == metakind::PARAMETERIZED {
            children.push(n.getOperator());
        }
        for nc in n.begin() {
            let nc = Node::from(nc);
            if n.getType(None).isRegExp() {
                children.push(nc);
            } else {
                let ns = self.getSymbolicDefinition(&nc, exp);
                if ns.isNull() {
                    return Node::null();
                } else {
                    children.push(ns);
                }
            }
        }
        self.base.nodeManager().mkNode(n.getKind(), &children)
    }

    /// Get proxy variable
    ///
    /// If this method returns the proxy variable for (string) term n if one
    /// exists, otherwise it returns null.
    pub fn getProxyVariableFor(&self, n: &Node) -> Node {
        if let Some(it) = self.d_proxyVar.find(n) {
            return it.get().clone();
        }
        Node::null()
    }

    /// Get the proxy variable for a term. If the proxy variable does not
    /// exist, this method registers the term and then returns its proxy
    /// variable.
    ///
    /// @param n The term
    /// @return Proxy variable for `n`
    pub fn ensureProxyVariableFor(&self, n: &Node) -> Node {
        let mut proxy = self.getProxyVariableFor(n);
        if proxy.isNull() {
            self.registerTerm(n);
            proxy = self.getProxyVariableFor(n);
        }
        Assert!(!proxy.isNull());
        proxy
    }

    /// This method attempts to (partially) remove trivial parts of an
    /// explanation n. It adds conjuncts of n that must be included in the
    /// explanation into unproc and drops the rest.
    ///
    /// For example, say that v1 was introduced as a proxy variable for "ABC".
    ///
    /// Given the input n := v1 = "ABC" ^ x = "AA", this method sets:
    /// unproc = { x = "AA" }.
    /// In particular, this says that the information content of n is
    /// essentially x = "AA". The first conjunct can be dropped from the
    /// explanation since that equality simply corresponds to definition of a
    /// proxy variable.
    ///
    /// This method is used as a performance heuristic. It can infer when the
    /// explanation of a fact depends only on equalities corresponding to
    /// definitions of proxy variables, which can be omitted since they are
    /// assumed to hold globally.
    pub fn removeProxyEqs(&self, n: &Node, unproc: &mut Vec<Node>) {
        if n.getKind() == Kind::AND {
            for nc in n.begin() {
                self.removeProxyEqs(&Node::from(nc), unproc);
            }
            return;
        }
        let ns = self.base.rewrite(n);
        if ns.getKind() == Kind::EQUAL {
            for i in 0..2 {
                // determine whether this side has a proxy variable
                let nsi = Node::from(&ns[i]);
                if self.d_proxyVar.find(&nsi).is_some()
                    && self.getProxyVariableFor(&Node::from(&ns[1 - i])) == nsi
                {
                    // it is a trivial equality, e.g. between a proxy variable
                    // and its definition
                    return;
                }
            }
        }
        if !n.isConst() || !*n.getConst::<bool>() {
            unproc.push(n.clone());
        }
    }
    //---------------------------- end proxy variables

    /// Returns the rewritten form of the string concatenation of n1 and n2.
    pub fn mkNConcat(&self, n1: &Node, n2: &Node) -> Node {
        self.base.rewrite(
            &self
                .base
                .nodeManager()
                .mkNode(Kind::STRING_CONCAT, (n1, n2)),
        )
    }

    /// Returns the rewritten form of the string concatenation of n1, n2 and
    /// n3.
    pub fn mkNConcat3(&self, n1: &Node, n2: &Node, n3: &Node) -> Node {
        self.base.rewrite(
            &self
                .base
                .nodeManager()
                .mkNode(Kind::STRING_CONCAT, (n1, n2, n3)),
        )
    }

    /// Returns the rewritten form of the concatenation from vector c of
    /// (string-like) type tn.
    pub fn mkNConcat_vec(&self, c: &[Node], tn: &TypeNode) -> Node {
        self.base.rewrite(&utils::mkConcat(c, tn))
    }

    /// Called at the beginning of full effort checkby TheoryStrings.
    /// This computes relevant terms of the theory of strings (e.g. those that
    /// appear in assertions or in shared terms).
    pub fn notifyStartFullEffortCheck(&self) {
        self.d_inFullEffortCheck.set(true);
        let mut relevantTerms: BTreeSet<Node> = BTreeSet::new();
        // get the asserted terms
        let irrKinds: BTreeSet<Kind> = BTreeSet::new();
        let theory = self.d_theory.get();
        theory.collectAssertedTerms(&mut relevantTerms, true, &irrKinds);
        // also, get the additionally relevant terms
        theory.computeRelevantTerms(&mut relevantTerms);
        *self.d_relevantTerms.borrow_mut() = relevantTerms;
    }

    /// Called at the end of full effort check by TheoryStrings.
    pub fn notifyEndFullEffortCheck(&self) {
        self.d_inFullEffortCheck.set(false);
    }

    /// Get the relevant term set, returns the set computed by the above
    /// function. It is valid only during a full effort check.
    ///
    /// The relevant term set is all terms that belong to theory of strings
    /// that appear in the current set of assertions, or are marked as shared
    /// terms for the theory of strings.
    pub fn getRelevantTermSet(&self) -> std::cell::Ref<'_, BTreeSet<Node>> {
        // must be in full effort check for relevant terms to be valid
        Assert!(self.d_inFullEffortCheck.get());
        self.d_relevantTerms.borrow()
    }
}
