//! Port of src/theory/uf/distinct_extension.{h,cpp}. No tracing.
//!
//! `d_eqcToDistinct` and `d_eqcToDMem` are `BTreeMap`s; their order of
//! destruction has not been audited (docs/porting.md, "Order of
//! destruction"). The map of representatives in `assertDistinct`, an
//! `std::unordered_map` that is iterated, updates each representative's entry
//! independently, so its order does not matter.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::proveCong;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, ProofRewriteRule, ProofRule};

/// A proof generator for lemmas added by the distinct extension
pub struct DistinctProofGenerator {
    base: EnvObj,
}

impl DistinctProofGenerator {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }

    fn cdProof(&self) -> CDProof {
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        CDProof::new(&pnm, None, "CDProof", true)
    }

    /// Proves false from an element equality and a distinct constraint, as
    /// described below. This is used both for giving proofs of lemmas and
    /// conflicts.
    pub fn getConflictProof(&self, eeq: &Node, distinct: &Node) -> Pf {
        let cdp = self.cdProof();
        let mut cpremises: Vec<Node> = Vec::new();
        for e in distinct.begin() {
            if *e == eeq[0] {
                cpremises.push(eeq.clone());
            } else {
                // otherwise will be refl
                cpremises.push(Node::null());
            }
        }
        //                      ------  -----
        //              a = c   b = b   c = c
        //              ------------------------- cong  -------------------
        //              dist(a,b,c) = dist(c,b,c)       dist(c,b,c) = false
        //              ----------------------------------------------------
        // dist(a,b,c)  dist(a,b,c) = false
        // --------------------------------
        // false
        // --------------------- scope {a=c,dist(a,b,c)}
        // ~(a=c ^ dist(a,b,c))
        let ceq = proveCong(&self.base.env(), &cdp, distinct, &cpremises);
        Assert!(ceq.getKind() == Kind::EQUAL && ceq[0] != ceq[1]);
        // dist(c,b,c) = false
        let falsen = self.base.nodeManager().mkConst(&false);
        let eq = ceq[1].eqNode(&falsen);
        cdp.addTheoryRewriteStep(
            &eq,
            ProofRewriteRule::DISTINCT_FALSE,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // dist(a,b,c) = false
        let eq2 = ceq[0].eqNode(&falsen);
        cdp.addStep(
            &eq2,
            ProofRule::TRANS,
            &[ceq, eq],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // false
        cdp.addStep(
            &falsen,
            ProofRule::EQ_RESOLVE,
            &[distinct.clone(), eq2],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.getProofFor(&falsen)
    }
}

impl ProofGenerator for DistinctProofGenerator {
    /// Get proof for, which expects lemmas of the form
    /// (not (and (= x y) (distinct ... x ... y ...))), or
    /// (=> B (distinct ....)) where B is the result of expanding distinct.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        if fact.getKind() == Kind::NOT
            && fact[0].getKind() == Kind::AND
            && fact[0].getNumChildren() == 2
            && fact[0][0].getKind() == Kind::EQUAL
            && fact[0][1].getKind() == Kind::DISTINCT
        {
            let eq = Node::from(&fact[0][0]);
            let distinct = Node::from(&fact[0][1]);
            let pfn = self.getConflictProof(&eq, &distinct);
            let mut assumps = vec![eq, distinct];
            return pnm.mkScope(&pfn, &mut assumps, true, false, &Node::null());
        } else if fact.getKind() == Kind::IMPLIES && fact[1].getKind() == Kind::DISTINCT {
            let atom = Node::from(&fact[1]);
            let batom = TheoryUfRewriter::blastDistinct(&self.base.nodeManager(), &atom);
            if batom == fact[0] {
                let cdp = self.cdProof();
                let eq = atom.eqNode(&batom);
                cdp.addTheoryRewriteStep(
                    &eq,
                    ProofRewriteRule::DISTINCT_ELIM,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                let eqs = eq[1].eqNode(&eq[0]);
                // eqs proven via eq based on auto-symm handling in CDProof
                cdp.addStep(
                    &atom,
                    ProofRule::EQ_RESOLVE,
                    &[batom, eqs],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                //   ----------------
                // B  B = dist(a,b,c)
                // ------------------
                // dist(a,b,c)
                // ---------------- scope {B}
                // B => dist(a,b,c)
                // where B is the result of eliminating distinct.
                let pfn = cdp.getProofFor(&Node::from(&fact[1]));
                let mut assumps = vec![Node::from(&fact[0])];
                return pnm.mkScope(&pfn, &mut assumps, true, false, &Node::null());
            }
        }
        let cdp = self.cdProof();
        cdp.addTrustedStep(
            fact,
            TrustId::UF_DISTINCT,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        String::from("DistinctProofGenerator")
    }
}

/// Lazy handling of distinct. This subsolver manages distinct constraints by
/// tracking if the equivalence class of two children of positively asserted
/// distinct are merged. It also reduces negatively asserted distincts if
/// necessary based on the constructed model.
pub struct DistinctExtension {
    base: EnvObj,
    d_false: Node,
    /// Reference to the state object
    d_state: Weak<dyn TheoryState>,
    /// Reference to the inference manager
    d_im: Weak<dyn TheoryInferenceManager>,
    // For lazy handling of distinct. We map equivalence classes to a set of
    // distinct constraints that they occur in. For example, if we have an
    // equivalence class {a, b} where a is the representative, and
    // distinct(b,c,d) distinct(e,f,a) are constraints, then for example:
    // d_ndistinct[a] = 2,
    // d_eqcToDistinct[a] = {distinct(b,c,d), distinct(e,f,a)},
    // d_eqcToDMem[a] = {b,a}
    // Similarly if {d} is an equivalence class, then
    // d_ndistinct[d] = 1,
    // d_eqcToDistinct[d] = {distinct(b,c,d)},
    // d_eqcToDMem[d] = {d}
    // If {a,b} and {d} merge, we recognize a conflict since distinct(b,c,d) is
    // in both lists (d_eqcToDistinct[a] and d_eqcToDistinct[d]), where b=d is
    // the explanation for the conflict, accessible via d_eqcToDMem. In particular
    // d_eqcToDMem[a] indicates that b is the child of distinct(b,c,d) that is
    // in the equivalence class of a, and similarly d_eqcToDMem[d] indicates that
    // d is the child of distinct(b,c,d) that is in the equivalence class of d.
    /// The number of entries in d_eqcToDistinct/d_eqcToDMem that are valid in the
    /// current SAT context.
    /// We track this because d_eqcToDistinct/d_eqcToDMem are *not* stored in a
    /// context dependent manner for efficiency, but whose entries are valid only
    /// in the current SAT context. For example, in a SAT context we could have
    /// allocated 3 entries in d_eqcToDistinct[a] and d_eqcToDMem[a]. When
    /// we backtrack, d_ndistinct[a] could be equal to 1, while these two vectors
    /// will still have size 3, meaning that only the first element in these lists
    /// should be considered.
    d_ndistinct: CDHashMap<Node, usize>,
    /// Mapping from equivalence classes to the list of distincts that they belong
    /// to.
    d_eqcToDistinct: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// The corresponding term in the equivalence class, for each entry in
    /// d_eqcToDistinct, as described in the comment above.
    d_eqcToDMem: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// The set of asserted negated distinct constraints
    d_negDistinct: CDList<Node>,
    /// The number of constraints in the above list we have reduced.
    d_negDistinctIndex: CDO<usize>,
    /// The set of asserted positive distinct constraints
    d_posDistinct: CDList<Node>,
    /// A proof generator for distinct constraints, which is used to given proofs
    /// for lemmas on demand.
    d_dproof: Option<Rc<DistinctProofGenerator>>,
    /// Eager proof generator, which stores SAT-context dependent proof steps that
    /// conclude false based on facts in the equality engine.
    d_epg: Option<Rc<EagerProofGenerator>>,
    /// The pending conflict if one exists. These are of the form described in
    /// InferenceId::UF_DISTINCT_DEQ. Pending conflicts are necessary since we
    /// may discover a conflict when two equivalence classes merge, but we should
    /// wait until the equality engine is finished merging before reporting the
    /// conflict.
    d_pendingConflict: CDO<Node>,
}

impl DistinctExtension {
    pub fn new(
        env: &Rc<Env>,
        state: &Weak<dyn TheoryState>,
        im: &Weak<dyn TheoryInferenceManager>,
    ) -> Self {
        let base = EnvObj::new(env);
        let context = base.context();
        let proofs = env.isTheoryProofProducing();
        Self {
            d_false: base.nodeManager().mkConst(&false),
            d_state: state.clone(),
            d_im: im.clone(),
            d_ndistinct: CDHashMap::new(&context),
            d_eqcToDistinct: RefCell::new(BTreeMap::new()),
            d_eqcToDMem: RefCell::new(BTreeMap::new()),
            d_negDistinct: CDList::new(&context, None, None),
            d_negDistinctIndex: CDO::new(&context, Some(&0)),
            d_posDistinct: CDList::new(&context, None, None),
            d_dproof: proofs.then(|| Rc::new(DistinctProofGenerator::new(env))),
            d_epg: proofs.then(|| {
                Rc::new(EagerProofGenerator::new(
                    &env.getProofNodeManager()
                        .expect("proofs without a proof node manager"),
                    Some(&context),
                    "DistinctEpg",
                ))
            }),
            d_pendingConflict: CDO::new(&context, None),
            base,
        }
    }

    fn state(&self) -> Rc<dyn TheoryState> {
        self.d_state.get()
    }

    fn im(&self) -> Rc<dyn TheoryInferenceManager> {
        self.d_im.get()
    }

    fn epg(&self) -> Option<Rc<dyn ProofGenerator>> {
        self.d_epg
            .as_ref()
            .map(|g| g.clone() as Rc<dyn ProofGenerator>)
    }

    /// Check, called after the fact queue of the theory is processed.
    pub fn check(&self, level: Effort) {
        let pending = self.d_pendingConflict.get().clone();
        if !pending.isNull() {
            let conf = pending;
            let exp: Vec<Node> = conf.begin().map(Node::from).collect();
            if self.base.env().isTheoryProofProducing() {
                Assert!(exp.len() == 2);
                let dproof = self.d_dproof.as_ref().expect("proofs without a generator");
                let pfn = dproof.getConflictProof(&exp[0], &exp[1]);
                self.d_epg
                    .as_ref()
                    .expect("proofs without a generator")
                    .setProofFor(&self.d_false, &pfn);
            }
            self.im().conflictExp_generator(
                InferenceId::UF_DISTINCT_DEQ,
                &exp,
                self.epg().as_ref(),
            );
            return;
        }
        if level != EFFORT_LAST_CALL {
            return;
        }
        let state = self.state();
        let tm = state.getModel().expect("a last call check without a model");
        let nm = self.base.nodeManager();
        let mut addedLemma = false;
        // Check negated distinct. We first check if the negated distinct constraint
        // is satisfied in this SAT context, which is the case if for
        // distinct(t1...tn), we have that the equality engine has ti=tj for some
        // i != j. If not, we reduce the negated distinct based on the method
        // TheoryUfRewriter::blastDistinct.
        let nnd = self.d_negDistinct.size();
        let start = *self.d_negDistinctIndex.get();
        for i in start..nnd {
            let ndistinct = self.d_negDistinct.index(i).clone();
            Assert!(ndistinct.getKind() == Kind::NOT && ndistinct[0].getKind() == Kind::DISTINCT);
            // check if satisfied
            let atom = Node::from(&ndistinct[0]);
            let mut reps: HashSet<Node> = HashSet::default();
            let mut isSat = false;
            for j in 0..atom.getNumChildren() {
                let ncr = Node::from(&state.getRepresentative(&atom[j]));
                if !reps.insert(ncr) {
                    isSat = true;
                    break;
                }
            }
            if !isSat {
                let batom = TheoryUfRewriter::blastDistinct(&nm, &atom);
                let lem = nm.mkNode(Kind::IMPLIES, (&batom, &atom));
                let pg = self
                    .d_dproof
                    .as_ref()
                    .map(|g| g.clone() as Rc<dyn ProofGenerator>);
                let tlem = TrustNode::mkTrustLemma(&lem, pg.as_ref());
                if self
                    .im()
                    .trustedLemma(&tlem, InferenceId::UF_NOT_DISTINCT_ELIM, None)
                {
                    addedLemma = true;
                }
            }
            // otherwise we determined that we are SAT in the remainder of this
            // SAT context (due to looking up representatives, instead of model values)
            // meaning that we don't need to check this constraint again in this
            // SAT context.
        }
        self.d_negDistinctIndex.set(&nnd);
        if addedLemma {
            return;
        }
        // Note that it still may the case that we have a (distinct t1 ... tn)
        // constraint where ti and tj were assigned the same value in the model,
        // but the UF theory was not informed of ti = tj. This is because we
        // do not insist that distinct induces care pairs in theory combination.
        // Thus we must double check that all values are distinct in the model.
        // If not, then we add the lemma (~distinct(t1,...,tn) or ti != tj) for
        // each pair of terms that have equal values.
        let posDistinct: Vec<Node> = self.d_posDistinct.begin().map(|a| a.clone()).collect();
        for atom in &posDistinct {
            Assert!(atom.getKind() == Kind::DISTINCT);
            // ensure the positive distinct are satisfied in model
            let mut vals: HashMap<Node, Node> = HashMap::default();
            for nc in atom.begin() {
                let ncr = tm.getValue(nc);
                let Some(prev) = vals.get(&ncr) else {
                    vals.insert(ncr, Node::from(nc));
                    continue;
                };
                let eq = prev.eqNode(nc);
                let lem = nm.mkNode(Kind::AND, (&eq, atom)).notNode();
                let pg = self
                    .d_dproof
                    .as_ref()
                    .map(|g| g.clone() as Rc<dyn ProofGenerator>);
                let tlem = TrustNode::mkTrustLemma(&lem, pg.as_ref());
                self.im()
                    .trustedLemma(&tlem, InferenceId::UF_DISTINCT_DEQ_MODEL, None);
            }
        }
    }

    /// Do we need a last call check?
    pub fn needsCheckLastEffort(&self) -> bool {
        *self.d_negDistinctIndex.get() < self.d_negDistinct.size() || !self.d_posDistinct.empty()
    }

    /// Assert distinct, may return a conflict
    pub fn assertDistinct(&self, atom: &TNode, pol: bool, fact: &TNode) {
        let state = self.state();
        // since we do not do congruence over distinct, we need to add all
        // children of distinct as terms to the equality engine. This ensures that
        // the model will assign values to them, which may be used during the check
        // method of this class.
        for nc in atom.begin() {
            state.addTerm(nc);
        }
        let fact = Node::from(fact);
        if pol {
            self.d_posDistinct.push_back(&fact);
            let mut reps: HashMap<Node, Node> = HashMap::default();
            let mut isConflict = false;
            // see if we are in conflict, which is the case if for
            // distinct(t1...tn) it is already the case that ti=tj for some i,j.
            for nc in atom.begin() {
                let ncr = Node::from(&state.getRepresentative(nc));
                let Some(prev) = reps.get(&ncr) else {
                    reps.insert(ncr, Node::from(nc));
                    continue;
                };
                isConflict = true;
                // otherwise already a conflict
                let eq = prev.eqNode(nc);
                if self.base.env().isTheoryProofProducing() {
                    let dproof = self.d_dproof.as_ref().expect("proofs without a generator");
                    let pfn = dproof.getConflictProof(&eq, &fact);
                    self.d_epg
                        .as_ref()
                        .expect("proofs without a generator")
                        .setProofFor(&self.d_false, &pfn);
                }
                self.im().conflictExp_generator(
                    InferenceId::UF_DISTINCT_DEQ,
                    &[eq, fact.clone()],
                    self.epg().as_ref(),
                );
                break;
            }
            if !isConflict {
                for (rep, member) in &reps {
                    let ndprev = *self.d_ndistinct.index(rep).get();
                    self.d_ndistinct.index(rep).set(&(ndprev + 1));
                    // Ensure the non-context dependent list has the right size in
                    // case we backtracked. This is tracked via d_ndistinct.
                    let mut eqcToDistinct = self.d_eqcToDistinct.borrow_mut();
                    let ndlist = eqcToDistinct.entry(rep.clone()).or_default();
                    ndlist.resize(ndprev, Node::null());
                    ndlist.push(fact.clone());
                    // also carry the member
                    let mut eqcToDMem = self.d_eqcToDMem.borrow_mut();
                    let ndmem = eqcToDMem.entry(rep.clone()).or_default();
                    ndmem.resize(ndprev, Node::null());
                    ndmem.push(member.clone());
                }
            }
        } else {
            // otherwise track that the negated distinct term
            self.d_negDistinct.push_back(&fact);
        }
    }

    /// Called when t1 and t2 merge, may return a conflict if there exists a
    /// distinct constraint with children (s1...sn) where si is in the equivalence
    /// class of t1 and sj is in the equivalence class of t2. This is recognized
    /// based on the comment below.
    pub fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        // Must ensure we track distinct constraints, moving those from t2 into t1.
        // If the same distinct constraint is in both, we are in conflict.
        let t1 = Node::from(t1);
        let t2 = Node::from(t2);
        let Some(it2) = self.d_ndistinct.find(&t2) else {
            return;
        };
        let n2 = *it2.get();
        let it1 = self.d_ndistinct.find(&t1);
        let mut eqcToDistinct = self.d_eqcToDistinct.borrow_mut();
        let mut eqcToDMem = self.d_eqcToDMem.borrow_mut();
        eqcToDistinct.entry(t1.clone()).or_default();
        eqcToDMem.entry(t1.clone()).or_default();
        // the prefix of d2 that is valid
        let d2: Vec<Node> = eqcToDistinct.entry(t2.clone()).or_default()[..n2].to_vec();
        if let Some(it1) = it1 {
            let n1 = *it1.get();
            // ensure the list of distinct constraints in t1 is resized now
            eqcToDistinct
                .get_mut(&t1)
                .expect("the entry made above")
                .resize(n1, Node::null());
            eqcToDMem
                .get_mut(&t1)
                .expect("the entry made above")
                .resize(n1, Node::null());
            // check for conflicts, in particular if any distinct constraint
            // associated with the first equivalence class is also associated with
            // the second equivalence class.
            for i in 0..n1 {
                let d = eqcToDistinct[&t1][i].clone();
                Assert!(d.getKind() == Kind::DISTINCT);
                if let Some(i2) = d2.iter().position(|x| *x == d) {
                    // conflict
                    Assert!(i < eqcToDMem[&t1].len());
                    Assert!(i2 < eqcToDMem[&t2].len());
                    let m1 = eqcToDMem[&t1][i].clone();
                    let m2 = eqcToDMem[&t2][i2].clone();
                    drop(eqcToDistinct);
                    drop(eqcToDMem);
                    let eq = m1.eqNode(&m2);
                    Assert!(self.state().areEqual(&m1, &m2));
                    let exp = vec![eq, d];
                    self.d_pendingConflict
                        .set(&self.base.nodeManager().mkAnd(&exp));
                    return;
                }
            }
        } else {
            eqcToDistinct
                .get_mut(&t1)
                .expect("the entry made above")
                .clear();
            eqcToDMem
                .get_mut(&t1)
                .expect("the entry made above")
                .clear();
        }
        // append lists
        // eikon: as cvc5, d_ndistinct[t1] is left as it was, so the entries
        // appended here lie past the prefix that later merges read.
        eqcToDistinct
            .get_mut(&t1)
            .expect("the entry made above")
            .extend(d2);
        let d2m: Vec<Node> = eqcToDMem.entry(t2.clone()).or_default()[..n2].to_vec();
        eqcToDMem
            .get_mut(&t1)
            .expect("the entry made above")
            .extend(d2m);
    }
}
