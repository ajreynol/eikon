//! Port of src/theory/difficulty_manager.{h,cpp}.
//!
//! Difficulty manager.
//!
//! eikon: the manager is a plain member of the relevance manager, which owns
//! it, and points back to it with a `Weak` (docs/porting.md, "Mutual
//! references").
//!
//! Left out, for option values that safe mode never has: `--difficulty-mode`
//! is expert and nothing sets it, so it is `lemma-literal-all`. So
//! `notifyLemma` considers every lemma, at whatever effort it is sent (the
//! branch of `lemma-literal`, which considers only those of full effort,
//! goes, and the parameter `inFullEffortCheck` is unused), and
//! `needsCandidateModel` is false: it goes with `notifyCandidateModel`,
//! which only `model-check` reaches, and the relevance manager, the module,
//! keeps TheoryEngineModule's defaults for both. `d_lemma`, which only
//! `notifyCandidateModel` reads, is kept: it keeps the lemmas alive as long
//! as cvc5 does, and with them the ids of later nodes (docs/porting.md,
//! "Nodes that left-out code makes").
//!
//! eikon does not copy one bug: `notifyLemma` walks a lemma as a DAG, not as
//! a tree, counting the times cvc5's walk meets each literal, which gives
//! cvc5's difficulties (unless the reason of an atom changes between two of
//! cvc5's meetings of it) without its exponential walk (docs/cvc5-changes.md,
//! "The difficulty manager walks a lemma as a tree").
//!
//! Left out as nothing reaches them
//! (docs/cvc5-changes.md, "Code that nothing reaches"):
//! `getCurrentDifficulty`, which nothing calls, and `d_val` with the
//! constructor's parameter `val`, which nothing reads. Trace output is
//! omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::expr::node_algorithm::isBooleanConnective;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::relevance_manager::RelevanceManager;
use crate::util::hash::HashMap;
use crate::util::rational::Rational;
use crate::{Assert, Kind, Node, TNode};

type NodeSet = CDHashSet<Node>;
type NodeUIntMap = CDHashMap<Node, u64>;

/// Difficulty manager, which tracks an estimate of the difficulty of each
/// preprocessed assertion during solving.
pub struct DifficultyManager {
    base: EnvObj,
    /// Pointer to the parent relevance manager
    d_rlv: Weak<RelevanceManager>,
    /// The input assertions
    d_input: NodeSet,
    /// The lemmas
    ///
    /// eikon: only the left-out `notifyCandidateModel` reads it (see the
    /// header).
    d_lemma: NodeSet,
    /// User-context dependent mapping from input assertions to difficulty
    /// measure
    d_dfmap: NodeUIntMap,
}

impl DifficultyManager {
    pub fn new(env: &Rc<Env>, rlv: &Weak<RelevanceManager>) -> Self {
        let base = EnvObj::new(env);
        let userContext = base.userContext();
        Self {
            d_rlv: rlv.clone(),
            d_input: CDHashSet::new(&userContext),
            d_lemma: CDHashSet::new(&userContext),
            d_dfmap: CDHashMap::new(&userContext),
            base,
        }
    }

    /// Notify input assertions
    pub fn notifyInputAssertions(&self, assertions: &[Node]) {
        for a in assertions {
            self.d_input.insert(a);
        }
    }

    /// Get difficulty map, which populates dmap mapping preprocessed
    /// assertions to a difficulty measure (a constant integer).
    ///
    /// @param dmap The difficulty map to populate.
    /// @param includeLemmas Whether to include difficulty of lemmas in the
    /// domain of dmap.
    pub fn getDifficultyMap(&self, dmap: &mut BTreeMap<Node, Node>, includeLemmas: Option<bool>) {
        let includeLemmas = includeLemmas.unwrap_or(false);
        let nm = self.base.nodeManager();
        for p in &self.d_dfmap {
            if !includeLemmas && !self.d_input.contains(p.getKey()) {
                continue;
            }
            dmap.insert(p.getKey().clone(), nm.mkConstInt(&Rational::from(*p.get())));
        }
    }

    /// Notify lemma, for difficulty measurements based on lemmas, and to
    /// subsequently track difficulty for lem. This increments the difficulty
    /// of assertions that share literals with that lemma if the difficulty
    /// mode is LEMMA_LITERAL. In particular, for each literal lit in the
    /// lemma lem, we increment the difficulty of the assertion res[lit],
    /// which corresponds to the assertion that was the reason why the
    /// literal is relevant in the current context.
    ///
    /// @param lem The lemma
    /// @param inFullEffortCheck Whether we are in a full effort check when
    /// the lemma was sent.
    pub fn notifyLemma(&self, n: &Node, _inFullEffortCheck: bool) {
        self.d_lemma.insert(n);
        // compute if we should consider the lemma
        //
        // eikon: the difficulty mode is lemma-literal-all (see the header),
        // so we consider it.
        let nk = n.getKind();
        // for lemma (or a_1 ... a_n), if a_i is a literal that is not true in
        // the valuation, then we increment the difficulty of that assertion
        let mut litsToCheck: Vec<Node> = Vec::new();
        if nk == Kind::OR {
            litsToCheck.extend(n.begin().map(Node::from));
        } else if nk == Kind::IMPLIES {
            litsToCheck.push(n[0].negate());
            litsToCheck.push(Node::from(&n[1]));
        } else {
            litsToCheck.push(n.clone());
        }
        // eikon: cvc5 walks the lemma as a tree: it appends the children of
        // a Boolean connective to litsToCheck each time it meets it, and
        // increments the difficulty once for each time it meets a literal.
        // A lemma that shares subformulas (the bit-blasting of a 6-bit
        // bvurem) has exponentially many paths, and cvc5 runs out of memory.
        // Here the walk meets each formula once, in the order in which
        // cvc5's first meets it, counting the times cvc5's would meet it,
        // and increments the reason of each literal by that number
        // (docs/cvc5-changes.md, "The difficulty manager walks a lemma as a
        // tree").
        let mut count: HashMap<Node, u64> = HashMap::default();
        let mut order: Vec<Node> = Vec::new();
        for nc in &litsToCheck {
            if !count.contains_key(nc) {
                count.insert(nc.clone(), 0);
                order.push(nc.clone());
            }
            let c = count.get_mut(nc).expect("a counted literal");
            *c = c.saturating_add(1);
        }
        let mut index = 0;
        while index < order.len() {
            let nc = order[index].clone();
            index += 1;
            if isBooleanConnective(&nc) {
                for c in nc.begin() {
                    let c = Node::from(c);
                    if !count.contains_key(&c) {
                        count.insert(c.clone(), 0);
                        order.push(c);
                    }
                }
            }
        }
        // the number of times each formula is a child of the formulas met,
        // to count the paths from the parents to their children in
        // topological order
        let mut parents: HashMap<Node, usize> = HashMap::default();
        for nc in &order {
            if isBooleanConnective(nc) {
                for c in nc.begin() {
                    *parents.entry(Node::from(c)).or_default() += 1;
                }
            }
        }
        let mut ready: Vec<Node> = order
            .iter()
            .filter(|nc| !parents.contains_key(*nc))
            .cloned()
            .collect();
        while let Some(p) = ready.pop() {
            if !isBooleanConnective(&p) {
                continue;
            }
            let cp = count[&p];
            for c in p.begin() {
                let c = Node::from(c);
                let cc = count.get_mut(&c).expect("a counted literal");
                *cc = cc.saturating_add(cp);
                let pc = parents.get_mut(&c).expect("a counted parent");
                *pc -= 1;
                if *pc == 0 {
                    ready.push(c);
                }
            }
        }
        for nc in &order {
            if isBooleanConnective(nc) {
                continue;
            }
            let exp = self.d_rlv.get().getExplanationForRelevant(nc);
            // could be input assertion or lemma
            if !exp.isNull() {
                self.incrementDifficulty(&exp, Some(count[nc]));
            }
        }
    }

    /// Increment difficulty on assertion a
    fn incrementDifficulty(&self, a: &TNode, amount: Option<u64>) {
        let amount = amount.unwrap_or(1);
        Assert!(a.getType(None).isBoolean());
        let a = Node::from(a);
        // eikon: saturating, as an amount counted by notifyLemma may be
        // more than cvc5 could count one by one.
        let d = self.d_dfmap.index(&a).get().saturating_add(amount);
        self.d_dfmap.index(&a).set(&d);
    }
}
