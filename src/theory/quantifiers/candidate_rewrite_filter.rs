//! Port of src/theory/quantifiers/candidate_rewrite_filter.{h,cpp}.
//!
//! Implements techniques for candidate rewrite rule filtering, which
//! filters the output of --sygus-rr-synth. The classes in this file implement
//! filtering based on congruence, variable ordering, and matching.
//!
//! eikon: the filter's methods take `&self`, with its state in `Cell`s and
//! `RefCell`s, as the candidate rewrite database that owns it does. The
//! sampler, which the database's owner owns, is kept by a `Weak`
//! (docs/porting.md, "Mutual references"). The notification object
//! `d_ssenm`, which points back to the filter, is made where it is used, as
//! the rewrite database's proof constructor makes its own
//! (src/rewriter/rewrite_db_proof_cons.rs). The `static thread_local`
//! counter of dynamic rewriters is a `thread_local!`. The `Trace`
//! statements are not ported.
//!
//! The previous right sides of a term are a hash set, so the order in which
//! a match checks them (and adds their terms to the dynamic rewriter) is
//! that of eikon's hash sets (docs/porting.md, "Hash tables iterate in their
//! own order").
//!
//! Simplified, as safe mode fixes the options: `--sygus-rr-synth-filter-order`,
//! `--sygus-rr-synth-filter-cong` and `--sygus-rr-synth-filter-match` are
//! expert and on, and `--sygus-rr-synth-filter-nl` is expert and off, and
//! cvc5 sets none of them, so every filter runs and their tests go; the
//! sampler's `checkVariables` checks the order only.
//!
//! Left out (cvc5-changes.md, "Code that nothing reaches"): the arguments
//! `tds` and `useSygusType` of `initialize`, and the members `d_tds` and
//! `d_use_sygus_type` that they set. The only caller that passes others,
//! `CandidateRewriteDatabase::initializeSygus`, is called by nothing, so the
//! terms are always their own builtin analogs.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::ostream::stringstream;
use crate::base::pointer::Pointer;
use crate::context::context::Context;
use crate::expr::match_trie::{MatchTrie, NotifyMatch};
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::stream;
use crate::theory::quantifiers::dynamic_rewrite::DynamicRewriter;
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::util::hash::HashSet;

thread_local! {
    // the number of d_drewrite objects we have allocated (to avoid name
    // conflicts)
    static drewrite_counter: Cell<u32> = const { Cell::new(0) };
}

/// candidate rewrite filter
///
/// This class is responsible for various filtering techniques for candidate
/// rewrite rules, including:
/// (1) filtering based on variable ordering,
/// (2) filtering based on congruence,
/// (3) filtering based on matching.
/// For details, see Reynolds et al "Rewrites for SMT Solvers using
/// Syntax-Guided Enumeration", SMT 2018.
///
/// In the following, we assume that the registerRelevantPair method of this
/// class been called for some pairs of terms. For each such call to
/// registerRelevantPair( t, s ), we say that (t,s) and (s,t) are "relevant
/// pairs". A relevant pair ( t, s ) typically corresponds to a (candidate)
/// rewrite t = s.
pub struct CandidateRewriteFilter {
    base: EnvObj,
    /// pointer to the sygus sampler that this class is filtering rewrites for
    d_ss: RefCell<Option<Weak<SygusSampler>>>,

    //----------------------------congruence filtering
    /// a (dummy) context, used for d_drewrite
    d_fakeContext: Rc<Context>,
    /// dynamic rewriter class
    d_drewrite: RefCell<Option<DynamicRewriter>>,
    //----------------------------end congruence filtering

    //----------------------------match filtering
    /// Stores all relevant pairs returned by this sampler (see registerTerm).
    /// In detail, if (t,s) is a relevant pair, then t in d_pairs[s].
    d_pairs: RefCell<BTreeMap<Node, HashSet<Node>>>,
    /// For each (builtin) type, a match trie storing all terms in the domain
    /// of d_pairs.
    ///
    /// Notice that we store d_drewrite->toInternal(t) instead of t, for each
    /// term t, so that polymorphism is handled properly. In particular, this
    /// prevents matches between terms select( x, y ) and select( z, y ) where
    /// the type of x and z are different.
    d_match_trie: RefCell<BTreeMap<TypeNode, MatchTrie>>,
    /// Stores the current right hand side of a pair we are considering.
    ///
    /// In more detail, in registerTerm, we are interested in whether a pair
    /// (s,t) is a relevant pair. We do this by:
    /// (1) Setting the node d_curr_pair_rhs to t,
    /// (2) Using d_match_trie, compute all terms s1...sn that match s.
    /// For each si, where s = si * sigma for some substitution sigma, we
    /// check whether t = ti * sigma for some previously relevant pair
    /// (si,ti), in which case (s,t) is an instance of (si,ti).
    d_curr_pair_rhs: RefCell<Node>,
    //----------------------------end match filtering
}

/// Notify class
struct CandidateRewriteFilterNotifyMatch<'a> {
    d_sse: &'a CandidateRewriteFilter,
}

impl NotifyMatch for CandidateRewriteFilterNotifyMatch<'_> {
    /// notify match
    fn notify(&mut self, n: Node, s: Node, vars: &mut Vec<Node>, subs: &mut Vec<Node>) -> bool {
        self.d_sse.notify(n, s, vars, subs)
    }
}

impl CandidateRewriteFilter {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_ss: RefCell::new(None),
            d_fakeContext: Context::new(),
            d_drewrite: RefCell::new(None),
            d_pairs: RefCell::new(BTreeMap::new()),
            d_match_trie: RefCell::new(BTreeMap::new()),
            d_curr_pair_rhs: RefCell::new(Node::null()),
        }
    }

    /// initialize
    ///
    /// Initializes this class, ss is the sygus sampler that this class is
    /// filtering rewrite rule pairs for.
    pub fn initialize(&self, ss: &Rc<SygusSampler>) {
        *self.d_ss.borrow_mut() = Some(Rc::downgrade(ss));
        // initialize members of this class
        self.d_match_trie.borrow_mut().clear();
        self.d_pairs.borrow_mut().clear();
        // (re)initialize the dynamic rewriter
        let mut ssn = stringstream::new();
        stream!(&mut ssn, "_dyn_rewriter_", drewrite_counter.get());
        drewrite_counter.set(drewrite_counter.get() + 1);
        *self.d_drewrite.borrow_mut() = Some(DynamicRewriter::new(
            &self.base.env(),
            &self.d_fakeContext,
            &ssn.str(),
        ));
    }

    /// The dynamic rewriter, which `initialize` makes.
    fn drewrite(&self) -> std::cell::RefMut<'_, DynamicRewriter> {
        std::cell::RefMut::map(self.d_drewrite.borrow_mut(), |d| {
            d.as_mut().expect("made by initialize")
        })
    }

    /// filter pair
    ///
    /// This method returns true if the pair (n, eq_n) should be filtered. If
    /// it is not filtered, then the caller may choose to call
    /// registerRelevantPair(n, eq_n) below, although it may not, say if it
    /// finds another reason to discard the pair.
    ///
    /// If this method returns false, then for all previous relevant pairs
    /// ( a, eq_a ), we have that n = eq_n is not an instance of a = eq_a
    /// modulo symmetry of equality, nor is n = eq_n derivable from the set of
    /// all previous relevant pairs. The latter is determined by the
    /// d_drewrite utility. For example:
    /// [1]  ( t+0, t ) and ( x+0, x )
    /// will not both be relevant pairs of this function since t+0=t is
    /// an instance of x+0=x.
    /// [2]  ( s, t ) and ( s+0, t+0 )
    /// will not both be relevant pairs of this function since s+0=t+0 is
    /// derivable from s=t.
    /// These two criteria may be combined, for example:
    /// [3] ( t+0, s ) is not a relevant pair if both ( x+0, x+s ) and
    /// ( t+s, s ) are relevant pairs, since t+0 is an instance of x+0 where
    /// { x |-> t }, and x+s { x |-> t } = s is derivable, via the third pair
    /// above (t+s = s).
    pub fn filterPair(&self, n: &Node, eq_n: &Node) -> bool {
        let bn = n;
        let beq_n = eq_n;
        // whether we will keep this pair
        let mut keep = true;

        // ----- check redundancy based on variables
        let d_ss = self
            .d_ss
            .borrow()
            .as_ref()
            .expect("set by initialize")
            .get();
        let nor = d_ss.checkVariables(bn);
        let eqor = d_ss.checkVariables(beq_n);
        if eqor || nor {
            // if only one is ordered, then we require that the ordered one's
            // variables cannot be a strict subset of the variables of the
            // other.
            if !eqor {
                if d_ss.containsFreeVariables(beq_n, bn, Some(true)) {
                    keep = false;
                } else {
                    // if the previous value stored was unordered, but n is
                    // ordered, we prefer n. Thus, we force its addition to the
                    // sampler database.
                    d_ss.registerTerm(n, Some(true));
                }
            } else if !nor {
                keep = !d_ss.containsFreeVariables(bn, beq_n, Some(true));
            }
        } else {
            keep = false;
        }

        // ----- check rewriting redundancy
        if keep {
            // When using sygus types, this filtering applies to the builtin
            // versions of n and eq_n. This means that we may filter out a
            // rewrite rule for one sygus type based on another, e.g. we won't
            // report x=x+0 for both A and B in:
            //   A -> x | 0 | A+A
            //   B -> x | 0 | B+B
            if self.drewrite().areEqual(bn, beq_n) {
                // must be unique according to the dynamic rewriter
                keep = false;
            }
        }

        if keep {
            // ----- check matchable
            // check whether the pair is matchable with a previous one
            *self.d_curr_pair_rhs.borrow_mut() = beq_n.clone();
            let bni = self.drewrite().toInternal(bn);
            if !bni.isNull() {
                // as with congruence filtering, we cache based on the builtin
                // type
                let tn = bn.getType(None);
                let mut d_ssenm = CandidateRewriteFilterNotifyMatch { d_sse: self };
                let matched = self
                    .d_match_trie
                    .borrow_mut()
                    .entry(tn)
                    .or_default()
                    .getMatches(&bni, &mut d_ssenm);
                if !matched {
                    keep = false;
                    // regardless, would help to remember it
                    self.registerRelevantPair(n, eq_n);
                }
            }
            // if bni is null, it may involve non-first-class types that we
            // cannot reason about
        }

        // a pair that is kept is not filtered
        !keep
    }

    /// register relevant pair
    ///
    /// This should be called after filterPair( n, eq_n ) returns false.
    /// This registers ( n, eq_n ) as a relevant pair with this class.
    pub fn registerRelevantPair(&self, n: &Node, eq_n: &Node) {
        let bn = n;
        let beq_n = eq_n;
        // ----- check rewriting redundancy
        Assert!(!self.drewrite().areEqual(bn, beq_n));
        self.drewrite().addRewrite(bn, beq_n);
        // cache based on the builtin type
        let tn = bn.getType(None);
        // add to match information
        for r in 0..2 {
            let t = if r == 0 { bn } else { beq_n };
            let to = if r == 0 { beq_n } else { bn };
            // insert in match trie if first time
            if !self.d_pairs.borrow().contains_key(t) {
                let ti = self.drewrite().toInternal(t);
                if !ti.isNull() {
                    self.d_match_trie
                        .borrow_mut()
                        .entry(tn.clone())
                        .or_default()
                        .addTerm(&ti);
                }
            }
            self.d_pairs
                .borrow_mut()
                .entry(t.clone())
                .or_default()
                .insert(to.clone());
        }
    }

    /// Called by the above class during d_match_trie.getMatches( s ), when we
    /// find that si = s * sigma, where si is a term that is stored in
    /// d_match_trie.
    ///
    /// This function returns false if ( s, d_curr_pair_rhs ) is an instance
    /// of previously relevant pair.
    fn notify(&self, s: Node, n: Node, vars: &[Node], subs: &[Node]) -> bool {
        Assert!(!self.d_curr_pair_rhs.borrow().isNull());
        // convert back to original forms
        let s = self.drewrite().toExternal(&s);
        Assert!(!s.isNull());
        let n = self.drewrite().toExternal(&n);
        Assert!(!n.isNull());
        if cfg!(feature = "assertions") {
            for i in 0..vars.len() {
                // By using internal representation of terms, we ensure
                // polymorphism is handled correctly.
                Assert!(vars[i].getType(None) == subs[i].getType(None));
            }
        }
        // must convert the inferred substitution to original form
        let mut esubs: Vec<Node> = Vec::new();
        for sb in subs.iter() {
            esubs.push(self.drewrite().toExternal(sb));
        }
        Assert!(self.d_pairs.borrow().contains_key(&n));
        let pairs = self.d_pairs.borrow();
        for nr in &pairs[&n] {
            let nrs = nr.substitute_iter(vars, &esubs, None);
            let curr_pair_rhs = self.d_curr_pair_rhs.borrow().clone();
            let mut areEqual = nrs == curr_pair_rhs;
            if !areEqual {
                // if dynamic rewriter is available, consult it
                areEqual = self.drewrite().areEqual(&nrs, &curr_pair_rhs);
            }
            if areEqual {
                return false;
            }
        }
        true
    }
}
