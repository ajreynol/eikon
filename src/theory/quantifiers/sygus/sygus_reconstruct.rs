//! Port of src/theory/quantifiers/sygus/sygus_reconstruct.{h,cpp}.
//!
//! Utility for reconstructing terms to match a grammar.
//!
//! eikon: `SygusReconstruct` derives from three classes. It holds `EnvObj`
//! as `base` and `NodeConverter_data` as `converter_base`, and implements
//! `NodeConverter`, whose methods take `&self`; so its own take `&self` too,
//! with its state in `RefCell`s. It is the notification object of its pool
//! trie: `NotifyMatch` is implemented for a shared reference to it, which
//! `getMatches` is given while the trie is borrowed. The obligations, which
//! it owns, are in `Rc`s, and its maps from candidate solutions to
//! obligations keep `Weak`s; the term database, which it does not own, is a
//! `Weak` too (docs/porting.md, "Mutual references"). The reconstruction
//! information of each sygus type is an `Rc` in its map, so that
//! enumerating or checking a term holds no borrow of the map; `stnInfo`,
//! `sol` and `solPairs` stand for cvc5's `d_stnInfo[stn]` and `d_sol[k]`,
//! which insert a default value, and for its iterators over `d_sol`. Where
//! cvc5 iterates over the watch set of an obligation or the pool of a type
//! while it calls other methods, which change neither, eikon iterates over a
//! copy. The `Trace` statements, and `printPool`, which only traces, are not
//! ported.
//!
//! cvc5 iterates over hash maps and sets of terms to reconstruct, of
//! matches and of obligations to watch, so the order in which obligations
//! are made and solved, and with it which of several equivalent solutions
//! is returned, is that of eikon's hash tables (docs/porting.md, "Hash
//! tables iterate in their own order").
//!
//! Left out: the calls to `RConsObligation::addCandidateSolution`, whose
//! set only the tracing reads (see rcons_obligation.rs).
//! The statistics, which the synthesis engine owns, are an `Rc`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::match_trie::{MatchTrie, NotifyMatch};
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::quantifiers_options::CegqiSingleInvRconsMode;
use crate::printer::printer::Printer;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as utils;
use crate::theory::quantifiers::sygus::rcons_obligation::RConsObligation;
use crate::theory::quantifiers::sygus::rcons_type_info::RConsTypeInfo;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::sygus::type_info::SygusTypeInfo;
use crate::util::hash::{HashMap, HashSet};

pub type BuiltinSet = HashSet<Node>;
pub type TypeBuiltinSetMap = HashMap<TypeNode, BuiltinSet>;
pub type NodePairMap = HashMap<Node, Node>;

/// SygusReconstruct
///
/// This class implements an algorithm for reconstructing a given term such
/// that the reconstructed term is equivalent to the original term and its
/// syntax matches a specified grammar.
///
/// Goal: find a term g in sygus type T0 that is equivalent to builtin term
/// t0.
///
/// rcons(t0, T0) returns g
/// {
///   Obs: A set of pairs to reconstruct into T, where each pair is of the
///        form (k, ts), where k is a skolem of a sygus type T and ts is a set
///        of builtin terms of the type encoded by T.
///
///   Terms: A map from skolems k to a set of builtin terms in the pairs
///          (k, ts). That is, Terms[k] = ts.
///
///   Sol: A map from skolems k to (possibly null) sygus terms of type T
///        representing solutions to the obligations.
///
///   CandSols : A map from a skolem k to a set of possible solutions for its
///              corresponding obligation. Whenever there is a successful
///              match, it is added to this set.
///
///   Pool : A map from a sygus type T to a set of enumerated terms in T.
///          The terms in this pool are patterns whose builtin analogs are
///          used for matching against the terms to reconstruct ts in (k, ts).
///
///   let k0 be a fresh skolem of sygus type T0
///   Obs[T0] += (k0, {t0})
///
///   TermsToRecons[T0] = {t0}
///
///   while Sol[k0] == null
///     // map from T to terms pending addition to TermsToRecons
///     TermsToRecons' = {}
///     // enumeration phase
///     for each subfield type T of T0
///       // enumerated terms may contain variables zs ranging over all terms
///       // of their type (subfield types of T0)
///       s[zs] = nextEnum(T)
///       if (s[zs] is ground)
///         builtin = rewrite(toBuiltIn(s[zs]))
///         // let X be the theory the solver is invoked with
///         find (k, ts) in Obs s.t. |=_X ts[0] = builtin
///         if no such pair exists
///           k = newVar(T)
///           ts = {builtin}
///           Obs += (k, ts)
///         markSolved((k, ts), s[zs])
///       else if no s' in Pool[T] and matcher sigma s.t.
///             rewrite(toBuiltIn(s')) * sigma = rewrite(toBuiltIn(s[zs]))
///         Pool[T] += s[zs]
///         for each t in TermsToRecons[T]
///           TermsToRecons' += matchNewObs(t, s[zs])
///     // match phase
///     while TermsToRecons' != {}
///       TermsToRecons'' = {}
///       for each subfield type T of T0
///         for each t in TermsToRecons'[T]
///           TermsToRecons[T] += t
///           for each s[zs] in Pool[T]
///             TermsToRecons'' += matchNewObs(t, s[zs])
///         TermsToRecons' = TermsToRecons''
///   g = Sol[k0]
///   instantiate free variables of g with arbitrary sygus datatype values
/// }
///
/// matchNewObs(t, s[zs]) returns TermsToRecons'
/// {
///   u = rewrite(toBuiltIn(s[zs]))
///   if match(u, t) == {toBuiltin(zs) -> sts}
///     Sub = {} // substitution map from zs to corresponding new vars ks
///     for each (z, st) in {zs -> sts}
///       // let X be the theory the solver is invoked with
///       if exists (k, ts) in Obs s.t. |=_X ts[0] = st
///         ts += st
///         Sub[z] = k
///       else
///         sk = newVar(typeOf(z))
///         Sub[z] = sk
///         TermsToRecons'[typeOf(z)] += st
///     if Sol[sk] != null forall (z, sk) in Sub
///       markSolved(k, s{Sub})
///     else
///       CandSol[k] += s{Sub}
/// }
///
/// markSolved((k, ts), s)
/// {
///   if Sol[k] != null
///     return
///   Sol[k] = s
///   CandSols[k] += s
///   Stack = {k}
///   while Stack != {}
///     k' = pop(Stack)
///     for all k'' in CandSols keys
///       for all s'[k'] in CandSols[k'']
///         s'{k' -> Sol[k']}
///         if s' does not contain free variables in Obs
///           Sol[k''] = s'
///           push(Stack, k'')
/// }
pub struct SygusReconstruct {
    base: EnvObj,
    converter_base: NodeConverter_data,
    /// pointer to the sygus term database
    d_tds: Weak<TermDbSygus>,
    /// reference to the statistics of parent
    d_stats: Rc<SygusStatistics>,
    /// a list of obligations to solve
    d_obs: RefCell<Vec<Rc<RConsObligation>>>,
    /// a map from a sygus datatype type to its reconstruction info
    d_stnInfo: RefCell<HashMap<TypeNode, Rc<RConsTypeInfo>>>,
    /// a map from an obligation's skolem to its sygus solution (if it exists)
    d_sol: RefCell<HashMap<TNode, TNode>>,
    /// a map from a candidate solution to its sub-obligations
    d_subObs: RefCell<HashMap<Node, Vec<Weak<RConsObligation>>>>,
    /// a map from a candidate solution to its parent obligation
    d_parentOb: RefCell<HashMap<Node, Weak<RConsObligation>>>,
    /// a cache of sygus variables treated as ground terms by matching
    d_sygusVars: RefCell<HashMap<Node, Node>>,
    /// a set of unique (up to rewriting) patterns/shapes in the grammar used
    /// by matching
    d_pool: RefCell<HashMap<TypeNode, Vec<Node>>>,
    /// A trie for filtering out redundant terms from the paterns pool
    d_poolTrie: RefCell<MatchTrie>,
}

impl SygusReconstruct {
    /// Constructor.
    ///
    /// @param env reference to the environment
    /// @param tds database for sygus terms
    /// @param s statistics managed for the synth engine
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>, s: &Rc<SygusStatistics>) -> Self {
        Self {
            converter_base: NodeConverter_data::new(&env.getNodeManager(), None),
            base: EnvObj::new(env),
            d_tds: Rc::downgrade(tds),
            d_stats: s.clone(),
            d_obs: RefCell::new(Vec::new()),
            d_stnInfo: RefCell::new(HashMap::default()),
            d_sol: RefCell::new(HashMap::default()),
            d_subObs: RefCell::new(HashMap::default()),
            d_parentOb: RefCell::new(HashMap::default()),
            d_sygusVars: RefCell::new(HashMap::default()),
            d_pool: RefCell::new(HashMap::default()),
            d_poolTrie: RefCell::new(MatchTrie::default()),
        }
    }

    /// `d_stnInfo[stn]`, which makes the information of stn if there is
    /// none.
    fn stnInfo(&self, stn: &TypeNode) -> Rc<RConsTypeInfo> {
        self.d_stnInfo
            .borrow_mut()
            .entry(stn.clone())
            .or_default()
            .clone()
    }

    /// `d_sol[k]`, which maps k to the null node if it has no solution yet.
    fn sol(&self, k: &Node) -> TNode {
        self.d_sol
            .borrow_mut()
            .entry(TNode::from(k))
            .or_default()
            .clone()
    }

    /// The pairs of `d_sol`, for its iterators.
    fn solPairs(&self) -> Vec<(TNode, TNode)> {
        self.d_sol
            .borrow()
            .iter()
            .map(|(k, s)| (k.clone(), s.clone()))
            .collect()
    }

    /// Reconstruct solution.
    ///
    /// Return (if possible) a sygus encoding of a node that is equivalent to
    /// sol and whose syntax matches the grammar corresponding to sygus
    /// datatype stn.
    ///
    /// For example, given:
    ///   sol = (* 2 x)
    ///   stn = A sygus datatype encoding the grammar
    ///           Start -> (c_PLUS Start Start) | c_x | c_0 | c_1
    /// This method may return (c_PLUS c_x c_x) and set reconstructed to 1.
    ///
    /// @param sol the target term
    /// @param stn the sygus datatype type encoding the syntax restrictions
    /// @param reconstructed the flag to update, set to 1 if we successfully
    ///                      return a node, otherwise it is set to -1
    /// @param enumLimit a value to limit the effort spent by this class
    ///                  (roughly equal to the number of intermediate terms to
    ///                  try)
    /// @return the reconstructed sygus term
    pub fn reconstructSolution(
        &self,
        sol: &Node,
        stn: &TypeNode,
        reconstructed: &mut i8,
        enumLimit: u64,
    ) -> Node {
        // this method may get called multiple times with the same object. We
        // need to reset the state to avoid conflicts
        self.clear();

        self.initialize(stn);

        // add the main obligation to the set of obligations
        // paramaters stn and sol constitute the main obligation to satisfy
        self.d_obs
            .borrow_mut()
            .push(Rc::new(RConsObligation::new(stn, sol)));
        let ob0 = self.d_obs.borrow()[0].clone();
        self.stnInfo(stn).setBuiltinToOb(sol, &ob0);
        let k0 = ob0.getSkolem();

        let mode = self
            .base
            .options()
            .borrow()
            .quantifiers()
            .cegqiSingleInvReconstruct;
        if mode == CegqiSingleInvRconsMode::TRY {
            self.fast(sol, stn);
        } else {
            self.main(sol, stn, enumLimit);
        }

        // if the main obligation is solved, return the solution
        if !self.sol(&k0).isNull() {
            *reconstructed = 1;
            // The algorithm mostly works with rewritten terms and may not
            // notice that the original terms contain variables eliminated by
            // the rewriter. For example, rewrite((ite true 0 z)) = 0. In such
            // cases, we replace those variables with ground values.
            let s = Node::from(&self.sol(&k0));
            return if s.isConst() { s } else { self.mkGround(&s) };
        }

        // we ran out of elements, return null
        *reconstructed = -1;
        let warning = self.base.warning();
        let mut warning = warning.borrow_mut();
        <dyn Printer>::getPrinter(&mut *warning).toStreamCmdFailure(
            &mut *warning,
            "Cannot get synth function: reconstruction to syntax failed.",
        );
        Node::null()
    }

    /// Implements the reconstruction procedure.
    ///
    /// @param sol the target term
    /// @param stn the sygus datatype type encoding the syntax restrictions
    /// @param enumLimit a value to limit the effort spent by this class
    ///                  (roughly equal to the number of intermediate terms to
    ///                  try)
    fn main(&self, sol: &Node, stn: &TypeNode, enumLimit: u64) {
        let noLimit = self
            .base
            .options()
            .borrow()
            .quantifiers()
            .cegqiSingleInvReconstruct
            == CegqiSingleInvRconsMode::ALL;

        // Skolem of the main obligation
        let k0 = self.d_obs.borrow()[0].getSkolem();

        // a set of builtin terms to reconstruct for each sygus datatype
        let mut termsToRecons: TypeBuiltinSetMap = HashMap::default();
        termsToRecons
            .entry(stn.clone())
            .or_default()
            .insert(sol.clone());

        let mut count: u64 = 0;

        // We need to add the main obligation to the crd in case it cannot be
        // broken down by matching. By doing so, we can solve the obligation
        // using enumeration and crd (if it is in the grammar)
        self.stnInfo(stn).addTerm(sol);

        // procedure
        while self.sol(&k0).isNull() && (noLimit || count < enumLimit) {
            // enumeration phase
            // a temporary set of new terms to reconstruct cached for
            // processing in the match phase
            let mut termsToReconsPrime: TypeBuiltinSetMap = HashMap::default();
            for (pfirst, psecond) in &termsToRecons {
                // enumerate a new term
                let sz = self.stnInfo(pfirst).nextEnum();
                if sz.isNull() {
                    continue;
                }
                let builtin = self.base.rewrite(&utils::sygusToBuiltin(&sz, None));
                // if enumerated term does not contain free variables, then its
                // corresponding obligation can be solved immediately
                if sz.isConst() {
                    let rep = self.stnInfo(pfirst).addTerm(&builtin);
                    let mut ob = self.stnInfo(pfirst).builtinToOb(&rep);
                    // check if the enumerated term solves an obligation
                    if ob.is_none() {
                        // if not, create an "artifical" obligation whose
                        // solution would be the enumerated term
                        let newOb = Rc::new(RConsObligation::new(pfirst, &builtin));
                        self.d_obs.borrow_mut().push(newOb.clone());
                        self.stnInfo(pfirst).setBuiltinToOb(&builtin, &newOb);
                        ob = Some(newOb);
                    }
                    // mark the obligation as solved
                    self.markSolved(&ob.expect("set above"), &sz);
                    // Since we added the term to the candidate rewrite
                    // database, there is no point in adding it to the pool too
                    continue;
                }
                // if there are no matches (all calls to notify return true)...
                let noMatches = self
                    .d_poolTrie
                    .borrow_mut()
                    .getMatches(&builtin, &mut &*self);
                if noMatches {
                    // then, this is a new term and we should add it to pool
                    self.d_poolTrie.borrow_mut().addTerm(&builtin);
                    self.d_pool
                        .borrow_mut()
                        .entry(pfirst.clone())
                        .or_default()
                        .push(sz.clone());
                    for t in psecond {
                        let ob = self
                            .stnInfo(pfirst)
                            .builtinToOb(t)
                            .expect("every term to reconstruct has an obligation");
                        if self.sol(&ob.getSkolem()).isNull() {
                            // try to match builtin term `t` with the
                            // enumerated term sz
                            let temp = self.matchNewObs(t, &sz);
                            // cache the new obligations for processing in the
                            // match phase
                            for (tfirst, tsecond) in temp {
                                termsToReconsPrime
                                    .entry(tfirst)
                                    .or_default()
                                    .extend(tsecond);
                            }
                        }
                    }
                }
            }
            // match phase
            while !termsToReconsPrime.is_empty() {
                // a temporary set of new terms to reconstruct cached for later
                // processing
                let mut termsToReconsDPrime: TypeBuiltinSetMap = HashMap::default();
                for (pfirst, psecond) in &termsToReconsPrime {
                    for t in psecond {
                        termsToRecons
                            .entry(pfirst.clone())
                            .or_default()
                            .insert(t.clone());
                        let ob = self
                            .stnInfo(pfirst)
                            .builtinToOb(t)
                            .expect("every term to reconstruct has an obligation");
                        if self.sol(&ob.getSkolem()).isNull() {
                            let pool = self
                                .d_pool
                                .borrow_mut()
                                .entry(pfirst.clone())
                                .or_default()
                                .clone();
                            for sz in &pool {
                                // try to match each newly generated and cached
                                // term with patterns in pool
                                let temp = self.matchNewObs(t, sz);
                                // cache the new terms for later processing
                                for (tfirst, tsecond) in temp {
                                    termsToReconsDPrime
                                        .entry(tfirst)
                                        .or_default()
                                        .extend(tsecond);
                                }
                            }
                        }
                    }
                }
                termsToReconsPrime = termsToReconsDPrime;
            }
            // remove reconstructed terms from termsToRecons
            self.removeReconstructedTerms(&mut termsToRecons);
            count += 1;
        }
    }

    /// Implements the match phase of the reconstruction procedure with the
    /// pool prepopulated with sygus datatype type constructors (grammar
    /// rules).
    ///
    /// @param sol the target term
    /// @param stn the sygus datatype type encoding the syntax restrictions
    fn fast(&self, sol: &Node, stn: &TypeNode) {
        let nm = self.base.nodeManager();
        let tds = self.d_tds.get();

        Assert!(stn.isDatatype());
        Assert!(stn.getDType().isSygus());
        let sti = SygusTypeInfo::new();
        sti.initialize(&tds, stn);
        let mut stns: Vec<TypeNode> = Vec::new();
        sti.getSubfieldTypes(&mut stns);
        let mut varCount: BTreeMap<TypeNode, usize> = BTreeMap::new();

        // add the constructors for each sygus datatype to the pool
        for cstn in &stns {
            let cons_list = cstn.getDType().getConstructors().clone();
            for cons in &cons_list {
                if cons.getNumArgs() == 0 {
                    // just like in the main procedure, add no-argument
                    // constructors directly to the crd
                    let sz = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &[cons.getConstructor()]);
                    let builtin = utils::sygusToBuiltin(&sz, None);
                    let rep = self.stnInfo(cstn).addTerm(&builtin);
                    let mut ob = self.stnInfo(cstn).builtinToOb(&rep);
                    // check if the enumerated term solves an obligation
                    if ob.is_none() {
                        // if not, create an "artifical" obligation whose
                        // solution would be the enumerated term
                        let newOb = Rc::new(RConsObligation::new(cstn, &builtin));
                        self.d_obs.borrow_mut().push(newOb.clone());
                        self.stnInfo(cstn).setBuiltinToOb(&builtin, &newOb);
                        ob = Some(newOb);
                    }
                    // mark the obligation as solved
                    self.markSolved(&ob.expect("set above"), &sz);
                } else {
                    let mut args: Vec<Node> = Vec::new();
                    args.push(cons.getConstructor());
                    // populate each constructor argument with a free variable
                    // of the corresponding type
                    let cargs = cons.getArgs().clone();
                    for arg in &cargs {
                        args.push(tds.getFreeVarInc(&arg.getRangeType(), &mut varCount).into());
                    }
                    let sz = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &args);
                    self.d_pool
                        .borrow_mut()
                        .entry(cstn.clone())
                        .or_default()
                        .push(sz);
                }
            }
        }

        // a set of builtin terms to reconstruct for each sygus datatype
        let mut termsToRecons: TypeBuiltinSetMap = HashMap::default();
        termsToRecons
            .entry(stn.clone())
            .or_default()
            .insert(sol.clone());

        // match phase of the rcons procedure
        while !termsToRecons.is_empty() {
            // a temporary set of new terms to reconstruct cached for later
            // processing
            let mut termsToReconsPrime: TypeBuiltinSetMap = HashMap::default();
            for (pfirst, psecond) in &termsToRecons {
                for t in psecond {
                    let ob = self
                        .stnInfo(pfirst)
                        .builtinToOb(t)
                        .expect("every term to reconstruct has an obligation");
                    if self.sol(&ob.getSkolem()).isNull() {
                        let pool = self
                            .d_pool
                            .borrow_mut()
                            .entry(pfirst.clone())
                            .or_default()
                            .clone();
                        for sz in &pool {
                            // try to match each newly generated and cached
                            // term with patterns in pool
                            let temp = self.matchNewObs(t, sz);
                            // cache the new terms for later processing
                            for (tfirst, tsecond) in temp {
                                termsToReconsPrime
                                    .entry(tfirst)
                                    .or_default()
                                    .extend(tsecond);
                            }
                        }
                    }
                }
            }
            termsToRecons = termsToReconsPrime;
        }
    }

    /// Match builtin term `t` with pattern `sz` and create new obligations.
    ///
    /// This function calls `match` to reconstruct `t` with the builtin analog
    /// of the pattern `sz`. If the match succeeds, `sz` is added to the set of
    /// candidate solutions for the obligation `ob` corresponding to the
    /// builtin term `t` and a set of new sub-terms to reconstruct is returned.
    /// If there are no new sub-terms to reconstruct, then `sz` is considered a
    /// solution to obligation `ob` and `markSolved(ob, sz)` is called. For
    /// example, given:
    ///
    /// Obs = [(k0, {(+ 1 1)})]
    /// Pool[T0] = {(c_+ z1 z2)}
    /// CandSols = {}
    ///
    /// Then calling `matchNewObs((+ 1 1), (c_+ z1 z2))` will result in:
    ///
    /// Obs = [(k0, {(+ 1 1)}), (k1, {1})]
    /// Pool[T0] = {(c_+ z1 z2)}
    /// CandSols = {k0 -> {(c_+ k1 k1)}}
    ///
    /// and will return `{T0 -> {1}}`.
    ///
    /// Notice that the patterns/shapes in pool are generic, and thus, contain
    /// vars `z` as opposed to skolems `k`. Also, notice that `(c_+ z1 z2)` is
    /// instantiated with only one skolem `k1`, which is then added to the set
    /// of obligations. That's because the builtin analogs of `z1` and `z2`
    /// match with the same builtin term `1`.
    ///
    /// @param t builtin term we need to reconstruct
    /// @param sz a pattern to match against `t`
    /// @return a set of new builtin terms to reconstruct if the match succeeds
    fn matchNewObs(&self, t: &Node, sz: &Node) -> TypeBuiltinSetMap {
        let mut termsToReconsPrime: TypeBuiltinSetMap = HashMap::default();

        // substitutions generated by match. Note that we might have already
        // seen (and even solved) obligations corresponsing to those
        // substitutions
        let mut matches: NodePairMap = HashMap::default();
        // the builtin terms corresponding to sygus variables in the grammar
        // are bound variables. However, we want the `match` method to treat
        // them as ground terms. So, we add redundant substitutions
        for (k, v) in self.d_sygusVars.borrow().iter() {
            matches.entry(k.clone()).or_insert_with(|| v.clone());
        }

        // try to match the builtin term with the pattern sz
        if self.r#match(t, &utils::sygusToBuiltin(sz, None), &mut matches) {
            // the bound variables z generated by the enumerators are reused
            // across enumerated terms, so we need to replace them with our own
            // skolems
            let mut subs: NodePairMap = HashMap::default();
            // remove redundant substitutions
            for k in self.d_sygusVars.borrow().keys() {
                matches.remove(k);
            }
            // for each match
            for (mfirst, msecond) in &matches {
                let stn = utils::builtinVarToSygus(mfirst).getType(None);
                let newOb: Rc<RConsObligation>;
                // did we come across an equivalent obligation before?
                let rep = self.stnInfo(&stn).addTerm(msecond);
                let repOb = self.stnInfo(&stn).builtinToOb(&rep);
                if let Some(repOb) = repOb {
                    // if so, use the original obligation
                    newOb = repOb.clone();
                    // while `match.second` is equivalent to `rep`, it may be
                    // easier to reconstruct than `rep`. For example:
                    //
                    // Grammar: S -> p | q | (not S) | (and S S) | (or S S)
                    // rep = (= p q)
                    // match.second = (or (and p q) (and (not p) (not q)))
                    //
                    // In this case, `match.second` is easy to reconstruct by
                    // matching because it only uses operators that are
                    // already in the grammar. `rep`, on the other hand, cannot
                    // be reconstructed by matching and can only be solved by
                    // enumeration (currently).
                    //
                    // At this point, we do not know which one is easier to
                    // reconstruct by matching, so we add `match.second` to the
                    // set of equivalent builtin terms in `repOb` and match
                    // against both terms.
                    let found = repOb.getBuiltins().contains(msecond);
                    if !found {
                        repOb.addBuiltin(msecond);
                        self.stnInfo(&stn).setBuiltinToOb(msecond, &repOb);
                        termsToReconsPrime
                            .entry(stn.clone())
                            .or_default()
                            .insert(msecond.clone());
                    }
                } else {
                    // otherwise, create a new obligation of the corresponding
                    // sygus type
                    let ob = Rc::new(RConsObligation::new(&stn, msecond));
                    self.d_obs.borrow_mut().push(ob.clone());
                    self.stnInfo(&stn).setBuiltinToOb(msecond, &ob);
                    newOb = ob;
                    // if the match is a constant and the grammar allows random
                    // constants
                    if msecond.isConst() && stn.getDType().getSygusAllowConst() {
                        // then immediately solve the obligation
                        let proxy = self.d_tds.get().getProxyVariable(&stn, msecond);
                        self.markSolved(&newOb, &proxy);
                    } else {
                        // otherwise, add this match to the list of obligations
                        termsToReconsPrime
                            .entry(stn.clone())
                            .or_default()
                            .insert(msecond.clone());
                    }
                }
                subs.entry(utils::builtinVarToSygus(mfirst))
                    .or_insert_with(|| newOb.getSkolem());
            }
            // replace original free vars in sz with new ones
            let mut sz = sz.clone();
            if !subs.is_empty() {
                let pairs: Vec<(Node, Node)> =
                    subs.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
                sz = sz.substitute_pairs(&pairs, None);
            }
            // sz is solved if it has no sub-obligations or if all of them are
            // solved
            let mut isSolved = true;
            for (mfirst, msecond) in &matches {
                let stn = utils::builtinVarToSygus(mfirst).getType(None);
                let ob = self.stnInfo(&stn).builtinToOb(msecond).expect("made above");
                if self.sol(&ob.getSkolem()).isNull() {
                    isSolved = false;
                    self.d_subObs
                        .borrow_mut()
                        .entry(sz.clone())
                        .or_default()
                        .push(Rc::downgrade(&ob));
                }
            }

            let ob = self
                .stnInfo(&sz.getType(None))
                .builtinToOb(t)
                .expect("every term to reconstruct has an obligation");

            if isSolved {
                // As it traverses sz, substitute populates its input cache
                // with TNodes that are not preserved by this module and maybe
                // destroyed after the method call. To avoid referencing those
                // unsafe TNodes throughout this module, we pass a iterators of
                // d_sol instead.
                let s = sz.substitute_pairs(&self.solPairs(), None);
                self.markSolved(&ob, &s);
            } else {
                // add sz as a possible solution to ob
                self.d_parentOb
                    .borrow_mut()
                    .insert(sz.clone(), Rc::downgrade(&ob));
                let back = self.d_subObs.borrow()[&sz]
                    .last()
                    .expect("not solved")
                    .get();
                back.addCandidateSolutionToWatchSet(&sz);
            }
        }

        termsToReconsPrime
    }

    /// Match builtin term `t` with builtin pattern `tz`.
    ///
    /// If the match succeeds, `subs` will contain substitions from variables
    /// `z` in `tz` to builtin terms such that:
    ///
    /// |=_X tz * subs = t (where * denotes application of substitution).
    ///
    /// For example, given:
    /// tz = (+ a (* z1 2)) (z1 denotes a free variable)
    /// t  = (+ a (* b 2))
    /// a call to match may return `false` or `true` with `subs` = {(z1, b)}
    ///
    /// This method may perform simple pattern-matching or more elaborate
    /// procedures. For example, given:
    /// tz = (and z1 z2) (z1 and z2 denote free variables)
    /// t  = (not (or a b))
    /// a call to match may return `false` or `true` with `subs` =
    /// {(z1, (not a)), (z2, (not b))}
    ///
    /// @param t target builtin term to match against
    /// @param tz pattern to instantiate
    /// @param subs mapping from free vars in `tz` to builtin terms
    /// @return whether or not matching `tz` against `t` was successful
    fn r#match(&self, t: &Node, tz: &Node, subs: &mut NodePairMap) -> bool {
        // rewrite pattern and replace n-ary ops with binary ones before
        // performing simple pattern-matching.
        // Use convertedTz to ensure deterministic node ID assignments
        let convertedTz = self.convert(&self.base.rewrite(tz), None);
        expr::r#match(&convertedTz, &self.convert(t, None), subs)
    }

    /// mark obligation `ob` as solved.
    ///
    /// This function first marks `s` as the complete/constant solution for
    /// `ob`. Then it substitutes all instances of `ob` in partial solutions to
    /// other obligations with `s`. The function repeats those two steps for
    /// each partial solution that gets completed because of the second step.
    /// For example, given:
    ///
    /// CandSols = {
    ///   k0 -> {(c_+ k1 c_1)},
    ///   k1 -> {(c_* k2 c_x)},
    ///   k2 -> {c_2}
    /// }
    /// Sol = {}
    ///
    /// Then calling `markSolved(k2, c_2)` will result in:
    ///
    /// CandSols = {
    ///   k0 -> {(c_+ k1 c_1), (c_+ (c_* c_2 c_x) c_1)},
    ///   k1 -> {(c_* k2 c_x), (c_* c_2 c_x)},
    ///   k2 -> {c_2}
    /// }
    /// Sol = {
    ///   k0 -> (c_+ (c_* c_2 c_x) c_1),
    ///   k1 -> (c_* c_2 c_x),
    ///   k2 -> c_2
    /// }
    ///
    /// @param ob free var to mark as solved and substitute
    /// @param sol solution to `ob`
    fn markSolved(&self, ob: &Rc<RConsObligation>, s: &Node) {
        // return if ob is already solved
        if !self.sol(&ob.getSkolem()).isNull() {
            return;
        }

        // First, mark ob as solved
        self.d_sol
            .borrow_mut()
            .insert(TNode::from(&ob.getSkolem()), TNode::from(s));
        self.d_parentOb
            .borrow_mut()
            .insert(s.clone(), Rc::downgrade(ob));

        let mut stack: Vec<Rc<RConsObligation>> = Vec::new();
        stack.push(ob.clone());

        while let Some(curr) = stack.pop() {
            // for each partial solution/parent of the now solved obligation
            // `curr`
            let watchSet: Vec<Node> = curr.getWatchSet().iter().cloned().collect();
            for parent in &watchSet {
                // remove `curr` and (possibly) other solved obligations from
                // its list of children
                loop {
                    let back = self
                        .d_subObs
                        .borrow_mut()
                        .entry(parent.clone())
                        .or_default()
                        .last()
                        .map(|b| b.get());
                    match back {
                        Some(back) if !self.sol(&back.getSkolem()).isNull() => {
                            self.d_subObs
                                .borrow_mut()
                                .get_mut(parent)
                                .expect("inserted above")
                                .pop();
                        }
                        _ => break,
                    }
                }

                // if the partial solution does not have any more children...
                let empty = self
                    .d_subObs
                    .borrow_mut()
                    .entry(parent.clone())
                    .or_default()
                    .is_empty();
                if empty {
                    // then it is completely solved and can be used as a
                    // solution of its corresponding obligation
                    // pass iterators of d_sol to avoid populating it with
                    // unsafe TNodes
                    let parentSol = parent.substitute_pairs(&self.solPairs(), None);
                    let parentOb = self
                        .d_parentOb
                        .borrow()
                        .get(parent)
                        .expect("every candidate solution has an obligation")
                        .get();
                    // proceed only if parent obligation is not already solved
                    if self.sol(&parentOb.getSkolem()).isNull() {
                        self.d_sol
                            .borrow_mut()
                            .insert(TNode::from(&parentOb.getSkolem()), TNode::from(&parentSol));
                        self.d_parentOb
                            .borrow_mut()
                            .insert(parentSol, Rc::downgrade(&parentOb));
                        // repeat the same process for the parent obligation
                        stack.push(parentOb);
                    }
                } else {
                    // if it does have remaining children, add it to the watch
                    // list of one of them (picked arbitrarily)
                    let back = self.d_subObs.borrow()[parent]
                        .last()
                        .expect("not empty")
                        .get();
                    back.addCandidateSolutionToWatchSet(parent);
                }
            }
        }
    }

    /// Initialize a sygus enumerator and a candidate rewrite database for
    /// each sygus datatype type.
    ///
    /// @param stn The sygus datatype type encoding the syntax restrictions
    fn initialize(&self, stn: &TypeNode) {
        let mut builtinVars: Vec<Node> = Vec::new();

        // Cache the sygus variables introduced by the problem (which we treat
        // as ground terms when calling the `match` method) as opposed to the
        // sygus variables introduced by the enumerators (which we treat as
        // bound variables).
        let varList = stn.getDType().getSygusVarList();
        for sv in &varList {
            // Use builtinSv to ensure deterministic node ID assignments
            let builtinSv = utils::sygusToBuiltin(&sv.into(), None);
            builtinVars.push(builtinSv.clone());
            self.d_sygusVars
                .borrow_mut()
                .entry(builtinSv.clone())
                .or_insert(builtinSv);
        }

        let tds = self.d_tds.get();
        let stnInfo = SygusTypeInfo::new();
        stnInfo.initialize(&tds, stn);

        // find the non-terminals of the grammar
        let mut sfTypes: Vec<TypeNode> = Vec::new();
        stnInfo.getSubfieldTypes(&mut sfTypes);

        // initialize the enumerators and candidate rewrite databases. Notice
        // here that we treat the sygus variables introduced by the problem as
        // bound variables (needed for making sure that obligations are
        // equal). This is fine as we will never add variables that were
        // introduced by the enumerators to the database.
        let env = self.base.env();
        for tn in &sfTypes {
            self.stnInfo(tn)
                .initialize(&env, &tds, &self.d_stats, tn, &builtinVars);
        }
    }

    /// Remove reconstructed terms from the given set of terms to reconstruct.
    ///
    /// @param termsToRecons a set of terms to reconstruct possibly containing
    ///                      already reconstructed ones
    fn removeReconstructedTerms(&self, termsToRecons: &mut TypeBuiltinSetMap) {
        for (pfirst, psecond) in termsToRecons.iter_mut() {
            psecond.retain(|t| {
                let ob = self
                    .stnInfo(pfirst)
                    .builtinToOb(t)
                    .expect("every term to reconstruct has an obligation");
                self.sol(&ob.getSkolem()).isNull()
            });
        }
    }

    /// Replace all variables in `n` with ground values. Before, calling
    /// `match`, `matchNewObs` rewrites the builtin analog of `n` which
    /// contains variables. The rewritten term, however, may contain fewer
    /// variables:
    ///
    /// rewrite((ite true z1 z2)) = z1 // n = (c_ite c_true z1 z2)
    ///
    /// In such cases, `matchNewObs` replaces the remaining variables (`z1`)
    /// with obligations and ignores the eliminated ones (`z2`). Since the
    /// values of the eliminated variables do not matter, they are replaced
    /// with some ground values by calling this method.
    ///
    /// @param n a term containing variables
    /// @return `n` with all vars in `n` replaced with ground values
    fn mkGround(&self, n: &Node) -> Node {
        // get the set of bound variables in n
        let mut vars: HashSet<Node> = HashSet::default();
        expr::getVariables(n, &mut vars);

        let mut subs: HashMap<TNode, TNode> = HashMap::default();

        // generate a ground value for each one of those variables
        for var in &vars {
            subs.entry(TNode::from(var))
                .or_insert_with(|| TNode::from(&NodeManager::mkGroundValue(&var.getType(None))));
        }

        // substitute the variables with ground values
        n.substitute_cache(&mut subs)
    }

    /// Reset the state of this SygusReconstruct object.
    fn clear(&self) {
        self.d_obs.borrow_mut().clear();
        self.d_stnInfo.borrow_mut().clear();
        self.d_sol.borrow_mut().clear();
        self.d_subObs.borrow_mut().clear();
        self.d_parentOb.borrow_mut().clear();
        self.d_sygusVars.borrow_mut().clear();
        self.d_pool.borrow_mut().clear();
        self.d_poolTrie.borrow_mut().clear();
    }
}

impl NotifyMatch for &SygusReconstruct {
    /// A notification that s is equal to n * { vars -> subs }. This function
    /// should return false if we do not wish to be notified of further
    /// matches.
    fn notify(&mut self, _s: Node, _n: Node, _vars: &mut Vec<Node>, _subs: &mut Vec<Node>) -> bool {
        // If we are too aggressive in filtering enumerated shapes, we may miss
        // some that speedup reconstruction time. So, for now, we disable
        // filtering.
        true
    }
}

impl NodeConverter for SygusReconstruct {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.converter_base
    }

    /// Replaces n-ary operators with their binary versions.
    ///
    /// @param n the term to convert term
    /// @return the converted term
    fn postConvert(&self, n: &Node) -> Node {
        let k = n.getKind();
        if NodeManager::isNAryKind(n.getKind()) && n.getNumChildren() > 2 {
            let nm = self.base.nodeManager();
            let mut np: Node = n[0].clone().into();
            for i in 1..n.getNumChildren() {
                np = nm.mkNode(k, (np, &n[i]));
            }
            return np;
        }
        Node::null()
    }
}
