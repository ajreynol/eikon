//! Port of src/theory/quantifiers/sygus/sygus_pbe.{h,cpp}.
//!
//! Utility for processing programming by examples synthesis conjectures.
//!
//! eikon: `SygusPbe` derives from `SygusModule`, whose members it holds as
//! `base` (docs/porting.md, "Inheritance and virtual methods"). Its methods
//! take `&self`, with its maps in `RefCell`s; the unification utilities are
//! `Rc<SygusUnifIo>`s, taken out of the map before they are called. The
//! `Trace` statements are not ported.
//!
//! Left out, since safe mode cannot reach them (docs/porting.md, "Safe mode
//! decides the scope"): the fair enumeration of `--sygus-pbe-multi-fair` and
//! `--sygus-pbe-multi-fair-diff`, expert options that nothing sets, so
//! `allowPartialModel` is true and `constructCandidates` registers the value of
//! each enumerator that has one (with the sizes it computed for them). Left
//! out as code that nothing reaches (cvc5-changes.md, "Code that nothing
//! reaches"): `isPbe` and `d_is_pbe`, which only `SynthConjecture::getPbe`
//! reads, which nothing calls, and `d_true` and `d_false`, which nothing
//! reads.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::sygus_module::{SygusModule, SygusModule_data};
use crate::theory::quantifiers::sygus::sygus_unif::SygusUnif;
use crate::theory::quantifiers::sygus::sygus_unif_io::SygusUnifIo;
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::{EnumeratorRole, TermDbSygus};
use crate::{Assert, Kind};

/// SygusPbe
///
/// This class implements optimizations that target synthesis conjectures
/// that are in Programming-By-Examples (PBE) form.
///
/// [EX#1] An example of a synthesis conjecture in PBE form is :
/// exists f. forall x.
/// ( f( 0 ) = 2 ) ^ ( f( 5 ) = 7 ) ^ ( f( 6 ) = 8 )
///
/// We say that the above conjecture has I/O examples (0)->2, (5)->7, (6)->8.
///
/// Internally, this class does the following for SyGuS inputs:
///
/// (1) Infers whether the input conjecture is in PBE form or not, which
///     is based on looking up information in the ExampleInfer utility.
/// (2) Based on this information and on the syntactic restrictions, it
///     devises a strategy for enumerating terms and construction solutions,
///     which is inspired by Alur et al. "Scaling Enumerative Program Synthesis
///     via Divide and Conquer" TACAS 2017. In particular, it may consider
///     strategies for constructing decision trees when the grammar permits ITEs
///     and a strategy for divide-and-conquer string synthesis when the grammar
///     permits string concatenation. This is managed through the SygusUnif
///     utilities, d_sygus_unif.
/// (3) It makes (possibly multiple) calls to
///     TermDatabaseSygus::regstierEnumerator(...) based
///     on the strategy, which inform the rest of the system to enumerate values
///     of particular types in the grammar through use of fresh variables which
///     we call "enumerators".
///
/// Points (1)-(3) happen within a call to SygusPbe::initialize(...).
///
/// Notice that each enumerator is associated with a single
/// function-to-synthesize, but a function-to-sythesize may be mapped to multiple
/// enumerators. Some public functions of this class expect an enumerator as
/// input, which we map to a function-to-synthesize via
/// TermDatabaseSygus::getSynthFunFor(e).
///
/// An enumerator is initially "active" but may become inactive if the
/// enumeration exhausts all possible values in the datatype corresponding to
/// syntactic restrictions for it. The search may continue unless all enumerators
/// become inactive.
///
/// (4) When the extension of quantifier-free datatypes procedure for SyGuS
///     datatypes terminates with a model, the parent of this class calls
///     SygusPbe::getCandidateList(...), where this class returns the list
///     of active enumerators.
/// (5) The parent class subsequently calls
///     SygusPbe::constructValues(...), which informs this class that new
///     values have been enumerated for active enumerators, as indicated by the
///     current model. This call also requests that based on these
///     newly enumerated values, whether this class is now able to construct a
///     solution based on the high-level strategy (stored in d_sygus_unif).
///
/// This class is not designed to work in incremental mode, since there is no way
/// to specify incremental problems in SyguS.
pub struct SygusPbe {
    base: SygusModule_data,
    /// Map from candidates to sygus unif utility. This class implements
    /// the core algorithm (e.g. decision tree learning) that this module relies
    /// upon.
    d_sygus_unif: RefCell<BTreeMap<Node, Rc<SygusUnifIo>>>,
    /// map from candidates to the list of enumerators that are being used to
    /// build solutions for that candidate by the above utility.
    d_candidate_to_enum: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// reverse map of above
    d_enum_to_candidate: RefCell<BTreeMap<Node, Node>>,
}

impl SygusPbe {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        tds: &Rc<TermDbSygus>,
        p: &Weak<SynthConjecture>,
    ) -> Self {
        SygusPbe {
            base: SygusModule_data::new(env, qs, qim, tds, p),
            d_sygus_unif: RefCell::new(BTreeMap::new()),
            d_candidate_to_enum: RefCell::new(BTreeMap::new()),
            d_enum_to_candidate: RefCell::new(BTreeMap::new()),
        }
    }

    /// eikon: the unification utility of candidate c, `d_sygus_unif[c]`.
    fn getSygusUnif(&self, c: &Node) -> Rc<SygusUnifIo> {
        let su = self.d_sygus_unif.borrow().get(c).cloned();
        Assert!(su.is_some());
        su.expect("a unification utility for the candidate")
    }
}

impl SygusModule for SygusPbe {
    fn SygusModule_data(&self) -> &SygusModule_data {
        &self.base
    }

    /// initialize this class
    ///
    /// This function may add lemmas via the inference manager corresponding
    /// to initial lemmas regarding static analysis of enumerators it
    /// introduced. For example, we may say that the top-level symbol
    /// of an enumerator is not ITE if it is being used to construct
    /// return values for decision trees.
    fn initialize(&self, _conj: &Node, _n: &Node, candidates: &[Node]) -> bool {
        let nm = self.base.base.nodeManager();
        if !self.base.base.options().borrow().quantifiers().sygusUnifPbe {
            // we are not doing unification
            return false;
        }
        let d_tds = &self.base.d_tds;

        // PBE does not repair symbolic any-constant constructors in candidate
        // solutions. Let CEGIS handle these grammars so SygusRepairConst can repair
        // the concrete values for any-constant holes.
        for c in candidates {
            let tn = c.getType(None);
            d_tds.registerSygusType(&tn);
            if d_tds.getTypeInfo(&tn).hasSubtermSymbolicCons() {
                return false;
            }
        }

        // check if all candidates are valid examples
        let parent = self.base.d_parent.get();
        let ei = parent.getExampleInfer();
        for c in candidates {
            // if it has no examples or the output of the examples is invalid
            if ei.getNumExamples(c) == 0 || !ei.hasExamplesOut(c) {
                return false;
            }
        }
        for c in candidates {
            Assert!(ei.hasExamples(c));
            let su = Rc::new(SygusUnifIo::new(&self.base.base.env(), &self.base.d_parent));
            self.d_sygus_unif.borrow_mut().insert(c.clone(), su.clone());
            let mut strategy_lemmas: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
            let mut enums: Vec<Node> = self
                .d_candidate_to_enum
                .borrow_mut()
                .remove(c)
                .unwrap_or_default();
            su.initializeCandidate(d_tds, c, &mut enums, &mut strategy_lemmas);
            Assert!(!enums.is_empty());
            self.d_candidate_to_enum
                .borrow_mut()
                .insert(c.clone(), enums.clone());
            // collect list per type of strategy points with strategy lemmas
            let mut tn_to_strategy_pt: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
            for p_first in strategy_lemmas.keys() {
                let tnsp = p_first.getType(None);
                tn_to_strategy_pt
                    .entry(tnsp)
                    .or_default()
                    .push(p_first.clone());
            }
            // initialize the enumerators
            for e in &enums {
                let etn = e.getType(None);
                d_tds.registerEnumerator(
                    e,
                    c,
                    Some(&self.base.d_parent),
                    EnumeratorRole::ROLE_ENUM_POOL,
                );
                self.d_enum_to_candidate
                    .borrow_mut()
                    .insert(e.clone(), c.clone());
                let te = TNode::from(e);
                // initialize static symmetry breaking lemmas for it
                // we register only one "master" enumerator per type
                // thus, the strategy lemmas (which are for individual strategy points)
                // are applicable (disjunctively) to the master enumerator
                if let Some(itt) = tn_to_strategy_pt.get(&etn) {
                    let mut disj: Vec<Node> = Vec::new();
                    for sp in itt {
                        let itsl = strategy_lemmas.get(sp);
                        Assert!(itsl.is_some());
                        let itsl = itsl.expect("the strategy lemmas of the point");
                        if !itsl.is_empty() {
                            let tsp = TNode::from(sp);
                            let mut lem = if itsl.len() == 1 {
                                itsl[0].clone()
                            } else {
                                nm.mkNode(Kind::AND, itsl)
                            };
                            if tsp != te {
                                lem = lem.substitute(&tsp, &te, None);
                            }
                            if !disj.contains(&lem) {
                                disj.push(lem);
                            }
                        }
                    }
                    // add its active guard
                    let ag = d_tds.getActiveGuardForEnumerator(e);
                    Assert!(!ag.isNull());
                    disj.push(ag.negate());
                    let mut lem = if disj.len() == 1 {
                        disj[0].clone()
                    } else {
                        nm.mkNode(Kind::OR, &disj)
                    };
                    // Apply extended rewriting on the lemma. This helps utilities like
                    // SygusEnumerator more easily recognize the shape of this lemma, e.g.
                    // ( ~is-ite(x) or ( ~is-ite(x) ^ P ) ) --> ~is-ite(x).
                    lem = self.base.base.extendedRewrite(&lem, None);
                    // Register as a symmetry breaking lemma with the term database.
                    // This will either be processed via a lemma on the output channel
                    // of the sygus extension of the datatypes solver, or internally
                    // encoded as a constraint to an active enumerator.
                    d_tds.registerSymBreakLemma(e, &lem, &etn, 0, Some(false));
                }
            }
        }
        true
    }

    // ------------------------------------------- solution construction from
    // enumeration

    /// get term list
    ///
    /// Adds all active enumerators associated with functions-to-synthesize in
    /// candidates to terms.
    fn getTermList(&self, candidates: &[Node], terms: &mut Vec<Node>) {
        for v in candidates {
            if let Some(it) = self.d_candidate_to_enum.borrow().get(v) {
                terms.extend(it.iter().cloned());
            }
        }
    }

    /// PBE allows partial models to handle multiple enumerators if we are not
    /// using a strictly fair enumeration strategy.
    fn allowPartialModel(&self) -> bool {
        true
    }

    /// construct candidates
    ///
    /// This function attempts to use unification-based approaches for constructing
    /// solutions for all functions-to-synthesize (indicated by candidates). These
    /// approaches include decision tree learning and a divide-and-conquer
    /// algorithm based on string concatenation.
    ///
    /// Calls to this function are such that terms is the list of active
    /// enumerators (returned by getTermList), and term_values are their current
    /// model values. This function registers { terms -> terms_values } in
    /// the database of values that have been enumerated, which are in turn used
    /// for constructing candidate solutions when possible.
    ///
    /// This function also excludes models where (terms = terms_values) by adding
    /// blocking clauses to d_qim pending lemmas. For example, for grammar:
    ///   A -> A+A | x | 1 | 0
    /// and a call where terms = { d } and term_values = { +( x, 1 ) }, it adds:
    ///   ~G V ~is_+( d ) V ~is_x( d.1 ) V ~is_1( d.2 )
    /// to d_qim, where G is active guard of the enumerator d (see
    /// TermDatabaseSygus::getActiveGuardForEnumerator). This blocking clause
    /// indicates that d should not be given the model value +( x, 1 ) anymore,
    /// since { d -> +( x, 1 ) } has now been added to the database of this class.
    fn constructCandidates(
        &self,
        enums: &[Node],
        enum_values: &[Node],
        candidates: &[Node],
        candidate_values: &mut Vec<Node>,
    ) -> bool {
        Assert!(enums.len() == enum_values.len());
        let qim = self.base.d_qim.get();
        if !enums.is_empty() {
            let mut enum_consider: Vec<usize> = Vec::new();
            for (i, ev) in enum_values.iter().enumerate() {
                if !ev.isNull() {
                    enum_consider.push(i);
                }
            }
            let nm = self.base.base.nodeManager();
            for &j in &enum_consider {
                let e = &enums[j];
                let v = &enum_values[j];
                let c = self.d_enum_to_candidate.borrow().get(e).cloned();
                Assert!(c.is_some());
                let c = c.expect("the candidate of the enumerator");
                let mut enum_lems: Vec<Node> = Vec::new();
                self.getSygusUnif(&c)
                    .notifyEnumeration(e, v, &mut enum_lems);
                if !enum_lems.is_empty() {
                    // the lemmas must be guarded by the active guard of the enumerator
                    let g = self.base.d_tds.getActiveGuardForEnumerator(e);
                    Assert!(!g.isNull());
                    for el in &enum_lems {
                        let lem = nm.mkNode(Kind::OR, (&g.negate(), el));
                        qim.addPendingLemma(
                            &lem,
                            InferenceId::QUANTIFIERS_SYGUS_PBE_EXCLUDE,
                            None,
                            None,
                            None,
                        );
                    }
                }
            }
        }
        for c in candidates {
            // build decision tree for candidate
            let mut sol: Vec<Node> = Vec::new();
            let mut lems: Vec<Node> = Vec::new();
            let solSuccess = self.getSygusUnif(c).constructSolution(&mut sol, &mut lems);
            for lem in &lems {
                qim.addPendingLemma(
                    lem,
                    InferenceId::QUANTIFIERS_SYGUS_PBE_CONSTRUCT_SOL,
                    None,
                    None,
                    None,
                );
            }
            if solSuccess {
                Assert!(sol.len() == 1);
                candidate_values.push(sol[0].clone());
            } else {
                return false;
            }
        }
        true
    }
}
