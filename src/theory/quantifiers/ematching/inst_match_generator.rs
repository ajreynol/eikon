//! Port of src/theory/quantifiers/ematching/inst_match_generator.{h,cpp}.
//!
//! Inst match generator class.
//!
//! InstMatchGenerator derives from IMGenerator and is derived from by
//! generators that override its methods, so it is a trait over IMGenerator
//! whose members are in `InstMatchGenerator_data`, which is also the class
//! itself (docs/porting.md, "Inheritance and virtual methods"). Its versions
//! of IMGenerator's methods are functions named for the class and the method
//! (`InstMatchGenerator_reset`), which the derived classes call where they do
//! not override them. A generator is in an `Rc<RefCell<..>>`: the generator
//! above it in the tree of children owns it, and the generator before it in
//! the linked list (`d_next`, a `Weak`) points to it; the head is owned by
//! the trigger. A list never comes back to a generator, so a call down it
//! never borrows a generator twice. The candidate generator is a
//! `Box<dyn CandidateGenerator>`. The static functions are associated
//! functions of the class; the overload of `mkInstMatchGenerator` that
//! chains given generators is `mkInstMatchGenerator_inits`.
//!
//! Simplified, as safe mode fixes the option: in `getInstMatchGenerator`,
//! the case of `--purify-triggers`, which is expert and which cvc5 sets only
//! for `--int-wf-ind`, also expert: it is false, so the variable match
//! generator (`VarMatchGeneratorTermSubs`, ematching/var_match_generator) is
//! never made, and is not ported; and the case of a relational trigger
//! (`x ~ t`, for `~` an equality or `>=` and `t` ground), which only
//! `--relational-triggers` (expert) lets pattern selection make, so that the
//! relational match generator (ematching/relational_match_generator) is never
//! made either, and is not ported. `getActiveScore` is left out: only
//! `--trigger-active-sel` other than `all` (expert) asks for it.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::datatypes::theory_datatypes_utils as utils;
use crate::theory::inference_id::InferenceId;
use crate::theory::quantifiers::ematching::candidate_generator::{
    CandidateGenerator, CandidateGeneratorConsExpand, CandidateGeneratorQE,
    CandidateGeneratorQE_data, CandidateGeneratorQEAll, CandidateGeneratorQELitDeq,
    CandidateGeneratorSelector,
};
use crate::theory::quantifiers::ematching::im_generator::{IMGenerator, IMGenerator_data};
use crate::theory::quantifiers::ematching::inst_match_generator_multi_linear::InstMatchGeneratorMultiLinear;
use crate::theory::quantifiers::ematching::trigger::Trigger;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::inst_match::InstMatch;
use crate::theory::quantifiers::term_util::{InstVarNumAttribute, TermUtil};
use crate::theory::theory_state::TheoryState;
use crate::util::rational::Rational;

/// The members of InstMatchGenerator, and the class itself.
pub struct InstMatchGenerator_data {
    pub base: IMGenerator_data,
    /// The pattern we are producing matches for.
    ///
    /// This term and d_match_pattern can be different since this
    /// term may involve  information regarding phase and (dis)equality entailment,
    /// or other special cases of Triggers.
    ///
    /// For example, for the trigger for P( x ) = false, which matches P( x ) with
    /// P( t ) in the equivalence class of false,
    ///   P( x ) = false is d_pattern
    ///   P( x ) is d_match_pattern
    /// Another example, for pure theory triggers like head( x ), we have
    ///   head( x ) is d_pattern
    ///   x is d_match_pattern
    /// since head( x ) can match any (List) datatype term x.
    ///
    /// If null, this is a multi trigger that is merging matches from d_children,
    /// which is used in InstMatchGeneratorMulti.
    pub d_pattern: Node,
    /// The match pattern
    /// This is the term that is matched against ground terms,
    /// see examples above.
    pub d_match_pattern: Node,
    /// The current term we are matching.
    pub d_curr_matched: Node,
    /// do we need to call reset on this generator?
    pub d_needsReset: bool,
    /// candidate generator
    /// This is the back-end utility for InstMatchGenerator.
    /// It generates a stream of candidate terms to match against d_match_pattern
    /// below, dependending upon what kind of term we are matching
    /// (e.g. a matchable term, a variable, a relation, etc.).
    pub d_cg: Option<Box<dyn CandidateGenerator>>,
    /// children generators
    /// These match generators correspond to the children of the term
    /// we are matching with this generator.
    /// For example [ f( x, a ) ] is a child of [ f( y, f( x, a ) ) ]
    /// in the example (EX1) above.
    pub d_children: Vec<Rc<RefCell<dyn InstMatchGenerator>>>,
    /// for each child, the index in the term
    /// For example [ f( x, a ) ] has index 1 in [ f( y, f( x, a ) ) ]
    /// in the example (EX1) above, indicating it is the 2nd child
    /// of the term.
    pub d_children_index: Vec<usize>,
    /// children types
    ///
    /// If d_match_pattern is an instantiation constant, then this is a singleton
    /// vector containing the variable number of the d_match_pattern itself.
    /// If d_match_patterm is a term of the form f( t1, ..., tn ), then for each
    /// index i, d_children[i] stores the type of node ti is, where:
    ///   >= 0 : variable (indicates its number),
    /// > -1 : ground term,
    /// > -2 : child term.
    pub d_children_types: Vec<i64>,
    /// The next generator in the linked list
    /// that this generator is a part of.
    pub d_next: Option<Weak<RefCell<dyn InstMatchGenerator>>>,
    /// The equivalence class we are currently matching in.
    pub d_eq_class: Node,
    /// If non-null, then this is a relational trigger of the form x ~
    /// d_eq_class_rel.
    pub d_eq_class_rel: Node,
    /// Excluded matches
    /// Stores the terms we are not allowed to match.
    /// These can for instance be specified by the smt2
    /// extended syntax (! ... :no-pattern).
    pub d_curr_exclude_match: BTreeMap<Node, bool>,
    /// Current first candidate
    /// Used in a key fail-quickly optimization which generates
    /// the first candidate term to match during reset().
    pub d_curr_first_candidate: Node,
    /// Indepdendent generate
    /// If this flag is true, failures to match should be cached.
    pub d_independent_gen: bool,
    /// active add flag, described above.
    pub d_active_add: bool,
    /// cached value of d_match_pattern.getType()
    pub d_match_pattern_type: TypeNode,
    /// the match operator for d_match_pattern
    ///
    /// See TermDatabase::getMatchOperator for details on match operators.
    pub d_match_pattern_op: Node,
}

impl InstMatchGenerator_data {
    /// constructors
    ///
    /// These are intentionally private, and are called during linked list
    /// construction in mkInstMatchGenerator.
    pub(crate) fn new(env: &Rc<Env>, tparent: &Rc<Trigger>, pat: &Node) -> Self {
        Assert!(pat.isNull() || TermUtil::hasInstConstAttr(pat));
        let d_match_pattern_type = if pat.isNull() {
            TypeNode::null()
        } else {
            pat.getType(None)
        };
        Self {
            base: IMGenerator_data::new(env, tparent),
            d_pattern: pat.clone(),
            d_match_pattern: pat.clone(),
            d_curr_matched: Node::null(),
            d_needsReset: true,
            d_cg: None,
            d_children: Vec::new(),
            d_children_index: Vec::new(),
            d_children_types: Vec::new(),
            d_next: None,
            d_eq_class: Node::null(),
            d_eq_class_rel: Node::null(),
            d_curr_exclude_match: BTreeMap::new(),
            d_curr_first_candidate: Node::null(),
            d_independent_gen: false,
            d_active_add: true,
            d_match_pattern_type,
            d_match_pattern_op: Node::null(),
        }
    }

    //-------------------------------construction of inst match generators
    /// mkInstMatchGenerator for single triggers, calls the method below
    pub fn mkInstMatchGenerator(
        env: &Rc<Env>,
        tparent: &Rc<Trigger>,
        q: &Node,
        pat: &Node,
    ) -> Rc<RefCell<dyn InstMatchGenerator>> {
        let inits = vec![Self::getInstMatchGenerator(env, tparent, q, pat)];
        Self::mkInstMatchGenerator_inits(q, &inits).expect("a generator")
    }

    /// mkInstMatchGenerator for the multi trigger case
    ///
    /// This linked list of InstMatchGenerator classes with one
    /// InstMatchGeneratorMultiLinear at the head and a list of trailing
    /// InstMatchGenerators corresponding to each unique subterm of pats with
    /// free variables.
    pub fn mkInstMatchGeneratorMulti(
        env: &Rc<Env>,
        tparent: &Rc<Trigger>,
        q: &Node,
        pats: &[Node],
    ) -> Rc<RefCell<dyn InstMatchGenerator>> {
        Assert!(pats.len() > 1);
        let imgm: Rc<RefCell<dyn InstMatchGenerator>> = Rc::new(RefCell::new(
            InstMatchGeneratorMultiLinear::new(env, tparent, q, pats),
        ));
        let mut gens: Vec<Rc<RefCell<dyn InstMatchGenerator>>> = Vec::new();
        imgm.borrow_mut().initialize(q, &mut gens);
        Assert!(gens.len() == pats.len());
        // Chain the generators for each pattern in order. Note that we use the
        // generators themselves, rather than their match patterns, since distinct
        // generators may have the same (possibly null) match pattern, e.g.
        // relational or term substitution generators.
        let next = Self::mkInstMatchGenerator_inits(q, &gens);
        imgm.borrow_mut().InstMatchGenerator_data_mut().d_next = next.as_ref().map(Rc::downgrade);
        imgm
    }

    /// mkInstMatchGenerator
    ///
    /// This generates a linked list of InstMatchGenerators consisting of each
    /// generator in inits, in order, where each is followed by the generators
    /// for its subterms with free variables.
    ///
    /// q is the quantified formula associated with the generator we are making
    /// inits is the list of (distinct) initial generators, one for each pattern.
    ///
    /// It calls initialize(...) for all InstMatchGenerators in the resulting
    /// list, and returns the head of the list.
    pub fn mkInstMatchGenerator_inits(
        q: &Node,
        inits: &[Rc<RefCell<dyn InstMatchGenerator>>],
    ) -> Option<Rc<RefCell<dyn InstMatchGenerator>>> {
        let mut prev: Option<Rc<RefCell<dyn InstMatchGenerator>>> = None;
        for init in inits {
            let mut counter = 0;
            let mut gens: Vec<Rc<RefCell<dyn InstMatchGenerator>>> = vec![init.clone()];
            // chain the resulting match generators together
            while counter < gens.len() {
                let curr = gens[counter].clone();
                if let Some(prev) = &prev {
                    // a generator should never be chained to itself, which would lead to
                    // non-termination
                    Assert!(!Rc::ptr_eq(prev, &curr));
                    prev.borrow_mut().InstMatchGenerator_data_mut().d_next =
                        Some(Rc::downgrade(&curr));
                }
                curr.borrow_mut().initialize(q, &mut gens);
                prev = Some(curr);
                counter += 1;
            }
        }
        inits.first().cloned()
    }

    /// Get inst match generator
    ///
    /// Gets the InstMatchGenerator that implements the
    /// appropriate matching algorithm for n within q
    /// within a linked list of InstMatchGenerators.
    pub(crate) fn getInstMatchGenerator(
        env: &Rc<Env>,
        tparent: &Rc<Trigger>,
        _q: &Node,
        n: &Node,
    ) -> Rc<RefCell<dyn InstMatchGenerator>> {
        // maybe variable match generator
        //
        // eikon: --purify-triggers is false (see the header).
        // relational triggers
        //
        // eikon: there are none (see the header).
        Assert!(!TriggerTermInfo::isUsableRelationTrigger(n));
        Rc::new(RefCell::new(InstMatchGenerator_data::new(env, tparent, n)))
    }
    //-------------------------------end construction of inst match generators
}

/// InstMatchGenerator class
/// This is the default generator class for non-simple single triggers, that is,
/// triggers composed of a single term with nested term applications.
/// For example, { f( y, f( x, a ) ) } and { f( g( x ), a ) } are non-simple
/// triggers.
///
/// Handling non-simple triggers is done by constructing a linked list of
/// InstMatchGenerator classes (see mkInstMatchGenerator), where each
/// InstMatchGenerator has a "d_next" pointer.  If d_next is NULL,
/// then this is the end of the InstMatchGenerator and the last
/// InstMatchGenerator is responsible for finalizing the instantiation.
///
/// For (EX1), for the trigger f( y, f( x, a ) ), we construct the linked list:
///
/// [ f( y, f( x, a ) ) ] -> [ f( x, a ) ] -> NULL
///
/// In a call to getNextMatch,
/// if we match against a ground term f( b, c ), then the first
/// InstMatchGenerator in this list binds y to b, and tells the
/// InstMatchGenerator [ f( x, a ) ] to match f-applications in the equivalence
/// class of c.
///
/// cvc5 employs techniques that ensure that the number of instantiations
/// is worst-case polynomial wrt the number of ground terms.
/// Consider the axiom/pattern/context (EX2) :
///
/// ```text
///          axiom : forall x1 x2 x3 x4. F[ x1...x4 ]
///
///        trigger : P( f( x1 ), f( x2 ), f( x3 ), f( x4 ) )
///
/// ground context : ~P( a, a, a, a ), a = f( c_1 ) = ... = f( c_100 )
/// ```
///
/// If E-matching were applied exhaustively, then x1, x2, x3, x4 would be
/// instantiated with all combinations of c_1, ... c_100, giving 100^4
/// instantiations.
///
/// Instead, we enforce that at most 1 instantiation is produced for a
/// ( pattern, ground term ) pair per round. Meaning, only one instantiation is
/// generated when matching P( a, a, a, a ) against the generator
/// [P( f( x1 ), f( x2 ), f( x3 ), f( x4 ) )]. For details, see Section 3 of
/// Reynolds, Vampire 2016.
///
/// To enforce these policies, we use a flag "d_active_add" which dictates the
/// behavior of the last element in the linked list. If d_active_add is
///   true -> a call to getNextMatch(...) returns 1 only if adding the
///           instantiation via a call to IMGenerator::sendInstantiation(...)
///           successfully enqueues a lemma via a call to
///           Instantiate::addInstantiation(...). This call may fail e.g. if we
///           have already added the instantiation, or the instantiation is
///           entailed.
///   false -> a call to getNextMatch(...) returns 1 whenever an m is
///            constructed, where typically the caller would use m.
/// This is important since a return value >0 signals that the current matched
/// terms should be flushed. Consider the above example (EX1), where
/// [ f(y,f(x,a)) ] is being matched against f(b,c),
/// [ f(x,a) ] is being matched against f(d,a) where c=f(d,a)
/// A successfully added instantiation { x->d, y->b } here signals we should
/// not produce further instantiations that match f(y,f(x,a)) with f(b,c).
///
/// A number of special cases of triggers are covered by this generator (see
/// implementation of initialize), including :
///   Literal triggers, e.g. x >= a, ~x = y
///   Selector triggers, e.g. head( x )
///   Triggers with invertible subterms, e.g. f( x+1 )
///   Variable triggers, e.g. x
///
/// All triggers above can be in the context of an equality, e.g.
/// { f( y, f( x, a ) ) = b } is a trigger that matches f( y, f( x, a ) ) to
/// ground terms in the equivalence class of b.
/// { ~f( y, f( x, a ) ) = b } is a trigger that matches f( y, f( x, a ) ) to any
/// ground terms not in the equivalence class of b.
pub trait InstMatchGenerator: IMGenerator {
    fn InstMatchGenerator_data(&self) -> &InstMatchGenerator_data;
    fn InstMatchGenerator_data_mut(&mut self) -> &mut InstMatchGenerator_data;

    /// set active add flag (true by default)
    ///
    /// If active add is true, we call sendInstantiation in calls to getNextMatch,
    /// instead of returning the match. This is necessary so that we can ensure
    /// policies that are dependent upon knowing when instantiations are
    /// successfully added to the output channel through
    /// Instantiate::addInstantiation(...).
    fn setActiveAdd(&mut self, val: bool) {
        let d = self.InstMatchGenerator_data_mut();
        d.d_active_add = val;
        if let Some(next) = &d.d_next {
            next.get().borrow_mut().setActiveAdd(val);
        }
    }

    /// exclude match
    ///
    /// Exclude matching d_match_pattern with Node n on subsequent calls to
    /// getNextMatch.
    fn excludeMatch(&mut self, n: &Node) {
        self.InstMatchGenerator_data_mut()
            .d_curr_exclude_match
            .insert(n.clone(), true);
    }
    /// Get current match.
    /// Returns the term we are currently matching.
    fn getCurrentMatch(&self) -> Node {
        self.InstMatchGenerator_data().d_curr_matched.clone()
    }
    /// set that this match generator is independent
    ///
    /// A match generator is indepndent when this generator fails to produce a
    /// match in a call to getNextMatch, the overall matching fails.
    fn setIndependent(&mut self) {
        self.InstMatchGenerator_data_mut().d_independent_gen = true;
    }

    /// get the match against ground term or formula t.
    ///
    /// d_match_pattern and t should have the same shape, that is,
    /// their match operator (see TermDatabase::getMatchOperator) is the same.
    /// only valid for use where !d_match_pattern.isNull().
    fn getMatch(&mut self, t: &Node, m: &mut InstMatch) -> i32 {
        let d = self.InstMatchGenerator_data();
        Assert!(!d.d_match_pattern.isNull());
        if d.d_cg.is_none() {
            return -2;
        }
        let qstate = d.base.d_qstate.get();
        let mut success = true;
        let mut prev: Vec<usize> = Vec::new();
        // if t is null
        Assert!(!t.isNull());
        Assert!(!TermUtil::hasInstConstAttr(t));
        // notice that t may have a different kind or operator from our match
        // pattern, e.g. for APPLY_SELECTOR triggers.
        // Check that each nested pattern has a candidate in the required
        // equivalence class before binding variables in the parent. For
        // f(x, g(y)), this avoids evaluating x when the second argument cannot
        // match g.
        let children: Vec<(Rc<RefCell<dyn InstMatchGenerator>>, usize)> = d
            .d_children
            .iter()
            .cloned()
            .zip(d.d_children_index.iter().copied())
            .collect();
        for (child, index) in &children {
            if !child.borrow_mut().reset(&Node::from(&t[*index])) || qstate.isInConflict() {
                return -1;
            }
        }
        // Check ground arguments and bind immediate variables.
        for i in 0..d.d_match_pattern.getNumChildren() {
            let ct = d.d_children_types[i];
            if ct >= 0 {
                let ct = ct as usize;
                let addToPrev = m.get(ct).isNull();
                if !m.set(ct, &t[i]) {
                    // match is in conflict
                    success = false;
                    break;
                } else if addToPrev {
                    prev.push(ct);
                }
            } else if ct == -1 && !qstate.areEqual(&d.d_match_pattern[i], &t[i]) {
                // ground arguments are not equal
                success = false;
                break;
            }
        }
        // for variable matching
        if d.d_match_pattern.getKind() == Kind::INST_CONSTANT {
            let ct = d.d_children_types[0] as usize;
            let addToPrev = m.get(ct).isNull();
            if !m.set(ct, &TNode::from(t)) {
                success = false;
            } else if addToPrev {
                prev.push(ct);
            }
        }
        // for relational matching
        if !d.d_eq_class_rel.isNull() && d.d_eq_class_rel.getKind() == Kind::INST_CONSTANT {
            let nm = d.base.base.nodeManager();
            let v = d.d_eq_class_rel.getAttribute(InstVarNumAttribute) as usize;
            // also must fit match to equivalence class
            let pol = d.d_pattern.getKind() != Kind::NOT;
            let pat = if d.d_pattern.getKind() == Kind::NOT {
                Node::from(&d.d_pattern[0])
            } else {
                d.d_pattern.clone()
            };
            let mut t_match = Node::null();
            if pol {
                if pat.getKind() == Kind::GT {
                    t_match = nm.mkNode(
                        Kind::SUB,
                        (
                            t,
                            &NodeManager::mkConstRealOrInt_type(
                                &t.getType(None),
                                &Rational::from(1),
                            ),
                        ),
                    );
                } else {
                    t_match = t.clone();
                }
            } else if pat.getKind() == Kind::EQUAL {
                let tn = t.getType(None);
                if tn.isBoolean() {
                    t_match = nm.mkConst(
                        &!qstate.areEqual(&TNode::from(&nm.mkConst(&true)), &TNode::from(t)),
                    );
                } else {
                    Assert!(tn.isRealOrInt());
                    t_match = nm.mkNode(
                        Kind::ADD,
                        (
                            t,
                            &NodeManager::mkConstRealOrInt_type(&tn, &Rational::from(1)),
                        ),
                    );
                }
            } else if pat.getKind() == Kind::GEQ {
                t_match = nm.mkNode(
                    Kind::ADD,
                    (
                        t,
                        &NodeManager::mkConstRealOrInt_type(&t.getType(None), &Rational::from(1)),
                    ),
                );
            } else if pat.getKind() == Kind::GT {
                t_match = t.clone();
            }
            if !t_match.isNull() {
                let addToPrev = m.get(v).isNull();
                if !m.set(v, &TNode::from(&t_match)) {
                    success = false;
                } else if addToPrev {
                    prev.push(v);
                }
            }
        }
        let mut ret_val = -1;
        if success {
            ret_val = self.continueNextMatch(m);
        }
        if ret_val < 0 {
            for pv in prev {
                m.reset(pv);
            }
        }
        ret_val
    }

    /// Initialize this generator.
    ///
    /// q is the quantified formula associated with this generator.
    ///
    /// This constructs the appropriate information about what
    /// patterns we are matching and children generators.
    ///
    /// It may construct new (child) generators needed to implement
    /// the matching algorithm for this term. For each new generator
    /// constructed in this way, it adds them to gens.
    fn initialize(&mut self, q: &Node, gens: &mut Vec<Rc<RefCell<dyn InstMatchGenerator>>>) {
        let d = self.InstMatchGenerator_data_mut();
        if d.d_pattern.isNull() {
            gens.extend(d.d_children.iter().cloned());
            return;
        }
        if d.d_match_pattern.getKind() == Kind::NOT {
            Assert!(d.d_pattern.getKind() == Kind::NOT);
            // we want to add the children of the NOT
            d.d_match_pattern = Node::from(&d.d_match_pattern[0]);
        }

        if d.d_pattern.getKind() == Kind::NOT
            && d.d_match_pattern.getKind() == Kind::EQUAL
            && d.d_match_pattern[0].getKind() == Kind::INST_CONSTANT
            && d.d_match_pattern[1].getKind() == Kind::INST_CONSTANT
        {
            // special case: disequalities between variables x != y will match ground
            // disequalities.
        } else if d.d_match_pattern.getKind() == Kind::EQUAL
            || d.d_match_pattern.getKind() == Kind::GEQ
        {
            // We are one of the following cases:
            //   f(x)~a, f(x)~y, x~a, x~y
            // If we are the first or third case, we ensure that f(x)/x is on the left
            // hand side of the relation d_pattern, d_match_pattern is f(x)/x and
            // d_eq_class_rel (indicating the equivalence class that we are related
            // to) is set to a.
            for i in 0..2 {
                let mp = Node::from(&d.d_match_pattern[i]);
                let mpo = Node::from(&d.d_match_pattern[1 - i]);
                // If this side has free variables, and the other side does not or
                // it is a free variable, then we will match on this side of the
                // relation.
                if TermUtil::hasInstConstAttr(&mp)
                    && (!TermUtil::hasInstConstAttr(&mpo) || mpo.getKind() == Kind::INST_CONSTANT)
                {
                    if i == 1 {
                        let nm = d.base.base.nodeManager();
                        if d.d_match_pattern.getKind() == Kind::GEQ {
                            d.d_pattern = nm.mkNode(Kind::GT, (&mp, &mpo));
                            d.d_pattern = d.d_pattern.negate();
                        } else {
                            d.d_pattern = nm.mkNode(d.d_match_pattern.getKind(), (&mp, &mpo));
                        }
                    }
                    d.d_eq_class_rel = mpo;
                    d.d_match_pattern = mp;
                    // we won't find a term in the other direction
                    break;
                }
            }
        }
        d.d_match_pattern_type = d.d_match_pattern.getType(None);
        let tdb = d.base.d_treg.get().getTermDatabase();
        d.d_match_pattern_op = tdb.getMatchOperator(&TNode::from(&d.d_match_pattern));

        // now, collect children of d_match_pattern
        let mpk = d.d_match_pattern.getKind();
        if mpk == Kind::INST_CONSTANT {
            d.d_children_types
                .push(d.d_match_pattern.getAttribute(InstVarNumAttribute) as i64);
        } else {
            let env = d.base.base.env();
            let tparent = d.base.d_tparent.get();
            for i in 0..d.d_match_pattern.getNumChildren() {
                let pat = Node::from(&d.d_match_pattern[i]);
                let qa = TermUtil::getInstConstAttr(&pat);
                if !qa.isNull() {
                    if pat.getKind() == Kind::INST_CONSTANT && qa == *q {
                        d.d_children_types
                            .push(pat.getAttribute(InstVarNumAttribute) as i64);
                    } else {
                        let cimg =
                            InstMatchGenerator_data::getInstMatchGenerator(&env, &tparent, q, &pat);
                        d.d_children.push(cimg);
                        d.d_children_index.push(i);
                        d.d_children_types.push(-2);
                    }
                } else {
                    d.d_children_types.push(-1);
                }
            }
        }

        // create candidate generator
        let env = d.base.base.env();
        let qstate = d.base.d_qstate.clone();
        let treg = d.base.d_treg.clone();
        if mpk == Kind::APPLY_SELECTOR {
            // candidates for apply selector are a union of correctly and incorrectly
            // applied selectors
            d.d_cg = Some(Box::new(CandidateGeneratorSelector::new(
                &env,
                &qstate,
                &treg,
                &d.d_match_pattern,
            )));
        } else if TriggerTermInfo::isAtomicTriggerKind(mpk) {
            if mpk == Kind::APPLY_CONSTRUCTOR {
                // 1-constructors have a trivial way of generating candidates in a
                // given equivalence class
                let dt = d.d_match_pattern.getType(None).getDType();
                if dt.getNumConstructors() == 1 {
                    d.d_cg = Some(Box::new(CandidateGeneratorConsExpand::new(
                        &env,
                        &qstate,
                        &treg,
                        &d.d_match_pattern,
                    )));
                }
            }
            if d.d_cg.is_none() {
                let mut cg =
                    CandidateGeneratorQE_data::new(&env, &qstate, &treg, &d.d_match_pattern);
                // we will be scanning lists trying to find ground terms whose operator
                // is the same as d_match_operator's.
                //
                // if matching on disequality, inform the candidate generator not to
                // match on eqc
                if d.d_pattern.getKind() == Kind::NOT && d.d_pattern[0].getKind() == Kind::EQUAL {
                    cg.excludeEqc(&d.d_eq_class_rel);
                    d.d_eq_class_rel = Node::null();
                }
                d.d_cg = Some(Box::new(cg));
            }
        } else if mpk == Kind::INST_CONSTANT {
            if d.d_pattern.getKind() == Kind::APPLY_SELECTOR {
                let selectorExpr = tdb.getMatchOperator(&TNode::from(&d.d_pattern));
                let selectorIndex = utils::cindexOf(&selectorExpr);
                let dt = utils::datatypeOf(&selectorExpr);
                let c = dt.index(selectorIndex);
                let cOp = c.getConstructor();
                d.d_cg = Some(Box::new(CandidateGeneratorQE_data::new(
                    &env, &qstate, &treg, &cOp,
                )));
            } else {
                d.d_cg = Some(Box::new(CandidateGeneratorQEAll::new(
                    &env,
                    &qstate,
                    &treg,
                    &d.d_match_pattern,
                )));
            }
        } else if mpk == Kind::EQUAL {
            // we will be producing candidates via literal matching heuristics
            if d.d_pattern.getKind() == Kind::NOT {
                // candidates will be all disequalities
                d.d_cg = Some(Box::new(CandidateGeneratorQELitDeq::new(
                    &env,
                    &qstate,
                    &treg,
                    &d.d_match_pattern,
                )));
            }
        }
        gens.extend(d.d_children.iter().cloned());
    }

    /// Continue next match
    ///
    /// This is called during getNextMatch when the current generator in the linked
    /// list successfully satisfies its matching constraint. This function either
    /// calls getNextMatch of the next element in the linked list, or finalizes the
    /// match (calling sendInstantiation(...) if active add is true, or returning a
    /// value >0 if active add is false).  Its return value has the same semantics
    /// as getNextMatch.
    fn continueNextMatch(&mut self, m: &mut InstMatch) -> i32 {
        let d = self.InstMatchGenerator_data();
        if let Some(next) = &d.d_next {
            let next = next.get();
            return next.borrow_mut().getNextMatch(m);
        }
        if d.d_active_add {
            let mut mc: Vec<Node> = m.get_all().clone();
            return if self.sendInstantiation(&mut mc) {
                1
            } else {
                -1
            };
        }
        1
    }
}

/// InstMatchGenerator::resetInstantiationRound, which the classes derived
/// from it call where they do not override it.
pub fn InstMatchGenerator_resetInstantiationRound<T: InstMatchGenerator + ?Sized>(this: &mut T) {
    let d = this.InstMatchGenerator_data_mut();
    if !d.d_match_pattern.isNull() {
        d.d_needsReset = true;
        if let Some(cg) = &mut d.d_cg {
            cg.resetInstantiationRound();
        }
    }
    if let Some(next) = &d.d_next {
        next.get().borrow_mut().resetInstantiationRound();
    }
    d.d_curr_exclude_match.clear();
}

/// InstMatchGenerator::reset, which the classes derived from it call where
/// they do not override it.
pub fn InstMatchGenerator_reset<T: InstMatchGenerator + ?Sized>(this: &mut T, eqc: &Node) -> bool {
    let d = this.InstMatchGenerator_data_mut();
    if d.d_cg.is_none() {
        // we did not properly initialize the candidate generator, thus we fail
        return false;
    }
    let eqc = Node::from(&d.base.d_qstate.get().getRepresentative(&TNode::from(eqc)));
    if !d.d_eq_class_rel.isNull() && d.d_eq_class_rel.getKind() != Kind::INST_CONSTANT {
        d.d_eq_class = d.d_eq_class_rel.clone();
    } else if !eqc.isNull() {
        d.d_eq_class = eqc;
    }
    // we have a specific equivalence class in mind
    // we are producing matches for f(E) ~ t, where E is a non-ground vector of
    // terms, and t is a ground term just look in equivalence class of the RHS
    let eq_class = d.d_eq_class.clone();
    let cg = d.d_cg.as_mut().expect("a candidate generator");
    cg.reset(&eq_class);
    d.d_needsReset = false;

    // generate the first candidate preemptively
    d.d_curr_first_candidate = Node::null();
    loop {
        let t = d
            .d_cg
            .as_mut()
            .expect("a candidate generator")
            .getNextCandidate();
        if !d.d_curr_exclude_match.contains_key(&t) {
            d.d_curr_first_candidate = t.clone();
        }
        if t.isNull() || !d.d_curr_first_candidate.isNull() {
            break;
        }
    }

    !d.d_curr_first_candidate.isNull()
}

/// InstMatchGenerator::getNextMatch, which the classes derived from it call
/// where they do not override it.
pub fn InstMatchGenerator_getNextMatch<T: InstMatchGenerator + ?Sized>(
    this: &mut T,
    m: &mut InstMatch,
) -> i32 {
    if this.InstMatchGenerator_data().d_needsReset {
        let eq_class = this.InstMatchGenerator_data().d_eq_class.clone();
        this.reset(&eq_class);
    }
    let qstate = this.InstMatchGenerator_data().base.d_qstate.get();
    this.InstMatchGenerator_data_mut().d_curr_matched = Node::null();
    let mut success = -1;
    let mut t = this
        .InstMatchGenerator_data()
        .d_curr_first_candidate
        .clone();
    loop {
        Assert!(!qstate.isInConflict());
        // if t not null, try to fit it into match m
        if !t.isNull() {
            if !this
                .InstMatchGenerator_data()
                .d_curr_exclude_match
                .contains_key(&t)
            {
                Assert!(t.getType(None) == this.InstMatchGenerator_data().d_match_pattern_type);
                success = this.getMatch(&t, m);
                let d = this.InstMatchGenerator_data_mut();
                if d.d_independent_gen && success < 0 {
                    Assert!(d.d_eq_class.isNull() || !d.d_eq_class_rel.isNull());
                    d.d_curr_exclude_match.insert(t.clone(), true);
                }
            }
            // get the next candidate term t
            let d = this.InstMatchGenerator_data_mut();
            if success < 0 {
                t = if qstate.isInConflict() {
                    Node::null()
                } else {
                    d.d_cg
                        .as_mut()
                        .expect("a candidate generator")
                        .getNextCandidate()
                };
            } else {
                d.d_curr_first_candidate = d
                    .d_cg
                    .as_mut()
                    .expect("a candidate generator")
                    .getNextCandidate();
            }
        }
        if !(success < 0 && !t.isNull()) {
            break;
        }
    }
    this.InstMatchGenerator_data_mut().d_curr_matched = t;
    if success < 0 {
        // we failed, must reset
        let eq_class = this.InstMatchGenerator_data().d_eq_class.clone();
        this.reset(&eq_class);
    }
    success
}

/// InstMatchGenerator::addInstantiations, which the classes derived from it
/// call where they do not override it.
pub fn InstMatchGenerator_addInstantiations<T: InstMatchGenerator + ?Sized>(
    this: &mut T,
    m: &mut InstMatch,
) -> u64 {
    let qstate = this.InstMatchGenerator_data().base.d_qstate.get();
    // try to add instantiation for each match produced
    let mut addedLemmas: u64 = 0;
    m.resetAll();
    while this.getNextMatch(m) > 0 {
        if !this.InstMatchGenerator_data().d_active_add {
            let mut mc: Vec<Node> = m.get_all().clone();
            if this.sendInstantiation(&mut mc) {
                addedLemmas += 1;
                if qstate.isInConflict() {
                    break;
                }
            }
        } else {
            addedLemmas += 1;
            if qstate.isInConflict() {
                break;
            }
        }
        m.resetAll();
    }
    // return number of lemmas added
    addedLemmas
}

impl IMGenerator for InstMatchGenerator_data {
    fn IMGenerator_data(&self) -> &IMGenerator_data {
        &self.base
    }

    /// Reset instantiation round.
    fn resetInstantiationRound(&mut self) {
        InstMatchGenerator_resetInstantiationRound(self);
    }
    /// Reset.
    fn reset(&mut self, eqc: &Node) -> bool {
        InstMatchGenerator_reset(self, eqc)
    }
    /// Get the next match.
    fn getNextMatch(&mut self, m: &mut InstMatch) -> i32 {
        InstMatchGenerator_getNextMatch(self, m)
    }
    /// Add instantiations.
    fn addInstantiations(&mut self, m: &mut InstMatch) -> u64 {
        InstMatchGenerator_addInstantiations(self, m)
    }
    /// Get the inference id, for statistics.
    fn getInferenceId(&self) -> InferenceId {
        InferenceId::QUANTIFIERS_INST_E_MATCHING
    }
}

impl InstMatchGenerator for InstMatchGenerator_data {
    fn InstMatchGenerator_data(&self) -> &InstMatchGenerator_data {
        self
    }
    fn InstMatchGenerator_data_mut(&mut self) -> &mut InstMatchGenerator_data {
        self
    }
}
