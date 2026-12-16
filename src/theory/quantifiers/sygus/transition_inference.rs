//! Port of src/theory/quantifiers/sygus/transition_inference.{h,cpp}.
//!
//! Implmentation of utility for inferring whether a synthesis conjecture
//! encodes a transition system.
//!
//! eikon: the nested classes `DetTrace::DetTraceTrie` and
//! `TransitionInference::Component` sit beside their classes
//! (docs/porting.md, "Conventions"). `TraceIncStatus` is an unscoped enum
//! that cvc5 also uses as an integer (the template inference compares it
//! with 0 and 1), so it is a newtype over that integer with its values as
//! module-level constants, as `TheoryId` is. The two overloads of `process`
//! are one method whose function is an `Option`, and the private overloads
//! of `initializeTrace` and `incrementTrace`, which take the conjunct
//! `loc`, are `initializeTrace_loc` and `incrementTrace_loc`. These two
//! look up the constant substitution of `loc` without inserting, where cvc5
//! uses `operator[]` after asserting that the entry is there; a missing
//! entry gives the null node in both. The `Trace` statements, and
//! `DetTrace::print`, which only traces, are not ported.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::rc::Rc;

use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::{AlwaysAssert, Assert, DebugUnhandled};

/// Utility for storing a deterministic trace of a transition system. A trace
/// is stored as a collection of vectors of values that have been taken by
/// the variables of transition system. For example, say we have a transition
/// system with variables x,y,z. Say the precondition constrains these
/// variables to x=1,y=2,z=3, and say that the transition relation admits the
/// single trace: [1,2,3], [2,3,4], [3,4,5]. We store these three vectors of
/// variables in the trie within this class.
///
/// This utility is used for determining whether a transition system has a
/// deterministic terminating trace and hence a trivial invariant.
#[derive(Default)]
pub struct DetTrace {
    /// The current value of the trace
    pub d_curr: Vec<Node>,
    /// The above trie data structure for this class
    d_trie: DetTraceTrie,
}

/// A trie of value vectors for the variables of a transition system. Nodes
/// are stored as data in tries with no children at the leaves of this trie.
#[derive(Default)]
struct DetTraceTrie {
    /// the children of this trie
    d_children: BTreeMap<Node, DetTraceTrie>,
}

impl DetTraceTrie {
    /// Add data loc to this trie, indexed by val.
    fn add(&mut self, loc: &Node, val: &[Node]) -> bool {
        let mut curr: &mut DetTraceTrie = self;
        for v in val {
            curr = curr.d_children.entry(v.clone()).or_default();
        }
        if curr.d_children.is_empty() {
            curr.d_children.entry(loc.clone()).or_default().clear();
            return true;
        }
        false
    }

    /// clear the trie
    fn clear(&mut self) {
        self.d_children.clear();
    }

    /// Construct the formula corresponding to this trie with respect to
    /// variables in vars. For example, if we have indexed [1,2,3] and
    /// [2,3,4] and vars is [x,y,z], then this method returns:
    ///   ( x=1 ^ y=2 ^ z=3 ) V ( x=2 ^ y=3 ^ z=4 ).
    fn constructFormula(&self, nm: &NodeManager, vars: &[Node], index: Option<u32>) -> Node {
        let index = index.unwrap_or(0) as usize;
        if index == vars.len() {
            return nm.mkConst(&true);
        }
        let mut disj: Vec<Node> = Vec::new();
        for (first, second) in &self.d_children {
            let eq = vars[index].eqNode(first);
            if index < vars.len() - 1 {
                let conc = second.constructFormula(nm, vars, Some(index as u32 + 1));
                disj.push(nm.mkNode(Kind::AND, (eq, conc)));
            } else {
                disj.push(eq);
            }
        }
        Assert!(!disj.is_empty());
        if disj.len() == 1 {
            disj[0].clone()
        } else {
            nm.mkNode(Kind::OR, &disj)
        }
    }
}

impl DetTrace {
    /// Increment the trace: index the current values, if successful (they
    /// are not a duplicate of a previous value), update the current values to
    /// vals. Returns true if the increment was successful.
    pub fn increment(&mut self, loc: &Node, vals: &[Node]) -> bool {
        if self.d_trie.add(loc, vals) {
            self.d_curr[..vals.len()].clone_from_slice(vals);
            return true;
        }
        false
    }

    /// Construct the formula that this trace represents with respect to
    /// variables in vars. For details, see DetTraceTrie::constructFormula
    /// below.
    pub fn constructFormula(&self, nm: &NodeManager, vars: &[Node]) -> Node {
        self.d_trie.constructFormula(nm, vars, None)
    }
}

/// Trace increment status, used for incrementTrace below.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TraceIncStatus(pub u32);

// the trace was successfully incremented to a new value
pub const TRACE_INC_SUCCESS: TraceIncStatus = TraceIncStatus(0);
// the trace terminated
pub const TRACE_INC_TERMINATE: TraceIncStatus = TraceIncStatus(1);
// the trace encountered a bad state (violating the post-condition)
pub const TRACE_INC_CEX: TraceIncStatus = TraceIncStatus(2);
// the trace was invalid
pub const TRACE_INC_INVALID: TraceIncStatus = TraceIncStatus(3);

/// This class is used for inferring that an arbitrary synthesis conjecture
/// corresponds to an invariant synthesis problem for some predicate
/// (d_func).
///
/// The invariant-to-synthesize can either be explicitly given, via a call
/// to initialize( f, vars ), or otherwise inferred if this method is not
/// called.
pub struct TransitionInference {
    base: EnvObj,
    /// The function (predicate) that is the subject of the invariant
    /// synthesis problem we are inferring.
    d_func: Node,
    /// The variables that the function is applied to
    d_vars: Vec<Node>,
    /// The variables that the function is applied to in the next state of
    /// the inferred transition relation.
    d_prime_vars: Vec<Node>,
    /// Was the analysis of the synthesis conjecture passed to the process
    /// method of this class complete?
    d_complete: bool,
    /// Was the analyis trivial?
    d_trivial: bool,
    /// Components for the pre/post condition and transition relation.
    d_pre: Component,
    d_post: Component,
    d_trans: Component,
}

/// Stores one of the components of the inferred form of the synthesis
/// conjecture (precondition, postcondition, or transition relation).
#[derive(Default)]
struct Component {
    /// The formula that was inferred for this component
    d_this: Node,
    /// The list of conjuncts of the above formula
    d_conjuncts: Vec<Node>,
    /// Maps formulas to the constant equality substitution that it entails.
    /// For example, the formula (x=4 ^ y=x+5) may map to { x -> 4, y -> 9 }.
    d_const_eq: BTreeMap<Node, BTreeMap<Node, Node>>,
}

impl Component {
    /// Does this component have conjunct c?
    fn has(&self, c: &Node) -> bool {
        self.d_conjuncts.contains(c)
    }
}

impl TransitionInference {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_func: Node::null(),
            d_vars: Vec::new(),
            d_prime_vars: Vec::new(),
            d_complete: false,
            // cvc5 leaves d_trivial uninitialized until process sets it
            d_trivial: false,
            d_pre: Component::default(),
            d_post: Component::default(),
            d_trans: Component::default(),
        }
    }

    /// Get the function that is the subject of the synthesis problem we are
    /// analyzing.
    pub fn getFunction(&self) -> Node {
        self.d_func.clone()
    }

    /// Get the variables that the function is applied to. These are the free
    /// variables of the pre/post condition, and transition relation. These
    /// are fresh (Skolem) variables allocated by this class.
    pub fn getVariables(&self, vars: &mut Vec<Node>) {
        vars.extend(self.d_vars.iter().cloned());
    }

    /// Get the pre/post condition, or transition relation that was inferred
    /// by this class.
    pub fn getPreCondition(&self) -> Node {
        self.d_pre.d_this.clone()
    }
    pub fn getPostCondition(&self) -> Node {
        self.d_post.d_this.clone()
    }
    pub fn getTransitionRelation(&self) -> Node {
        self.d_trans.d_this.clone()
    }

    /// Was the analysis of the conjecture complete?
    ///
    /// If this is false, then the system we have inferred does not take into
    /// account all of the synthesis conjecture. This is the case when
    /// process(...) was called on formula that does not have the shape of a
    /// transition system.
    pub fn isComplete(&self) -> bool {
        self.d_complete
    }

    /// Was the analysis of the conjecture trivial? This is true if the
    /// function did not occur in the conjecture.
    pub fn isTrivial(&self) -> bool {
        self.d_trivial
    }

    /// This method infers if the conjunction of disjuncts is equivalent to a
    /// conjunction of the form
    ///   (~) const_var[1] = const_subs[1] ... (~) const_var[n] = const_subs[n]
    /// where the above equalities are negated iff reqPol is false, and
    ///   const_var[1] ... const_var[n]
    /// are distinct members of vars
    fn getConstantSubstitution(
        &self,
        vars: &[Node],
        disjuncts: &[Node],
        const_var: &mut Vec<Node>,
        const_subs: &mut Vec<Node>,
        reqPol: bool,
    ) {
        for d in disjuncts {
            let sn = if !const_var.is_empty() {
                let sn = d.substitute_iter(const_var, const_subs, None);
                self.base.rewrite(&sn)
            } else {
                d.clone()
            };
            let slit_pol = sn.getKind() != Kind::NOT;
            let slit: Node = if sn.getKind() == Kind::NOT {
                sn[0].clone().into()
            } else {
                sn.clone()
            };
            if slit.getKind() == Kind::EQUAL && slit_pol == reqPol {
                // check if it is a variable equality
                let mut v = TNode::null();
                let mut s = Node::null();
                for r in 0..2 {
                    if vars.iter().any(|x| *x == slit[r])
                        && !expr::hasSubterm(&slit[1 - r], &slit[r], None)
                    {
                        v = slit[r].clone();
                        s = slit[1 - r].clone().into();
                        break;
                    }
                }
                if v.isNull() {
                    // solve for var
                    let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
                    if ArithMSum::getMonomialSumLit(&slit, &mut msum) {
                        for m in msum.keys() {
                            if vars.contains(m) {
                                let mut veq_c = Node::null();
                                let mut val = Node::null();
                                let ires =
                                    ArithMSum::isolate(m, &msum, &mut veq_c, &mut val, Kind::EQUAL);
                                if ires != 0 && veq_c.isNull() && !expr::hasSubterm(&val, m, None) {
                                    v = TNode::from(m);
                                    s = val;
                                }
                            }
                        }
                    }
                }
                if !v.isNull() {
                    let ts = TNode::from(&s);
                    for cs in const_subs.iter_mut() {
                        *cs = self.base.rewrite(&cs.substitute(&v, &ts, None));
                    }
                    const_var.push(v.into());
                    const_subs.push(s);
                }
            }
        }
    }

    /// Process the conjecture n
    ///
    /// This initializes this class with information related to viewing it
    /// as a transition system. This means we infer a function, the state
    /// variables, the pre/post condition and transition relation.
    ///
    /// The node n should be the inner body of the negated synthesis
    /// conjecture, prior to generating the deep embedding. That is, given:
    ///   forall f. ~forall x. P( f, x ),
    /// this method expects n to be P( f, x ), and the argument f to be the
    /// function f above.
    ///
    /// Without f, this will try to infer a function f based on the body of
    /// n.
    pub fn process(&mut self, n: &Node, f: Option<&Node>) {
        if let Some(f) = f {
            // set the function
            self.d_func = f.clone();
        }
        let nm = self.base.nodeManager();
        self.d_complete = true;
        self.d_trivial = true;
        let mut n_check: Vec<Node> = Vec::new();
        if n.getKind() == Kind::AND {
            for nc in n {
                n_check.push(nc.into());
            }
        } else {
            n_check.push(n.clone());
        }
        for nn in &n_check {
            let mut visited: BTreeMap<bool, BTreeMap<Node, bool>> = BTreeMap::new();
            let mut terms: BTreeMap<bool, Node> = BTreeMap::new();
            let mut disjuncts: Vec<Node> = Vec::new();
            if !self.processDisjunct(nn, &mut terms, &mut disjuncts, &mut visited, true) {
                self.d_complete = false;
                continue;
            }
            if terms.is_empty() {
                continue;
            }
            let curr: Node;
            // The component that this disjunct contributes to, where
            // 1 : pre-condition, -1 : post-condition, 0 : transition relation
            let comp_num: i32;
            if let Some(itt) = terms.get(&false) {
                curr = itt.clone();
                if terms.contains_key(&true) {
                    comp_num = 0;
                } else {
                    comp_num = -1;
                }
            } else {
                curr = terms.entry(true).or_default().clone();
                comp_num = 1;
            }
            let mut vars: Vec<Node> = Vec::new();
            let mut svars: Vec<Node> = Vec::new();
            self.getNormalizedSubstitution(
                &curr,
                &self.d_vars,
                &mut vars,
                &mut svars,
                &mut disjuncts,
            );
            for d in disjuncts.iter_mut() {
                *d = self.base.rewrite(&d.substitute_iter(&vars, &svars, None));
            }
            let mut const_var: Vec<Node> = Vec::new();
            let mut const_subs: Vec<Node> = Vec::new();
            if comp_num == 0 {
                // transition
                Assert!(terms.contains_key(&true));
                let mut next = terms.entry(true).or_default().clone();
                next = self
                    .base
                    .rewrite(&next.substitute_iter(&vars, &svars, None));
                // make the primed variables if we have not already
                if self.d_prime_vars.is_empty() {
                    for j in 0..next.getNumChildren() {
                        let v = NodeManager::mkDummySkolem("ir", &next[j].getType(None), None);
                        self.d_prime_vars.push(v);
                    }
                }
                // normalize the other direction
                let mut rvars: Vec<Node> = Vec::new();
                let mut rsvars: Vec<Node> = Vec::new();
                self.getNormalizedSubstitution(
                    &next,
                    &self.d_prime_vars,
                    &mut rvars,
                    &mut rsvars,
                    &mut disjuncts,
                );
                Assert!(rvars.len() == rsvars.len());
                for d in disjuncts.iter_mut() {
                    *d = self.base.rewrite(&d.substitute_iter(&rvars, &rsvars, None));
                }
                self.getConstantSubstitution(
                    &self.d_prime_vars,
                    &disjuncts,
                    &mut const_var,
                    &mut const_subs,
                    false,
                );
            } else {
                self.getConstantSubstitution(
                    &self.d_vars,
                    &disjuncts,
                    &mut const_var,
                    &mut const_subs,
                    false,
                );
            }
            let res = if disjuncts.is_empty() {
                nm.mkConst(&false)
            } else if disjuncts.len() == 1 {
                disjuncts[0].clone()
            } else {
                nm.mkNode(Kind::OR, &disjuncts)
            };
            if expr::hasBoundVar(&res) {
                self.d_complete = false;
                continue;
            }
            let has_const_eq = const_var.len() == self.d_vars.len();
            let c = if comp_num == 1 {
                &mut self.d_pre
            } else if comp_num == -1 {
                &mut self.d_post
            } else {
                &mut self.d_trans
            };
            c.d_conjuncts.push(res.clone());
            if !const_var.is_empty() {
                for i in 0..const_var.len() {
                    if has_const_eq {
                        c.d_const_eq
                            .entry(res.clone())
                            .or_default()
                            .insert(const_var[i].clone(), const_subs[i].clone());
                    }
                }
            }
        }

        // finalize the components
        for i in -1..=1 {
            let c = if i == 1 {
                &mut self.d_pre
            } else if i == -1 {
                &mut self.d_post
            } else {
                &mut self.d_trans
            };
            let mut ret = if c.d_conjuncts.is_empty() {
                nm.mkConst(&true)
            } else if c.d_conjuncts.len() == 1 {
                c.d_conjuncts[0].clone()
            } else {
                nm.mkNode(Kind::AND, &c.d_conjuncts)
            };
            if i == 0 || i == 1 {
                // pre-condition and transition are negated
                ret = TermUtil::simpleNegate(&ret);
            }
            c.d_this = ret;
        }
    }

    /// get normalized substitution
    ///
    /// This method takes as input a node curr of the form I( t1, ..., tn )
    /// and a vector of variables pvars, where pvars.size()=n. For each ti
    /// that is a variable, it adds ti to vars, and pvars[i] to subs. For each
    /// ti that is not a variable, it adds the disequality ti != pvars[i] to
    /// disjuncts.
    ///
    /// This function is used for instance to normalize an arbitrary
    /// application of I so that is over arguments pvars. For instance if curr
    /// is I(3,5,y) and pvars = { x1,x2,x3 }, then the formula:
    ///   I(3,5,y) ^ P(y)
    /// is equivalent to:
    ///   x1 != 3 V x2 != 5 V I(x1,x2,x3) V P( y ) { y -> x3 }
    /// Here, we add y and x3 to vars and subs respectively, and x1!=3 and
    /// x2!=5 to disjuncts.
    fn getNormalizedSubstitution(
        &self,
        curr: &Node,
        pvars: &[Node],
        vars: &mut Vec<Node>,
        subs: &mut Vec<Node>,
        disjuncts: &mut Vec<Node>,
    ) {
        for j in 0..curr.getNumChildren() {
            if curr[j].getKind() == Kind::BOUND_VARIABLE {
                // if the argument is a bound variable, add to the renaming
                vars.push(curr[j].clone().into());
                subs.push(pvars[j].clone());
            } else {
                // otherwise, treat as a constraint on the variable
                // For example, this transforms e.g. a precondition clause
                // I( 0, 1 ) to x1 != 0 OR x2 != 1 OR I( x1, x2 ).
                let eq = curr[j].eqNode(&pvars[j]);
                disjuncts.push(eq.negate());
            }
        }
    }

    /// process disjunct
    ///
    /// The purpose of this function is to infer pre/post/transition
    /// conditions for a (possibly unknown) invariant-to-synthesis, given a
    /// conjunct from an arbitrary synthesis conjecture.
    ///
    /// Assume our negated synthesis conjecture is of the form:
    ///    forall f. exists x. (and (or F11 ... F1{m_1}) ... (or Fn1 ... Fn{m_n}))
    /// This method is called on each (or Fi1 ... Fi{m_i}), where topLevel is
    /// true for each of Fi1...F1{m_i} and false otherwise. It adds each of
    /// Fi1..Fi{m_i} to disjuncts.
    ///
    /// If this method returns true, then (1) all applications of free
    /// function symbols have operator d_func. Note this function may set
    /// d_func to a function symbol in n if d_func was null prior to this
    /// call. In other words, this method may infer the subject of the
    /// invariant synthesis problem; (2) all occurrences of d_func are
    /// "top-level", that is, each Fij may be of the form (not) <d_func>( tj ),
    /// but otherwise d_func does not occur in (or Fi1 ... Fi{m_i}); (3) there
    /// exists at most one occurrence of <d_func>( tj ), and
    /// (not <d_func>( tk )).
    ///
    /// If the above conditions are met, then terms[true] is set to
    /// <d_func>( tj ) if Fij is <d_func>( tj ) for some j, and likewise
    /// terms[false] is set to <d_func>( tk ) if Fik is (not <d_func>( tk ))
    /// for some k.
    ///
    /// The argument visited caches the results of this function for
    /// (topLevel, n).
    fn processDisjunct(
        &mut self,
        n: &Node,
        terms: &mut BTreeMap<bool, Node>,
        disjuncts: &mut Vec<Node>,
        visited: &mut BTreeMap<bool, BTreeMap<Node, bool>>,
        topLevel: bool,
    ) -> bool {
        if visited.entry(topLevel).or_default().contains_key(n) {
            return true;
        }
        visited.entry(topLevel).or_default().insert(n.clone(), true);
        let childTopLevel = n.getKind() == Kind::OR && topLevel;
        // if another part mentions UF or a free variable, then fail
        let lit_pol = n.getKind() != Kind::NOT;
        let lit: Node = if n.getKind() == Kind::NOT {
            n[0].clone().into()
        } else {
            n.clone()
        };
        // is it an application of the function-to-synthesize? Yes if we
        // haven't encountered a function or if it matches the existing
        // d_func.
        if lit.getKind() == Kind::APPLY_UF
            && (self.d_func.isNull() || lit.getOperator() == self.d_func)
        {
            let op = lit.getOperator();
            // initialize the variables
            if self.d_trivial {
                self.d_trivial = false;
                self.d_func = op;
                for l in &lit {
                    let v = NodeManager::mkDummySkolem("i", &l.getType(None), None);
                    self.d_vars.push(v);
                }
            }
            Assert!(!self.d_func.isNull());
            if topLevel {
                if let Entry::Vacant(e) = terms.entry(lit_pol) {
                    e.insert(lit);
                    return true;
                } else {
                    return false;
                }
            }
            return false;
        } else if topLevel && !childTopLevel {
            disjuncts.push(n.clone());
        }
        for nc in n {
            if !self.processDisjunct(&nc.into(), terms, disjuncts, visited, childTopLevel) {
                return false;
            }
        }
        true
    }

    /// Initialize trace dt, loc is a node to identify the trace, fwd is
    /// whether we are going in the forward direction of the transition
    /// system (starting from the precondition).
    ///
    /// The argument loc is a conjunct of transition relation that entails
    /// that the trace dt has executed in its last step to its current value.
    /// For example, if the transition relation is
    /// ( x'=x+1 ^ P( x ) ) => P(x'), and our trace's current value was last
    /// updated [x:=1] -> [x:=2] based on x'=x+1, then loc is the node x'=x+1.
    fn initializeTrace_loc(
        &self,
        dt: &mut DetTrace,
        loc: &Node,
        fwd: Option<bool>,
    ) -> TraceIncStatus {
        let fwd = fwd.unwrap_or(true);
        let c = if fwd { &self.d_pre } else { &self.d_post };
        Assert!(c.has(loc));
        if let Some(it) = c.d_const_eq.get(loc) {
            let mut next: Vec<Node> = Vec::new();
            for v in &self.d_vars {
                Assert!(it.contains_key(v));
                let val = it.get(v).cloned().unwrap_or_default();
                next.push(val.clone());
                dt.d_curr.push(val);
            }
            let ret = dt.increment(loc, &next);
            AlwaysAssert!(ret);
            return TRACE_INC_SUCCESS;
        }
        TRACE_INC_INVALID
    }

    /// Same as above, for incrementing the trace dt
    fn incrementTrace_loc(
        &self,
        dt: &mut DetTrace,
        loc: &Node,
        fwd: Option<bool>,
    ) -> TraceIncStatus {
        let fwd = fwd.unwrap_or(true);
        Assert!(self.d_trans.has(loc));
        // check if it satisfies the pre/post condition
        let cc = if fwd {
            self.getPostCondition()
        } else {
            self.getPreCondition()
        };
        Assert!(!cc.isNull());
        let ccr = self
            .base
            .rewrite(&cc.substitute_iter(&self.d_vars, &dt.d_curr, None));
        if ccr.isConst() && *ccr.getConst::<bool>() == !fwd {
            return TRACE_INC_CEX;
        }

        // terminates?
        let c = self.getTransitionRelation();
        Assert!(!c.isNull());

        Assert!(self.d_vars.len() == dt.d_curr.len());
        let cr = self
            .base
            .rewrite(&c.substitute_iter(&self.d_vars, &dt.d_curr, None));
        if cr.isConst() {
            if !*cr.getConst::<bool>() {
                return TRACE_INC_TERMINATE;
            }
            return TRACE_INC_INVALID;
        }
        if !fwd {
            // only implemented in forward direction
            DebugUnhandled!();
            return TRACE_INC_INVALID;
        }
        let cm = &self.d_trans;
        let Some(it) = cm.d_const_eq.get(loc) else {
            return TRACE_INC_INVALID;
        };
        let mut next: Vec<Node> = Vec::new();
        for pv in &self.d_prime_vars {
            Assert!(it.contains_key(pv));
            let pvs = it.get(pv).cloned().unwrap_or_default();
            Assert!(self.d_vars.len() == dt.d_curr.len());
            let pvsr = self
                .base
                .rewrite(&pvs.substitute_iter(&self.d_vars, &dt.d_curr, None));
            next.push(pvsr);
        }
        if dt.increment(loc, &next) {
            return TRACE_INC_SUCCESS;
        }
        // looped
        TRACE_INC_TERMINATE
    }

    /// The following two functions are used for computing whether this
    /// transition relation is deterministic and terminating.
    ///
    /// The argument fwd is whether we are going in the forward direction of
    /// the transition system (starting from the precondition).
    ///
    /// If fwd is true, the initializeTrace method returns TRACE_INC_SUCCESS
    /// if the precondition consists of a single conjunct of the form
    ///   ( x1 = t1 ^ ... ^ xn = tn )
    /// where x1...xn are the state variables of the transition system.
    /// Otherwise it returns TRACE_INC_INVALID.
    pub fn initializeTrace(&self, dt: &mut DetTrace, fwd: Option<bool>) -> TraceIncStatus {
        let c = if fwd.unwrap_or(true) {
            &self.d_pre
        } else {
            &self.d_post
        };
        if c.d_conjuncts.len() == 1 {
            return self.initializeTrace_loc(dt, &c.d_conjuncts[0], fwd);
        }
        TRACE_INC_INVALID
    }

    /// Increment the trace dt in direction fwd.
    ///
    /// If fwd is true, the incrementTrace method returns TRACE_INC_INVALID if
    /// the transition relation is not of the form
    ///   ( x1' = t1[X] ^ ... ^ xn' = tn[X] ^ Q[X] ^ P(x1...xn) ) => P( x1'...xn' )
    /// Otherwise, it returns TRACE_INC_TERMINATE if the values of
    /// x1' = t1[dt.d_curr] ^ ... ^ xn' = tn[dt.d_curr] have already been
    /// executed on trace dt (the trace has looped), or if
    /// x1' = t1[dt.d_curr] ^ ... ^ xn' = tn[dt.d_curr] ^ Q[dt.d_curr] is
    /// unsat (the trace has terminated). It returns TRACE_INC_CEX if the
    /// postcondition is false for the values t1[dt.d_curr] ^ ... ^
    /// tn[dt.d_curr]. Otherwise, it returns TRACE_INC_SUCCESS.
    pub fn incrementTrace(&self, dt: &mut DetTrace, fwd: Option<bool>) -> TraceIncStatus {
        if self.d_trans.d_conjuncts.len() == 1 {
            return self.incrementTrace_loc(dt, &self.d_trans.d_conjuncts[0], fwd);
        }
        TRACE_INC_INVALID
    }

    /// Constructs the formula corresponding to trace dt with respect to the
    /// variables of this class.
    pub fn constructFormulaTrace(&self, dt: &DetTrace) -> Node {
        dt.constructFormula(&self.base.nodeManager(), &self.d_vars)
    }
}
