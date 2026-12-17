//! Port of src/theory/arith/nl/nl_model.{h,cpp}: the model object for the
//! non-linear extension.
//!
//! NlModel is owned by NonlinearExtension and read by its checks, so its
//! methods take `&self`, with its state in cells (docs/porting.md,
//! "Ownership"). Its users find it through `Rc`/`Weak`.
//!
//! Left out, as only the transcendental solver reaches them and safe mode
//! excludes transcendental functions (docs/porting.md, "Safe mode decides
//! the scope"): `addBound`, the only writer of the model bounds
//! (`d_check_model_bounds`), so the bounds are always empty and what reads
//! them goes: `hasAssignment` asks only the substitution, `simpleCheckModelLit`
//! does not try the univariate quadratic analysis on bounded variables, and
//! `simpleCheckModelMsum` meets no bounded variable (each variable left in
//! the sum is the debug failure cvc5 reports); `setUsedApproximate`, the
//! only writer of `d_used_approx`, so `usedApproximate` and the flag go, as
//! does what NonlinearExtension does when it is set. `d_two` stays although
//! only the quadratic analysis reads it, as cvc5 makes the constant here and
//! keeps it alive: dropping it would move the constant's id among later
//! terms (docs/porting.md, "Nodes that left-out code makes"). Also left
//! out: the cases of `PI` and
//! `STAR_CONTAINS` in `computeModelValue` and the exclusion of
//! transcendental kinds, `IAND`, `PIAND` and `POW2` in `checkModel`, kinds
//! eikon does not have or arithmetic refuses (`POW2`, theory_arith.rs);
//! `printModelValue` and the approximations printed on traces, which only
//! tracing uses; and the members `d_false` and `d_null`, which nothing
//! reads.
//!
//! `d_check_model_solved` is a hash table, as in cvc5. The unconstrained
//! variables of `solveEqualitySimple`, which cvc5 keeps in hash sets and
//! tries in their order, are vectors in the order of the monomial sum, and
//! the factors are fixed from the highest degree down (docs/cvc5-changes.md,
//! "The nonlinear model check fixes a factor chosen in hash order").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::kind::kindToTheoryId;
use crate::expr::metakind::metakind;
use crate::expr::node_algorithm::hasSubterm;
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_subs::ArithSubs;
use crate::theory::arith::arith_utilities::mkZero;
use crate::theory::arith::nl::nl_lemma_utils::NlLemma;
use crate::theory::theory_id::{THEORY_ARITH, THEORY_BOOL, THEORY_BUILTIN};
use crate::util::hash::{HashMap, HashSet};
use crate::{AlwaysAssert, Assert, AssertEqual, DebugUnhandled, Kind, Node, Rational, TNode};

/// This class is a model object for the non-linear extension class. Its
/// API is used by the non-linear extension class to construct and check
/// candidate models.
///
/// This class is used to compute model values in the non-linear extension,
/// which is done both for "concrete" semantics and "abstract" semantics
/// (see computeModelValue below).
pub struct NlModel {
    base: EnvObj,
    /// Cache for concrete model values
    d_concreteModelCache: RefCell<BTreeMap<Node, Node>>,
    /// Cache for abstract model values
    d_abstractModelCache: RefCell<BTreeMap<Node, Node>>,
    /// The values that the arithmetic theory solver assigned in the model.
    /// This corresponds to the set of equalities that linear solver (via
    /// TheoryArith) is currently sending to TheoryModel during
    /// collectModelValues, plus additional entries x -> 0 for variables that
    /// were unassigned by the linear solver.
    pub(crate) d_arithVal: RefCell<BTreeMap<Node, Node>>,
    /// A substitution from variables that appear in assertions to a solved
    /// form term.
    d_substitutions: ArithSubs,
    /// commonly used terms
    d_zero: Node,
    d_one: Node,
    /// eikon: unread (see the header).
    #[allow(dead_code)]
    d_two: Node,
    d_true: Node,
    /// The map from literals that our model construction solved, to the
    /// variable that was solved for. Examples of such literals are:
    /// (1) Equalities x = t, which we turned into a model substitution
    /// x -> t, where x not in FV( t ), and
    /// (2) Equalities a*x*x + b*x + c = 0, which we turned into a model bound
    /// -b+s*sqrt(b*b-4*a*c)/2a - E <= x <= -b+s*sqrt(b*b-4*a*c)/2a + E.
    /// These literals are exempt from check-model, since they are satisfied
    /// by definition of our model construction.
    d_check_model_solved: RefCell<HashMap<Node, Node>>,
}

impl NlModel {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        Self {
            d_concreteModelCache: RefCell::new(BTreeMap::new()),
            d_abstractModelCache: RefCell::new(BTreeMap::new()),
            d_arithVal: RefCell::new(BTreeMap::new()),
            d_substitutions: ArithSubs::default(),
            d_true: nm.mkConst(&true),
            d_zero: nm.mkConstReal(&Rational::from(0)),
            d_one: nm.mkConstReal(&Rational::from(1)),
            d_two: nm.mkConstReal(&Rational::from(2)),
            d_check_model_solved: RefCell::new(HashMap::default()),
            base,
        }
    }

    /// This method is called once at the beginning of a last call effort
    /// check, where m is the model of the theory of arithmetic. This method
    /// resets the cache of computed model values.
    pub fn reset(&self, arithModel: &BTreeMap<Node, Node>) {
        self.d_concreteModelCache.borrow_mut().clear();
        self.d_abstractModelCache.borrow_mut().clear();
        *self.d_arithVal.borrow_mut() = arithModel.clone();
    }

    /// This method is called when the non-linear arithmetic solver restarts
    /// its computation of lemmas and models during a last call effort check.
    pub fn resetCheck(&self) {
        self.d_check_model_solved.borrow_mut().clear();
        self.d_substitutions.clear();
    }

    /// This computes model values for terms based on two semantics, a
    /// "concrete" semantics and an "abstract" semantics.
    /// if isConcrete is true, this means compute the value of n based on its
    ///          children recursively. (we call this its "concrete" value)
    /// if isConcrete is false, this means lookup the value of n in the
    ///          model. (we call this its "abstract" value)
    /// In other words, !isConcrete treats multiplication terms and
    /// transcendental function applications as variables, whereas isConcrete
    /// computes their actual values based on the semantics of
    /// multiplication. This is a key distinction used in the model-based
    /// refinement scheme in Cimatti et al. TACAS 2017.
    /// For example, if M( a ) = 2, M( b ) = 3, M( a*b ) = 5, i.e. the
    /// variable for a*b has been assigned a value 5 by the linear solver,
    /// then :
    ///   computeModelValue( a*b, true ) =
    ///   computeModelValue( a, true )*computeModelValue( b, true ) = 2*3 = 6
    /// whereas:
    ///   computeModelValue( a*b, false ) = 5
    pub fn computeConcreteModelValue(&self, n: &Node) -> Node {
        self.computeModelValue(n, true)
    }

    pub fn computeAbstractModelValue(&self, n: &Node) -> Node {
        self.computeModelValue(n, false)
    }

    pub fn computeModelValue(&self, n: &Node, isConcrete: bool) -> Node {
        let cache = if isConcrete {
            &self.d_concreteModelCache
        } else {
            &self.d_abstractModelCache
        };
        if let Some(it) = cache.borrow().get(n) {
            return it.clone();
        }
        let mut ret = Node::null();
        if n.isConst() {
            ret = n.clone();
        } else if !isConcrete && self.hasLinearModelValue(n, &mut ret) {
            // use model value for abstraction
        } else if n.getNumChildren() == 0 {
            // eikon: cvc5 returns PI itself here, a kind eikon does not have.
            ret = self.getValueInternal(n);
        } else {
            // eikon: cvc5 returns a STAR_CONTAINS term itself here, a kind
            // eikon does not have.
            // otherwise, compute true value
            let ctid = kindToTheoryId(n.getKind());
            if ctid != THEORY_ARITH && ctid != THEORY_BOOL && ctid != THEORY_BUILTIN {
                // we directly look up terms not belonging to arithmetic
                ret = self.getValueInternal(n);
            } else {
                let mut children: Vec<Node> = Vec::new();
                if n.getMetaKind() == metakind::PARAMETERIZED {
                    children.push(n.getOperator());
                }
                for i in 0..n.getNumChildren() {
                    children.push(self.computeModelValue(&Node::from(&n[i]), isConcrete));
                }
                ret = self.base.nodeManager().mkNode(n.getKind(), &children);
                ret = self.base.rewrite(&TNode::from(&ret));
            }
        }
        AssertEqual!(n.getType(None), ret.getType(None));
        cache.borrow_mut().insert(n.clone(), ret.clone());
        ret
    }

    /// Compare arithmetic terms i and j based an ordering.
    /// This returns:
    ///  -1 if i < j, 1 if i > j, or 0 if i == j
    /// If isConcrete is true, we consider the concrete model values of i and
    /// j, otherwise, we consider their abstract model values. For
    /// definitions of concrete vs abstract model values, see
    /// NlModel::computeModelValue.
    /// If isAbsolute is true, we compare the absolute value of the above
    /// values.
    pub fn compare(&self, i: &Node, j: &Node, isConcrete: bool, isAbsolute: bool) -> i32 {
        if i == j {
            return 0;
        }
        let ci = self.computeModelValue(i, isConcrete);
        let cj = self.computeModelValue(j, isConcrete);
        if ci.isConst() {
            if cj.isConst() {
                return self.compareValue(&ci, &cj, isAbsolute);
            }
            return 1;
        }
        if cj.isConst() { -1 } else { 0 }
    }

    /// Compare arithmetic terms i and j based an ordering.
    /// This returns:
    ///  -1 if i < j, 1 if i > j, or 0 if i == j
    /// If isAbsolute is true, we compare the absolute value of i and j
    pub fn compareValue(&self, i: &Node, j: &Node, isAbsolute: bool) -> i32 {
        Assert!(i.isConst() && j.isConst());
        if i == j {
            return 0;
        }
        if !isAbsolute {
            return if *i.getConst::<Rational>() < *j.getConst::<Rational>() {
                -1
            } else {
                1
            };
        }
        let iabs = i.getConst::<Rational>().abs();
        let jabs = j.getConst::<Rational>().abs();
        if iabs == jabs {
            return 0;
        }
        if iabs < jabs { -1 } else { 1 }
    }

    //------------------------------ recording model substitutions and bounds

    /// Adds the model substitution v -> s. This applies the substitution
    /// { v -> s } to each term in d_substitutions and then adds v,s to
    /// d_substitutions.
    /// If this method returns false, then the substitution v -> s is
    /// inconsistent with the current substitution and bounds.
    pub fn addSubstitution(&self, v: &Node, s: &Node) -> bool {
        Assert!(v.getKind() != Kind::TO_REAL);
        Assert!(self.getSubstitutedForm(s) == *s);
        // cannot substitute real for integer
        Assert!(v.getType(None).isReal() || s.getType(None).isInteger());
        // should not substitute the same variable twice
        // should not set exact bound more than once
        if self.d_substitutions.contains(v) {
            let cur = self.d_substitutions.getSubs(v);
            if cur != *s {
                // We set two different substitutions for a variable v. If
                // both are constant, then we throw an error. Otherwise, we
                // ignore the newer substitution and return false here.
                Assert!(
                    !cur.isConst() || !s.isConst(),
                    "Conflicting exact bounds given for a variable"
                );
                return false;
            }
        }
        // Check if the substitution is cyclic, considering arithmetic
        // subterms. This prevents an assignment like x -> (* 2 x) but allows
        // an assignment like x -> (f x) where f is an uninterpreted function.
        let subsFull = self.d_substitutions.applyArith(s, None);
        if ArithSubs::hasArithSubterm(&TNode::from(&subsFull), &TNode::from(v), None) {
            return false;
        }
        // eikon: cvc5 checks here that s is in the range of an approximate
        // bound of v; there are none (see the header).
        let tmp = ArithSubs::default();
        tmp.addArith(v, s);
        let subs = self.d_substitutions.d_subs.borrow().clone();
        let subs: Vec<Node> = subs
            .into_iter()
            .map(|sub| {
                let ms = tmp.applyArith(&sub, None);
                if ms != sub {
                    self.base.rewrite(&TNode::from(&ms))
                } else {
                    sub
                }
            })
            .collect();
        *self.d_substitutions.d_subs.borrow_mut() = subs;
        self.d_substitutions.addArith(v, s);
        true
    }

    /// Checks the current model based on solving for equalities, and using
    /// error bounds on the Taylor approximation.
    /// If this function returns true, then all assertions in the input
    /// argument "assertions" are satisfied for all interpretations of
    /// variables within their computed bounds (as stored in
    /// d_check_model_bounds).
    /// For details, see Section 3 of Cimatti et al CADE 2017 under the
    /// heading "Detecting Satisfiable Formulas".
    ///
    /// eikon: cvc5 also takes d, the degree of the Taylor approximation,
    /// which only the transcendental solver gives and nothing here reads.
    pub fn checkModel(&self, assertions: &[Node], lemmas: &mut Vec<NlLemma>) -> bool {
        for atom in assertions {
            // see if it corresponds to a univariate polynomial equation of
            // degree two
            if atom.getKind() == Kind::EQUAL {
                // we substitute inside of solve equality simple
                if !self.solveEqualitySimple(atom, lemmas) {
                    // no chance we will satisfy this equality
                }
            }
        }

        // all remaining variables are constrained to their exact model values
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = Vec::new();
        for a in assertions {
            visit.push(TNode::from(a));
            while let Some(cur) = visit.pop() {
                if visited.insert(cur.clone()) {
                    if cur.getType(None).isRealOrInt() && !cur.isConst() {
                        let k = cur.getKind();
                        // eikon: cvc5 also leaves out transcendental kinds,
                        // IAND, PIAND and POW2 here (see the header).
                        if k != Kind::MULT
                            && k != Kind::ADD
                            && k != Kind::NONLINEAR_MULT
                            && k != Kind::TO_REAL
                        {
                            // if we have not set an approximate bound for it
                            let curn = Node::from(&cur);
                            if !self.hasAssignment(&curn) {
                                // set its exact model value in the
                                // substitution, if we compute a constant
                                // value
                                let curv = self.computeConcreteModelValue(&curn);
                                if curv.isConst() {
                                    let ret = self.addSubstitution(&curn, &curv);
                                    AlwaysAssert!(ret);
                                }
                            }
                        }
                    }
                    visit.extend(cur.begin().cloned());
                }
            }
        }

        let mut check_assertions: Vec<Node> = Vec::new();
        for a in assertions {
            if !self.d_check_model_solved.borrow().contains_key(a) {
                // apply the substitution to a
                let av = self.getSubstitutedForm(a);
                // simple check literal
                if !self.simpleCheckModelLit(&av) {
                    check_assertions.push(av);
                }
            }
        }

        if !check_assertions.is_empty() {
            // TODO (#1450) check model for general case
            return false;
        }
        true
    }

    //------------------------------ end recording model substitutions and bounds

    /// This gets mappings that indicate how to repair the model generated by
    /// the linear arithmetic solver. This method should be called after a
    /// successful call to checkModel above.
    /// The mapping arithModel is updated by this method to map arithmetic
    /// terms v to their (exact) value that was computed during checkModel.
    pub fn getModelValueRepair(&self, arithModel: &mut BTreeMap<Node, Node>) {
        // If we extended the model with entries x -> 0 for unconstrained
        // values, we first update the map to the extended one.
        if self.d_arithVal.borrow().len() > arithModel.len() {
            *arithModel = self.d_arithVal.borrow().clone();
        }
        // eikon: cvc5 records the approximations it used here, from the
        // model bounds; there are none (see the header).
        // Also record the exact values we used. An exact value can be seen
        // as a special kind approximation of the form (witness x. x =
        // exact_value). Notice that the above term gets rewritten such that
        // the choice function is eliminated.
        for i in 0..self.d_substitutions.size() {
            // overwrite, ensure the type is correct
            let v = self.d_substitutions.d_vars.borrow()[i].clone();
            let s = self.d_substitutions.d_subs.borrow()[i].clone();
            let mut ss = s.clone();
            // If its a rational constant, ensure it has the proper type now.
            // It also may be a RAN, in which case v should be a real.
            if s.isConst() {
                ss =
                    NodeManager::mkConstRealOrInt_type(&v.getType(None), &s.getConst::<Rational>());
            }
            arithModel.insert(v, ss);
        }
        // multiplication terms should not be given values; their values are
        // implied by the monomials that they consist of
        arithModel.retain(|k, _| k.getKind() != Kind::NONLINEAR_MULT);
    }

    /// Return the substituted form of s
    pub fn getSubstitutedForm(&self, s: &Node) -> Node {
        if self.d_substitutions.empty() {
            // no substitutions, just return s
            return s.clone();
        }
        self.base
            .rewrite(&TNode::from(&self.d_substitutions.applyArith(s, None)))
    }

    /// Get the model value of n from the model object above
    fn getValueInternal(&self, n: &Node) -> Node {
        if n.isConst() {
            return n.clone();
        }
        if let Some(it) = self.d_arithVal.borrow().get(n) {
            AlwaysAssert!(it.isConst());
            return it.clone();
        }
        // It is unconstrained in the model, return 0. We additionally add it
        // to mapping from the linear solver. This ensures that if the
        // nonlinear solver assumes that n = 0, then this assumption is
        // recorded in the overall model.
        let zero = mkZero(&n.getType(None));
        self.d_arithVal.borrow_mut().insert(n.clone(), zero.clone());
        zero
    }

    /// Have we assigned v in the current checkModel(...) call?
    /// This method returns true if variable v is in the domain of
    /// d_check_model_bounds or if it occurs in d_substitutions.
    fn hasAssignment(&self, v: &Node) -> bool {
        // eikon: cvc5 first looks v up in the model bounds; there are none
        // (see the header).
        self.d_substitutions.contains(v)
    }

    /// Checks whether we have a linear model value for v, i.e. whether v is
    /// contained in d_arithVal. If so, we also store the value that v is
    /// mapped to in val.
    fn hasLinearModelValue(&self, v: &Node, val: &mut Node) -> bool {
        if let Some(it) = self.d_arithVal.borrow().get(v) {
            *val = it.clone();
            return true;
        }
        false
    }

    //---------------------------check model

    /// This method is used during checkModel(...). It takes as input an
    /// equality eq. If it returns true, then eq is correct-by-construction
    /// based on the information stored in our model representation (see
    /// d_substitutions, d_check_model_bounds), and eq
    /// is added to d_check_model_solved. The equality eq may involve any
    /// number of variables, and monomials of arbitrary degree. If this
    /// method returns false, then we did not show that the equality was true
    /// in the model. This method uses incomplete techniques based on
    /// interval analysis and quadratic equation solving.
    /// If it can be shown that the equality must be false in the current
    /// model, then we may add a lemma to lemmas explaining why this is the
    /// case. For instance, if eq reduces to a univariate quadratic equation
    /// with no root, we send a conflict clause of the form
    /// a*x^2 + b*x + c != 0.
    // eikon: as in cvc5, lemmas is only passed on to the recursive call;
    // cvc5 also takes the Taylor degree d (see checkModel).
    #[allow(clippy::only_used_in_recursion)]
    fn solveEqualitySimple(&self, eq: &Node, lemmas: &mut Vec<NlLemma>) -> bool {
        let mut seq = eq.clone();
        if !self.d_substitutions.empty() {
            seq = self.getSubstitutedForm(eq);
            if seq.isConst() {
                if *seq.getConst::<bool>() {
                    // already true
                    self.d_check_model_solved
                        .borrow_mut()
                        .insert(eq.clone(), Node::null());
                    return true;
                }
                return false;
            }
        }
        Assert!(seq.getKind() == Kind::EQUAL);
        let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
        if !ArithMSum::getMonomialSumLit(&seq, &mut msum) {
            return false;
        }
        let mut is_valid = true;
        // the variable we will solve a quadratic equation for
        let mut var = Node::null();
        let mut b = self.d_zero.clone();
        let mut c = self.d_zero.clone();
        let nm = self.base.nodeManager();
        // the list of variables that occur as a monomial in msum, and whose
        // value is so far unconstrained in the model.
        // eikon: this list and the next are vectors without repetition, in
        // the order of msum, where cvc5 has hash sets and tries their
        // variables in the sets' order (docs/cvc5-changes.md, "The nonlinear
        // model check fixes a factor chosen in hash order").
        let mut unc_vars: Vec<Node> = Vec::new();
        // the list of variables that occur as a factor in a monomial, and
        // whose value is so far unconstrained in the model.
        let mut unc_vars_factor: Vec<Node> = Vec::new();
        let insert = |vs: &mut Vec<Node>, v: &Node| {
            if !vs.contains(v) {
                vs.push(v.clone());
            }
        };
        for (v, mc) in &msum {
            let coeff = if mc.isNull() {
                self.d_one.clone()
            } else {
                mc.clone()
            };
            if v.isNull() {
                c = coeff;
            } else if v.getKind() == Kind::NONLINEAR_MULT {
                is_valid = false;
                // may wish to set an exact bound for a factor and repeat
                for vc in v.begin() {
                    insert(&mut unc_vars_factor, &Node::from(vc));
                }
            } else if !v.isVar() || (!var.isNull() && var != *v) {
                // cannot solve multivariate
                if is_valid {
                    is_valid = false;
                    // if b is non-zero, then var is also an unconstrained
                    // variable
                    if b != self.d_zero {
                        insert(&mut unc_vars, &var);
                        insert(&mut unc_vars_factor, &var);
                    }
                }
                // if v is unconstrained, we may turn this equality into a
                // substitution
                insert(&mut unc_vars, v);
                insert(&mut unc_vars_factor, v);
            } else {
                // set the variable to solve for
                b = coeff;
                var = v.clone();
            }
        }
        if !is_valid {
            // see if we can solve for a variable?
            for uv in &unc_vars {
                // cannot already have a bound
                if uv.isVar() && !self.hasAssignment(uv) {
                    let mut slv = Node::null();
                    let mut veqc = Node::null();
                    if ArithMSum::isolate(uv, &msum, &mut veqc, &mut slv, Kind::EQUAL) != 0 {
                        Assert!(!slv.isNull());
                        // must rewrite here to be in substituted form
                        slv = self.base.rewrite(&TNode::from(&slv));
                        // Currently do not support substitution-with-
                        // coefficients. We also ensure types are correct
                        // here, which avoids substituting a term of
                        // non-integer type for a variable of integer type.
                        if veqc.isNull()
                            && !hasSubterm(&TNode::from(&slv), &TNode::from(uv), None)
                            && slv.getType(None) == uv.getType(None)
                        {
                            let ret = self.addSubstitution(uv, &slv);
                            if ret {
                                self.d_check_model_solved
                                    .borrow_mut()
                                    .insert(eq.clone(), uv.clone());
                            }
                            return ret;
                        }
                    }
                }
            }
            // see if we can assign a variable to a constant
            // eikon: fix first the factor of the highest degree, the most
            // times it occurs in one monomial of msum, and among equals the
            // first in msum, so that a factor of degree one, if any, is left
            // to be solved for: on 1 + a*a*a*c = 0, fixing a leaves an
            // equation linear in c, where fixing c leaves a^3, which cannot
            // be solved. cvc5 fixes the first factor of a hash set
            // (docs/cvc5-changes.md, "The nonlinear model check fixes a
            // factor chosen in hash order").
            let degree = |x: &Node| -> usize {
                msum.keys()
                    .filter(|m| !m.isNull() && m.getKind() == Kind::NONLINEAR_MULT)
                    .map(|m| m.begin().filter(|c| Node::from(*c) == *x).count())
                    .max()
                    .unwrap_or(1)
            };
            // a stable sort, so that equals keep the order of msum
            unc_vars_factor.sort_by_key(|x| std::cmp::Reverse(degree(x)));
            for uvf in &unc_vars_factor {
                // cannot already have a bound
                if uvf.isVar() && !self.hasAssignment(uvf) {
                    let uvfv = self.computeConcreteModelValue(uvf);
                    // fail if model value is non-constant
                    if !uvfv.isConst() {
                        return false;
                    }
                    let ret = self.addSubstitution(uvf, &uvfv);
                    // recurse
                    return if ret {
                        self.solveEqualitySimple(eq, lemmas)
                    } else {
                        false
                    };
                }
            }
            return false;
        } else if var.isNull() || var.getType(None).isInteger() {
            // cannot solve quadratic equations for integer variables
            return false;
        }

        // we are linear, it is simple
        if b == self.d_zero {
            DebugUnhandled!("Bad linear equality");
            return false;
        }
        let cr = c.getConst::<Rational>().clone();
        let br = b.getConst::<Rational>().clone();
        let val = nm.mkConstReal(&(-cr / br));
        let ret = self.addSubstitution(&var, &val);
        if ret {
            self.d_check_model_solved
                .borrow_mut()
                .insert(eq.clone(), var.clone());
        }
        ret
    }

    /// simple check model for transcendental functions for literal
    /// This method returns true if literal is true for all interpretations
    /// of transcendental functions within their error bounds (as stored
    /// in d_check_model_bounds). This is determined by a simple under/over
    /// approximation of the value of sum of (linear) monomials. For example,
    /// if we determine that .8 < sin( 1 ) < .9, this function will return
    /// true for literals like:
    ///   2.0*sin( 1 ) > 1.5
    ///   -1.0*sin( 1 ) < -0.79
    ///   -1.0*sin( 1 ) > -0.91
    ///   sin( 1 )*sin( 1 ) + sin( 1 ) > 0.0
    /// It will return false for literals like:
    ///   sin( 1 ) > 0.85
    /// It will also return false for literals like:
    ///   -0.3*sin( 1 )*sin( 2 ) + sin( 2 ) > .7
    ///   sin( sin( 1 ) ) > .5
    /// since the bounds on these terms cannot quickly be determined.
    fn simpleCheckModelLit(&self, lit: &Node) -> bool {
        if lit.isConst() {
            return *lit.getConst::<bool>();
        }
        let nm = self.base.nodeManager();
        let pol = lit.getKind() != Kind::NOT;
        let atom = if lit.getKind() == Kind::NOT {
            Node::from(&lit[0])
        } else {
            lit.clone()
        };

        if atom.getKind() == Kind::EQUAL {
            // x = a is ( x >= a ^ x <= a )
            for i in 0..2 {
                let mut lit2 = nm.mkNode(Kind::GEQ, (&atom[i], &atom[1 - i]));
                if !pol {
                    lit2 = lit2.negate();
                }
                lit2 = self.base.rewrite(&TNode::from(&lit2));
                let success = self.simpleCheckModelLit(&lit2);
                if success != pol {
                    // false != true -> one conjunct of equality is false, we
                    // fail
                    // true != false -> one disjunct of disequality is true,
                    // we succeed
                    return success;
                }
            }
            // both checks passed and polarity is true, or both checks failed
            // and polarity is false
            return pol;
        } else if atom.getKind() != Kind::GEQ {
            return false;
        }
        // get the monomial sum
        let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
        if !ArithMSum::getMonomialSumLit(&atom, &mut msum) {
            return false;
        }
        // simple interval analysis
        if self.simpleCheckModelMsum(&msum, pol) {
            return true;
        }
        // eikon: cvc5 tries reasoning about univariate quadratic equations
        // here, on the variables that have a model bound; there are none
        // (see the header). It builds the sum of the other monomials first,
        // which is built here too, so that the nodes made after it are
        // cvc5's.
        let vs_invalid: Vec<Node> = msum
            .keys()
            .filter(|v| {
                !v.isNull()
                    && !v.isVar()
                    && !(v.getKind() == Kind::NONLINEAR_MULT
                        && v.getNumChildren() == 2
                        && v[0] == v[1]
                        && v[0].isVar())
            })
            .cloned()
            .collect();
        if vs_invalid.len() > 1 {
            nm.mkNode(Kind::ADD, &vs_invalid);
        }
        false
    }

    fn simpleCheckModelMsum(&self, msum: &BTreeMap<Node, Node>, pol: bool) -> bool {
        let nm = self.base.nodeManager();
        let mut sum_bound: Vec<Node> = Vec::new();
        for (v, c) in msum {
            if v.isNull() {
                sum_bound.push(if c.isNull() {
                    self.d_one.clone()
                } else {
                    c.clone()
                });
            } else {
                // eikon: cvc5 bounds each factor of v by its model bound,
                // and fails on the first factor without one; there are none
                // (see the header).
                let vc = if v.getKind() == Kind::NONLINEAR_MULT {
                    Node::from(&v[0])
                } else {
                    v.clone()
                };
                DebugUnhandled!("A variable {} has no model bound", vc.toString());
                return false;
            }
        }
        // if the exact bound was computed via simple analysis above
        // make the bound
        let bound = if sum_bound.len() > 1 {
            nm.mkNode(Kind::ADD, &sum_bound)
        } else if sum_bound.len() == 1 {
            sum_bound[0].clone()
        } else {
            self.d_zero.clone()
        };
        // make the comparison
        let mut comp = nm.mkNode(Kind::GEQ, (&bound, &self.d_zero));
        if !pol {
            comp = comp.negate();
        }
        comp = self.base.rewrite(&TNode::from(&comp));
        Assert!(comp.isConst());
        comp == self.d_true
    }

    //---------------------------end check model
}
