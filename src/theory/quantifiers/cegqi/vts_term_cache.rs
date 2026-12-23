//! Port of src/theory/quantifiers/cegqi/vts_term_cache.{h,cpp}.
//!
//! Virtual term substitution term cache.
//!
//! The members that cvc5 assigns in non-`const` methods are in `Cell`s and
//! `RefCell`s. The overload of `containsVtsTerm` for a vector is
//! `containsVtsTerm_vec`. The tracing of the monomial sum is not ported.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::SkolemId;
use crate::attribute;
use crate::expr::kind::Kind;
use crate::expr::metakind::MetaKind;
use crate::expr::node::Node;
use crate::expr::node_algorithm::{hasSubterm, hasSubterm_nodes};
use crate::expr::node_manager::NodeManager;
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::util::rational::Rational;

/// Attribute to mark Skolems as virtual terms
pub struct VirtualTermSkolemAttributeId;
attribute!(pub VirtualTermSkolemAttribute = Attribute<VirtualTermSkolemAttributeId, bool>);

/// Virtual term substitution term cache
/// This class stores skolems corresponding to virtual terms (e.g. delta and
/// infinity) and has methods for performing virtual term substitution.
/// In detail, there are three kinds of virtual terms:
/// (1) delta, of Real type, representing a infinitesimally small real value,
/// (2) infinity, of Real type, representing an infinitely large real value,
/// (3) infinity, of Int type, representing an infinitely large integer value.
/// For each of the above three virtual terms, we have 2 variants.
/// The first variant we simply call "virtual terms". These terms are intended
/// to never appear in assertions and are simply used by algorithms e.g. CEGQI
/// for specifying instantiations. They are eliminated by the standard rules
/// of virtual term substitution, e.g.:
///   t < s + delta ---> t <=s
///   t <= s + delta ---> t <= s
///   t < s - delta ----> t < s
///   t <= s - delta -----> t < s
///   t <= s + inf ----> true
///   t <= s - inf ----> false
/// The second variant we call "free virtual terms". These terms are intended
/// to appear in assertions and are constrained to have the semantics of the
/// above virtual terms, e.g.:
///   0 < delta_free
///   forall x. x < inf_free
/// We use free virtual terms for some instantiation strategies, e.g. those
/// that combine instantiating quantified formulas with nested quantifiers
/// with terms containing virtual terms.
pub struct VtsTermCache {
    base: EnvObj,
    /// Have we allocated any vts symbol?
    d_hasAllocated: Cell<bool>,
    /// The virtual term substitution delta
    d_vts_delta: RefCell<Node>,
    /// The virtual term substitution "free delta"
    d_vts_delta_free: RefCell<Node>,
    /// The virtual term substitution infinities for int/real types
    d_vts_inf: RefCell<BTreeMap<TypeNode, Node>>,
    /// The virtual term substitution "free infinities" for int/real types
    d_vts_inf_free: RefCell<BTreeMap<TypeNode, Node>>,
}

impl VtsTermCache {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_hasAllocated: Cell::new(false),
            d_vts_delta: RefCell::new(Node::null()),
            d_vts_delta_free: RefCell::new(Node::null()),
            d_vts_inf: RefCell::new(BTreeMap::new()),
            d_vts_inf_free: RefCell::new(BTreeMap::new()),
        }
    }

    /// Have we allocated any VTS symbol? This impacts quantifier
    /// instantiation. In particular we use virtual term substitution for all
    /// instantiations when this is true.
    pub fn hasAllocated(&self) -> bool {
        self.d_hasAllocated.get()
    }

    /// Get vts delta. The argument isFree indicates if we are getting the
    /// free variant of delta. If create is false, this method returns
    /// Node::null if the requested delta has not already been created.
    pub fn getVtsDelta(&self, isFree: Option<bool>, create: Option<bool>) -> Node {
        if create.unwrap_or(true) {
            let nm = self.base.nodeManager();
            let sm = nm.getSkolemManager();
            if self.d_vts_delta_free.borrow().isNull() {
                self.d_hasAllocated.set(true);
                *self.d_vts_delta_free.borrow_mut() =
                    sm.mkSkolemFunction(SkolemId::ARITH_VTS_DELTA_FREE, None);
            }
            if self.d_vts_delta.borrow().isNull() {
                self.d_hasAllocated.set(true);
                let d = sm.mkSkolemFunction(SkolemId::ARITH_VTS_DELTA, None);
                // mark as a virtual term
                d.setAttribute(VirtualTermSkolemAttribute, true);
                *self.d_vts_delta.borrow_mut() = d;
            }
        }
        if isFree.unwrap_or(false) {
            self.d_vts_delta_free.borrow().clone()
        } else {
            self.d_vts_delta.borrow().clone()
        }
    }

    /// Get vts infinity of type tn, where tn should be Int or Real.
    /// The argument isFree indicates if we are getting the free variant of
    /// infinity. If create is false, this method returns Node::null if the
    /// requested infinity has not already been created.
    pub fn getVtsInfinity(
        &self,
        tn: &TypeNode,
        isFree: Option<bool>,
        create: Option<bool>,
    ) -> Node {
        Assert!(tn.isRealOrInt());
        if create.unwrap_or(true) {
            let nm = self.base.nodeManager();
            let sm = nm.getSkolemManager();
            let stt = nm.mkConst(&SortToTerm::new(tn));
            let freeNull = self
                .d_vts_inf_free
                .borrow()
                .get(tn)
                .is_none_or(|n| n.isNull());
            if freeNull {
                self.d_hasAllocated.set(true);
                let k = sm.mkSkolemFunction(SkolemId::ARITH_VTS_INFINITY_FREE, Some(&stt));
                self.d_vts_inf_free.borrow_mut().insert(tn.clone(), k);
            }
            let infNull = self.d_vts_inf.borrow().get(tn).is_none_or(|n| n.isNull());
            if infNull {
                self.d_hasAllocated.set(true);
                let k = sm.mkSkolemFunction(SkolemId::ARITH_VTS_INFINITY, Some(&stt));
                // mark as a virtual term
                k.setAttribute(VirtualTermSkolemAttribute, true);
                self.d_vts_inf.borrow_mut().insert(tn.clone(), k);
            }
        }
        // cvc5's operator[] makes an entry for tn
        let map = if isFree.unwrap_or(false) {
            &self.d_vts_inf_free
        } else {
            &self.d_vts_inf
        };
        map.borrow_mut()
            .entry(tn.clone())
            .or_insert_with(Node::null)
            .clone()
    }

    /// Get all vts terms and add them to vector t.
    /// If the argument isFree is true, we return the free variant of all
    /// virtual terms. If create is false, we do not add virtual terms that
    /// have not already been created. If inc_delta is false, we do not include
    /// delta.
    pub fn getVtsTerms(
        &self,
        t: &mut Vec<Node>,
        isFree: Option<bool>,
        create: Option<bool>,
        inc_delta: Option<bool>,
    ) {
        if inc_delta.unwrap_or(true) {
            let delta = self.getVtsDelta(isFree, create);
            if !delta.isNull() {
                t.push(delta);
            }
        }
        let nm = self.base.nodeManager();
        for r in 0..2 {
            let tn = if r == 0 {
                nm.realType()
            } else {
                nm.integerType()
            };
            let inf = self.getVtsInfinity(&tn, isFree, create);
            if !inf.isNull() {
                t.push(inf);
            }
        }
    }

    /// Rewrite virtual terms in node n. This returns the rewritten form of n
    /// after virtual term substitution, which does not contain (non-free)
    /// virtual terms.
    ///
    /// We replace each arithmetic literal containing a virtual term by its
    /// limit, e.g. (>= (+ x delta) 0) becomes (>= x 0). If some occurrence of
    /// a virtual term cannot be eliminated this way, e.g. because it occurs
    /// nonlinearly or beneath a binder, we instead replace all virtual terms
    /// in n by their free variants. Taking the limit of some literals while
    /// replacing virtual terms by their free variants in others is unsound in
    /// general.
    pub fn rewriteVtsSymbols(&self, n: &Node) -> Node {
        let mut ret = self.rewriteVtsSymbolsRec(n);
        if self.containsVtsTerm(&ret, None) {
            // Some occurrence of a virtual term could not be eliminated by
            // taking a limit, e.g. since it occurs nonlinearly or beneath a
            // binder. Taking the limit of the other literals of n while fixing
            // the remaining virtual terms to some value is unsound in general.
            // Instead, we replace all virtual terms in n by their free
            // variants, which is sound since this gives an ordinary instance
            // of the quantified formula.
            ret = self.substituteVtsFreeTerms(n);
        }
        ret
    }

    /// This method returns true iff n contains a virtual term. If isFree is
    /// true, if returns true iff n contains a free virtual term.
    pub fn containsVtsTerm(&self, n: &Node, isFree: Option<bool>) -> bool {
        let mut t: Vec<Node> = Vec::new();
        self.getVtsTerms(&mut t, isFree, Some(false), None);
        hasSubterm_nodes(n, &t, None)
    }

    /// This method returns true iff any term in vector n contains a virtual
    /// term. If isFree is true, if returns true iff any term in vector n
    /// contains a free virtual term.
    pub fn containsVtsTerm_vec(&self, n: &[Node], isFree: Option<bool>) -> bool {
        let mut t: Vec<Node> = Vec::new();
        self.getVtsTerms(&mut t, isFree, Some(false), None);
        if !t.is_empty() {
            for nc in n {
                if hasSubterm_nodes(nc, &t, None) {
                    return true;
                }
            }
        }
        false
    }

    /// This method returns true iff n contains an occurrence of the virtual
    /// term infinity. If isFree is true, if returns true iff n contains the
    /// free virtual term infinity.
    pub fn containsVtsInfinity(&self, n: &Node, isFree: Option<bool>) -> bool {
        let mut t: Vec<Node> = Vec::new();
        self.getVtsTerms(&mut t, isFree, Some(false), Some(false));
        hasSubterm_nodes(n, &t, None)
    }

    /// substitute vts terms with their corresponding vts free terms
    fn substituteVtsFreeTerms(&self, n: &Node) -> Node {
        let mut vars: Vec<Node> = Vec::new();
        self.getVtsTerms(&mut vars, Some(false), Some(false), None);
        let mut vars_free: Vec<Node> = Vec::new();
        self.getVtsTerms(&mut vars_free, Some(true), Some(false), None);
        Assert!(vars.len() == vars_free.len());
        if vars.is_empty() {
            return n.clone();
        }
        n.substitute_iter(&vars, &vars_free, None)
    }

    /// Helper for rewriteVtsSymbols, which replaces the literals of n
    /// containing virtual terms by their limits. If this is not possible for
    /// some literal, e.g. since a virtual term occurs nonlinearly or beneath a
    /// binder, the returned node still contains virtual terms. Such a literal
    /// may still have been rewritten, e.g. a literal containing both the
    /// integer and real infinity is returned after replacing the former by the
    /// latter and rewriting. In this case, rewriteVtsSymbols discards the
    /// returned node and instead replaces all virtual terms in n by their free
    /// variants.
    fn rewriteVtsSymbolsRec(&self, n: &Node) -> Node {
        let nm = self.base.nodeManager();
        let mut n = n.clone();
        if (n.getKind() == Kind::EQUAL && n[0].getType(None).isRealOrInt())
            || n.getKind() == Kind::GEQ
        {
            let mut rew_vts_inf = Node::null();
            let mut rew_delta = false;
            // rewriting infinity always takes precedence over rewriting delta
            for r in 0..2 {
                let tn = if r == 0 {
                    nm.realType()
                } else {
                    nm.integerType()
                };
                let inf = self.getVtsInfinity(&tn, Some(false), Some(false));
                if !inf.isNull() && hasSubterm(&n, &inf, None) {
                    if rew_vts_inf.isNull() {
                        rew_vts_inf = inf;
                    } else {
                        // for mixed int/real with multiple infinities
                        n = n.substitute(&inf, &rew_vts_inf, None);
                        n = self.base.rewrite(&n);
                        // may have cancelled
                        if !hasSubterm(&n, &rew_vts_inf, None) {
                            rew_vts_inf = Node::null();
                        }
                    }
                }
            }
            let d_vts_delta = self.d_vts_delta.borrow().clone();
            if rew_vts_inf.isNull() && !d_vts_delta.isNull() && hasSubterm(&n, &d_vts_delta, None) {
                rew_delta = true;
            }
            if !rew_vts_inf.isNull() || rew_delta {
                let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
                if ArithMSum::getMonomialSumLit(&n, &mut msum) {
                    let vts_sym = if !rew_vts_inf.isNull() {
                        rew_vts_inf.clone()
                    } else {
                        d_vts_delta.clone()
                    };
                    Assert!(!vts_sym.isNull());
                    // We only require the solved form of the vts symbol here,
                    // which is returned by the following method also when an
                    // equivalent literal cannot be constructed, e.g. for
                    // integer infinity in an equality between real terms.
                    let mut veq_c = Node::null();
                    let mut slv = Node::null();
                    let res =
                        ArithMSum::isolate(&vts_sym, &msum, &mut veq_c, &mut slv, n.getKind());
                    if res != 0 {
                        // Ensure the vts symbol has been eliminated. For
                        // infinity, the solved form may contain delta, which is
                        // bounded and hence does not impact the limit.
                        let badSlv = if !rew_vts_inf.isNull() {
                            self.containsVtsInfinity(&slv, None)
                        } else {
                            self.containsVtsTerm(&slv, None)
                        };
                        if badSlv {
                            // handled by the caller
                            return n;
                        }
                        let nlit = if !rew_vts_inf.isNull() {
                            nm.mkConst(&(n.getKind() == Kind::GEQ && res == 1))
                        } else {
                            // delta has real type, hence it has no coefficient
                            Assert!(veq_c.isNull());
                            if n.getKind() == Kind::EQUAL {
                                nm.mkConst(&false)
                            } else {
                                let zero = NodeManager::mkConstRealOrInt_type(
                                    &slv.getType(None),
                                    &Rational::from(0),
                                );
                                if res == 1 {
                                    nm.mkNode(Kind::GEQ, (&zero, &slv))
                                } else {
                                    nm.mkNode(Kind::GT, (&slv, &zero))
                                }
                            }
                        };
                        return nlit;
                    }
                    // handled by the caller
                    return n;
                }
            }
            return n;
        } else if n.isClosure() {
            // We cannot take limits beneath binders, since the limit of a
            // literal depends on the values of the variables it binds. Virtual
            // terms here are handled by the caller.
            return n;
        }
        let mut childChanged = false;
        let mut children: Vec<Node> = Vec::new();
        for nc in &*n {
            let nc = Node::from(nc);
            let nn = self.rewriteVtsSymbolsRec(&nc);
            childChanged = childChanged || nn != nc;
            children.push(nn);
        }
        if childChanged {
            if n.getMetaKind() == MetaKind::PARAMETERIZED {
                children.insert(0, n.getOperator());
            }
            return nm.mkNode(n.getKind(), &children);
        }
        n
    }
}
