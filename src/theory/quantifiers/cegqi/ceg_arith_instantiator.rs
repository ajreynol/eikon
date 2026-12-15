//! Port of src/theory/quantifiers/cegqi/ceg_arith_instantiator.{h,cpp}.
//!
//! Arithmetic instantiator for counterexample-guided instantiation.
//!
//! eikon: an Instantiator (see instantiator.rs); the current bounds, which
//! `reset` and `processAssertion` change, are in `RefCell`s, and
//! `processAssertions` reads a copy of them. The cache of virtual terms,
//! which the term registry owns, is shared (`Rc`).
//!
//! Left out, for option values that safe mode never has (all are expert,
//! and cvc5 sets them, if at all, only to their defaults): instantiating
//! with infinity when a variable has no bound (`--cegqi-inf-int`,
//! `--cegqi-inf-real`), choosing the side with fewer bounds first
//! (`--cegqi-min-bounds`), trying more than one instantiation
//! (`--cegqi-multi-inst`), and rounding up integer division for lower
//! bounds (`--cegqi-round-up-lia`). `--cegqi-midpoint` and `--cegqi-nopt`
//! are on. Left out, as nothing reads it (docs/cvc5-changes.md, "Code that
//! nothing reaches"): `d_mbp_lit`, the source literal of each bound.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::AssertEqual;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_utilities as arith;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::*;
use crate::theory::quantifiers::cegqi::instantiator::{Instantiator, Instantiator_data};
use crate::theory::quantifiers::cegqi::vts_term_cache::VtsTermCache;
use crate::util::integer::Integer;
use crate::util::random::Random;
use crate::util::rational::Rational;

/// Arithmetic instantiator
///
/// This implements a selection function for arithmetic, which is based on
/// variants of:
/// - Loos/Weispfenning's method (virtual term substitution) for linear real
///    arithmetic,
/// - Ferrante/Rackoff's method (interior points) for linear real arithmetic,
/// - Cooper's method for linear arithmetic.
/// For details, see Reynolds et al, "Solving Linear Arithmetic Using
/// Counterexample-Guided Instantiation", FMSD 2017.
///
/// This class contains all necessary information for instantiating a single
/// real or integer typed variable of a single quantified formula.
pub struct ArithInstantiator {
    base: Instantiator_data,
    /// pointer to the virtual term substitution term cache class
    d_vtc: Rc<VtsTermCache>,
    /// zero/one
    d_zero: Node,
    d_one: Node,
    //--------------------------------------current bounds
    /// Virtual term symbols (vts), where 0: infinity, 1: delta.
    d_vts_sym: RefCell<[Node; 2]>,
    /// Current 0:lower, 1:upper bounds for the variable to instantiate
    d_mbp_bounds: RefCell<[Vec<Node>; 2]>,
    /// Coefficients for the lower/upper bounds for the variable to instantiate
    d_mbp_coeff: RefCell<[Vec<Node>; 2]>,
    /// Coefficients for virtual terms for each bound.
    d_mbp_vts_coeff: RefCell<[[Vec<Node>; 2]; 2]>,
    //--------------------------------------end current bounds
}

impl ArithInstantiator {
    pub fn new(env: &Rc<Env>, tn: &TypeNode, vtc: &Rc<VtsTermCache>) -> Self {
        let d_zero = NodeManager::mkConstRealOrInt_type(tn, &Rational::from(0));
        let d_one = NodeManager::mkConstRealOrInt_type(tn, &Rational::from(1));
        Self {
            base: Instantiator_data::new(env, tn),
            d_vtc: vtc.clone(),
            d_zero,
            d_one,
            d_vts_sym: RefCell::new([Node::null(), Node::null()]),
            d_mbp_bounds: RefCell::new([Vec::new(), Vec::new()]),
            d_mbp_coeff: RefCell::new([Vec::new(), Vec::new()]),
            d_mbp_vts_coeff: RefCell::new([[Vec::new(), Vec::new()], [Vec::new(), Vec::new()]]),
        }
    }

    fn d_type(&self) -> &TypeNode {
        &self.base.d_type
    }

    fn nodeManager(&self) -> Rc<NodeManager> {
        self.base.base.nodeManager()
    }

    fn rewrite(&self, n: &Node) -> Node {
        self.base.base.rewrite(&TNode::from(n))
    }

    /// solve arith
    ///
    /// Given variable to instantiate pv, this isolates the atom into solved
    /// form:
    ///    veq_c * pv <> val + vts_coeff_delta * delta + vts_coeff_inf * inf
    /// where we ensure val has Int type if pv has Int type, and val does not
    /// contain vts symbols.
    ///
    /// It returns a CegTermType:
    ///   CEG_TT_INVALID if it was not possible to put atom into a solved form,
    ///   CEG_TT_LOWER if <> in the above equation is >=,
    ///   CEG_TT_UPPER if <> in the above equation is <=, or
    ///   CEG_TT_EQUAL if <> in the above equation is =.
    fn solve_arith(
        &self,
        ci: &CegInstantiator,
        pv: &Node,
        atom: &Node,
        veq_c: &mut Node,
        val: &mut Node,
        vts_coeff_inf: &mut Node,
        vts_coeff_delta: &mut Node,
    ) -> CegTermType {
        let nm = self.nodeManager();
        let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
        if !ArithMSum::getMonomialSumLit(atom, &mut msum) {
            return CEG_TT_INVALID;
        }
        let pvtn = pv.getType(None);
        // remove vts symbols from polynomial
        let mut vts_coeff: [Node; 2] = [Node::null(), Node::null()];
        let vts_sym = self.d_vts_sym.borrow().clone();
        for t in 0..2 {
            if !vts_sym[t].isNull() {
                if let Some(c) = msum.get(&vts_sym[t]).cloned() {
                    vts_coeff[t] = c;
                    if vts_coeff[t].isNull() {
                        vts_coeff[t] =
                            NodeManager::mkConstRealOrInt_type(self.d_type(), &Rational::from(1));
                    }
                    // negate if coefficient on variable is positive
                    if let Some(itv) = msum.get(pv).cloned() {
                        // multiply by the coefficient we will isolate for
                        if itv.isNull() {
                            vts_coeff[t] = self.negate(&vts_coeff[t]);
                        } else if !pvtn.isInteger() {
                            vts_coeff[t] = nm.mkNode(
                                Kind::MULT,
                                (
                                    &nm.mkConstReal(
                                        &(Rational::from(-1) / &*itv.getConst::<Rational>()),
                                    ),
                                    &vts_coeff[t],
                                ),
                            );
                            vts_coeff[t] = self.rewrite(&vts_coeff[t]);
                        } else if itv.getConst::<Rational>().sgn() == 1 {
                            vts_coeff[t] = self.negate(&vts_coeff[t]);
                        }
                    }
                    msum.remove(&vts_sym[t]);
                }
            }
        }

        let mut ires = ArithMSum::isolate(pv, &msum, veq_c, val, atom.getKind());
        if ires == 0 {
            return CEG_TT_INVALID;
        }
        // when not pure LIA/LRA, we must check whether the lhs contains pv
        if expr::hasSubterm(&TNode::from(&*val), &TNode::from(pv), None) {
            return CEG_TT_INVALID;
        }
        // if its type is integer but the substitution is not integer
        let vval = self.mkVtsSum(val, &vts_coeff[0], &vts_coeff[1]);
        if pvtn.isInteger()
            && ((!veq_c.isNull() && !veq_c.getType(None).isInteger())
                || !vval.getType(None).isInteger())
        {
            // redo, split integer/non-integer parts
            let mut useCoeff = false;
            let mut coeff = Integer::from(1);
            for (k, c) in msum.iter() {
                if k.isNull() || k.getType(None).isInteger() {
                    if !c.isNull() {
                        coeff = coeff.lcm(&c.getConst::<Rational>().getDenominator());
                        useCoeff = true;
                    }
                }
            }
            // multiply everything by this coefficient
            let rcoeff = nm.mkConstInt(&Rational::from(coeff));
            let mut real_part: Vec<Node> = Vec::new();
            let keys: Vec<Node> = msum.keys().cloned().collect();
            for k in &keys {
                if useCoeff {
                    let c = msum[k].clone();
                    if c.isNull() {
                        msum.insert(k.clone(), rcoeff.clone());
                    } else {
                        let r = self.rewrite(&nm.mkNode(Kind::MULT, (&c, &rcoeff)));
                        msum.insert(k.clone(), r);
                    }
                }
                if !k.isNull() && !k.getType(None).isInteger() {
                    let c = msum[k].clone();
                    real_part.push(if c.isNull() {
                        k.clone()
                    } else {
                        nm.mkNode(Kind::MULT, (&c, k))
                    });
                }
            }
            // remove delta
            vts_coeff[1] = Node::null();
            // multiply inf
            if !vts_coeff[0].isNull() {
                vts_coeff[0] = self.rewrite(&nm.mkNode(Kind::MULT, (&rcoeff, &vts_coeff[0])));
            }
            let realPart = if real_part.is_empty() {
                self.d_zero.clone()
            } else if real_part.len() == 1 {
                real_part[0].clone()
            } else {
                nm.mkNode(Kind::ADD, &real_part)
            };
            Assert!(ci.isEligibleForInstantiation(&realPart));
            // re-isolate
            *veq_c = Node::null();
            ires = ArithMSum::isolate(pv, &msum, veq_c, val, atom.getKind());
            if ires != 0 {
                let mpv = msum.get(pv).cloned().unwrap_or_default();
                let ires_use = if mpv.isNull() || mpv.getConst::<Rational>().sgn() == 1 {
                    1
                } else {
                    -1
                };
                let inner = nm.mkNode(
                    if ires_use == -1 { Kind::SUB } else { Kind::ADD },
                    (&*val, &realPart),
                );
                let toint = nm.mkNode(Kind::TO_INTEGER, &realPart);
                let outer = nm.mkNode(
                    if ires_use == -1 { Kind::ADD } else { Kind::SUB },
                    (&inner, &toint),
                );
                *val = nm.mkNode(Kind::TO_INTEGER, &outer);
                *val = self.rewrite(val);
                // could round up for upper bounds here
                Assert!(val.getType(None).isInteger());
            } else {
                return CEG_TT_INVALID;
            }
        }
        *vts_coeff_inf = vts_coeff[0].clone();
        *vts_coeff_delta = vts_coeff[1].clone();
        if !pv.getType(None).isInteger() && val.getType(None).isInteger() {
            *val = nm.mkNode(Kind::TO_REAL, &*val);
        }
        AssertEqual!(pv.getType(None), val.getType(None));
        Assert!(ires != 0);
        if atom.getKind() == Kind::EQUAL {
            return CEG_TT_EQUAL;
        }
        if ires == 1 {
            CEG_TT_UPPER
        } else {
            CEG_TT_LOWER
        }
    }

    /// get model based projection value
    ///
    /// Given a implied (non-strict) bound:
    ///   c*e <=/>= t + inf_coeff*INF + delta_coeff*DELTA
    /// this method returns ret, the minimal (resp. maximal) term such that:
    ///   c*ret <> t + inf_coeff*INF + delta_coeff*DELTA
    /// is satisfied in the current model M, and such that the divisibilty
    /// constraint is also satisfied:
    ///   ret^M mod c*theta = (c*e)^M mod c*theta
    /// where the input theta is a constant (which is assumed to be 1 if
    /// null). The values of me and mt are the current model values of e and t
    /// respectively.
    ///
    /// For example, if e has Real type and:
    ///   isLower = false, e^M = 0, t^M = 2, inf_coeff = 0, delta_coeff = 2
    /// Then, this function returns t+2*delta.
    ///
    /// For example, if e has Int type and:
    ///   isLower = true, e^M = 4, t^M = 2, theta = 3
    /// Then, this function returns t+2, noting that (t+2)^M mod 3 = e^M mod 3
    /// = 2.
    ///
    /// For example, if e has Int type and:
    ///   isLower = false, e^M = 1, t^M = 5, theta = 3
    /// Then, this function returns t-1, noting that (t-1)^M mod 3 = e^M mod 3
    /// = 1.
    ///
    /// The value that is added or substracted from t in the return value when
    /// e is an integer is the value of "rho" from Figure 6 of Reynolds et al,
    /// "Solving Linear Arithmetic Using Counterexample-Guided Instantiation",
    /// FMSD 2017.
    #[allow(clippy::too_many_arguments)]
    fn getModelBasedProjectionValue(
        &self,
        _ci: &CegInstantiator,
        e: &Node,
        t: &Node,
        isLower: bool,
        c: &Node,
        me: &Node,
        mt: &Node,
        theta: &Node,
        inf_coeff: &Node,
        delta_coeff: &Node,
    ) -> Node {
        let nm = self.nodeManager();
        let mut val = t.clone();
        Assert!(!e.getType(None).isInteger() || t.getType(None).isInteger());
        Assert!(!e.getType(None).isInteger() || mt.getType(None).isInteger());
        // add rho value
        // get the value of c*e
        let mut ceValue = me.clone();
        let mut new_theta = theta.clone();
        if !c.isNull() {
            Assert!(c.getType(None).isInteger());
            ceValue = nm.mkNode(Kind::MULT, (&ceValue, c));
            ceValue = self.rewrite(&ceValue);
            if new_theta.isNull() {
                new_theta = c.clone();
            } else {
                new_theta = nm.mkNode(Kind::MULT, (&new_theta, c));
                new_theta = self.rewrite(&new_theta);
            }
        }
        if !new_theta.isNull() && e.getType(None).isInteger() {
            let mut rho = if isLower {
                nm.mkNode(Kind::SUB, (&ceValue, mt))
            } else {
                nm.mkNode(Kind::SUB, (mt, &ceValue))
            };
            rho = self.rewrite(&rho);
            rho = nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&rho, &new_theta));
            rho = self.rewrite(&rho);
            let rk = if isLower { Kind::ADD } else { Kind::SUB };
            val = nm.mkNode(rk, (&val, &rho));
            val = self.rewrite(&val);
        }
        self.mkVtsSum(&val, inf_coeff, delta_coeff)
    }

    /// Return the rewritten form of the negation of t
    fn negate(&self, t: &Node) -> Node {
        let nm = self.nodeManager();
        self.rewrite(&nm.mkNode(
            Kind::MULT,
            (
                &NodeManager::mkConstRealOrInt_type(&t.getType(None), &Rational::from(-1)),
                t,
            ),
        ))
    }

    /// Make the node from base value, with infinity and delta coefficients.
    fn mkVtsSum(&self, val: &Node, inf_coeff: &Node, delta_coeff: &Node) -> Node {
        let nm = self.nodeManager();
        let mut vval = val.clone();
        if !inf_coeff.isNull() {
            let inf = self.d_vts_sym.borrow()[0].clone();
            Assert!(!inf.isNull());
            vval = nm.mkNode(
                Kind::ADD,
                (&vval, &nm.mkNode(Kind::MULT, (inf_coeff, &inf))),
            );
        }
        if !delta_coeff.isNull() {
            // create delta here if necessary
            let delta = self.d_vtc.getVtsDelta(Some(false), Some(true));
            vval = nm.mkNode(
                Kind::ADD,
                (&vval, &nm.mkNode(Kind::MULT, (delta_coeff, &delta))),
            );
        }
        self.rewrite(&vval)
    }
}

impl Instantiator for ArithInstantiator {
    fn Instantiator_data(&self) -> &Instantiator_data {
        &self.base
    }

    /// reset
    fn reset(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        pv: &Node,
        _effort: CegInstEffort,
    ) {
        Assert!(pv.getType(None) == *self.d_type());
        {
            let mut vts = self.d_vts_sym.borrow_mut();
            vts[0] = self
                .d_vtc
                .getVtsInfinity(self.d_type(), Some(false), Some(false));
            vts[1] = self.d_vtc.getVtsDelta(Some(false), Some(false));
        }
        for i in 0..2 {
            self.d_mbp_bounds.borrow_mut()[i].clear();
            self.d_mbp_coeff.borrow_mut()[i].clear();
            for j in 0..2 {
                self.d_mbp_vts_coeff.borrow_mut()[i][j].clear();
            }
        }
    }

    /// this instantiator processes equalities
    fn hasProcessEquality(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        true
    }

    /// Process the equality term[0]=term[1]. If this equality is equivalent
    /// to one of the form c * pv = t, then we add the substitution c * pv ->
    /// t to sf and recurse.
    fn processEquality(
        &self,
        ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        term_props: &mut Vec<TermProperties>,
        terms: &mut Vec<Node>,
        _effort: CegInstEffort,
    ) -> bool {
        let nm = self.nodeManager();
        let mut eq_lhs = terms[0].clone();
        let mut eq_rhs = terms[1].clone();
        let lhs_coeff = term_props[0].d_coeff.clone();
        let rhs_coeff = term_props[1].d_coeff.clone();
        // make the same coefficient
        if rhs_coeff != lhs_coeff {
            if !rhs_coeff.isNull() {
                eq_lhs = nm.mkNode(Kind::MULT, (&rhs_coeff, &eq_lhs));
            }
            if !lhs_coeff.isNull() {
                eq_rhs = nm.mkNode(Kind::MULT, (&lhs_coeff, &eq_rhs));
            }
        }
        let mut eq = arith::mkEquality(&eq_lhs, &eq_rhs);
        eq = self.rewrite(&eq);
        let mut val = Node::null();
        let mut pv_prop = TermProperties::new();
        let mut vts_coeff_inf = Node::null();
        let mut vts_coeff_delta = Node::null();
        // isolate pv in the equality
        let ires = self.solve_arith(
            ci,
            pv,
            &eq,
            &mut pv_prop.d_coeff,
            &mut val,
            &mut vts_coeff_inf,
            &mut vts_coeff_delta,
        );
        if ires != CEG_TT_INVALID {
            pv_prop.d_type = CEG_TT_EQUAL;
            if ci.constructInstantiationInc(pv, &val, &mut pv_prop, sf, None) {
                return true;
            }
        }
        false
    }

    /// this instantiator processes assertions
    fn hasProcessAssertion(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        effort: CegInstEffort,
    ) -> bool {
        effort != CEG_INST_EFFORT_FULL
    }

    /// this instantiator processes literals lit of kinds EQUAL and GEQ
    fn hasProcessAssertion_lit(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        lit: &Node,
        _effort: CegInstEffort,
    ) -> Node {
        let atom = if lit.getKind() == Kind::NOT {
            Node::from(&lit[0])
        } else {
            lit.clone()
        };
        // arithmetic inequalities and disequalities
        if atom.getKind() == Kind::GEQ
            || (atom.getKind() == Kind::EQUAL && atom[0].getType(None).isRealOrInt())
        {
            return lit.clone();
        }
        Node::null()
    }

    /// process assertion lit
    ///
    /// If lit can be turned into a bound of the form c * pv <> t, then we
    /// store information about this bound (see d_mbp_bounds).
    ///
    /// If cbqiModel is false (not the default), we recursively try adding the
    /// substitution { c * pv -> t } to sf and recursing.
    fn processAssertion(
        &self,
        ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        pv: &Node,
        lit: &Node,
        _alit: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        let nm = self.nodeManager();
        let atom = if lit.getKind() == Kind::NOT {
            Node::from(&lit[0])
        } else {
            lit.clone()
        };
        let pol = lit.getKind() != Kind::NOT;
        // arithmetic inequalities and disequalities
        Assert!(
            atom.getKind() == Kind::GEQ
                || (atom.getKind() == Kind::EQUAL && atom[0].getType(None).isRealOrInt())
        );
        // get model value for pv
        let pv_value = ci.getModelValue(pv);
        // cannot contain infinity?
        let mut vts_coeff_inf = Node::null();
        let mut vts_coeff_delta = Node::null();
        let mut val = Node::null();
        let mut pv_prop = TermProperties::new();
        // isolate pv in the inequality
        let ires = self.solve_arith(
            ci,
            pv,
            &atom,
            &mut pv_prop.d_coeff,
            &mut val,
            &mut vts_coeff_inf,
            &mut vts_coeff_delta,
        );
        if ires == CEG_TT_INVALID {
            return false;
        }
        // compute how many bounds we will consider
        let mut rmax = 1;
        if atom.getKind() == Kind::EQUAL && pol {
            rmax = 2;
        }
        for r in 0..rmax {
            let mut uires = ires;
            let mut uval = val.clone();
            if atom.getKind() == Kind::GEQ {
                // push negation downwards
                if !pol {
                    uires = mkNegateCTT(ires);
                    if self.d_type().isInteger() {
                        uval = nm.mkNode(
                            Kind::ADD,
                            (
                                &val,
                                &nm.mkConstInt(&Rational::from(if isUpperBoundCTT(uires) {
                                    1
                                } else {
                                    -1
                                })),
                            ),
                        );
                        uval = self.rewrite(&uval);
                    } else {
                        Assert!(self.d_type().isReal());
                        // now is strict inequality
                        uires = mkStrictCTT(uires);
                    }
                }
            } else if pol {
                // equalities are both non-strict upper and lower bounds
                uires = if r == 0 { CEG_TT_UPPER } else { CEG_TT_LOWER };
            } else {
                // disequalities are either strict upper or lower bounds
                let is_upper: bool;
                // disequality is a disjunction : only consider the bound in the
                // direction of the model
                // first check if there is an infinity...
                if !vts_coeff_inf.isNull() {
                    // coefficient or val won't make a difference, just compare with zero
                    Assert!(vts_coeff_inf.isConst());
                    is_upper = vts_coeff_inf.getConst::<Rational>().sgn() == 1;
                } else {
                    let rhs_value = ci.getModelValue(&val);
                    let mut lhs_value = pv_prop.getModifiedTerm(&pv_value);
                    if !pv_prop.isBasic() {
                        lhs_value = pv_prop.getModifiedTerm(&pv_value);
                        lhs_value = self.rewrite(&lhs_value);
                    }
                    // it generally should be the case that lhs_value!=rhs_value
                    // however, this assertion is violated e.g. if non-linear is
                    // enabled since the quantifier-free arithmetic solver may pass
                    // full effort with no lemmas even when we are not guaranteed to
                    // have a model. By convention, we use GEQ to compare the values
                    // here. It also may be the case that cmp is non-constant, in
                    // the case where lhs or rhs contains a transcendental function.
                    // We consider the bound to be an upper bound in this case.
                    let mut cmp = nm.mkNode(Kind::GEQ, (&lhs_value, &rhs_value));
                    cmp = self.rewrite(&cmp);
                    is_upper = !cmp.isConst() || !*cmp.getConst::<bool>();
                }
                Assert!(atom.getKind() == Kind::EQUAL && !pol);
                if self.d_type().isInteger() {
                    uires = if is_upper { CEG_TT_LOWER } else { CEG_TT_UPPER };
                    uval = nm.mkNode(
                        Kind::ADD,
                        (
                            &val,
                            &nm.mkConstInt(&Rational::from(if isUpperBoundCTT(uires) {
                                1
                            } else {
                                -1
                            })),
                        ),
                    );
                    uval = self.rewrite(&uval);
                } else {
                    Assert!(self.d_type().isReal());
                    uires = if is_upper {
                        CEG_TT_LOWER_STRICT
                    } else {
                        CEG_TT_UPPER_STRICT
                    };
                }
            }
            // take into account delta
            if uires == CEG_TT_UPPER_STRICT || uires == CEG_TT_LOWER_STRICT {
                let delta_coeff = NodeManager::mkConstRealOrInt_type(
                    self.d_type(),
                    &Rational::from(if isUpperBoundCTT(uires) { 1 } else { -1 }),
                );
                if vts_coeff_delta.isNull() {
                    vts_coeff_delta = delta_coeff;
                } else {
                    vts_coeff_delta = nm.mkNode(Kind::ADD, (&vts_coeff_delta, &delta_coeff));
                    vts_coeff_delta = self.rewrite(&vts_coeff_delta);
                }
            }
            // just store bounds, will choose based on tighest bound
            let index = if isUpperBoundCTT(uires) { 0 } else { 1 };
            self.d_mbp_bounds.borrow_mut()[index].push(uval);
            self.d_mbp_coeff.borrow_mut()[index].push(pv_prop.d_coeff.clone());
            for t in 0..2 {
                self.d_mbp_vts_coeff.borrow_mut()[index][t].push(if t == 0 {
                    vts_coeff_inf.clone()
                } else {
                    vts_coeff_delta.clone()
                });
            }
        }
        false
    }

    /// process assertions
    ///
    /// This is called after processAssertion has been called on all current
    /// bounds for pv. This method selects the "best" bound of those we have
    /// seen, which can be one of the following:
    /// - Maximal lower bound,
    /// - Minimal upper bound,
    /// - Midpoint of maximal lower and minimal upper bounds, [if pv is not
    ///   Int, and --cbqi-midpoint]
    /// - (+-) Infinity, [if no upper (resp. lower) bounds, and
    ///   --cbqi-use-vts-inf]
    /// - Zero, [if no bounds]
    /// - Non-optimal bounds. [if the above bounds fail, and --cbqi-nopt]
    fn processAssertions(
        &self,
        ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        let nm = self.nodeManager();
        // eikon: --cegqi-inf-int, --cegqi-inf-real and --cegqi-min-bounds are
        // off (see the header).
        let upper_first = Random::getRandom().pickWithProb(0.5);
        let mbp_bounds = self.d_mbp_bounds.borrow().clone();
        let mbp_coeff = self.d_mbp_coeff.borrow().clone();
        let mbp_vts_coeff = self.d_mbp_vts_coeff.borrow().clone();
        let mut best_used: [i32; 2] = [-1, -1];
        let mut t_values: [Vec<Node>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let pv_value = ci.getModelValue(pv);
        // try optimal bounds
        for r in 0..2 {
            let rr: usize = if upper_first { 1 - r } else { r };
            best_used[rr] = -1;
            if mbp_bounds[rr].is_empty() {
                // eikon: no infinity (see the header).
            } else {
                let mut best: i32 = -1;
                let mut best_bound_value: [Node; 3] = [Node::null(), Node::null(), Node::null()];
                for j in 0..mbp_bounds[rr].len() {
                    let mut value: [Node; 3] = [Node::null(), Node::null(), Node::null()];
                    t_values[rr].push(Node::null());
                    // check if it is better than the current best bound :
                    // lexicographic order infinite/finite/infinitesimal parts
                    let mut new_best_set = false;
                    let mut new_best = true;
                    for t in 0..3 {
                        // get the value
                        if t == 0 {
                            value[0] = mbp_vts_coeff[rr][0][j].clone();
                            if value[0].isNull() {
                                value[0] = self.d_zero.clone();
                            }
                        } else if t == 1 {
                            let t_value = ci.getModelValue(&mbp_bounds[rr][j]);
                            t_values[rr][j] = t_value.clone();
                            value[1] = t_value;
                        } else {
                            value[2] = mbp_vts_coeff[rr][1][j].clone();
                            if value[2].isNull() {
                                value[2] = self.d_zero.clone();
                            }
                        }
                        // multiply by coefficient
                        if value[t] != self.d_zero && !mbp_coeff[rr][j].isNull() {
                            Assert!(mbp_coeff[rr][j].isConst());
                            value[t] = nm.mkNode(
                                Kind::MULT,
                                (
                                    &nm.mkConstReal(
                                        &(Rational::from(1)
                                            / &*mbp_coeff[rr][j].getConst::<Rational>()),
                                    ),
                                    &nm.mkNode(Kind::TO_REAL, &value[t]),
                                ),
                            );
                            value[t] = self.rewrite(&value[t]);
                        }
                        // check if new best, if we have not already set it.
                        if best != -1 && !new_best_set {
                            Assert!(!value[t].isNull() && !best_bound_value[t].isNull());
                            if value[t] != best_bound_value[t] {
                                // Should be comparing two constant values which should
                                // rewrite to a constant. If a step failed, we assume
                                // that this is not the new best bound. We might not be
                                // comparing constant values (for instance if
                                // transcendental functions are involved), in which case
                                // we do not update the best bound value.
                                if !value[t].isConst() || !best_bound_value[t].isConst() {
                                    new_best = false;
                                    break;
                                }
                                let rt = value[t].getConst::<Rational>();
                                let brt = best_bound_value[t].getConst::<Rational>();
                                let cmp = if rr == 0 { *rt >= *brt } else { *rt <= *brt };
                                if !cmp {
                                    new_best = false;
                                    break;
                                }
                                // indicate that the value of new_best is now
                                // established.
                                new_best_set = true;
                            }
                        }
                    }
                    if new_best {
                        for t in 0..3 {
                            best_bound_value[t] = value[t].clone();
                        }
                        best = j as i32;
                    }
                }
                if best != -1 {
                    let b = best as usize;
                    best_used[rr] = best;
                    // if using cbqiMidpoint, only add the instance based on one
                    // bound if the bound is non-strict
                    // eikon: --cegqi-midpoint is on (see the header).
                    if self.d_type().isInteger() || mbp_vts_coeff[rr][1][b].isNull() {
                        let mut val = mbp_bounds[rr][b].clone();
                        val = self.getModelBasedProjectionValue(
                            ci,
                            pv,
                            &val,
                            rr == 0,
                            &mbp_coeff[rr][b],
                            &pv_value,
                            &t_values[rr][b],
                            &sf.getTheta(),
                            &mbp_vts_coeff[rr][0][b],
                            &mbp_vts_coeff[rr][1][b],
                        );
                        if !val.isNull() {
                            let mut pv_prop_bound = TermProperties::new();
                            pv_prop_bound.d_coeff = mbp_coeff[rr][b].clone();
                            pv_prop_bound.d_type =
                                if rr == 0 { CEG_TT_UPPER } else { CEG_TT_LOWER };
                            // eikon: --cegqi-multi-inst is off (see the header).
                            return ci.constructInstantiationInc(
                                pv,
                                &val,
                                &mut pv_prop_bound,
                                sf,
                                None,
                            );
                        }
                    }
                }
            }
        }
        // if not using infinity, use model value of zero
        if mbp_bounds[0].is_empty() && mbp_bounds[1].is_empty() {
            let mut val = self.d_zero.clone();
            let mut pv_prop_zero = TermProperties::new();
            val = self.getModelBasedProjectionValue(
                ci,
                pv,
                &val,
                true,
                &pv_prop_zero.d_coeff.clone(),
                &pv_value,
                &self.d_zero,
                &sf.getTheta(),
                &Node::null(),
                &Node::null(),
            );
            if !val.isNull() {
                // eikon: --cegqi-multi-inst is off (see the header).
                return ci.constructInstantiationInc(pv, &val, &mut pv_prop_zero, sf, None);
            }
        }
        // eikon: --cegqi-midpoint is on (see the header).
        if !self.d_type().isInteger() {
            let mut vals: [Node; 2] = [Node::null(), Node::null()];
            let mut bothBounds = true;
            for rr in 0..2 {
                let best = best_used[rr];
                if best == -1 {
                    bothBounds = false;
                } else {
                    let b = best as usize;
                    vals[rr] = mbp_bounds[rr][b].clone();
                    vals[rr] = self.getModelBasedProjectionValue(
                        ci,
                        pv,
                        &vals[rr],
                        rr == 0,
                        &Node::null(),
                        &pv_value,
                        &t_values[rr][b],
                        &sf.getTheta(),
                        &mbp_vts_coeff[rr][0][b],
                        &Node::null(),
                    );
                }
            }
            let mut val = Node::null();
            if bothBounds {
                Assert!(!vals[0].isNull() && !vals[1].isNull());
                if vals[0] == vals[1] {
                    val = vals[0].clone();
                } else {
                    val = nm.mkNode(
                        Kind::MULT,
                        (
                            &nm.mkNode(Kind::ADD, (&vals[0], &vals[1])),
                            &nm.mkConstReal(&(Rational::from(1) / Rational::from(2))),
                        ),
                    );
                    val = self.rewrite(&val);
                }
            } else if !vals[0].isNull() {
                val = nm.mkNode(Kind::ADD, (&vals[0], &self.d_one));
                val = self.rewrite(&val);
            } else if !vals[1].isNull() {
                val = nm.mkNode(Kind::SUB, (&vals[1], &self.d_one));
                val = self.rewrite(&val);
            }
            if !val.isNull() {
                let mut pv_prop_midpoint = TermProperties::new();
                // eikon: --cegqi-multi-inst is off (see the header).
                return ci.constructInstantiationInc(pv, &val, &mut pv_prop_midpoint, sf, None);
            }
        }
        // generally should not make it to this point, unless we are using a
        // non-monotonic selection function

        // eikon: --cegqi-nopt is on (see the header).
        // try non-optimal bounds (heuristic, may help when nested
        // quantification) ?
        for r in 0..2 {
            let rr: usize = if upper_first { 1 - r } else { r };
            for j in 0..mbp_bounds[rr].len() {
                if j as i32 != best_used[rr] && mbp_vts_coeff[rr][1][j].isNull() {
                    let val = self.getModelBasedProjectionValue(
                        ci,
                        pv,
                        &mbp_bounds[rr][j],
                        rr == 0,
                        &mbp_coeff[rr][j],
                        &pv_value,
                        &t_values[rr][j],
                        &sf.getTheta(),
                        &mbp_vts_coeff[rr][0][j],
                        &mbp_vts_coeff[rr][1][j],
                    );
                    if !val.isNull() {
                        let mut pv_prop_nopt_bound = TermProperties::new();
                        pv_prop_nopt_bound.d_coeff = mbp_coeff[rr][j].clone();
                        pv_prop_nopt_bound.d_type =
                            if rr == 0 { CEG_TT_UPPER } else { CEG_TT_LOWER };
                        // eikon: --cegqi-multi-inst is off (see the header).
                        return ci.constructInstantiationInc(
                            pv,
                            &val,
                            &mut pv_prop_nopt_bound,
                            sf,
                            None,
                        );
                    }
                }
            }
        }
        false
    }

    /// This instantiator needs to postprocess variables that have
    /// substitutions with coefficients, i.e. c*x -> t.
    fn needsPostProcessInstantiationForVariable(
        &self,
        _ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        sf.d_non_basic.contains(pv)
    }

    /// post-process instantiation for variable
    ///
    /// If the solved form for integer variable pv is a substitution with
    /// coefficients c*x -> t, this turns its solved form into x -> div(t,c),
    /// where div is integer division.
    fn postProcessInstantiationForVariable(
        &self,
        _ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        Assert!(sf.d_non_basic.contains(pv));
        Assert!(sf.d_vars.contains(pv));
        let index = sf
            .d_vars
            .iter()
            .position(|v| v == pv)
            .expect("the variable in the solved form");
        Assert!(!sf.d_props[index].isBasic());
        let eq_lhs = sf.d_props[index].getModifiedTerm(&sf.d_vars[index]);
        Assert!(sf.d_vars[index].getType(None).isInteger());
        // must ensure that divisibility constraints are met
        // solve updated rewritten equality for vars[index], if coefficient is
        // one, then we are successful
        let eq_rhs = sf.d_subs[index].clone();
        let mut eq = arith::mkEquality(&eq_lhs, &eq_rhs);
        eq = self.rewrite(&eq);
        let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
        if !ArithMSum::getMonomialSumLit(&eq, &mut msum) {
            return false;
        }
        let mut veq = Node::null();
        if ArithMSum::isolate_literal(&sf.d_vars[index], &msum, &mut veq, Kind::EQUAL, Some(true))
            == 0
        {
            return false;
        }
        let mut veq_c = Node::null();
        if veq[0] != sf.d_vars[index] {
            let mut veq_v = Node::null();
            if ArithMSum::getMonomial(&Node::from(&veq[0]), &mut veq_c, &mut veq_v) {
                Assert!(veq_v == sf.d_vars[index]);
            }
        }
        sf.d_subs[index] = Node::from(&veq[1]);
        if !veq_c.isNull() {
            let nm = self.nodeManager();
            sf.d_subs[index] = nm.mkNode(Kind::INTS_DIVISION_TOTAL, (&veq[1], &veq_c));
            // eikon: --cegqi-round-up-lia is off (see the header).
        }
        true
    }

    fn identify(&self) -> String {
        "Arith".to_string()
    }
}
