//! Port of src/theory/arith/nl/ext/monomial_bounds_check.{h,cpp}: the check
//! for monomial bound inference.
//!
//! The check holds ExtState by `Weak` (cvc5's `ExtState*`) and its maps in
//! cells (docs/porting.md, "Ownership"). Trace output and `debugPrintBound`,
//! which only tracing calls, are omitted, as in the safe build.
//!
//! Left out: `checkResBounds`, which no strategy step runs: the strategy
//! never adds `NL_RESOLUTION_BOUNDS` (docs/cvc5-changes.md, "Code that
//! nothing reaches").

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_proof_utilities::addArithPolyNormRel;
use crate::theory::arith::arith_utilities::{
    joinKinds, mkSameType, negateKind, reverseRelationKind,
};
use crate::theory::arith::nl::ext::constraint::ConstraintDb;
use crate::theory::arith::nl::ext::ext_state::ExtState;
use crate::theory::inference_id::InferenceId;
use crate::{Assert, Kind, Node, ProofRule, Rational};

type CiMap<T> = BTreeMap<Node, BTreeMap<Node, BTreeMap<Node, T>>>;

fn hasNewMonomials(n: &Node, existing: &[Node]) -> bool {
    let mut visited: BTreeSet<Node> = BTreeSet::new();

    let mut worklist: Vec<Node> = vec![n.clone()];
    while let Some(current) = worklist.pop() {
        if !visited.contains(&current) {
            visited.insert(current.clone());
            if current.getKind() == Kind::NONLINEAR_MULT {
                if !existing.contains(&current) {
                    return true;
                }
            } else {
                worklist.extend(current.begin().map(Node::from));
            }
        }
    }
    false
}

pub struct MonomialBoundsCheck {
    base: EnvObj,
    /// Basic data that is shared with other checks
    d_data: Weak<ExtState>,
    /// Context-independent database of constraint information
    d_cdb: ConstraintDb,
    // term -> coeff -> rhs -> ( status, exp, b ),
    //   where we have that : exp =>  ( coeff * term <status> rhs )
    //   b is true if degree( term ) >= degree( rhs )
    d_ci: RefCell<CiMap<Kind>>,
    d_ci_exp: RefCell<CiMap<Node>>,
    d_ci_max: RefCell<CiMap<bool>>,
}

impl MonomialBoundsCheck {
    pub fn new(env: &Rc<Env>, data: &Rc<ExtState>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_data: Rc::downgrade(data),
            d_cdb: ConstraintDb::new(&data.d_mdb),
            d_ci: RefCell::new(BTreeMap::new()),
            d_ci_exp: RefCell::new(BTreeMap::new()),
            d_ci_max: RefCell::new(BTreeMap::new()),
        }
    }

    pub fn init(&self) {
        self.d_ci.borrow_mut().clear();
        self.d_ci_exp.borrow_mut().clear();
        self.d_ci_max.borrow_mut().clear();
    }

    /// `d_ci[x][coeff][rhs]`, if present.
    fn ci(&self, x: &Node, coeff: &Node, rhs: &Node) -> Option<Kind> {
        self.d_ci.borrow().get(x)?.get(coeff)?.get(rhs).copied()
    }

    /// `d_ci_exp[x][coeff][rhs]`, null if absent.
    fn ciExp(&self, x: &Node, coeff: &Node, rhs: &Node) -> Node {
        let m = self.d_ci_exp.borrow();
        m.get(x)
            .and_then(|m| m.get(coeff))
            .and_then(|m| m.get(rhs))
            .cloned()
            .unwrap_or_else(Node::null)
    }

    /// `d_ci_max[x][coeff][rhs]`, false if absent.
    fn ciMax(&self, x: &Node, coeff: &Node, rhs: &Node) -> bool {
        let m = self.d_ci_max.borrow();
        m.get(x)
            .and_then(|m| m.get(coeff))
            .and_then(|m| m.get(rhs))
            .copied()
            .unwrap_or(false)
    }

    fn setCi<T>(map: &RefCell<CiMap<T>>, x: &Node, coeff: &Node, rhs: &Node, v: T) {
        map.borrow_mut()
            .entry(x.clone())
            .or_default()
            .entry(coeff.clone())
            .or_default()
            .insert(rhs.clone(), v);
    }

    /// check monomial inferred bounds
    ///
    /// Returns a set of valid theory lemmas, based on a
    /// lemma schema that infers new constraints about existing
    /// terms based on mulitplying both sides of an existing
    /// constraint by a term.
    /// For more details, see Section 5 of "Design Theory
    /// Solvers with Extensions" by Reynolds et al., FroCoS 2017,
    /// Figure 5, this is the schema "Multiply".
    ///
    /// Examples:
    ///
    /// x > 0 ^ (y > z + w) => x*y > x*(z+w)
    /// x < 0 ^ (y > z + w) => x*y < x*(z+w)
    ///   ...where (y > z + w) and x*y are a constraint and term
    ///      that occur in the current context.
    pub fn checkBounds(&self, asserts: &[Node], false_asserts: &[Node]) {
        let data = self.d_data.get();
        let model = data.d_model.get();
        // sort monomials by degree
        data.d_mdb.sortByDegree(&mut data.d_ms.borrow_mut());
        // all monomials
        let ms_vars = data.d_ms_vars.borrow().clone();
        data.d_mterms.borrow_mut().extend(ms_vars);
        let ms = data.d_ms.borrow().clone();
        data.d_mterms.borrow_mut().extend(ms);

        let nm = self.base.nodeManager();

        // register constraints
        for lit in asserts {
            let polarity = lit.getKind() != Kind::NOT;
            let atom = if lit.getKind() == Kind::NOT {
                Node::from(&lit[0])
            } else {
                lit.clone()
            };
            self.d_cdb.registerConstraint(&atom);
            let is_false_lit = false_asserts.contains(lit);
            // add information about bounds to variables
            let Some(itc) = self.d_cdb.getConstraints().get(&atom).cloned() else {
                continue;
            };
            for (x, info) in &itc {
                let coeff = info.d_coeff.clone();
                let rhs = info.d_rhs.clone();
                let mut ty = info.d_type;
                let mut exp = lit.clone();
                if !polarity {
                    // reverse
                    if ty == Kind::EQUAL {
                        // we will take the strict inequality in the direction
                        // of the model
                        let lhs = ArithMSum::mkCoeffTerm(&coeff, x);
                        let query = nm.mkNode(Kind::GT, (&lhs, &rhs));
                        let query_mv = model.computeAbstractModelValue(&query);
                        if query_mv == data.d_true {
                            exp = query;
                            ty = Kind::GT;
                        } else {
                            Assert!(query_mv == data.d_false);
                            exp = nm.mkNode(Kind::LT, (&lhs, &rhs));
                            ty = Kind::LT;
                        }
                    } else {
                        ty = negateKind(ty);
                    }
                }
                // add to status if maximal degree
                Self::setCi(
                    &self.d_ci_max,
                    x,
                    &coeff,
                    &rhs,
                    self.d_cdb.isMaximal(&atom, x),
                );
                match self.ci(x, &coeff, &rhs) {
                    None => {
                        Self::setCi(&self.d_ci, x, &coeff, &rhs, ty);
                        Self::setCi(&self.d_ci_exp, x, &coeff, &rhs, exp);
                    }
                    Some(its) if ty != its => {
                        let jk = joinKinds(ty, its);
                        if jk != Kind::UNDEFINED_KIND && jk != its {
                            if jk == ty {
                                Self::setCi(&self.d_ci, x, &coeff, &rhs, ty);
                                Self::setCi(&self.d_ci_exp, x, &coeff, &rhs, exp);
                            } else {
                                Self::setCi(&self.d_ci, x, &coeff, &rhs, jk);
                                let prev = self.ciExp(x, &coeff, &rhs);
                                Self::setCi(
                                    &self.d_ci_exp,
                                    x,
                                    &coeff,
                                    &rhs,
                                    nm.mkNode(Kind::AND, (&prev, &exp)),
                                );
                            }
                        }
                    }
                    Some(_) => {}
                }
                // compute if bound is not satisfied, and store what is
                // required for a possible refinement
                if self.base.options().borrow().arith().nlExtTangentPlanes && is_false_lit {
                    data.d_tplane_refine.borrow_mut().insert(x.clone());
                }
            }
        }
        // reflexive constraints
        let null_coeff = Node::null();
        let mterms = data.d_mterms.borrow().clone();
        for n in &mterms {
            Self::setCi(&self.d_ci, n, &null_coeff, n, Kind::EQUAL);
            Self::setCi(&self.d_ci_exp, n, &null_coeff, n, data.d_true.clone());
            Self::setCi(&self.d_ci_max, n, &null_coeff, n, false);
        }

        let cpMap = data.d_mdb.getContainsParentMap();
        for x in &mterms {
            let Some(parents) = cpMap.get(x) else {
                continue;
            };
            // check derived bounds
            let Some(itc) = self.d_ci.borrow().get(x).cloned() else {
                continue;
            };
            for (coeff, itcc) in &itc {
                let t = ArithMSum::mkCoeffTerm(coeff, x);
                for (rhs, ty) in itcc {
                    // only consider this bound if maximal degree
                    if !self.ciMax(x, coeff, rhs) {
                        continue;
                    }
                    let ty = *ty;
                    for y in parents {
                        let mult = data.d_mdb.getContainsDiff(x, y);
                        // x <k> t => m*x <k'> t  where y = m*x
                        // get the sign of mult
                        let mmv = model.computeConcreteModelValue(&mult);
                        if !mmv.isConst() {
                            continue;
                        }
                        let mmv_sign = mmv.getConst::<Rational>().sgn();
                        if mmv_sign == 0 {
                            continue;
                        }
                        let mut lhsTgt = t.clone();
                        let mut rhsTgt = rhs.clone();
                        // if we are making an equality below, we require
                        // making it well-typed so that lhs/rhs have the same
                        // type. We use the mkSameType utility to do this
                        if ty == Kind::EQUAL {
                            (lhsTgt, rhsTgt) = mkSameType(&lhsTgt, &rhsTgt);
                        }
                        let infer_type = if mmv_sign == -1 {
                            reverseRelationKind(ty)
                        } else {
                            ty
                        };
                        let infer_lhs = nm.mkNode(Kind::MULT, (&mult, &lhsTgt));
                        let infer_rhs = nm.mkNode(Kind::MULT, (&mult, &rhsTgt));
                        let infer = nm.mkNode(infer_type, (&infer_lhs, &infer_rhs));
                        let infer_mv = model.computeAbstractModelValue(&self.base.rewrite(&infer));
                        if infer_mv.isConst() && !*infer_mv.getConst::<bool>() {
                            let exp = nm.mkNode(
                                Kind::AND,
                                (
                                    &nm.mkNode(
                                        if mmv_sign == 1 { Kind::GT } else { Kind::LT },
                                        (
                                            &mult,
                                            &NodeManager::mkConstRealOrInt_type(
                                                &mult.getType(None),
                                                &Rational::from(0),
                                            ),
                                        ),
                                    ),
                                    &self.ciExp(x, coeff, rhs),
                                ),
                            );
                            let iblem = nm.mkNode(Kind::IMPLIES, (&exp, &infer));
                            let iblem_rw = self.base.rewrite(&iblem);
                            let introNewTerms = hasNewMonomials(&iblem_rw, &data.d_ms.borrow());
                            let mut proof: Option<Rc<CDProof>> = None;
                            if data.isProofEnabled() {
                                let pf = data.getProof();
                                self.addInferBoundsProof(
                                    &pf, ty, mmv_sign, &mult, &lhsTgt, &rhsTgt, &exp, &infer,
                                    &iblem,
                                );
                                proof = Some(pf);
                            }
                            let pg = proof.map(|p| p as Rc<dyn ProofGenerator>);
                            data.d_im.get().addPendingLemma_node(
                                &iblem,
                                InferenceId::ARITH_NL_INFER_BOUNDS_NT,
                                pg.as_ref(),
                                Some(introNewTerms),
                                None,
                            );
                        }
                    }
                }
            }
        }
    }

    /// eikon: the proof of the lemma of checkBounds, which cvc5 writes in
    /// its body.
    #[allow(clippy::too_many_arguments)]
    fn addInferBoundsProof(
        &self,
        proof: &CDProof,
        ty: Kind,
        mmv_sign: i32,
        mult: &Node,
        lhsTgt: &Node,
        rhsTgt: &Node,
        exp: &Node,
        infer: &Node,
        iblem: &Node,
    ) {
        let nm = self.base.nodeManager();
        let step = |n: &Node, r: ProofRule, children: &[Node], args: &[Node]| {
            proof.addStep(n, r, children, args, false, CDPOverwrite::ASSUME_ONLY);
        };
        let exp0 = Node::from(&exp[0]);
        let exp1 = Node::from(&exp[1]);
        let simpleeq = nm.mkNode(ty, (lhsTgt, rhsTgt));
        // this is iblem, but uses (type t rhs) instead of the original
        // variant (which is identical under rewriting)
        // we first infer the "clean" version of the lemma and then
        // use MACRO_SR_PRED_TRANSFORM to rewrite
        let tmplem = nm.mkNode(
            Kind::IMPLIES,
            (&nm.mkNode(Kind::AND, (&exp0, &simpleeq)), infer),
        );
        step(
            &tmplem,
            if mmv_sign == 1 {
                ProofRule::ARITH_MULT_POS
            } else {
                ProofRule::ARITH_MULT_NEG
            },
            &[],
            &[mult.clone(), simpleeq.clone()],
        );
        // CVC5_EQUAL: the left side is rewritten first.
        if ty == Kind::EQUAL && {
            let l = self.base.rewrite(&simpleeq);
            let r = self.base.rewrite(&exp1);
            l != r
        } {
            // it is not identical under rewriting and we need to do some
            // work here The proof looks like this: (SCOPE
            //   (MODUS_PONENS
            //     <tmplem>
            //     (AND_INTRO
            //       <first premise of iblem>
            //       (ARITH_TRICHOTOMY ***
            //         (AND_ELIM <second premise of iblem> 1)
            //         (AND_ELIM <second premise of iblem> 2)
            //       )
            //     )
            //   )
            //   :args <the two premises of iblem>
            // )
            // ***: the result of the AND_ELIM are rewritten forms of what
            // ARITH_TRICHOTOMY expects, and also their order is not clear.
            // Hence, we apply MACRO_SR_PRED_TRANSFORM to them, and check
            // which corresponds to which subterm of the premise.
            // Note that the explanation may also be an equality that is
            // equivalent to simpleeq up to polynomial normalization only,
            // in which case we relate the two directly.
            if exp1.getKind() == Kind::EQUAL && addArithPolyNormRel(proof, &exp1, &simpleeq) {
                step(
                    &simpleeq,
                    ProofRule::EQ_RESOLVE,
                    &[exp1.clone(), exp1.eqNode(&simpleeq)],
                    &[],
                );
            } else {
                let exp10 = Node::from(&exp1[0]);
                let exp11 = Node::from(&exp1[1]);
                step(
                    &exp10,
                    ProofRule::AND_ELIM,
                    std::slice::from_ref(&exp1),
                    &[nm.mkConstInt(&Rational::from(0))],
                );
                step(
                    &exp11,
                    ProofRule::AND_ELIM,
                    std::slice::from_ref(&exp1),
                    &[nm.mkConstInt(&Rational::from(1))],
                );
                let lb = nm.mkNode(Kind::GEQ, (&simpleeq[0], &simpleeq[1]));
                let rb = nm.mkNode(Kind::LEQ, (&simpleeq[0], &simpleeq[1]));
                // CVC5_EQUAL: the left side is rewritten first.
                let lbr = self.base.rewrite(&lb);
                let exp10r = self.base.rewrite(&exp10);
                if lbr == exp10r {
                    step(
                        &lb,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(&exp10),
                        std::slice::from_ref(&lb),
                    );
                    step(
                        &rb,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(&exp11),
                        std::slice::from_ref(&rb),
                    );
                } else {
                    step(
                        &lb,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(&exp11),
                        std::slice::from_ref(&lb),
                    );
                    step(
                        &rb,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(&exp10),
                        std::slice::from_ref(&rb),
                    );
                }
                step(&simpleeq, ProofRule::ARITH_TRICHOTOMY, &[lb, rb], &[]);
            }
            let tmplem0 = Node::from(&tmplem[0]);
            let tmplem1 = Node::from(&tmplem[1]);
            step(
                &tmplem0,
                ProofRule::AND_INTRO,
                &[exp0.clone(), simpleeq],
                &[],
            );
            step(
                &tmplem1,
                ProofRule::MODUS_PONENS,
                &[tmplem0, tmplem.clone()],
                &[],
            );
            step(iblem, ProofRule::SCOPE, &[tmplem1], &[exp0, exp1]);
        } else {
            step(
                iblem,
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                std::slice::from_ref(&tmplem),
                std::slice::from_ref(iblem),
            );
        }
    }
}
