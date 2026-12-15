//! Port of src/theory/arith/nl/ext/tangent_plane_check.{h,cpp}: the check
//! for tangent plane lemmas.
//!
//! The check holds ExtState by `Weak` (cvc5's `ExtState*`) and its bounds
//! in a cell (docs/porting.md, "Ownership"). Trace output is omitted, as in
//! the safe build.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_utilities::mkOne;
use crate::theory::arith::nl::ext::ext_state::ExtState;
use crate::theory::inference_id::InferenceId;
use crate::{Assert, Kind, Node, ProofRule};

pub struct TangentPlaneCheck {
    base: EnvObj,
    /// Basic data that is shared with other checks
    d_data: Weak<ExtState>,
    /// tangent plane bounds
    d_tangent_val_bound: RefCell<[BTreeMap<Node, BTreeMap<Node, Node>>; 4]>,
}

impl TangentPlaneCheck {
    pub fn new(env: &Rc<Env>, data: &Weak<ExtState>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_data: data.clone(),
            d_tangent_val_bound: RefCell::new(Default::default()),
        }
    }

    /// check tangent planes
    ///
    /// Returns a set of valid theory lemmas, based on an
    /// "incremental linearization" of non-linear monomials.
    /// This linearization is accomplished by adding constraints
    /// corresponding to "tangent planes" at the current
    /// model value of each non-linear monomial. In particular
    /// consider the definition for constants a,b :
    ///   T_{a,b}( x*y ) = b*x + a*y - a*b.
    /// The lemmas added by this function are of the form :
    ///  ( ( x>a ^ y<b) ^ (x<a ^ y>b) ) => x*y < T_{a,b}( x*y )
    ///  ( ( x>a ^ y>b) ^ (x<a ^ y<b) ) => x*y > T_{a,b}( x*y )
    /// It is inspired by "Invariant Checking of NRA Transition
    /// Systems via Incremental Reduction to LRA with EUF" by
    /// Cimatti et al., TACAS 2017.
    /// This schema is not terminating in general.
    /// It is not enabled by default, and can
    /// be enabled by --nl-ext-tplanes.
    ///
    /// Examples:
    ///
    /// ( ( x>2 ^ y>5) ^ (x<2 ^ y<5) ) => x*y > 5*x + 2*y - 10
    /// ( ( x>2 ^ y<5) ^ (x<2 ^ y>5) ) => x*y < 5*x + 2*y - 10
    pub fn check(&self, asWaitingLemmas: bool) {
        let nm = self.base.nodeManager();
        let data = self.d_data.get();
        let model = data.d_model.get();
        let ccMap = data.d_mdb.getContainsChildrenMap();
        let kstart = data.d_ms_vars.borrow().len();
        let mterms = data.d_mterms.borrow().clone();
        for t in mterms.iter().skip(kstart) {
            // if this term requires a refinement
            if !data.d_tplane_refine.borrow().contains(t) {
                continue;
            }
            // get a decomposition
            let Some(children) = ccMap.get(t) else {
                continue;
            };
            let mut dproc: BTreeMap<Node, BTreeMap<Node, bool>> = BTreeMap::new();
            for tc in children {
                let one = mkOne(&tc.getType(None), None);
                if *tc != one {
                    let tc_diff = data.d_mdb.getContainsDiffNl(tc, t);
                    Assert!(!tc_diff.isNull());
                    let a = if *tc < tc_diff {
                        tc.clone()
                    } else {
                        tc_diff.clone()
                    };
                    let b = if *tc < tc_diff {
                        tc_diff.clone()
                    } else {
                        tc.clone()
                    };
                    if !dproc.get(&a).is_some_and(|m| m.contains_key(&b)) {
                        dproc.entry(a.clone()).or_default().insert(b.clone(), true);
                        let a_v_c = model.computeAbstractModelValue(&a);
                        let b_v_c = model.computeAbstractModelValue(&b);
                        // points we will add tangent planes for
                        let mut pts: [Vec<Node>; 2] = [vec![a_v_c.clone()], vec![b_v_c.clone()]];
                        // if previously refined
                        let prevRefine = self.d_tangent_val_bound.borrow()[0]
                            .get(&a)
                            .is_some_and(|m| m.contains_key(&b));
                        // a_min, a_max, b_min, b_max
                        for p in 0..4 {
                            let curr_v = if p <= 1 { a_v_c.clone() } else { b_v_c.clone() };
                            if prevRefine {
                                let pt_v = self.tangentValBound(p, &a, &b);
                                Assert!(!pt_v.isNull());
                                if curr_v != pt_v {
                                    let mut do_extend = nm.mkNode(
                                        if p == 1 || p == 3 { Kind::GT } else { Kind::LT },
                                        &[curr_v.clone(), pt_v],
                                    );
                                    do_extend = self.base.rewrite(&do_extend);
                                    if do_extend == data.d_true {
                                        for q in 0..2 {
                                            pts[if p <= 1 { 0 } else { 1 }].push(curr_v.clone());
                                            pts[if p <= 1 { 1 } else { 0 }].push(
                                                self.tangentValBound(
                                                    if p <= 1 { 2 + q } else { q },
                                                    &a,
                                                    &b,
                                                ),
                                            );
                                        }
                                    }
                                }
                            } else {
                                self.d_tangent_val_bound.borrow_mut()[p]
                                    .entry(a.clone())
                                    .or_default()
                                    .insert(b.clone(), curr_v);
                            }
                        }

                        for p in 0..pts[0].len() {
                            let a_v = &pts[0][p];
                            let b_v = &pts[1][p];
                            let mult_bv_a = nm.mkNode(Kind::MULT, &[b_v.clone(), a.clone()]);
                            let mult_av_b = nm.mkNode(Kind::MULT, &[a_v.clone(), b.clone()]);
                            let add_mults = nm.mkNode(Kind::ADD, &[mult_bv_a, mult_av_b]);
                            let mult_av_bv = nm.mkNode(Kind::MULT, &[a_v.clone(), b_v.clone()]);
                            // tangent plane
                            let tplane = nm.mkNode(Kind::SUB, &[add_mults, mult_av_bv]);
                            // construct the following lemmas:
                            // t <= tplane  <=>  ((a <= a_v ^ b >= b_v) v (a >= a_v ^ b <= b_v))
                            // t >= tplane  <=>  ((a <= a_v ^ b <= b_v) v (a >= a_v ^ b >= b_v))

                            for d in 0..2 {
                                let b1 = nm.mkNode(
                                    if d == 0 { Kind::GEQ } else { Kind::LEQ },
                                    &[b.clone(), b_v.clone()],
                                );
                                let b2 = nm.mkNode(
                                    if d == 0 { Kind::LEQ } else { Kind::GEQ },
                                    &[b.clone(), b_v.clone()],
                                );
                                let t2 = nm.mkNode(Kind::NONLINEAR_MULT, &[a.clone(), b.clone()]);
                                let eq_lhs = nm.mkNode(
                                    if d == 0 { Kind::LEQ } else { Kind::GEQ },
                                    &[t2, tplane.clone()],
                                );
                                let or1 = nm.mkNode(
                                    Kind::AND,
                                    &[nm.mkNode(Kind::LEQ, &[a.clone(), a_v.clone()]), b1],
                                );
                                let or2 = nm.mkNode(
                                    Kind::AND,
                                    &[nm.mkNode(Kind::GEQ, &[a.clone(), a_v.clone()]), b2],
                                );
                                let eq_rhs = nm.mkNode(Kind::OR, &[or1, or2]);
                                let tlem = nm.mkNode(Kind::EQUAL, &[eq_lhs, eq_rhs]);
                                let mut proof: Option<Rc<dyn ProofGenerator>> = None;
                                if data.isProofEnabled() {
                                    let pf = data.getProof();
                                    pf.addStep(
                                        &tlem,
                                        ProofRule::ARITH_MULT_TANGENT,
                                        &[],
                                        &[
                                            a.clone(),
                                            b.clone(),
                                            a_v.clone(),
                                            b_v.clone(),
                                            nm.mkConst(&(d == 1)),
                                        ],
                                        false,
                                        CDPOverwrite::ASSUME_ONLY,
                                    );
                                    proof = Some(pf);
                                }
                                data.d_im.get().addPendingLemma_node(
                                    &tlem,
                                    InferenceId::ARITH_NL_TANGENT_PLANE,
                                    proof.as_ref(),
                                    Some(asWaitingLemmas),
                                    None,
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// eikon: `d_tangent_val_bound[p][a][b]`, which is null when absent.
    fn tangentValBound(&self, p: usize, a: &Node, b: &Node) -> Node {
        self.d_tangent_val_bound.borrow()[p]
            .get(a)
            .and_then(|m| m.get(b))
            .cloned()
            .unwrap_or_else(Node::null)
    }
}
