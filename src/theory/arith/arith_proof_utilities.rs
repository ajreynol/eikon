//! Port of src/theory/arith/arith_proof_utilities.{h,cpp}.
//!
//! Utilities for arithmetic proofs: coefficients and the expansion of
//! MACRO_ARITH_SCALE_SUM_UB, and relating arithmetic relations by polynomial
//! normalization.

use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::proof_step_buffer::ProofStepBuffer;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::{Assert, Kind, ProofRule, Rational};

/// Get the list of coefficients to use for an application of
/// ProofRule::MACRO_ARITH_SCALE_SUM_UB. This method ensures the types of the
/// coefficients in coeffs are appropriate for the proofs in pfs. In
/// particular, this method returns a vector of constants ret of the same
/// magnitude as coeffs. It ensures ret[i] has real type iff either coeffs[i]
/// is not integral or pfs[i] is of the form (~ t1 t2) where either t1 or t2
/// has real type.
///
/// This method ensures we do not spuriously introduce mixed arithmetic, which
/// the proof checker for MACRO_ARITH_SCALE_SUM_UB requires.
pub fn getMacroSumUbCoeff(nm: &NodeManager, pfs: &[Pf], coeffs: &[Node]) -> Vec<Node> {
    Assert!(pfs.len() == coeffs.len());

    let premises: Vec<Node> = pfs.iter().map(|p| p.getResult()).collect();
    getMacroSumUbCoeff_premises(nm, &premises, coeffs)
}

/// Same as above, but with proven formulas.
pub fn getMacroSumUbCoeff_premises(
    nm: &NodeManager,
    premises: &[Node],
    coeffs: &[Node],
) -> Vec<Node> {
    Assert!(premises.len() == coeffs.len());

    let mut ret = Vec::new();
    let itype = nm.integerType();
    let rtype = nm.realType();
    // For each coefficient, we must use a real if the lhs or rhs of the
    // relation is a real, or if the coefficient is not integral.
    for (res, coeff) in premises.iter().zip(coeffs) {
        Assert!(coeff.isConst());
        Assert!(res.getType(None).isBoolean() && res.getNumChildren() == 2);
        let r = coeff.getConst::<Rational>();
        let isReal =
            !r.isIntegral() || res[0].getType(None).isReal() || res[1].getType(None).isReal();
        ret.push(NodeManager::mkConstRealOrInt_type(
            if isReal { &rtype } else { &itype },
            &r,
        ));
    }
    ret
}

/// Expand an instance of ProofRule::MACRO_ARITH_SCALE_SUM_UB. This adds steps
/// to cdp that prove the same as an application of this rule, assuming that
/// children are free assumptions.
///
/// This method assumes that children and args are valid parameters to
/// MACRO_ARITH_SCALE_SUM_UB.
///
/// @param children The children of MACRO_ARITH_SCALE_SUM_UB.
/// @param args The arguments of MACRO_ARITH_SCALE_SUM_UB.
/// @param cdp The proof to add steps to.
/// @return The conclusion of the proof rule.
pub fn expandMacroSumUb(nm: &NodeManager, children: &[Node], args: &[Node], cdp: &CDProof) -> Node {
    Assert!(args.len() == children.len());
    let steps = ProofStepBuffer::new(Some(&cdp.getManager().getChecker()), false, true);

    // Scale all children, accumulating
    let mut scaledRels = Vec::new();
    for (child, scalar) in children.iter().zip(args) {
        let child = TNode::from(child);
        let scalar = TNode::from(scalar);
        if scalar.getConst::<Rational>().isOne() {
            // if scaled by one, just take original
            scaledRels.push(Node::from(&child));
            continue;
        }
        let isPos = scalar.getConst::<Rational>().sgn() > 0;
        let scalarCmp = nm.mkNode(
            if isPos { Kind::GT } else { Kind::LT },
            &[
                Node::from(&scalar),
                NodeManager::mkConstRealOrInt_type(&scalar.getType(None), &Rational::from(0)),
            ],
        );
        // (= scalarCmp true)
        let scalarCmpOrTrue = steps.tryStep(
            ProofRule::EVALUATE,
            &[],
            std::slice::from_ref(&scalarCmp),
            &Node::null(),
        );
        Assert!(!scalarCmpOrTrue.isNull());
        // scalarCmp
        steps.addStep(ProofRule::TRUE_ELIM, &[scalarCmpOrTrue], &[], &scalarCmp);
        // (and scalarCmp relation)
        let scalarCmpAndRel = steps.tryStep(
            ProofRule::AND_INTRO,
            &[scalarCmp, Node::from(&child)],
            &[],
            &Node::null(),
        );
        Assert!(!scalarCmpAndRel.isNull());
        // (=> (and scalarCmp relation) scaled)
        let impl_ = steps.tryStep(
            if isPos {
                ProofRule::ARITH_MULT_POS
            } else {
                ProofRule::ARITH_MULT_NEG
            },
            &[],
            &[Node::from(&scalar), Node::from(&child)],
            &Node::null(),
        );
        Assert!(!impl_.isNull());
        // scaled
        let scaled = steps.tryStep(
            ProofRule::MODUS_PONENS,
            &[scalarCmpAndRel, impl_],
            &[],
            &Node::null(),
        );
        Assert!(!scaled.isNull());
        scaledRels.push(scaled);
    }

    let sumBounds = steps.tryStep(ProofRule::ARITH_SUM_UB, &scaledRels, &[], &Node::null());
    cdp.addSteps(&steps, false, CDPOverwrite::ASSUME_ONLY);
    sumBounds
}

/// Is n a (possibly negated) arithmetic relation, i.e. one that can be
/// related to another arithmetic relation via polynomial normalization?
fn isArithRel(n: &Node) -> bool {
    let atom = if n.getKind() == Kind::NOT {
        Node::from(&n[0])
    } else {
        n.clone()
    };
    let k = atom.getKind();
    if !matches!(k, Kind::EQUAL | Kind::GEQ | Kind::LEQ | Kind::GT | Kind::LT) {
        return false;
    }
    atom[0].getType(None).isRealOrInt()
}

/// Return a proof that proves pred, based on pf. It is expected that pf
/// proves a formula pred' such that pred and pred' are equivalent up to
/// rewriting. In particular, when applicable, pf is taken as a premise of a
/// MACRO_SR_PRED_TRANSFORM step that proves pred. If pf is already a proof of
/// pred, it is returned as-is.
///
/// @param pnm Reference to the proof manager.
/// @param pf The proof.
/// @param pred The desired conclusion.
/// @return The proof of pred.
pub fn ensurePredTransform(pnm: &ProofNodeManager, pf: &Pf, pred: &Node) -> Option<Pf> {
    let res = pf.getResult();
    if res == *pred {
        return Some(pf.clone());
    }
    // The rewriter does not normalize equalities and does not change the type
    // of an equality, hence e.g. (= (+ x 1) 2) and (= x 1), or
    // (= (to_real x) 0.0) and (= x 0), have distinct rewritten forms and
    // cannot be related by MACRO_SR_PRED_TRANSFORM. We relate such predicates
    // by polynomial normalization instead, whenever possible.
    if let Some(epf) = mkArithPolyNormRel(pnm, &res, pred) {
        return pnm.mkNode(ProofRule::EQ_RESOLVE, &[pf.clone(), epf], &[], pred);
    }
    // give the predicate as the expected result, which is important for
    // performance (does not require proof checking).
    pnm.mkNode(
        ProofRule::MACRO_SR_PRED_TRANSFORM,
        std::slice::from_ref(pf),
        std::slice::from_ref(pred),
        pred,
    )
}

/// Return a proof of (= a b) by ProofRule::ARITH_POLY_NORM_REL, extended by a
/// congruence step if a and b are negated. This is used for relating
/// relations that are not equivalent under rewriting alone, e.g.
/// (= (+ x 1) 2) and (= x 1), which is possible since the rewriter does not
/// normalize equalities, see rewriter::normalizeEquality.
///
/// @param pnm Reference to the proof manager.
/// @param a The first relation, or its negation.
/// @param b The second relation, or its negation.
/// @return The proof of (= a b), or None if a and b are not arithmetic
/// relations that are equivalent up to polynomial normalization.
pub fn mkArithPolyNormRel(pnm: &ProofNodeManager, a: &Node, b: &Node) -> Option<Pf> {
    let negated = a.getKind() == Kind::NOT;
    if !isArithRel(a) || !isArithRel(b) || negated != (b.getKind() == Kind::NOT) {
        return None;
    }
    let aatom = if negated {
        Node::from(&a[0])
    } else {
        a.clone()
    };
    let batom = if negated {
        Node::from(&b[0])
    } else {
        b.clone()
    };
    let mut ca = Rational::default();
    let mut cb = Rational::default();
    if !PolyNorm::isArithPolyNormRel(&aatom, &batom, &mut ca, &mut cb) {
        return None;
    }
    let premise = PolyNorm::getArithPolyNormRelPremise(&aatom, &batom, &ca, &cb);
    // cvc5 uses the proofs below as premises without testing them; where one
    // failed to check, it would read through a null pointer.
    let ppf = pnm
        .mkNode(
            ProofRule::ARITH_POLY_NORM,
            &[],
            std::slice::from_ref(&premise),
            &premise,
        )
        .expect("ARITH_POLY_NORM checks");
    let equiv = aatom.eqNode(&batom);
    let mut epf = pnm.mkNode(
        ProofRule::ARITH_POLY_NORM_REL,
        &[ppf],
        std::slice::from_ref(&equiv),
        &equiv,
    );
    if negated {
        // lift the equivalence of the atoms to the negated relations
        let nequiv = a.eqNode(b);
        let mut cargs = Vec::new();
        let cr = getCongRule(a, &mut cargs);
        epf = pnm.mkNode(
            cr,
            &[epf.expect("ARITH_POLY_NORM_REL checks")],
            &cargs,
            &nequiv,
        );
    }
    epf
}

/// Same as above, but adds the steps proving (= a b) to cdp. Returns false
/// and adds no steps if a and b are not related by polynomial normalization.
pub fn addArithPolyNormRel(cdp: &CDProof, a: &Node, b: &Node) -> bool {
    let Some(pf) = mkArithPolyNormRel(&cdp.getManager(), a, b) else {
        return false;
    };
    cdp.addProof(&pf, CDPOverwrite::ASSUME_ONLY, false);
    true
}
