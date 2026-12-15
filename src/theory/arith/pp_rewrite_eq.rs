//! Port of src/theory/arith/pp_rewrite_eq.{h,cpp}.
//!
//! The proof generator is built only when proofs are enabled
//! (docs/porting.md, "Trust nodes and eager generators"). Left out
//! of `ppRewriteEq`: a local `t` that cvc5 makes and never reads.

use std::rc::Rc;

use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_proof_utilities::mkArithPolyNormRel;
use crate::{Assert, Kind, Node, NodeBuilder, TNode};

/// This class is responsible for rewriting arithmetic equalities based on
/// the current options.
///
/// In particular, we may rewrite (= x y) to (and (>= x y) (<= x y)).
/// Otherwise, we rewrite an equality to its normal form, e.g. (= (+ x 1) 2)
/// to (= x 1).
pub struct PreprocessRewriteEq {
    base: EnvObj,
    /// Used to prove pp-rewrites
    d_ppPfGen: Option<Rc<EagerProofGenerator>>,
}

impl PreprocessRewriteEq {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_ppPfGen = env.getProofNodeManager().map(|pnm| {
            Rc::new(EagerProofGenerator::new(
                &pnm,
                Some(&base.context()),
                "Arith::ppRewrite",
            ))
        });
        Self { base, d_ppPfGen }
    }

    /// Preprocess equality, applies ppRewrite for equalities. This method is
    /// distinct from ppRewrite since it is not allowed to construct lemmas.
    ///
    /// If the above option is not enabled, this returns the normal form of
    /// eq, see rewriter::normalizeEquality, if it differs from eq. Note this
    /// normalization is not applied by the rewriter, since it does not
    /// preserve the terms of the equality.
    pub fn ppRewriteEq(&self, atom: &TNode) -> TrustNode {
        Assert!(atom.getKind() == Kind::EQUAL);
        Assert!(atom[0].getType(None).isRealOrInt());
        if !self.base.options().borrow().arith().arithRewriteEq {
            // We are not splitting the equality into inequalities below, in
            // which case we normalize it. Note this is applied here and not by
            // Rewriter::rewrite, since normalizing an equality does not
            // preserve its terms, which is incompatible with theory
            // combination for equalities that are generated as literals in
            // lemmas. It is instead an extended equality rewrite, see
            // ArithRewriter::rewriteEqualityExt.
            let atomn = self.base.rewriteEqualityExt(atom);
            if atomn == *atom {
                return TrustNode::null();
            }
            return self.ppNormalizeEq(atom, &TNode::from(&atomn));
        }
        let nm = self.base.nodeManager();
        let leq = NodeBuilder::new(&nm, Some(Kind::LEQ))
            .append(&atom[0])
            .append(&atom[1])
            .constructNode();
        let geq = NodeBuilder::new(&nm, Some(Kind::GEQ))
            .append(&atom[0])
            .append(&atom[1])
            .constructNode();
        let rewritten = leq.andNode(&geq);
        // don't need to rewrite terms since rewritten is not a non-standard op
        if self.base.env().isTheoryProofProducing() {
            let eq = atom.eqNode(&rewritten);
            let pnm = self.base.env().getProofNodeManager().unwrap();
            return self.ppPfGen().mkTrustedRewrite(
                &Node::from(atom),
                &rewritten,
                pnm.mkTrustedNode(TrustId::THEORY_INFERENCE_ARITH, &[], &[], &eq)
                    .as_ref(),
            );
        }
        TrustNode::mkTrustRewrite(&Node::from(atom), &rewritten, None)
    }

    /// Return a trust node proving that eq is equivalent to its normal form
    /// eqn, see rewriter::normalizeEquality.
    fn ppNormalizeEq(&self, eq: &TNode, eqn: &TNode) -> TrustNode {
        Assert!(eq.getKind() == Kind::EQUAL);
        let eqN = Node::from(eq);
        let eqnN = Node::from(eqn);
        if self.base.env().isTheoryProofProducing() {
            let pnm = self.base.env().getProofNodeManager().unwrap();
            // The two are equivalent up to polynomial normalization, unless
            // the normalized form is a Boolean constant.
            if let Some(pf) = mkArithPolyNormRel(&pnm, &eqN, &eqnN) {
                return self.ppPfGen().mkTrustedRewrite(&eqN, &eqnN, Some(&pf));
            }
            let equiv = eq.eqNode(eqn);
            return self.ppPfGen().mkTrustedRewrite(
                &eqN,
                &eqnN,
                pnm.mkTrustedNode(TrustId::THEORY_INFERENCE_ARITH, &[], &[], &equiv)
                    .as_ref(),
            );
        }
        TrustNode::mkTrustRewrite(&eqN, &eqnN, None)
    }

    /// eikon: the proof generator, which exists when proofs are enabled.
    fn ppPfGen(&self) -> &Rc<EagerProofGenerator> {
        self.d_ppPfGen
            .as_ref()
            .expect("proofs without a proof generator")
    }
}
