//! Port of src/theory/bv/theory_bv_rewriter.{h,cpp}.
//!
//! Theory BV rewriter, including named rules and overflow definitions.
//! Tracing, commented-out rewrites, the unused UndefinedRewrite and the two
//! undefined total-division declarations are omitted. See "Code that nothing
//! reaches" in cvc5-changes.md. Private table functions always receive the
//! prerewrite argument explicitly, so their unused C++ defaults are omitted.

use super::theory_bv_rewrite_rules::*;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::theory_rewriter::{
    REWRITE_AGAIN, REWRITE_AGAIN_FULL, REWRITE_DONE, RewriteResponse, TheoryRewriteCtx,
    TheoryRewriter, TheoryRewriter_data,
};
use crate::{BitVector, Kind, ProofRewriteRule};

pub type RewriteFunction = fn(&TNode, bool) -> RewriteResponse;

macro_rules! TRY_REWRITE {
    ($node:expr, $rule:ident) => {
        if RewriteRule::<{ $rule as u32 }>::applies($node) {
            let nrew = RewriteRule::<{ $rule as u32 }>::run::<false>($node);
            if nrew != *$node {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, nrew);
            }
        }
    };
}

pub struct TheoryBVRewriter {
    pub base: TheoryRewriter_data,
    d_rewriteTable: [RewriteFunction; Kind::LAST_KIND as usize],
}

impl TheoryBVRewriter {
    pub fn new(nm: &NodeManager) -> Self {
        let mut ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_rewriteTable: [Self::IdentityRewrite; Kind::LAST_KIND as usize],
        };
        ret.initializeRewrites();
        for rule in [
            ProofRewriteRule::MACRO_BV_EQ_SOLVE,
            ProofRewriteRule::MACRO_BV_EXTRACT_CONCAT,
            ProofRewriteRule::MACRO_BV_OR_SIMPLIFY,
            ProofRewriteRule::MACRO_BV_AND_SIMPLIFY,
            ProofRewriteRule::MACRO_BV_XOR_SIMPLIFY,
            ProofRewriteRule::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP,
            ProofRewriteRule::MACRO_BV_MULT_SLT_MULT,
            ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE,
            ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE,
            ProofRewriteRule::BV_UMULO_ELIM,
            ProofRewriteRule::BV_SMULO_ELIM,
            ProofRewriteRule::BV_BITWISE_SLICING,
        ] {
            ret.registerProofRewriteRule(rule, TheoryRewriteCtx::POST_DSL);
        }
        ret.registerProofRewriteRule(ProofRewriteRule::BV_REPEAT_ELIM, TheoryRewriteCtx::PRE_DSL);
        ret
    }
}

impl TheoryRewriter for TheoryBVRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        (self.d_rewriteTable[node.getKind() as usize])(node, true)
    }

    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        (self.d_rewriteTable[node.getKind() as usize])(node, false)
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        macro_rules! BV_PROOF_REWRITE_CASE {
            ($rule:ident) => {
                if RewriteRule::<{ $rule as u32 }>::applies(n) {
                    LinearRewriteStrategy::<RewriteRule<{ $rule as u32 }>>::apply(n)
                } else {
                    Node::null()
                }
            };
        }
        match id {
            ProofRewriteRule::MACRO_BV_EQ_SOLVE => {
                if n.getKind() == Kind::EQUAL && n[0] != n[1] {
                    let ns = self
                        .nodeManager()
                        .mkNode(Kind::BITVECTOR_SUB, (&n[0], &n[1]));
                    let nsn = PolyNorm::getPolyNorm(&ns);
                    if nsn.isConst() {
                        return self
                            .nodeManager()
                            .mkConst(&nsn.getConst::<BitVector>().toInteger().isZero());
                    }
                }
                Node::null()
            }
            ProofRewriteRule::MACRO_BV_EXTRACT_CONCAT => BV_PROOF_REWRITE_CASE!(ExtractConcat),
            ProofRewriteRule::MACRO_BV_OR_SIMPLIFY => BV_PROOF_REWRITE_CASE!(OrSimplify),
            ProofRewriteRule::MACRO_BV_AND_SIMPLIFY => BV_PROOF_REWRITE_CASE!(AndSimplify),
            ProofRewriteRule::MACRO_BV_XOR_SIMPLIFY => BV_PROOF_REWRITE_CASE!(XorSimplify),
            ProofRewriteRule::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP => {
                BV_PROOF_REWRITE_CASE!(AndOrXorConcatPullUp)
            }
            ProofRewriteRule::MACRO_BV_MULT_SLT_MULT => BV_PROOF_REWRITE_CASE!(MultSltMult),
            ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE => {
                BV_PROOF_REWRITE_CASE!(ConcatExtractMerge)
            }
            ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE => {
                BV_PROOF_REWRITE_CASE!(ConcatConstantMerge)
            }
            ProofRewriteRule::BV_UMULO_ELIM => BV_PROOF_REWRITE_CASE!(UmuloEliminate),
            ProofRewriteRule::BV_SMULO_ELIM => BV_PROOF_REWRITE_CASE!(SmuloEliminate),
            ProofRewriteRule::BV_BITWISE_SLICING => BV_PROOF_REWRITE_CASE!(BitwiseSlicing),
            ProofRewriteRule::BV_REPEAT_ELIM => BV_PROOF_REWRITE_CASE!(RepeatEliminate),
            _ => Node::null(),
        }
    }

    fn expandDefinition(&self, node: &Node) -> Node {
        Self::eliminateOverflows(node)
    }
}

impl TheoryBVRewriter {
    /// Expand the six overflow predicates normally eliminated at preprocessing.
    pub fn eliminateOverflows(node: &Node) -> Node {
        if RewriteRule::<{ UaddoEliminate as u32 }>::applies(node) {
            RewriteRule::<{ UaddoEliminate as u32 }>::run::<false>(node)
        } else if RewriteRule::<{ SaddoEliminate as u32 }>::applies(node) {
            RewriteRule::<{ SaddoEliminate as u32 }>::run::<false>(node)
        } else if RewriteRule::<{ UmuloEliminate as u32 }>::applies(node) {
            RewriteRule::<{ UmuloEliminate as u32 }>::run::<false>(node)
        } else if RewriteRule::<{ SmuloEliminate as u32 }>::applies(node) {
            RewriteRule::<{ SmuloEliminate as u32 }>::run::<false>(node)
        } else if RewriteRule::<{ UsuboEliminate as u32 }>::applies(node) {
            RewriteRule::<{ UsuboEliminate as u32 }>::run::<false>(node)
        } else if RewriteRule::<{ SsuboEliminate as u32 }>::applies(node) {
            RewriteRule::<{ SsuboEliminate as u32 }>::run::<false>(node)
        } else {
            node.clone()
        }
    }

    fn RewriteBit(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ BitConst as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteUlt(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalUlt as u32 }>,
            RewriteRule<{ UltSelf as u32 }>,
            RewriteRule<{ UltOne as u32 }>,
            RewriteRule<{ UltOnes as u32 }>,
            RewriteRule<{ UltZero as u32 }>,
            RewriteRule<{ SignExtendUltConst as u32 }>,
            RewriteRule<{ ZeroExtendUltConst as u32 }>,
            RewriteRule<{ IneqElimConversion as u32 }>,
        >::apply(node);
        RewriteResponse::new(
            if resultNode == *node {
                REWRITE_DONE
            } else {
                REWRITE_AGAIN_FULL
            },
            resultNode,
        )
    }

    fn RewriteUltBv(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ EvalUltBv as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteSlt(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalSlt as u32 }>,
            RewriteRule<{ SltSelf as u32 }>,
            RewriteRule<{ MultSltMult as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteSltBv(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ EvalSltBv as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteUle(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalUle as u32 }>,
            RewriteRule<{ UleMax as u32 }>,
            RewriteRule<{ ZeroUle as u32 }>,
            RewriteRule<{ IneqElimConversion as u32 }>,
            RewriteRule<{ UleZero as u32 }>,
            RewriteRule<{ UleSelf as u32 }>,
            RewriteRule<{ UleEliminate as u32 }>,
        >::apply(node);
        RewriteResponse::new(
            if resultNode == *node {
                REWRITE_DONE
            } else {
                REWRITE_AGAIN
            },
            resultNode,
        )
    }

    fn RewriteSle(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalSle as u32 }>,
            RewriteRule<{ SleEliminate as u32 }>,
        >::apply(node);
        RewriteResponse::new(
            if resultNode == *node {
                REWRITE_DONE
            } else {
                REWRITE_AGAIN
            },
            resultNode,
        )
    }

    fn RewriteUgt(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ UgtUrem as u32 }>,
            RewriteRule<{ UgtEliminate as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_AGAIN, resultNode)
    }

    fn RewriteSgt(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ SgtEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN, resultNode)
    }

    fn RewriteUge(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ UgeEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN, resultNode)
    }

    fn RewriteSge(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ SgeEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteITEBv(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalITEBv as u32 }>,
            RewriteRule<{ BvIteConstCond as u32 }>,
            RewriteRule<{ BvIteEqualChildren as u32 }>,
        >::apply(node);
        // Equal branches must reach a fixpoint before BvIteConstChildren,
        // which can otherwise rewrite unsoundly. Return control to Rewriter.
        if resultNode != *node {
            return RewriteResponse::new(REWRITE_AGAIN, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ BvIteConstChildren as u32 }>,
            RewriteRule<{ BvIteEqualCond as u32 }>,
        >::apply(node);
        if resultNode != *node {
            return RewriteResponse::new(REWRITE_AGAIN, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ BvIteMergeThenIf as u32 }>,
            RewriteRule<{ BvIteMergeElseIf as u32 }>,
            RewriteRule<{ BvIteMergeThenElse as u32 }>,
            RewriteRule<{ BvIteMergeElseElse as u32 }>,
        >::apply(node);
        RewriteResponse::new(
            if resultNode == *node {
                REWRITE_DONE
            } else {
                REWRITE_AGAIN_FULL
            },
            resultNode,
        )
    }

    fn RewriteNot(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ NotIdemp as u32 }>,
            RewriteRule<{ EvalNot as u32 }>,
        >::apply(node);
        // NotIdemp removes every pair, then EvalNot folds any remaining NOT.
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteExtract(node: &TNode, prerewrite: bool) -> RewriteResponse {
        if RewriteRule::<{ ExtractConcat as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ ExtractConcat as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        if RewriteRule::<{ ExtractSignExtend as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ ExtractSignExtend as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        if RewriteRule::<{ ExtractNot as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ ExtractNot as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        if !prerewrite {
            TRY_REWRITE!(node, ExtractExtract);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ ExtractWhole as u32 }>,
            RewriteRule<{ ExtractMultLeadingBit as u32 }>,
            RewriteRule<{ ExtractConstant as u32 }>,
        >::apply(node);
        // ExtractExtract and ExtractConcat may need to alternate repeatedly.
        RewriteResponse::new(
            if resultNode != *node {
                REWRITE_AGAIN
            } else {
                REWRITE_DONE
            },
            resultNode,
        )
    }

    fn RewriteConcat(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        TRY_REWRITE!(node, ConcatFlatten);
        TRY_REWRITE!(node, ConcatExtractMerge);
        let resultNode = LinearRewriteStrategy::<
            ApplyRuleToChildren<{ Kind::BITVECTOR_CONCAT as i32 }, { ExtractWhole as u32 }>,
            RewriteRule<{ ConcatConstantMerge as u32 }>,
        >::apply(node);
        // Removing whole extracts can expose more concats to flatten.
        RewriteResponse::new(
            if resultNode != *node {
                REWRITE_AGAIN
            } else {
                REWRITE_DONE
            },
            resultNode,
        )
    }

    fn RewriteAnd(node: &TNode, prerewrite: bool) -> RewriteResponse {
        TRY_REWRITE!(node, AndSimplify);
        TRY_REWRITE!(node, AndOrXorConcatPullUp);
        if !prerewrite {
            TRY_REWRITE!(node, BitwiseSlicing);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn RewriteOr(node: &TNode, prerewrite: bool) -> RewriteResponse {
        TRY_REWRITE!(node, OrSimplify);
        TRY_REWRITE!(node, AndOrXorConcatPullUp);
        if !prerewrite {
            TRY_REWRITE!(node, BitwiseSlicing);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn RewriteXor(node: &TNode, prerewrite: bool) -> RewriteResponse {
        TRY_REWRITE!(node, XorSimplify);
        TRY_REWRITE!(node, XorZero);
        TRY_REWRITE!(node, AndOrXorConcatPullUp);
        if !prerewrite {
            TRY_REWRITE!(node, XorOnes);
            TRY_REWRITE!(node, BitwiseSlicing);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn RewriteXnor(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ XnorEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteNand(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ NandEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteNor(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ NorEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteComp(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ EvalComp as u32 }>>::apply(node);
        if *node == resultNode && RewriteRule::<{ BvComp as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ BvComp as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN, resultNode);
        }
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteConstBvSym(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ EvalConstBvSym as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteOverflow(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        // Constant folding is required for model evaluation. Nonconstant
        // predicates are expanded separately during preprocessing.
        if node.begin().all(TNode::isConst) {
            let nodeo = Self::eliminateOverflows(&Node::from(node));
            return RewriteResponse::new(REWRITE_AGAIN_FULL, nodeo);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn RewriteSize(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ SizeEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteEagerAtom(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ EvalEagerAtom as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteMult(node: &TNode, prerewrite: bool) -> RewriteResponse {
        TRY_REWRITE!(node, FlattenAssocCommut);
        TRY_REWRITE!(node, MultSimplify);
        if !prerewrite {
            TRY_REWRITE!(node, MultPow2);
            TRY_REWRITE!(node, MultDistribConst);
            TRY_REWRITE!(node, MultDistrib);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn RewriteAdd(node: &TNode, prerewrite: bool) -> RewriteResponse {
        if prerewrite {
            let resultNode =
                LinearRewriteStrategy::<RewriteRule<{ FlattenAssocCommut as u32 }>>::apply(node);
            return RewriteResponse::new(REWRITE_DONE, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ FlattenAssocCommut as u32 }>,
            RewriteRule<{ AddCombineLikeTerms as u32 }>,
        >::apply(node);
        if *node != resultNode {
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteSub(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<RewriteRule<{ SubEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteNeg(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalNeg as u32 }>,
            RewriteRule<{ NegIdemp as u32 }>,
            RewriteRule<{ NegSub as u32 }>,
        >::apply(node);
        if RewriteRule::<{ NegAdd as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ NegAdd as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        // Nested negations can leave a term that needs another rewrite.
        RewriteResponse::new(
            if resultNode != *node {
                REWRITE_AGAIN
            } else {
                REWRITE_DONE
            },
            resultNode,
        )
    }

    fn RewriteUdiv(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        if RewriteRule::<{ UdivPow2 as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ UdivPow2 as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalUdiv as u32 }>,
            RewriteRule<{ UdivZero as u32 }>,
            RewriteRule<{ UdivOne as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteUrem(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        if RewriteRule::<{ UremPow2 as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ UremPow2 as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalUrem as u32 }>,
            RewriteRule<{ UremOne as u32 }>,
            RewriteRule<{ UremSelf as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteSmod(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ SmodEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteSdiv(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ SdivEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteSrem(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ SremEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteShl(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        if RewriteRule::<{ ShlByConst as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ ShlByConst as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalShl as u32 }>,
            RewriteRule<{ ShiftZero as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteLshr(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        if RewriteRule::<{ LshrByConst as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ LshrByConst as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalLshr as u32 }>,
            RewriteRule<{ ShiftZero as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteAshr(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        if RewriteRule::<{ AshrByConst as u32 }>::applies(node) {
            let resultNode = RewriteRule::<{ AshrByConst as u32 }>::run::<false>(node);
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ EvalAshr as u32 }>,
            RewriteRule<{ ShiftZero as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteRepeat(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ RepeatEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteZeroExtend(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ ZeroExtendEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN, resultNode)
    }

    fn RewriteSignExtend(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ MergeSignExtend as u32 }>,
            RewriteRule<{ EvalSignExtend as u32 }>,
        >::apply(node);
        if resultNode != *node {
            return RewriteResponse::new(REWRITE_AGAIN, resultNode);
        }
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteRotateRight(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ RotateRightEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteRotateLeft(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ RotateLeftEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteRedor(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ RedorEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteRedand(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ RedandEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode)
    }

    fn RewriteEqual(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        // The source's pre/post branches have the same strategy and status.
        let resultNode = LinearRewriteStrategy::<
            RewriteRule<{ FailEq as u32 }>,
            RewriteRule<{ SimplifyEq as u32 }>,
            RewriteRule<{ ReflexivityEq as u32 }>,
        >::apply(node);
        RewriteResponse::new(REWRITE_DONE, resultNode)
    }

    fn RewriteNego(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ NegoEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN, resultNode)
    }

    fn RewriteSdivo(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        let resultNode =
            LinearRewriteStrategy::<RewriteRule<{ SdivoEliminate as u32 }>>::apply(node);
        RewriteResponse::new(REWRITE_AGAIN, resultNode)
    }

    fn IdentityRewrite(node: &TNode, _prerewrite: bool) -> RewriteResponse {
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn initializeRewrites(&mut self) {
        self.d_rewriteTable.fill(Self::IdentityRewrite);
        self.d_rewriteTable[Kind::EQUAL as usize] = Self::RewriteEqual;
        self.d_rewriteTable[Kind::BITVECTOR_BIT as usize] = Self::RewriteBit;
        self.d_rewriteTable[Kind::BITVECTOR_ULT as usize] = Self::RewriteUlt;
        self.d_rewriteTable[Kind::BITVECTOR_SLT as usize] = Self::RewriteSlt;
        self.d_rewriteTable[Kind::BITVECTOR_ULE as usize] = Self::RewriteUle;
        self.d_rewriteTable[Kind::BITVECTOR_SLE as usize] = Self::RewriteSle;
        self.d_rewriteTable[Kind::BITVECTOR_UGT as usize] = Self::RewriteUgt;
        self.d_rewriteTable[Kind::BITVECTOR_SGT as usize] = Self::RewriteSgt;
        self.d_rewriteTable[Kind::BITVECTOR_UGE as usize] = Self::RewriteUge;
        self.d_rewriteTable[Kind::BITVECTOR_SGE as usize] = Self::RewriteSge;
        self.d_rewriteTable[Kind::BITVECTOR_NOT as usize] = Self::RewriteNot;
        self.d_rewriteTable[Kind::BITVECTOR_CONCAT as usize] = Self::RewriteConcat;
        self.d_rewriteTable[Kind::BITVECTOR_AND as usize] = Self::RewriteAnd;
        self.d_rewriteTable[Kind::BITVECTOR_OR as usize] = Self::RewriteOr;
        self.d_rewriteTable[Kind::BITVECTOR_XOR as usize] = Self::RewriteXor;
        self.d_rewriteTable[Kind::BITVECTOR_XNOR as usize] = Self::RewriteXnor;
        self.d_rewriteTable[Kind::BITVECTOR_NAND as usize] = Self::RewriteNand;
        self.d_rewriteTable[Kind::BITVECTOR_NOR as usize] = Self::RewriteNor;
        self.d_rewriteTable[Kind::BITVECTOR_COMP as usize] = Self::RewriteComp;
        self.d_rewriteTable[Kind::BITVECTOR_MULT as usize] = Self::RewriteMult;
        self.d_rewriteTable[Kind::BITVECTOR_ADD as usize] = Self::RewriteAdd;
        self.d_rewriteTable[Kind::BITVECTOR_SUB as usize] = Self::RewriteSub;
        self.d_rewriteTable[Kind::BITVECTOR_NEG as usize] = Self::RewriteNeg;
        self.d_rewriteTable[Kind::BITVECTOR_UDIV as usize] = Self::RewriteUdiv;
        self.d_rewriteTable[Kind::BITVECTOR_UREM as usize] = Self::RewriteUrem;
        self.d_rewriteTable[Kind::BITVECTOR_SMOD as usize] = Self::RewriteSmod;
        self.d_rewriteTable[Kind::BITVECTOR_SDIV as usize] = Self::RewriteSdiv;
        self.d_rewriteTable[Kind::BITVECTOR_SREM as usize] = Self::RewriteSrem;
        self.d_rewriteTable[Kind::BITVECTOR_SHL as usize] = Self::RewriteShl;
        self.d_rewriteTable[Kind::BITVECTOR_LSHR as usize] = Self::RewriteLshr;
        self.d_rewriteTable[Kind::BITVECTOR_ASHR as usize] = Self::RewriteAshr;
        self.d_rewriteTable[Kind::BITVECTOR_EXTRACT as usize] = Self::RewriteExtract;
        self.d_rewriteTable[Kind::BITVECTOR_REPEAT as usize] = Self::RewriteRepeat;
        self.d_rewriteTable[Kind::BITVECTOR_ZERO_EXTEND as usize] = Self::RewriteZeroExtend;
        self.d_rewriteTable[Kind::BITVECTOR_SIGN_EXTEND as usize] = Self::RewriteSignExtend;
        self.d_rewriteTable[Kind::BITVECTOR_ROTATE_RIGHT as usize] = Self::RewriteRotateRight;
        self.d_rewriteTable[Kind::BITVECTOR_ROTATE_LEFT as usize] = Self::RewriteRotateLeft;
        self.d_rewriteTable[Kind::BITVECTOR_REDOR as usize] = Self::RewriteRedor;
        self.d_rewriteTable[Kind::BITVECTOR_REDAND as usize] = Self::RewriteRedand;
        self.d_rewriteTable[Kind::BITVECTOR_ULTBV as usize] = Self::RewriteUltBv;
        self.d_rewriteTable[Kind::BITVECTOR_SLTBV as usize] = Self::RewriteSltBv;
        self.d_rewriteTable[Kind::BITVECTOR_ITE as usize] = Self::RewriteITEBv;
        self.d_rewriteTable[Kind::BITVECTOR_NEGO as usize] = Self::RewriteNego;
        self.d_rewriteTable[Kind::BITVECTOR_SDIVO as usize] = Self::RewriteSdivo;
        self.d_rewriteTable[Kind::BITVECTOR_EAGER_ATOM as usize] = Self::RewriteEagerAtom;
        self.d_rewriteTable[Kind::BITVECTOR_SIZE as usize] = Self::RewriteSize;
        self.d_rewriteTable[Kind::CONST_BITVECTOR_SYMBOLIC as usize] = Self::RewriteConstBvSym;
        self.d_rewriteTable[Kind::BITVECTOR_SADDO as usize] = Self::RewriteOverflow;
        self.d_rewriteTable[Kind::BITVECTOR_UADDO as usize] = Self::RewriteOverflow;
        self.d_rewriteTable[Kind::BITVECTOR_SMULO as usize] = Self::RewriteOverflow;
        self.d_rewriteTable[Kind::BITVECTOR_UMULO as usize] = Self::RewriteOverflow;
        self.d_rewriteTable[Kind::BITVECTOR_SSUBO as usize] = Self::RewriteOverflow;
        self.d_rewriteTable[Kind::BITVECTOR_USUBO as usize] = Self::RewriteOverflow;
    }
}
