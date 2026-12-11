//! Port of src/theory/strings/strings_rewriter.{h,cpp}.
//!
//! Rewrite rules for string-specific operators in theory of strings.
//!
//! The statistics of the rewrites applied, an argument of the constructor,
//! wait for the port of the statistics registry. Tracing is omitted in the
//! safe build.

use std::ops::Deref;
use std::rc::Rc;

use super::arith_entail::ArithEntail;
use super::rewrites::Rewrite;
use super::sequences_rewriter::SequencesRewriter;
use super::strings_entail::StringsEntail;
use super::theory_strings_utils::utils;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::theory::theory_rewriter::{
    REWRITE_AGAIN_FULL, REWRITE_DONE, RewriteResponse, TheoryRewriter, TheoryRewriter_data,
};
use crate::util::string::String;
use crate::{Assert, Kind, ProofRewriteRule, Rational};

/// An extension of SequencesRewriter that handles operators that
/// are specific to strings (and cannot be applied to sequences).
pub struct StringsRewriter {
    pub base: SequencesRewriter,
    /// The cardinality of the alphabet
    d_alphaCard: u32,
}

impl Deref for StringsRewriter {
    type Target = SequencesRewriter;

    fn deref(&self) -> &SequencesRewriter {
        &self.base
    }
}

impl StringsRewriter {
    pub fn new(
        nm: &NodeManager,
        ae: &Rc<ArithEntail>,
        se: &Rc<StringsEntail>,
        alphaCard: Option<u32>,
    ) -> Self {
        Self {
            base: SequencesRewriter::new(nm, ae, se),
            d_alphaCard: alphaCard.unwrap_or(196608),
        }
    }

    /// rewrite string to integer
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.to_int( s )
    /// Returns the rewritten form of n.
    pub fn rewriteStrToInt(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_STOI);
        let nm = self.nodeManager();
        if node[0].isConst() {
            let s = node[0].getConst::<String>();
            let ret = if s.isNumber() {
                nm.mkConstInt(&s.toNumber())
            } else {
                nm.mkConstInt(&Rational::from(-1))
            };
            return self.returnRewrite(node, ret, Rewrite::STOI_EVAL);
        } else if node[0].getKind() == Kind::STRING_CONCAT {
            for nc in &node[0] {
                if nc.isConst() && !nc.getConst::<String>().isNumber() {
                    let ret = nm.mkConstInt(&Rational::from(-1));
                    return self.returnRewrite(node, ret, Rewrite::STOI_CONCAT_NONNUM);
                }
            }
        }
        Node::from(node)
    }

    /// rewrite integer to string
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.from_int( i )
    /// Returns the rewritten form of n.
    pub fn rewriteIntToStr(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_ITOS);
        let nm = self.nodeManager();
        if node[0].isConst() {
            let r = node[0].getConst::<Rational>();
            let ret = if r.sgn() == -1 {
                nm.mkConst(&String::new_str("", None))
            } else {
                let stmp = r.getNumerator().toString(None);
                Assert!(!stmp.starts_with('-'));
                nm.mkConst(&String::new_str(&stmp, None))
            };
            return self.returnRewrite(node, ret, Rewrite::ITOS_EVAL);
        }
        Node::from(node)
    }

    /// rewrite string convert
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.to_lower( s ) and str.toupper( s )
    /// Returns the rewritten form of n.
    pub fn rewriteStrConvert(&self, node: &TNode) -> Node {
        let nk = node.getKind();
        Assert!(nk == Kind::STRING_TO_LOWER || nk == Kind::STRING_TO_UPPER);
        let nm = self.nodeManager();
        if node[0].isConst() {
            let mut nvec = node[0].getConst::<String>().getVec().clone();
            for newChar in &mut nvec {
                // transform it
                // upper 65 ... 90
                // lower 97 ... 122
                if nk == Kind::STRING_TO_UPPER {
                    if (97..=122).contains(newChar) {
                        *newChar -= 32;
                    }
                } else if (65..=90).contains(newChar) {
                    *newChar += 32;
                }
            }
            let retNode = nm.mkConst(&String::new(nvec));
            return self.returnRewrite(node, retNode, Rewrite::STR_CONV_CONST);
        } else if node[0].getKind() == Kind::STRING_CONCAT {
            let mut concatBuilder = NodeBuilder::new(nm, Some(Kind::STRING_CONCAT));
            for nc in &node[0] {
                concatBuilder.append(nm.mkNode(nk, nc));
            }
            // to_lower( x1 ++ x2 ) --> to_lower( x1 ) ++ to_lower( x2 )
            let retNode = concatBuilder.constructNode();
            return self.returnRewrite(node, retNode, Rewrite::STR_CONV_MINSCOPE_CONCAT);
        } else if node[0].getKind() == Kind::STRING_TO_LOWER
            || node[0].getKind() == Kind::STRING_TO_UPPER
        {
            // to_lower( to_lower( x ) ) --> to_lower( x )
            // to_lower( toupper( x ) ) --> to_lower( x )
            let retNode = nm.mkNode(nk, &node[0][0]);
            return self.returnRewrite(node, retNode, Rewrite::STR_CONV_IDEM);
        } else if node[0].getKind() == Kind::STRING_ITOS {
            // to_lower( str.from.int( x ) ) --> str.from.int( x )
            return self.returnRewrite(node, Node::from(&node[0]), Rewrite::STR_CONV_ITOS);
        }
        Node::from(node)
    }

    /// rewrite string less than
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.<( t, s )
    /// Returns the rewritten form of n.
    pub fn rewriteStringLt(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_LT);
        let nm = self.nodeManager();
        // eliminate s < t ---> s != t AND s <= t
        let retNode = nm.mkNode(
            Kind::AND,
            (
                &n[0].eqNode(&n[1]).negate(),
                &nm.mkNode(Kind::STRING_LEQ, (&n[0], &n[1])),
            ),
        );
        self.returnRewrite(n, retNode, Rewrite::STR_LT_ELIM)
    }

    /// rewrite string less than or equal
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.<=( t, s )
    /// Returns the rewritten form of n.
    pub fn rewriteStringLeq(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_LEQ);
        let nm = self.nodeManager();
        if n[0] == n[1] {
            let ret = nm.mkConst(&true);
            return self.returnRewrite(n, ret, Rewrite::STR_LEQ_ID);
        }
        if n[0].isConst() && n[1].isConst() {
            let s = n[0].getConst::<String>();
            let t = n[1].getConst::<String>();
            let ret = nm.mkConst(&s.isLeq(&t));
            return self.returnRewrite(n, ret, Rewrite::STR_LEQ_EVAL);
        }
        // empty strings
        for i in 0..2 {
            if n[i].isConst() && n[i].getConst::<String>().empty() {
                let ret = if i == 0 {
                    nm.mkConst(&true)
                } else {
                    n[0].eqNode(&n[1])
                };
                return self.returnRewrite(n, ret, Rewrite::STR_LEQ_EMPTY);
            }
        }

        let mut n1: Vec<Node> = Vec::new();
        utils::getConcat(&n[0], &mut n1);
        let mut n2: Vec<Node> = Vec::new();
        utils::getConcat(&n[1], &mut n2);
        Assert!(!n1.is_empty() && !n2.is_empty());

        // constant prefixes
        if n1[0].isConst() && n2[0].isConst() && n1[0] != n2[0] {
            let s = n1[0].getConst::<String>();
            let t = n2[0].getConst::<String>();
            let prefixLen = s.size().min(t.size());
            let s = s.prefix(prefixLen);
            let t = t.prefix(prefixLen);
            // if the prefixes are not the same, then we can already decide the outcome
            if s != t {
                let ret = nm.mkConst(&s.isLeq(&t));
                return self.returnRewrite(n, ret, Rewrite::STR_LEQ_CPREFIX);
            }
        }
        Node::from(n)
    }

    /// rewrite str.from_code
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.from_code( t )
    /// Returns the rewritten form of n.
    pub fn rewriteStringFromCode(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_FROM_CODE);
        let nm = self.nodeManager();

        if n[0].isConst() {
            let i = n[0].getConst::<Rational>().getNumerator();
            let ret = if i >= 0 && i < self.d_alphaCard {
                let svec = vec![i.toUnsignedInt()];
                nm.mkConst(&String::new(svec))
            } else {
                nm.mkConst(&String::new_str("", None))
            };
            return self.returnRewrite(n, ret, Rewrite::FROM_CODE_EVAL);
        }
        Node::from(n)
    }

    /// rewrite str.to_code
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.to_code( t )
    /// Returns the rewritten form of n.
    pub fn rewriteStringToCode(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_TO_CODE);
        if n[0].isConst() {
            let nm = self.nodeManager();
            let s = n[0].getConst::<String>();
            let ret = if s.size() == 1 {
                let vec = s.getVec();
                Assert!(vec.len() == 1);
                nm.mkConstInt(&Rational::from(vec[0]))
            } else {
                nm.mkConstInt(&Rational::from(-1))
            };
            return self.returnRewrite(n, ret, Rewrite::TO_CODE_EVAL);
        }
        Node::from(n)
    }

    /// rewrite is digit
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.is_digit( t )
    /// Returns the rewritten form of n.
    pub fn rewriteStringIsDigit(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_IS_DIGIT);
        let nm = self.nodeManager();
        // eliminate str.is_digit(s) ----> 48 <= str.to_code(s) <= 57
        let t = nm.mkNode(Kind::STRING_TO_CODE, &n[0]);
        let retNode = nm.mkNode(
            Kind::AND,
            (
                &nm.mkNode(Kind::LEQ, (&nm.mkConstInt(&Rational::from(48)), &t)),
                &nm.mkNode(Kind::LEQ, (&t, &nm.mkConstInt(&Rational::from(57)))),
            ),
        );
        self.returnRewrite(n, retNode, Rewrite::IS_DIGIT_ELIM)
    }

    /// rewrite string unit
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.unit( t )
    /// Returns the rewritten form of n.
    pub fn rewriteStringUnit(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_UNIT);
        let nm = self.nodeManager();
        if n[0].isConst() {
            let i = n[0].getConst::<Rational>().getNumerator();
            if i >= 0 && i < self.d_alphaCard {
                let svec = vec![i.toUnsignedInt()];
                let ret = nm.mkConst(&String::new(svec));
                return self.returnRewrite(n, ret, Rewrite::SEQ_UNIT_EVAL);
            }
        }
        Node::from(n)
    }
}

impl TheoryRewriter for StringsRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        self.base.TheoryRewriter_data()
    }

    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        let retNode = match node.getKind() {
            Kind::STRING_LT => self.rewriteStringLt(node),
            Kind::STRING_LEQ => self.rewriteStringLeq(node),
            Kind::STRING_TO_LOWER | Kind::STRING_TO_UPPER => self.rewriteStrConvert(node),
            Kind::STRING_IS_DIGIT => self.rewriteStringIsDigit(node),
            Kind::STRING_ITOS => self.rewriteIntToStr(node),
            Kind::STRING_STOI => self.rewriteStrToInt(node),
            Kind::STRING_TO_CODE => self.rewriteStringToCode(node),
            Kind::STRING_FROM_CODE => self.rewriteStringFromCode(node),
            Kind::STRING_UNIT => self.rewriteStringUnit(node),
            _ => return self.base.postRewrite(node),
        };

        if *node != retNode {
            return RewriteResponse::new(REWRITE_AGAIN_FULL, retNode);
        }
        RewriteResponse::new(REWRITE_DONE, retNode)
    }

    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        self.base.preRewrite(node)
    }

    fn rewriteEqualityExt(&self, node: &Node) -> Node {
        self.base.rewriteEqualityExt(node)
    }

    /// eikon: SEQ_EVAL_OP calls the virtual postRewrite, which here is
    /// SequencesRewriter's. This class's own cases are operators on strings,
    /// to which that rule does not apply.
    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        self.base.rewriteViaRule(id, n)
    }
}
