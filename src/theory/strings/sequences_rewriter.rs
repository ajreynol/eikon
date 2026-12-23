//! Port of src/theory/strings/sequences_rewriter.{h,cpp}.
//!
//! Rewriter for the theory of strings and sequences.
//!
//! Tracing is omitted in the safe build.

use std::rc::Rc;

use super::arith_entail::ArithEntail;
use super::regexp_entail::RegExpEntail;
use super::rewrites::Rewrite;
use super::skolem_cache::SkolemCache;
use super::strings_entail::StringsEntail;
use super::theory_strings_utils::utils;
use super::word::Word;
use crate::expr::kind::kindToTheoryId;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::type_node::TypeNode;
use crate::theory::theory_id::THEORY_STRINGS;
use crate::theory::theory_rewriter::{
    REWRITE_AGAIN_FULL, REWRITE_DONE, RewriteResponse, TheoryRewriteCtx, TheoryRewriter,
    TheoryRewriter_data,
};
use crate::util::hash::HashSet;
use crate::util::regexp::RegExpLoop;
use crate::util::statistics_stats::HistogramStat;
use crate::util::string::String;
use crate::{Assert, AssertEqual, Kind, ProofRewriteRule, Rational, Unimplemented};

pub struct SequencesRewriter {
    pub base: TheoryRewriter_data,
    /// The arithmetic entailment module
    d_arithEntail: Rc<ArithEntail>,
    /// Instance of the entailment checker for strings.
    d_stringsEntail: Rc<StringsEntail>,
    /// The rewriter statistics. eikon: a proxy of its own, where cvc5 points to
    /// that of the theory of strings.
    d_statistics: Option<HistogramStat<Rewrite>>,
    /// Common constants
    d_sigmaStar: Node,
    d_true: Node,
    d_false: Node,
}

impl SequencesRewriter {
    pub fn new(
        nm: &NodeManager,
        ae: &Rc<ArithEntail>,
        se: &Rc<StringsEntail>,
        statistics: Option<HistogramStat<Rewrite>>,
    ) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_arithEntail: ae.clone(),
            d_stringsEntail: se.clone(),
            d_statistics: statistics,
            d_sigmaStar: nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::REGEXP_ALLCHAR, ())),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
        };
        use ProofRewriteRule::*;
        use TheoryRewriteCtx::*;
        for (rule, ctx) in [
            (RE_LOOP_ELIM, PRE_DSL),
            (RE_EQ_ELIM, PRE_DSL),
            (MACRO_RE_INTER_UNION_INCLUSION, PRE_DSL),
            (STR_IN_RE_EVAL, DSL_SUBCALL),
            (STR_IN_RE_CONSUME, PRE_DSL),
            (STR_IN_RE_CONCAT_STAR_CHAR, PRE_DSL),
            (STR_IN_RE_SIGMA, PRE_DSL),
            (STR_IN_RE_SIGMA_STAR, PRE_DSL),
            (MACRO_SUBSTR_STRIP_SYM_LENGTH, POST_DSL),
            (MACRO_STR_INDEXOF_STRIP_SYM_LENGTH, POST_DSL),
            (MACRO_STR_INDEXOF_STRIP_CONST_PREFIX, POST_DSL),
            (MACRO_STR_CTN_CONST_SPLIT, POST_DSL),
            (STR_CTN_MULTISET_SUBSET, DSL_SUBCALL),
            (MACRO_STR_EQ_LEN_UNIFY_PREFIX, POST_DSL),
            (MACRO_STR_EQ_LEN_UNIFY, POST_DSL),
            (STR_INDEXOF_RE_EVAL, POST_DSL),
            (STR_REPLACE_RE_EVAL, POST_DSL),
            (STR_REPLACE_RE_ALL_EVAL, POST_DSL),
            (MACRO_STR_CONST_NCTN_CONCAT, DSL_SUBCALL),
            (MACRO_STR_IN_RE_INCLUSION, POST_DSL),
            (MACRO_STR_STRIP_ENDPOINTS, POST_DSL),
            (MACRO_STR_SPLIT_CTN, POST_DSL),
            // MACRO_RE_INTER_UNION_CONST_ELIM should always be called at post-dsl
            // as it is partly subsumed by RARE rewrites for intersection.
            (MACRO_RE_INTER_UNION_CONST_ELIM, POST_DSL),
            (MACRO_STR_COMPONENT_CTN, POST_DSL),
            // MACRO_STR_COMPONENT_NCTN is used during subcalls, since it may be
            // used to prove conditions of RARE rules, e.g. for
            // str-eq-ctn-full-false1.
            (MACRO_STR_COMPONENT_NCTN, DSL_SUBCALL),
            (SEQ_EVAL_OP, DSL_SUBCALL),
        ] {
            ret.registerProofRewriteRule(rule, ctx);
        }
        ret
    }

    /// The underlying entailment utilities
    pub fn getArithEntail(&self) -> &Rc<ArithEntail> {
        &self.d_arithEntail
    }

    pub fn getStringsEntail(&self) -> &Rc<StringsEntail> {
        &self.d_stringsEntail
    }

    /// rewrite equality
    ///
    /// This method returns a formula that is equivalent to the equality between
    /// two strings s = t, given by node. The result of rewrite is one of
    /// { s = t, t = s, true, false }.
    pub fn rewriteEquality(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::EQUAL);
        if node[0] == node[1] {
            return self.returnRewrite(node, self.d_true.clone(), Rewrite::EQ_REFL);
        } else if node[0].isConst() && node[1].isConst() {
            return self.returnRewrite(node, self.d_false.clone(), Rewrite::EQ_CONST_FALSE);
        }
        // standard ordering
        if node[0] > node[1] {
            let ret = self.nodeManager().mkNode(Kind::EQUAL, (&node[1], &node[0]));
            return self.returnRewrite(node, ret, Rewrite::EQ_SYM);
        }
        Node::from(node)
    }

    /// rewrite string equality extended
    ///
    /// This method returns a formula that is equivalent to the equality between
    /// two strings s = t, given by node. It is called by rewriteEqualityExt.
    fn rewriteStrEqualityExt(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::EQUAL && node[0].getType(None).isStringLike());
        let stype = node[0].getType(None);

        let mut hasStrTerm = false;
        for r in 0..2 {
            if !node[r].isConst() && kindToTheoryId(node[r].getKind()) == THEORY_STRINGS {
                hasStrTerm = true;
                break;
            }
        }
        if !hasStrTerm {
            // equality between variables and constants, no rewrites apply
            return Node::from(node);
        }

        let nm = self.nodeManager();
        // ( ~contains( s, t ) V ~contains( t, s ) ) => ( s == t ---> false )
        for r in 0..2 {
            // must call rewrite contains directly to avoid infinite loop
            let mut ctn = nm.mkNode(Kind::STRING_CONTAINS, (&node[r], &node[1 - r]));
            let mut prev = ctn.clone();
            ctn = self.rewriteContains(&ctn);
            Assert!(!ctn.isNull());
            if ctn != prev && ctn.getKind() == Kind::STRING_CONTAINS {
                // this frees the first one, and keeps the second one
                prev.clone_from(&ctn);
                ctn = self.rewriteContains(&ctn);
                Assert!(!ctn.isNull());
            }
            if ctn.isConst() {
                if !*ctn.getConst::<bool>() {
                    return self.returnRewrite(node, ctn, Rewrite::EQ_NCTN);
                } else {
                    // definitely contains but not syntactically equal
                    // We may be able to simplify, e.g.
                    //  str.++( x, "a" ) == "a"  ----> x = ""
                }
            }
        }

        let mut c: [Vec<Node>; 2] = Default::default();
        for i in 0..2 {
            utils::getConcat(&node[i], &mut c[i]);
        }

        // check if the prefix, suffix mismatches
        //   For example, str.++( x, "a", y ) == str.++( x, "bc", z ) ---> false
        let minsize = c[0].len().min(c[1].len());
        for r in 0..2 {
            for i in 0..minsize {
                let index1 = if r == 0 { i } else { (c[0].len() - 1) - i };
                let index2 = if r == 0 { i } else { (c[1].len() - 1) - i };
                let s = &c[0][index1];
                let t = &c[1][index2];
                if s.isConst() && t.isConst() {
                    let lenS = Word::getLength(s);
                    let lenT = Word::getLength(t);
                    let lenShort = lenS.min(lenT);
                    let isSameFix = if r == 1 {
                        Word::rstrncmp(s, t, lenShort)
                    } else {
                        Word::strncmp(s, t, lenShort)
                    };
                    if !isSameFix {
                        let ret = nm.mkConst(&false);
                        return self.returnRewrite(node, ret, Rewrite::EQ_NFIX);
                    }
                }
                if s != t {
                    break;
                }
            }
        }

        // ------- equality unification
        let mut changed = false;
        for i in 0..2 {
            while !c[0].is_empty() && !c[1].is_empty() && c[0].last() == c[1].last() {
                c[0].pop();
                c[1].pop();
                changed = true;
            }
            // splice constants
            if !c[0].is_empty()
                && !c[1].is_empty()
                && c[0].last().unwrap().isConst()
                && c[1].last().unwrap().isConst()
            {
                let cs = [c[0].last().unwrap().clone(), c[1].last().unwrap().clone()];
                let csl = [Word::getLength(&cs[0]), Word::getLength(&cs[1])];
                let larger = if csl[0] > csl[1] { 0 } else { 1 };
                let smallerSize = csl[1 - larger];
                if cs[1 - larger]
                    == (if i == 0 {
                        Word::suffix(&cs[larger], smallerSize)
                    } else {
                        Word::prefix(&cs[larger], smallerSize)
                    })
                {
                    let sizeDiff = csl[larger] - smallerSize;
                    *c[larger].last_mut().unwrap() = if i == 0 {
                        Word::prefix(&cs[larger], sizeDiff)
                    } else {
                        Word::suffix(&cs[larger], sizeDiff)
                    };
                    c[1 - larger].pop();
                    changed = true;
                }
            }
            for cj in &mut c {
                cj.reverse();
            }
        }
        if changed {
            // e.g. x++y = x++z ---> y = z, "AB" ++ x = "A" ++ y --> "B" ++ x = y
            let s1 = utils::mkConcat(&c[0], &stype);
            let s2 = utils::mkConcat(&c[1], &stype);
            if s1 != node[0] || s2 != node[1] {
                let new_ret = s1.eqNode(&s2);
                // We generally don't apply the extended equality rewriter if the
                // original node was an equality but we may be able to do additional
                // rewriting here, e.g.,
                // x++y = "" --> x = "" and y = ""
                return self.returnRewrite(node, new_ret, Rewrite::STR_EQ_UNIFY);
            }
        }

        // ------- rewrites for (= "" _)
        let empty = Word::mkEmptyWord(&stype);
        for i in 0..2 {
            if node[i] == empty {
                let ne = &node[1 - i];
                if ne.getKind() == Kind::STRING_REPLACE {
                    // (= "" (str.replace x y x)) ---> (= x "")
                    if ne[0] == ne[2] {
                        let ret = nm.mkNode(Kind::EQUAL, (&ne[0], &*empty));
                        return self.returnRewrite(node, ret, Rewrite::STR_EMP_REPL_X_Y_X);
                    }

                    // (= "" (str.replace x y "A")) ---> (and (= x "") (not (= y "")))
                    if self.d_stringsEntail.checkNonEmpty(&ne[2]) {
                        let ret = nm.mkNode(
                            Kind::AND,
                            (
                                &nm.mkNode(Kind::EQUAL, (&ne[0], &*empty)),
                                &nm.mkNode(Kind::NOT, nm.mkNode(Kind::EQUAL, (&ne[1], &*empty))),
                            ),
                        );
                        return self.returnRewrite(node, ret, Rewrite::STR_EMP_REPL_EMP);
                    }

                    // (= "" (str.replace x "A" "")) ---> (str.prefix x "A")
                    if self.d_stringsEntail.checkLengthOne(&ne[1], Some(true)) && ne[2] == empty {
                        let ret = nm.mkNode(Kind::STRING_PREFIX, (&ne[0], &ne[1]));
                        return self.returnRewrite(node, ret, Rewrite::STR_EMP_REPL_EMP);
                    }
                } else if ne.getKind() == Kind::STRING_SUBSTR {
                    let zero = nm.mkConstInt(&Rational::from(0));

                    if self.d_arithEntail.check_zero(&ne[1], Some(false), None)
                        && self.d_arithEntail.check_zero(&ne[2], Some(true), None)
                    {
                        // (= "" (str.substr x 0 m)) ---> (= "" x) if m > 0
                        if ne[1] == zero {
                            let ret = nm.mkNode(Kind::EQUAL, (&ne[0], &*empty));
                            return self.returnRewrite(node, ret, Rewrite::STR_EMP_SUBSTR_LEQ_LEN);
                        }

                        // (= "" (str.substr x n m)) ---> (<= (str.len x) n)
                        // if n >= 0 and m > 0
                        let ret = nm.mkNode(
                            Kind::LEQ,
                            (&*nm.mkNode(Kind::STRING_LENGTH, &ne[0]), &ne[1]),
                        );
                        return self.returnRewrite(node, ret, Rewrite::STR_EMP_SUBSTR_LEQ_LEN);
                    }

                    // (= "" (str.substr "A" 0 z)) ---> (<= z 0)
                    if self.d_stringsEntail.checkNonEmpty(&ne[0]) && ne[1] == zero {
                        let ret = nm.mkNode(Kind::LEQ, (&ne[2], &*zero));
                        return self.returnRewrite(node, ret, Rewrite::STR_EMP_SUBSTR_LEQ_Z);
                    }
                }
            }
        }

        // ------- rewrites for (= (str.replace _ _ _) _)
        for i in 0..2 {
            if node[i].getKind() == Kind::STRING_REPLACE {
                let repl = &node[i];
                let x = &node[1 - i];

                // (= "A" (str.replace "" x y)) ---> (and (= x "") (= y "A"))
                if self.d_stringsEntail.checkNonEmpty(x) && repl[0] == empty {
                    let ret = nm.mkNode(Kind::AND, (&repl[1].eqNode(&empty), &repl[2].eqNode(x)));
                    return self.returnRewrite(node, ret, Rewrite::STR_EQ_REPL_EMP);
                }

                // (= x (str.replace y x y)) ---> (= x y)
                if repl[0] == repl[2] && *x == repl[1] {
                    let ret = nm.mkNode(Kind::EQUAL, (x, &repl[0]));
                    return self.returnRewrite(node, ret, Rewrite::STR_EQ_REPL_TO_EQ);
                }

                // (= x (str.replace x "A" "B")) ---> (not (str.contains x "A"))
                if *x == repl[0] {
                    let eq = self.rewriteEquality(&nm.mkNode(Kind::EQUAL, (&repl[1], &repl[2])));
                    if eq.isConst() && !*eq.getConst::<bool>() {
                        let ret =
                            nm.mkNode(Kind::NOT, nm.mkNode(Kind::STRING_CONTAINS, (x, &repl[1])));
                        return self.returnRewrite(node, ret, Rewrite::STR_EQ_REPL_NOT_CTN);
                    }
                }

                // (= (str.replace x y z) z) --> (or (= x y) (= x z))
                // if (str.len y) = (str.len z)
                if repl[2] == *x {
                    let lenY = nm.mkNode(Kind::STRING_LENGTH, &repl[1]);
                    let lenZ = nm.mkNode(Kind::STRING_LENGTH, &repl[2]);
                    if self.d_arithEntail.checkEq(&lenY, &lenZ) {
                        let ret = nm.mkNode(
                            Kind::OR,
                            (
                                &nm.mkNode(Kind::EQUAL, (&repl[0], &repl[1])),
                                &nm.mkNode(Kind::EQUAL, (&repl[0], &repl[2])),
                            ),
                        );
                        return self.returnRewrite(node, ret, Rewrite::STR_EQ_REPL_TO_DIS);
                    }
                }
            }
        }

        // Try to rewrite (= x y) into a conjunction of equalities based on length
        // entailment.
        //
        // (<= (str.len x) (str.++ y1 ... yn)) AND (= x (str.++ y1 ... yn)) --->
        //  (and (= x (str.++ y1' ... ym')) (= y1'' "") ... (= yk'' ""))
        //
        // where yi' and yi'' correspond to some yj and
        //   (<= (str.len x) (str.++ y1' ... ym'))
        let new_ret = self.rewriteViaStrEqLenUnifyPrefix(node);
        if !new_ret.isNull() {
            return self.returnRewrite(node, new_ret, Rewrite::STR_EQ_CONJ_LEN_ENTAIL);
        }

        // (= (str.++ x_1 ... x_i x_{i + 1} ... x_n)
        //    (str.++ y_1 ... y_j y_{j + 1} ... y_m)) --->
        //  (and (= (str.++ x_1 ... x_i) (str.++ y_1 ... y_j))
        //       (= (str.++ x_{i + 1} ... x_n) (str.++ y_{j + 1} ... y_m)))
        //
        // if (str.len (str.++ x_1 ... x_i)) = (str.len (str.++ y_1 ... y_j))
        //
        // This rewrite performs length-based equality splitting: If we can show
        // that two prefixes have the same length, we can split an equality into
        // two equalities, one over the prefixes and another over the suffixes.
        let mut rule = Rewrite::NONE;
        let new_ret = self.rewriteViaStrEqLenUnify(node, &mut rule);
        if !new_ret.isNull() {
            return self.returnRewrite(node, new_ret, rule);
        }

        Node::from(node)
    }

    /// rewrite arithmetic equality extended
    ///
    /// This method returns a formula that is equivalent to the equality between
    /// two arithmetic string terms s = t, given by node. t is called by
    /// rewriteEqualityExt.
    fn rewriteArithEqualityExt(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::EQUAL && node[0].getType(None).isInteger());

        // cases where we can solve the equality

        // notice we cannot rewrite str.to.int(x)=n to x="n" due to leading zeroes.

        Node::from(node)
    }

    /// rewrite string length
    /// This is the entry point for post-rewriting terms node of the form
    ///   str.len( t )
    /// Returns the rewritten form of node.
    pub fn rewriteLength(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_LENGTH);
        let nm = self.nodeManager();
        let nk0 = node[0].getKind();
        if node[0].isConst() {
            let retNode = nm.mkConstInt(&Rational::from(Word::getLength(&node[0]) as u64));
            return self.returnRewrite(node, retNode, Rewrite::LEN_EVAL);
        } else if nk0 == Kind::STRING_CONCAT {
            let tmpNode = &node[0];
            let mut node_vec: Vec<Node> = Vec::new();
            for tc in tmpNode {
                if tc.isConst() {
                    node_vec.push(nm.mkConstInt(&Rational::from(Word::getLength(tc) as u64)));
                } else {
                    node_vec.push(nm.mkNode(Kind::STRING_LENGTH, tc));
                }
            }
            let retNode = nm.mkNode(Kind::ADD, &node_vec);
            return self.returnRewrite(node, retNode, Rewrite::LEN_CONCAT);
        } else if nk0 == Kind::STRING_REPLACE || nk0 == Kind::STRING_REPLACE_ALL {
            let len1 = nm.mkNode(Kind::STRING_LENGTH, &node[0][1]);
            let len2 = nm.mkNode(Kind::STRING_LENGTH, &node[0][2]);
            if self.d_arithEntail.checkEq(&len1, &len2) {
                // len( y ) == len( z ) => len( str.replace( x, y, z ) ) ---> len( x )
                let retNode = nm.mkNode(Kind::STRING_LENGTH, &node[0][0]);
                return self.returnRewrite(node, retNode, Rewrite::LEN_REPL_INV);
            }
        } else if matches!(
            nk0,
            Kind::STRING_TO_LOWER | Kind::STRING_TO_UPPER | Kind::STRING_REV | Kind::STRING_UPDATE
        ) {
            // len( f( x ) ) == len( x ) where f is to_lower, to_upper, or rev.
            // len( update( x, n, y ) ) = len( x )
            let retNode = nm.mkNode(Kind::STRING_LENGTH, &node[0][0]);
            return self.returnRewrite(node, retNode, Rewrite::LEN_CONV_INV);
        } else if nk0 == Kind::SEQ_UNIT || nk0 == Kind::STRING_UNIT {
            let retNode = nm.mkConstInt(&Rational::from(1));
            return self.returnRewrite(node, retNode, Rewrite::LEN_SEQ_UNIT);
        }
        Node::from(node)
    }

    // TODO (#1180) add rewrite
    //  str.++( str.substr( x, n1, n2 ), str.substr( x, n1+n2, n3 ) ) --->
    //  str.substr( x, n1, n2+n3 )
    /// rewrite concat
    /// This is the entry point for post-rewriting terms node of the form
    ///   str.++( t1, .., tn )
    /// Returns the rewritten form of node.
    pub fn rewriteConcat(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_CONCAT);
        let mut node_vec: Vec<Node> = Vec::new();
        // The current run of constant children. We combine it into one constant
        // when the run ends, since combining the constants one at a time would take
        // quadratic time in the length of the run.
        let mut preNodes: Vec<Node> = Vec::new();
        let mkPreNode = |preNodes: &[Node]| {
            if preNodes.len() == 1 {
                preNodes[0].clone()
            } else {
                Word::mkWordFlatten(preNodes)
            }
        };
        for tmpNode in node {
            let mut tmpNode = tmpNode;
            if tmpNode.getKind() == Kind::STRING_CONCAT {
                let mut j = 0;
                // combine the first term with the previous constant if applicable
                if !preNodes.is_empty() {
                    if tmpNode[0].isConst() {
                        preNodes.push(Node::from(&tmpNode[0]));
                        node_vec.push(mkPreNode(&preNodes));
                    } else {
                        node_vec.push(mkPreNode(&preNodes));
                        node_vec.push(Node::from(&tmpNode[0]));
                    }
                    preNodes.clear();
                    j += 1;
                }
                // insert the middle terms to node_vec
                let last = tmpNode.getNumChildren() - 1;
                for k in j..last {
                    node_vec.push(Node::from(&tmpNode[k]));
                }
                // take the last term as the current
                tmpNode = &tmpNode[last];
            }
            if !tmpNode.isConst() {
                if !preNodes.is_empty() {
                    let preNode = mkPreNode(&preNodes);
                    if !Word::isEmpty(&preNode) {
                        node_vec.push(preNode);
                    }
                    preNodes.clear();
                }
                node_vec.push(Node::from(tmpNode));
            } else {
                preNodes.push(Node::from(tmpNode));
            }
        }
        if !preNodes.is_empty() {
            let preNode = mkPreNode(&preNodes);
            if !Word::isEmpty(&preNode) {
                node_vec.push(preNode);
            }
        }

        let tn = node.getType(None);
        let retNode = utils::mkConcat(&node_vec, &tn);
        if retNode != *node {
            return self.returnRewrite(node, retNode, Rewrite::CONCAT_NORM);
        }
        Node::from(node)
    }

    /// rewrite regular expression all
    ///
    /// This is the entry point for post-rewriting applications of re.all.
    /// Returns the rewritten form of node.
    fn rewriteAllRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_ALL);
        let nm = self.nodeManager();
        // re.all ----> (re.* re.allchar)
        let ret = nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::REGEXP_ALLCHAR, ()));
        self.returnRewrite(node, ret, Rewrite::RE_ALL_ELIM)
    }

    /// rewrite regular expression concatenation
    ///
    /// This is the entry point for post-rewriting applications of re.++.
    /// Returns the rewritten form of node.
    fn rewriteConcatRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_CONCAT);
        let nm = self.nodeManager();
        let mut vec: Vec<Node> = Vec::new();
        let mut changed = false;
        let mut emptyRe = Node::null();

        // get the string type that are members of this regular expression
        let rtype = node.getType(None);
        let stype = if rtype.isRegExp() {
            // standard regular expressions are for strings
            nm.stringType()
        } else {
            Unimplemented!()
        };

        for c in node {
            if c.getKind() == Kind::REGEXP_CONCAT {
                changed = true;
                for cc in c {
                    vec.push(Node::from(cc));
                }
            } else if c.getKind() == Kind::STRING_TO_REGEXP
                && c[0].isConst()
                && Word::isEmpty(&c[0])
            {
                changed = true;
                emptyRe = Node::from(c);
            } else if c.getKind() == Kind::REGEXP_NONE {
                // re.++( ..., empty, ... ) ---> empty
                let ret = nm.mkNode(Kind::REGEXP_NONE, ());
                return self.returnRewrite(node, ret, Rewrite::RE_CONCAT_EMPTY);
            } else {
                vec.push(Node::from(c));
            }
        }
        if changed {
            // flatten
            // this handles nested re.++ and elimination or str.to.re(""), e.g.:
            // re.++( re.++( R1, R2 ), str.to.re(""), R3 ) ---> re.++( R1, R2, R3 )
            let retNode = if vec.is_empty() {
                Assert!(!emptyRe.isNull());
                emptyRe
            } else if vec.len() == 1 {
                vec[0].clone()
            } else {
                nm.mkNode(Kind::REGEXP_CONCAT, &vec)
            };
            return self.returnRewrite(node, retNode, Rewrite::RE_CONCAT_FLATTEN);
        }
        let mut cvec: Vec<Node> = Vec::new();
        // the current accumulation of constant strings
        let mut preReStr: Vec<Node> = Vec::new();
        // whether the last component was (_)*
        let mut lastAllStar = false;
        let emptyStr = String::new_str("", None);
        // this loop checks to see if components can be combined or dropped
        for i in 0..=vec.len() {
            let mut curr = Node::null();
            if i < vec.len() {
                curr = vec[i].clone();
                Assert!(curr.getKind() != Kind::REGEXP_CONCAT);
            }
            // update preReStr
            if !curr.isNull() && curr.getKind() == Kind::STRING_TO_REGEXP {
                lastAllStar = false;
                preReStr.push(Node::from(&curr[0]));
                curr = Node::null();
            } else if !preReStr.is_empty() {
                Assert!(!lastAllStar);
                // this groups consecutive strings a++b ---> ab
                let acc = nm.mkNode(Kind::STRING_TO_REGEXP, utils::mkConcat(&preReStr, &stype));
                cvec.push(acc);
                preReStr.clear();
            } else if !curr.isNull() && lastAllStar {
                // if empty, drop it
                // e.g. this ensures we rewrite (_)* ++ (a)* ---> (_)*
                if RegExpEntail::isConstRegExp(&curr)
                    && RegExpEntail::testConstStringInRegExp(&emptyStr, &curr)
                {
                    curr = Node::null();
                }
            }
            if !curr.isNull() {
                lastAllStar = false;
                if curr.getKind() == Kind::REGEXP_STAR {
                    // we can group stars (a)* ++ (a)* ---> (a)*
                    if cvec.last() == Some(&curr) {
                        curr = Node::null();
                    } else if curr[0].getKind() == Kind::REGEXP_ALLCHAR {
                        Assert!(!lastAllStar);
                        lastAllStar = true;
                        // go back and remove empty ones from back of cvec
                        // e.g. this ensures we rewrite (a)* ++ (_)* ---> (_)*
                        while cvec.last().is_some_and(|back| {
                            RegExpEntail::isConstRegExp(back)
                                && RegExpEntail::testConstStringInRegExp(&emptyStr, back)
                        }) {
                            cvec.pop();
                        }
                    }
                }
            }
            if !curr.isNull() {
                cvec.push(curr);
            }
        }
        Assert!(!cvec.is_empty());
        let mut retNode = utils::mkConcat(&cvec, &rtype);
        if retNode != *node {
            // handles all cases where consecutive re constants are combined or
            // dropped as described in the loop above.
            return self.returnRewrite(node, retNode, Rewrite::RE_CONCAT);
        }

        // flipping adjacent star arguments
        changed = false;
        for i in 0..cvec.len() - 1 {
            if cvec[i].getKind() == Kind::REGEXP_STAR && cvec[i][0] == cvec[i + 1] {
                // by convention, flip the order (a*)++a ---> a++(a*)
                cvec.swap(i, i + 1);
                changed = true;
            }
        }
        if changed {
            retNode = utils::mkConcat(&cvec, &rtype);
            return self.returnRewrite(node, retNode, Rewrite::RE_CONCAT_OPT);
        }
        Node::from(node)
    }

    /// rewrite regular expression star
    ///
    /// This is the entry point for post-rewriting applications of re.*.
    /// Returns the rewritten form of node.
    fn rewriteStarRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_STAR);
        let nm = self.nodeManager();
        if node[0].getKind() == Kind::REGEXP_STAR {
            // ((R)*)* ---> R*
            return self.returnRewrite(node, Node::from(&node[0]), Rewrite::RE_STAR_NESTED_STAR);
        } else if node[0].getKind() == Kind::STRING_TO_REGEXP
            && node[0][0].isConst()
            && Word::isEmpty(&node[0][0])
        {
            // ("")* ---> ""
            return self.returnRewrite(node, Node::from(&node[0]), Rewrite::RE_STAR_EMPTY_STRING);
        } else if node[0].getKind() == Kind::REGEXP_NONE {
            // (empty)* ---> ""
            let retNode = nm.mkNode(
                Kind::STRING_TO_REGEXP,
                nm.mkConst(&String::new_str("", None)),
            );
            return self.returnRewrite(node, retNode, Rewrite::RE_STAR_EMPTY);
        } else if node[0].getKind() == Kind::REGEXP_UNION {
            for nc in &node[0] {
                if nc.getKind() == Kind::REGEXP_ALLCHAR {
                    // (re.* (re.union ... re.allchar ...)) ---> (re.* re.allchar)
                    let retNode = nm.mkNode(Kind::REGEXP_STAR, nc);
                    return self.returnRewrite(node, retNode, Rewrite::RE_STAR_UNION_CHAR);
                }
            }
            // simplification of unions under star
            if RegExpEntail::hasEpsilonNode(&node[0]) {
                let mut changed = false;
                let mut node_vec: Vec<Node> = Vec::new();
                for nc in &node[0] {
                    if nc.getKind() == Kind::STRING_TO_REGEXP
                        && nc[0].isConst()
                        && Word::isEmpty(&nc[0])
                    {
                        // can be removed
                        changed = true;
                    } else {
                        node_vec.push(Node::from(nc));
                    }
                }
                if changed {
                    let mut retNode = if node_vec.len() == 1 {
                        node_vec[0].clone()
                    } else {
                        nm.mkNode(Kind::REGEXP_UNION, &node_vec)
                    };
                    retNode = nm.mkNode(Kind::REGEXP_STAR, &retNode);
                    // simplification of union beneath star based on loop above
                    // for example, ( "" | "a" )* ---> ("a")*
                    return self.returnRewrite(node, retNode, Rewrite::RE_STAR_UNION);
                }
            }
        }
        Node::from(node)
    }

    /// Rewrite based on MACRO_RE_INTER_UNION_INCLUSION
    fn rewriteViaMacroReInterUnionInclusion(&self, node: &TNode) -> Node {
        let nk = node.getKind();
        if nk != Kind::REGEXP_UNION && nk != Kind::REGEXP_INTER {
            return Node::null();
        }
        let mut polRegExp: [Vec<Node>; 2] = Default::default();
        for ni in node {
            if ni.getKind() == Kind::REGEXP_COMPLEMENT {
                polRegExp[1].push(Node::from(&ni[0]));
            } else {
                polRegExp[0].push(Node::from(ni));
            }
        }
        for negMem in &polRegExp[1] {
            for posMem in &polRegExp[0] {
                let (m1, m2) = if nk == Kind::REGEXP_INTER {
                    (negMem, posMem)
                } else {
                    (posMem, negMem)
                };
                // inclusion test for conflicting case m1 contains m2
                // (re.inter (re.comp R1) R2) --> re.none where R1 includes R2
                // (re.union R1 (re.comp R2)) --> (re.* re.allchar) where R1 includes R2
                if RegExpEntail::regExpIncludes(m1, m2) {
                    let nm = self.nodeManager();
                    let mut retNode = if nk == Kind::REGEXP_INTER {
                        nm.mkNode(Kind::REGEXP_NONE, ())
                    } else {
                        nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::REGEXP_ALLCHAR, ()))
                    };
                    let mut newChildren: Vec<Node> = vec![retNode.clone()];
                    // Now go back and include all the remaining children that were
                    // not involved. This simplifies proof checking, since we can isolate
                    // which children led to the conflict.
                    // In particular, if Ri includes Rj, then we rewrite
                    //    (re.inter R1 ... (re.comp Ri) ... Rj ... Rn)
                    // to
                    //    (re.inter re.none R1...R{i-1} R{i+1} ... R{j-1} R{j+1} .. Rn)
                    // where the latter will be rewritten to re.none.
                    let mut foundPos = false;
                    let mut foundNeg = false;
                    for nc in node {
                        if !foundPos && nc == posMem {
                            foundPos = true;
                            continue;
                        }
                        if !foundNeg && nc.getKind() == Kind::REGEXP_COMPLEMENT && nc[0] == *negMem
                        {
                            foundNeg = true;
                            continue;
                        }
                        newChildren.push(Node::from(nc));
                    }
                    if newChildren.len() > 1 {
                        retNode = nm.mkNode(nk, &newChildren);
                    }
                    return retNode;
                }
            }
        }
        Node::null()
    }

    /// Rewrite based on RE_INTER_INCLUSION, or RE_UNION_INCLUSION.
    fn rewriteViaReInterUnionInclusion(&self, id: ProofRewriteRule, n: &TNode) -> Node {
        if n.getNumChildren() != 2 || n[1].getKind() != Kind::REGEXP_COMPLEMENT {
            return Node::null();
        }
        let nm = self.nodeManager();
        let k = n.getKind();
        let pos = Node::from(&n[0]);
        let neg = Node::from(&n[1][0]);
        if id == ProofRewriteRule::RE_INTER_INCLUSION {
            if k == Kind::REGEXP_INTER && RegExpEntail::regExpIncludes(&neg, &pos) {
                return nm.mkNode(Kind::REGEXP_NONE, ());
            }
        } else {
            Assert!(id == ProofRewriteRule::RE_UNION_INCLUSION);
            if k == Kind::REGEXP_UNION && RegExpEntail::regExpIncludes(&pos, &neg) {
                return nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::REGEXP_ALLCHAR, ()));
            }
        }
        Node::null()
    }

    /// rewrite regular expression intersection/union
    ///
    /// This is the entry point for post-rewriting applications of re.inter and
    /// re.union. Returns the rewritten form of node.
    fn rewriteAndOrRegExp(&self, node: &TNode) -> Node {
        let nk = node.getKind();
        Assert!(nk == Kind::REGEXP_UNION || nk == Kind::REGEXP_INTER);
        let nm = self.nodeManager();
        let mut node_vec: Vec<Node> = Vec::new();
        // list of constant string regular expressions (str.to_re c)
        let mut constStrRe: Vec<Node> = Vec::new();
        let mut changed = false;
        for ni in node {
            let nik = ni.getKind();
            if nik == nk {
                for nic in ni {
                    if !node_vec.iter().any(|v| v == nic) {
                        node_vec.push(Node::from(nic));
                    }
                }
                changed = true;
            } else if nik == Kind::REGEXP_NONE {
                if nk == Kind::REGEXP_INTER {
                    return self.returnRewrite(node, Node::from(ni), Rewrite::RE_AND_EMPTY);
                }
                // otherwise, can ignore
                changed = true;
            } else if nik == Kind::REGEXP_STAR && ni[0].getKind() == Kind::REGEXP_ALLCHAR {
                if nk == Kind::REGEXP_UNION {
                    return self.returnRewrite(node, Node::from(ni), Rewrite::RE_OR_ALL);
                }
                // otherwise, can ignore
                changed = true;
            } else if !node_vec.iter().any(|v| v == ni) {
                if nik == Kind::STRING_TO_REGEXP && ni[0].isConst() {
                    if nk == Kind::REGEXP_INTER {
                        if !constStrRe.is_empty() {
                            Assert!(constStrRe[0][0] != ni[0]);
                            // (re.inter .. (str.to_re c1) .. (str.to_re c2) ..) ---> re.none
                            // for distinct constant strings c1, c2.
                            let ret = nm.mkNode(Kind::REGEXP_NONE, ());
                            return self.returnRewrite(
                                node,
                                ret,
                                Rewrite::RE_INTER_CONST_CONST_CONFLICT,
                            );
                        }
                    } else {
                        Assert!(nk == Kind::REGEXP_UNION);
                    }
                    constStrRe.push(Node::from(ni));
                }
                node_vec.push(Node::from(ni));
            } else {
                changed = true;
            }
        }
        // if we already changed due to flattening, return already
        if changed {
            let retNode = if node_vec.is_empty() {
                if nk == Kind::REGEXP_INTER {
                    nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::REGEXP_ALLCHAR, ()))
                } else {
                    nm.mkNode(Kind::REGEXP_NONE, ())
                }
            } else if node_vec.len() == 1 {
                node_vec[0].clone()
            } else {
                nm.mkNode(nk, &node_vec)
            };
            if retNode != *node {
                // flattening and removing children, based on loop above
                return self.returnRewrite(node, retNode, Rewrite::RE_ANDOR_FLATTEN);
            }
        }
        // try to eliminate components via constant membership tests
        let mut conflict = Node::null();
        let retNode = self.rewriteViaMacroReInterUnionConstElim(node, &mut conflict);
        if !retNode.isNull() {
            return self.returnRewrite(node, retNode, Rewrite::RE_ANDOR_CONST_REMOVE);
        }

        // use inclusion tests
        let retNode = self.rewriteViaMacroReInterUnionInclusion(node);
        if !retNode.isNull() {
            return self.returnRewrite(node, retNode, Rewrite::RE_ANDOR_INC_CONFLICT);
        }

        // otherwise there is no change
        Node::from(node)
    }

    /// rewrite regular expression loop
    ///
    /// This is the entry point for post-rewriting applications of re.loop.
    /// Returns the rewritten form of node.
    fn rewriteLoopRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_LOOP);
        let l = utils::getLoopMinOccurrences(node);
        let u = utils::getLoopMaxOccurrences(node);
        let r = &node[0];

        let nm = self.nodeManager();
        if u < l {
            // ((_ re.loop l u) r) --> re.none if u < l
            let retNode = nm.mkNode(Kind::REGEXP_NONE, ());
            return self.returnRewrite(node, retNode, Rewrite::RE_LOOP_NONE);
        } else if u == 0 {
            let retNode = nm.mkNode(
                Kind::STRING_TO_REGEXP,
                nm.mkConst(&String::new_str("", None)),
            );
            return self.returnRewrite(node, retNode, Rewrite::RE_LOOP_ZERO);
        } else if r.getKind() == Kind::REGEXP_STAR {
            return self.returnRewrite(node, Node::from(r), Rewrite::RE_LOOP_STAR);
        }
        let retNode = self.rewriteViaReLoopElim(node);
        Assert!(!retNode.isNull() && retNode != *node);
        self.returnRewrite(node, retNode, Rewrite::RE_LOOP)
    }

    /// Rewrite based on STR_EQ_LEN_UNIFY_PREFIX
    fn rewriteViaStrEqLenUnifyPrefix(&self, node: &TNode) -> Node {
        for i in 0..2 {
            if node[1 - i].getKind() == Kind::STRING_CONCAT {
                let mut newRet = self
                    .d_stringsEntail
                    .inferEqsFromContains(&node[i], &node[1 - i]);
                // don't rewrite if just returning a (flipped) equality
                if !newRet.isNull() && newRet.getKind() == Kind::AND {
                    if i == 1 {
                        // flip the first equality back
                        let mut nc: Vec<Node> = newRet.begin().map(Node::from).collect();
                        nc[0] = nc[0][1].eqNode(&nc[0][0]);
                        newRet = self.nodeManager().mkNode(Kind::AND, &nc);
                    }
                    return newRet;
                }
            }
        }
        Node::null()
    }

    /// Rewrite based on STR_EQ_LEN_UNIFY
    fn rewriteViaStrEqLenUnify(&self, node: &TNode, rule: &mut Rewrite) -> Node {
        if node[0].getKind() == Kind::STRING_CONCAT && node[1].getKind() == Kind::STRING_CONCAT {
            let nm = self.nodeManager();
            let mut v0: Vec<Node> = Vec::new();
            let mut v1: Vec<Node> = Vec::new();
            utils::getConcat(&node[0], &mut v0);
            utils::getConcat(&node[1], &mut v1);
            let mut startRhs = 0;
            let stype = node[0].getType(None);
            for i in 0..=v0.len() {
                let pfxv0: Vec<Node> = v0[..i].to_vec();
                let pfx0 = utils::mkConcat(&pfxv0, &stype);
                let start = startRhs;
                for j in start..=v1.len() {
                    if (i == 0 && j == 0) || (i == v0.len() && j == v1.len()) {
                        continue;
                    }
                    let mut pfxv1: Vec<Node> = v1[..j].to_vec();
                    let pfx1 = utils::mkConcat(&pfxv1, &stype);
                    let mut lenPfx0 = nm.mkNode(Kind::STRING_LENGTH, &pfx0);
                    let mut lenPfx1 = nm.mkNode(Kind::STRING_LENGTH, &pfx1);

                    if self.d_arithEntail.checkEq(&lenPfx0, &lenPfx1) {
                        let ret = nm.mkNode(
                            Kind::AND,
                            (
                                &pfx0.eqNode(&pfx1),
                                &utils::mkConcat(&v0[i..], &stype)
                                    .eqNode(&utils::mkConcat(&v1[j..], &stype)),
                            ),
                        );
                        *rule = Rewrite::SPLIT_EQ;
                        return ret;
                    } else if self
                        .d_arithEntail
                        .check(&lenPfx1, &lenPfx0, Some(true), None)
                    {
                        // The prefix on the right-hand side is strictly longer than the
                        // prefix on the left-hand side, so we try to strip the right-hand
                        // prefix by the length of the left-hand prefix
                        //
                        // Example:
                        // (= (str.++ "A" x y) (str.++ x "AB" z)) --->
                        //   (and (= (str.++ "A" x) (str.++ x "A")) (= y (str.++ "B" z)))
                        let mut rpfxv1: Vec<Node> = Vec::new();
                        if self.d_stringsEntail.stripSymbolicLength(
                            &mut pfxv1,
                            &mut rpfxv1,
                            1,
                            &mut lenPfx0,
                            Some(true),
                        ) {
                            // The rewrite requires the full left-hand prefix length to be
                            // stripped (otherwise we would have to keep parts of the
                            // left-hand prefix).
                            if lenPfx0.isConst() && lenPfx0.getConst::<Rational>().isZero() {
                                pfxv1.extend_from_slice(&v1[j..]);
                                let ret = nm.mkNode(
                                    Kind::AND,
                                    (
                                        &pfx0.eqNode(&utils::mkConcat(&rpfxv1, &stype)),
                                        &utils::mkConcat(&v0[i..], &stype)
                                            .eqNode(&utils::mkConcat(&pfxv1, &stype)),
                                    ),
                                );
                                *rule = Rewrite::SPLIT_EQ_STRIP_R;
                                return ret;
                            }
                        }

                        // If the prefix of the right-hand side is (strictly) longer than
                        // the prefix of the left-hand side, we can advance the left-hand
                        // side (since the length of the right-hand side is only increasing
                        // in the inner loop)
                        break;
                    } else if self
                        .d_arithEntail
                        .check(&lenPfx0, &lenPfx1, Some(true), None)
                    {
                        // The prefix on the left-hand side is strictly longer than the
                        // prefix on the right-hand side, so we try to strip the left-hand
                        // prefix by the length of the right-hand prefix
                        //
                        // Example:
                        // (= (str.++ x "AB" z) (str.++ "A" x y)) --->
                        //   (and (= (str.++ x "A") (str.++ "A" x)) (= (str.++ "B" z) y))
                        let mut sfxv0 = pfxv0.clone();
                        let mut rpfxv0: Vec<Node> = Vec::new();
                        if self.d_stringsEntail.stripSymbolicLength(
                            &mut sfxv0,
                            &mut rpfxv0,
                            1,
                            &mut lenPfx1,
                            Some(true),
                        ) {
                            // The rewrite requires the full right-hand prefix length to be
                            // stripped (otherwise we would have to keep parts of the
                            // right-hand prefix).
                            if lenPfx1.isConst() && lenPfx1.getConst::<Rational>().isZero() {
                                sfxv0.extend_from_slice(&v0[i..]);
                                let ret = nm.mkNode(
                                    Kind::AND,
                                    (
                                        &utils::mkConcat(&rpfxv0, &stype).eqNode(&pfx1),
                                        &utils::mkConcat(&sfxv0, &stype)
                                            .eqNode(&utils::mkConcat(&v1[j..], &stype)),
                                    ),
                                );
                                *rule = Rewrite::SPLIT_EQ_STRIP_L;
                                return ret;
                            }
                        }

                        // If the prefix of the left-hand side is (strictly) longer than
                        // the prefix of the right-hand side, then we don't need to check
                        // that right-hand prefix for future left-hand prefixes anymore
                        // (since they are increasing in length)
                        startRhs = j + 1;
                    }
                }
            }
        }
        Node::null()
    }

    /// Rewrite based on RE_LOOP_ELIM
    fn rewriteViaReLoopElim(&self, node: &TNode) -> Node {
        if node.getKind() != Kind::REGEXP_LOOP {
            return Node::null();
        }
        let l = utils::getLoopMinOccurrences(node);
        let u = utils::getLoopMaxOccurrences(node);
        if u < l {
            return Node::null();
        }
        let r = Node::from(&node[0]);
        let mut vec_nodes: Vec<Node> = vec![r.clone(); l as usize];
        let nm = self.nodeManager();
        let mut n = if vec_nodes.is_empty() {
            nm.mkNode(
                Kind::STRING_TO_REGEXP,
                nm.mkConst(&String::new_str("", None)),
            )
        } else if vec_nodes.len() == 1 {
            r.clone()
        } else {
            nm.mkNode(Kind::REGEXP_CONCAT, &vec_nodes)
        };
        let retNode = if u == l {
            n
        } else {
            let mut vec2: Vec<Node> = vec![n];
            let rtype = nm.regExpType();
            for _ in l..u {
                vec_nodes.push(r.clone());
                n = utils::mkConcat(&vec_nodes, &rtype);
                vec2.push(n);
            }
            nm.mkNode(Kind::REGEXP_UNION, &vec2)
        };
        Assert!(retNode != *node);
        retNode
    }

    /// Rewrite based on RE_EQ_ELIM
    fn rewriteViaReEqElim(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::EQUAL || !n[0].getType(None).isRegExp() {
            return Node::null();
        }
        let nm = self.nodeManager();
        let v = SkolemCache::mkRegExpEqVar(nm, &Node::from(n));
        let mem1 = nm.mkNode(Kind::STRING_IN_REGEXP, (&*v, &n[0]));
        let mem2 = nm.mkNode(Kind::STRING_IN_REGEXP, (&*v, &n[1]));
        nm.mkNode(
            Kind::FORALL,
            (&nm.mkNode(Kind::BOUND_VAR_LIST, &v), &mem1.eqNode(&mem2)),
        )
    }

    /// Rewrite based on STR_IN_RE_EVAL
    fn rewriteViaStrInReEval(&self, node: &TNode) -> Node {
        if node.getKind() != Kind::STRING_IN_REGEXP || !node[0].isConst() {
            return Node::null();
        }
        let s = node[0].getConst::<String>();
        if s.empty() {
            // If the string is empty, membership holds if and only if the regular
            // expression is nullable, which can often be determined even if the
            // regular expression is not constant, e.g. (str.in_re "" (re.* R)) is
            // true for any R.
            let mut res = false;
            if RegExpEntail::isNullable(&node[1], &mut res) {
                return self.nodeManager().mkConst(&res);
            }
            // otherwise, fall through, where note that the check below will fail
            // if the regular expression is not constant
        }
        if !RegExpEntail::isConstRegExp(&node[1]) {
            return Node::null();
        }
        // test whether x in node[1]
        let test = RegExpEntail::testConstStringInRegExp(&s, &node[1]);
        self.nodeManager().mkConst(&test)
    }

    /// Rewrite based on STR_IN_RE_CONCAT_STAR_CHAR
    fn rewriteViaStrInReConcatStarChar(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::STRING_IN_REGEXP
            || n[0].getKind() != Kind::STRING_CONCAT
            || n[1].getKind() != Kind::REGEXP_STAR
        {
            return Node::null();
        }
        let len = RegExpEntail::getFixedLengthForRegexp(&n[1][0]);
        if len.isNull() {
            return Node::null();
        }
        if !len.isConst() || !len.getConst::<Rational>().isOne() {
            return Node::null();
        }
        let nm = self.nodeManager();
        let mut cc: Vec<Node> = Vec::new();
        utils::getConcat(&n[0], &mut cc);
        let mut conj: Vec<Node> = Vec::new();
        for c in &cc {
            conj.push(nm.mkNode(Kind::STRING_IN_REGEXP, (&**c, &n[1])));
        }
        nm.mkAnd(&conj)
    }

    /// Rewrite based on STR_IN_RE_SIGMA
    fn rewriteViaStrInReSigma(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::STRING_IN_REGEXP || n[1].getKind() != Kind::REGEXP_CONCAT {
            return Node::null();
        }
        let r = &n[1];
        let mut allSigmaStrict = true;
        let mut allSigmaMinSize: u64 = 0;
        for rc in r {
            if rc.getKind() == Kind::REGEXP_ALLCHAR {
                allSigmaMinSize += 1;
            } else if rc.getKind() == Kind::REGEXP_STAR && rc[0].getKind() == Kind::REGEXP_ALLCHAR {
                allSigmaStrict = false;
            } else {
                return Node::null();
            }
        }
        // x in re.++(_*, _, _) ---> str.len(x) >= 2
        let nm = self.nodeManager();
        let num = nm.mkConstInt(&Rational::from(allSigmaMinSize));
        let lenx = nm.mkNode(Kind::STRING_LENGTH, &n[0]);
        let k = if allSigmaStrict {
            Kind::EQUAL
        } else {
            Kind::GEQ
        };
        nm.mkNode(k, (&lenx, &num))
    }

    /// Rewrite based on STR_IN_RE_SIGMA_STAR
    fn rewriteViaStrInReSigmaStar(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::STRING_IN_REGEXP
            || n[1].getKind() != Kind::REGEXP_STAR
            || n[1][0].getKind() != Kind::REGEXP_CONCAT
        {
            return Node::null();
        }
        let r = &n[1][0];
        for rc in r {
            if rc.getKind() != Kind::REGEXP_ALLCHAR {
                return Node::null();
            }
        }
        let nm = self.nodeManager();
        let zero = nm.mkConstInt(&Rational::from(0));
        let num = nm.mkConstInt(&Rational::from(r.getNumChildren() as u64));
        let lenx = nm.mkNode(Kind::STRING_LENGTH, &n[0]);
        let t = nm.mkNode(Kind::INTS_MODULUS, (&lenx, &num));
        nm.mkNode(Kind::EQUAL, (&t, &zero))
    }

    /// Rewrite based on MACRO_SUBSTR_STRIP_SYM_LENGTH
    fn rewriteViaMacroSubstrStripSymLength(
        &self,
        node: &TNode,
        rule: &mut Rewrite,
        sent: &StringsEntail,
    ) -> Node {
        if node.getKind() != Kind::STRING_SUBSTR {
            return Node::null();
        }
        let mut ch1: Vec<Node> = Vec::new();
        let mut ch2: Vec<Node> = Vec::new();
        sent.rewriteViaMacroSubstrStripSymLength(node, rule, &mut ch1, &mut ch2)
    }

    /// Rewrite based on MACRO_STR_COMPONENT_NCTN
    fn rewriteViaMacroStrComponentNctn(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::STRING_CONTAINS {
            return Node::null();
        }
        let mut nc2: Vec<Node> = Vec::new();
        utils::getConcat(&n[1], &mut nc2);
        if nc2.len() <= 1 {
            return Node::null();
        }
        for c in &nc2 {
            // Other components are handled by the RARE rule
            // str-contains-concat-find-contra, which cannot match a constant
            // of length greater than one, since RARE matching splits constants
            // into characters.
            if !c.isConst() || Word::getLength(c) <= 1 {
                continue;
            }
            let ctnConst = self.d_stringsEntail.checkContains(&n[0], c);
            if !ctnConst.isNull() && !*ctnConst.getConst::<bool>() {
                return self.nodeManager().mkConst(&false);
            }
        }
        Node::null()
    }

    /// Rewrite based on MACRO_STR_IN_RE_INCLUSION
    fn rewriteViaMacroStrInReInclusion(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::STRING_IN_REGEXP {
            return Node::null();
        }
        // check regular expression inclusion
        // This makes a regular expression that contains all possible model values
        // for x, and checks whether r includes this regular expression. If so,
        // the membership rewrites to true.
        let re = RegExpEntail::new(self.nodeManager(), None);
        let reForX = re.getGeneralizedConstRegExp(&Node::from(&n[0]));
        // only chance of success is if there was at least one constant
        if !reForX.isNull() && RegExpEntail::regExpIncludes(&Node::from(&n[1]), &reForX) {
            return self.d_true.clone();
        }
        Node::null()
    }

    /// Rewrite based on MACRO_STR_SPLIT_CTN
    fn rewriteViaMacroStrSplitCtn(&self, node: &TNode) -> Node {
        if node.getKind() != Kind::STRING_CONTAINS
            || node[0].getKind() != Kind::STRING_CONCAT
            || !node[1].isConst()
            || Word::getLength(&node[1]) == 0
        // don't bother if empty string
        {
            return Node::null();
        }
        let nm = self.nodeManager();
        // Below, we are looking for a constant component of node[0]
        // has no overlap with node[1], which means we can split.
        // Notice that if the first or last components had no
        // overlap, these would have been removed by strip
        // constant endpoints. Hence, we consider only the inner children.
        for i in 1..node[0].getNumChildren() - 1 {
            // constant contains
            if node[0][i].isConst() {
                // if no overlap, we can split into disjunction
                if !Word::hasOverlap(&node[0][i], &node[1], false)
                    && !Word::hasOverlap(&node[1], &node[0][i], false)
                {
                    let mut nc0: Vec<Node> = Vec::new();
                    utils::getConcat(&node[0], &mut nc0);
                    Assert!(i < nc0.len() - 1);
                    let stype = node[0].getType(None);
                    let ret = nm.mkNode(
                        Kind::OR,
                        (
                            &nm.mkNode(
                                Kind::STRING_CONTAINS,
                                (&*utils::mkConcat(&nc0[..i], &stype), &node[1]),
                            ),
                            &nm.mkNode(
                                Kind::STRING_CONTAINS,
                                (&*utils::mkConcat(&nc0[i + 1..], &stype), &node[1]),
                            ),
                        ),
                    );
                    return ret;
                }
            }
        }
        Node::null()
    }

    /// Rewrite based on MACRO_STR_STRIP_ENDPOINTS. We populate nb, nrem, ne such
    /// that n = nb ++ nrem ++ ne, and these components are the appropriate
    /// inputs to a STR_OVERLAP_* rule.
    pub fn rewriteViaMacroStrStripEndpoints(
        &self,
        n: &TNode,
        nb: &mut Vec<Node>,
        nrem: &mut Vec<Node>,
        ne: &mut Vec<Node>,
    ) -> Node {
        let k = n.getKind();
        let dirs: &[i32] = if k == Kind::STRING_INDEXOF {
            // must start at zero
            if !n[2].isConst() || n[2].getConst::<Rational>().sgn() != 0 {
                return Node::null();
            }
            // only strip off the end
            &[-1]
        } else if k == Kind::STRING_CONTAINS || k == Kind::STRING_REPLACE {
            if n[1].isConst() {
                // if constant, we strip from one direction at a time, to ease proof
                // reconstruction
                &[-1, 1]
            } else {
                &[0]
            }
        } else {
            return Node::null();
        };

        let mut nc2: Vec<Node> = Vec::new();
        utils::getConcat(&n[1], &mut nc2);
        if nc2.is_empty() {
            return Node::null();
        }
        // strip endpoints
        let mut success = false;
        for &dir in dirs {
            nrem.clear();
            utils::getConcat(&n[0], nrem);
            nb.clear();
            ne.clear();
            if StringsEntail::stripConstantEndpoints(nrem, &nc2, nb, ne, Some(dir)) {
                success = true;
                break;
            }
        }
        if success {
            let nm = self.nodeManager();
            let stype = n[0].getType(None);
            let rem = utils::mkConcat(nrem, &stype);
            match k {
                Kind::STRING_CONTAINS => {
                    return nm.mkNode(Kind::STRING_CONTAINS, (&*rem, &n[1]));
                }
                Kind::STRING_REPLACE => {
                    let mut cc: Vec<Node> = nb.clone();
                    cc.push(nm.mkNode(Kind::STRING_REPLACE, (&*rem, &n[1], &n[2])));
                    cc.extend_from_slice(ne);
                    return utils::mkConcat(&cc, &stype);
                }
                Kind::STRING_INDEXOF => {
                    return nm.mkNode(Kind::STRING_INDEXOF, (&*rem, &n[1], &n[2]));
                }
                _ => {}
            }
        }
        Node::null()
    }

    /// Rewrite based on MACRO_RE_INTER_UNION_CONST_ELIM. If we rewrite to re.none,
    /// then n is a regexp intersection and conflict is updated to the child of n
    /// that led to the conflict (which is a str.to_re regexp that is not contained
    /// in another child).
    pub fn rewriteViaMacroReInterUnionConstElim(&self, n: &TNode, conflict: &mut Node) -> Node {
        let k = n.getKind();
        if k != Kind::REGEXP_INTER && k != Kind::REGEXP_UNION {
            return Node::null();
        }
        let mut constStrRe: Vec<Node> = Vec::new();
        let mut otherRe: Vec<Node> = Vec::new();
        for nc in n {
            if !RegExpEntail::isConstRegExp(nc) {
                continue;
            }
            if nc.getKind() == Kind::STRING_TO_REGEXP {
                Assert!(nc[0].isConst());
                constStrRe.push(Node::from(nc));
            } else {
                otherRe.push(Node::from(nc));
            }
        }

        if constStrRe.is_empty() || otherRe.is_empty() {
            return Node::null();
        }
        // go back and process constant strings against the others
        let mut toRemove: HashSet<Node> = HashSet::default();
        for c in &constStrRe {
            Assert!(c.getKind() == Kind::STRING_TO_REGEXP && c[0].isConst());
            let s = c[0].getConst::<String>();
            for r in &otherRe {
                Assert!(RegExpEntail::isConstRegExp(r));
                // skip if already removing, or not constant
                if toRemove.contains(r) {
                    continue;
                }
                // test whether c from (str.to_re c) is in r
                if RegExpEntail::testConstStringInRegExp(&s, r) {
                    if k == Kind::REGEXP_INTER {
                        // (re.inter .. (str.to_re c) .. R ..) --->
                        // (re.inter .. (str.to_re c) .. ..) when c in R
                        toRemove.insert(r.clone());
                    } else {
                        // (re.union .. (str.to_re c) .. R ..) --->
                        // (re.union .. .. R ..) when c in R
                        toRemove.insert(c.clone());
                        break;
                    }
                } else if k == Kind::REGEXP_INTER {
                    *conflict = c.clone();
                    // (re.inter .. (str.to_re c) .. R ..) ---> re.none
                    // if c is not a member of R.
                    return self.nodeManager().mkNode(Kind::REGEXP_NONE, ());
                }
            }
        }

        if !toRemove.is_empty() {
            let vec: Vec<Node> = n
                .begin()
                .map(Node::from)
                .filter(|nc| !toRemove.contains(nc))
                .collect();
            Assert!(!vec.is_empty());
            return if vec.len() == 1 {
                vec[0].clone()
            } else {
                self.nodeManager().mkNode(k, &vec)
            };
        }

        Node::null()
    }

    /// Rewrite based on MACRO_STR_INDEXOF_STRIP_SYM_LENGTH, e.g.
    ///   str.indexof(str.++(x1, x2), y, z) --->
    ///   str.len(x1) + str.indexof(x2, y, z')
    /// if z >= str.len(x1), str.len(str.++(x1, x2)) >= z, and
    /// str.contains(str.substr(str.++(x1, x2), z, str.len(str.++(x1, x2))), y),
    /// where z' is equivalent to z - str.len(x1).
    /// Returns null if this does not apply.
    ///
    /// ch1 is the components of the stripped prefix (x1 above), ch2 those of
    /// the remainder (x2 above). checkCtn is whether we should check the
    /// containment condition: false if the caller has already checked it.
    pub fn rewriteViaMacroStrIndexofStripSymLength(
        &self,
        n: &TNode,
        ch1: &mut Vec<Node>,
        ch2: &mut Vec<Node>,
        checkCtn: Option<bool>,
    ) -> Node {
        if n.getKind() != Kind::STRING_INDEXOF {
            return Node::null();
        }
        let nm = self.nodeManager();
        let len0 = nm.mkNode(Kind::STRING_LENGTH, &n[0]);
        // To show that the first argument definitely contains the second, the
        // index must be a valid index in the first argument. This ensures that
        // (str.indexof t "" n) is not rewritten to something other than -1 when n
        // is beyond the length of t.
        if !self.d_arithEntail.check_zero(&n[2], None, None)
            || !self.d_arithEntail.check(&len0, &n[2], None, None)
        {
            return Node::null();
        }
        if checkCtn.unwrap_or(true) {
            let cmp = self
                .d_stringsEntail
                .checkContains(&self.mkSuffixFrom(&n[0], &n[2]), &n[1]);
            if cmp.isNull() || !*cmp.getConst::<bool>() {
                return Node::null();
            }
        }
        ch1.clear();
        ch2.clear();
        utils::getConcat(&n[0], ch2);
        let mut newLen = Node::from(&n[2]);
        if !self
            .d_stringsEntail
            .stripSymbolicLength(ch2, ch1, 1, &mut newLen, None)
        {
            return Node::null();
        }
        // For example:
        // z>=str.len( x1 ) and str.len( str.++( x1, x2 ) )>=z and
        // str.contains( str.substr( str.++( x1, x2 ), z, ... ), y )-->true
        // implies
        // str.indexof( str.++( x1, x2 ), y, z ) --->
        // str.len( x1 ) + str.indexof( x2, y, z' )
        // where z' is equivalent to z-str.len(x1).
        let stype = n[0].getType(None);
        let lenPre = nm.mkNode(Kind::STRING_LENGTH, utils::mkConcat(ch1, &stype));
        let rem = utils::mkConcat(ch2, &stype);
        // note that newLen is equivalent to n[2] - lenPre
        nm.mkNode(
            Kind::ADD,
            (
                &lenPre,
                &nm.mkNode(Kind::STRING_INDEXOF, (&*rem, &n[1], &*newLen)),
            ),
        )
    }

    /// Rewrite based on MACRO_STR_INDEXOF_STRIP_CONST_PREFIX, e.g.
    ///   str.indexof(str.++("AB", x, "C"), "C", 0) --->
    ///   str.len("AB") + str.indexof(str.++(x, "C"), "C", 0)
    /// where the first argument contains the second, the first component of the
    /// first argument is a constant, and "AB" is the prefix of that constant
    /// that is stripped by StringsEntail::stripConstantEndpoints. Returns null
    /// if this does not apply.
    ///
    /// checkCtn is whether we should check that the first argument of n
    /// contains the second. This is false if the caller has already checked it.
    pub fn rewriteViaMacroStrIndexofStripConstPrefix(
        &self,
        n: &TNode,
        checkCtn: Option<bool>,
    ) -> Node {
        if n.getKind() != Kind::STRING_INDEXOF
            || !n[2].isConst()
            || n[2].getConst::<Rational>().sgn() != 0
        {
            return Node::null();
        }
        let mut children0: Vec<Node> = Vec::new();
        utils::getConcat(&n[0], &mut children0);
        if !children0[0].isConst() {
            return Node::null();
        }
        if checkCtn.unwrap_or(true) {
            let cmp = self.d_stringsEntail.checkContains(&n[0], &n[1]);
            if cmp.isNull() || !*cmp.getConst::<bool>() {
                return Node::null();
            }
        }
        let mut children1: Vec<Node> = Vec::new();
        utils::getConcat(&n[1], &mut children1);
        let mut cc = children0.clone();
        let mut nb: Vec<Node> = Vec::new();
        let mut ne: Vec<Node> = Vec::new();
        if !StringsEntail::stripConstantEndpoints(&mut cc, &children1, &mut nb, &mut ne, Some(1)) {
            return Node::null();
        }
        // The stripped prefix starts with a prefix of the first component, which
        // is the only part we strip here.
        Assert!(!nb.is_empty() && nb[0].isConst());
        let pre = &nb[0];
        let plen = Word::getLength(pre);
        let len = Word::getLength(&children0[0]);
        Assert!(plen > 0 && plen <= len);
        let mut rem: Vec<Node> = children0[1..].to_vec();
        if plen < len {
            rem.insert(0, Word::suffix(&children0[0], len - plen));
        }
        if rem.is_empty() {
            return Node::null();
        }
        // For example:
        // str.indexof(str.++("AB", x, "C"), "C", 0) --->
        // str.len("AB") + str.indexof(str.++(x, "C"), "C", 0)
        let nm = self.nodeManager();
        let stype = n[0].getType(None);
        nm.mkNode(
            Kind::ADD,
            (
                &nm.mkNode(Kind::STRING_LENGTH, pre),
                &nm.mkNode(
                    Kind::STRING_INDEXOF,
                    (&*utils::mkConcat(&rem, &stype), &n[1], &n[2]),
                ),
            ),
        )
    }

    /// Rewrite based on MACRO_STR_CTN_CONST_SPLIT, e.g.
    ///   str.contains("ABC", t) ---> t = "" v t = "A" v t = "B" v t = "C"
    /// if the length of t is at most one. Returns null if this does not apply.
    pub fn rewriteViaMacroStrCtnConstSplit(&self, n: &TNode) -> Node {
        if n.getKind() != Kind::STRING_CONTAINS
            || !n[0].isConst()
            || n[1].isConst()
            || Word::isEmpty(&n[0])
            || !self.d_stringsEntail.checkLengthOne(&n[1], None)
        {
            return Node::null();
        }
        // str.contains("ABCabc", t) --->
        // t = "" v t = "A" v t = "B" v t = "C" v t = "a" v t = "b" v t = "c"
        // if len(t) <= 1
        let t = &n[1];
        let vec = Word::getChars(&n[0]);
        let emp = Word::mkEmptyWord(&t.getType(None));
        let mut nb = NodeBuilder::new(self.nodeManager(), Some(Kind::OR));
        nb.append(emp.eqNode(t));
        for c in &vec {
            AssertEqual!(c.getType(None), t.getType(None));
            nb.append(c.eqNode(t));
        }
        nb.constructNode()
    }

    /// The suffix of t starting at index n, i.e.
    /// str.substr(t, n, str.len(t)), or t itself if n is 0.
    pub fn mkSuffixFrom(&self, t: &TNode, n: &TNode) -> Node {
        if n.isConst() && n.getConst::<Rational>().sgn() == 0 {
            return Node::from(t);
        }
        let nm = self.nodeManager();
        nm.mkNode(
            Kind::STRING_SUBSTR,
            (t, n, &*nm.mkNode(Kind::STRING_LENGTH, t)),
        )
    }

    /// Rewrite based on STR_INDEXOF_RE_EVAL
    fn rewriteViaStrIndexofReEval(&self, n: &TNode) -> Node {
        if n.getKind() == Kind::STRING_INDEXOF_RE
            && n[0].isConst()
            && n[2].isConst()
            && RegExpEntail::isConstRegExp(&n[1])
        {
            let nm = self.nodeManager();
            let nrat = n[2].getConst::<Rational>();
            let s = n[0].getConst::<String>();
            let rsize = Rational::from(s.size() as u64);
            if *nrat > rsize || nrat.sgn() < 0 {
                let negone = nm.mkConstInt(&Rational::from(-1));
                return negone;
            }
            let start = nrat.getNumerator().toUnsignedInt() as usize;
            let rem = nm.mkConst(&s.substr(start, None));
            let match_ = self.firstMatch(&rem, &n[1]);
            let ret = nm.mkConstInt(&if match_.0 == usize::MAX {
                Rational::from(-1)
            } else {
                Rational::from((start + match_.0) as i64)
            });
            return ret;
        }
        Node::null()
    }

    /// Rewrite based on STR_REPLACE_RE_EVAL
    fn rewriteViaStrReplaceReEval(&self, n: &TNode) -> Node {
        if n.getKind() == Kind::STRING_REPLACE_RE
            && n[0].isConst()
            && RegExpEntail::isConstRegExp(&n[1])
        {
            let nm = self.nodeManager();
            // str.replace_re("ZABCZ", re.++("A", _*, "C"), y) ---> "Z" ++ y ++ "Z"
            let match_ = self.firstMatch(&n[0], &n[1]);
            if match_.0 != usize::MAX {
                let s = n[0].getConst::<String>();
                let ret = nm.mkNode(
                    Kind::STRING_CONCAT,
                    (
                        &*nm.mkConst(&s.substr(0, Some(match_.0))),
                        &n[2],
                        &*nm.mkConst(&s.substr(match_.1, None)),
                    ),
                );
                return ret;
            }
            return Node::from(&n[0]);
        }
        Node::null()
    }

    /// Rewrite based on STR_REPLACE_RE_ALL_EVAL
    fn rewriteViaStrReplaceReAllEval(&self, n: &TNode) -> Node {
        if n.getKind() == Kind::STRING_REPLACE_RE_ALL
            && n[0].isConst()
            && RegExpEntail::isConstRegExp(&n[1])
        {
            let nm = self.nodeManager();
            // str.replace_re_all("ZABCZAB", re.++("A", _*, "C"), y) --->
            //   "Z" ++ y ++ "Z" ++ y
            let t = n[0].getType(None);
            Assert!(t.isString());
            let emp = Word::mkEmptyWord(&t);
            let yp = nm.mkNode(
                Kind::REGEXP_INTER,
                (
                    &n[1],
                    &*nm.mkNode(
                        Kind::REGEXP_COMPLEMENT,
                        nm.mkNode(Kind::STRING_TO_REGEXP, &emp),
                    ),
                ),
            );
            let mut res: Vec<Node> = Vec::new();
            let mut rem = n[0].getConst::<String>().clone();
            while rem.size() != 0 {
                let match_ = self.firstMatch(&nm.mkConst(&rem), &yp);
                if match_.0 == usize::MAX {
                    break;
                }
                res.push(nm.mkConst(&rem.substr(0, Some(match_.0))));
                res.push(Node::from(&n[2]));
                rem = rem.substr(match_.1, None);
            }
            // only concatenate remainder if non-empty
            if rem.size() != 0 {
                res.push(nm.mkConst(&rem));
            }
            return utils::mkConcat(&res, &t);
        }
        Node::null()
    }

    /// Rewrite based on one of the STR_OVERLAP_* rules
    fn rewriteViaOverlap(&self, id: ProofRewriteRule, n: &TNode) -> Node {
        if n.getNumChildren() < 2 {
            return Node::null();
        }
        // The rules are about concatenations with the given number of
        // components. Other terms may have the same number of children, e.g.
        // str.replace or str.substr, but the rules do not hold for them.
        let isConcat =
            |t: &TNode, size| t.getKind() == Kind::STRING_CONCAT && t.getNumChildren() == size;
        // get the list of overlaps to check, based on the rule, which will be passed
        // to Word::hasOverlap below.
        let mut overlap: Vec<(&TNode, &TNode, bool)> = Vec::new();
        let k = n.getKind();
        match id {
            ProofRewriteRule::STR_OVERLAP_SPLIT_CTN => {
                if k != Kind::STRING_CONTAINS || !isConcat(&n[0], 3) {
                    return Node::null();
                }
                overlap.push((&n[0][1], &n[1], false));
                overlap.push((&n[1], &n[0][1], false));
            }
            ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN => {
                if k != Kind::STRING_CONTAINS || !isConcat(&n[0], 3) || !isConcat(&n[1], 3) {
                    return Node::null();
                }
                overlap.push((&n[0][0], &n[1][0], false));
                overlap.push((&n[0][2], &n[1][2], true));
            }
            ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF => {
                if k != Kind::STRING_INDEXOF
                    || !isConcat(&n[0], 2)
                    || !isConcat(&n[1], 2)
                    || !n[2].isConst()
                    || n[2].getConst::<Rational>().sgn() != 0
                {
                    return Node::null();
                }
                overlap.push((&n[0][1], &n[1][1], true));
            }
            ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE => {
                if k != Kind::STRING_REPLACE || !isConcat(&n[0], 3) || !isConcat(&n[1], 3) {
                    return Node::null();
                }
                overlap.push((&n[0][0], &n[1][0], false));
                overlap.push((&n[0][2], &n[1][2], true));
            }
            _ => return Node::null(),
        }
        for (c1, c2, rev) in overlap {
            // ensure it is a constant
            if !c1.isConst() || !c2.isConst() {
                return Node::null();
            }
            // if it has an overlap
            if Word::hasOverlap(c1, c2, rev) {
                return Node::null();
            }
        }

        // checks succeeded, make the appropriate rewritten term
        let nm = self.nodeManager();
        match id {
            ProofRewriteRule::STR_OVERLAP_SPLIT_CTN => nm.mkNode(
                Kind::OR,
                (
                    &nm.mkNode(k, (&n[0][0], &n[1])),
                    &nm.mkNode(k, (&n[0][2], &n[1])),
                ),
            ),
            ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN => nm.mkNode(k, (&n[0][1], &n[1])),
            ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF => {
                nm.mkNode(k, (&n[0][0], &n[1], &n[2]))
            }
            ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE => nm.mkNode(
                Kind::STRING_CONCAT,
                (&n[0][0], &*nm.mkNode(k, (&n[0][1], &n[1], &n[2])), &n[0][2]),
            ),
            _ => Node::null(),
        }
    }
}

impl SequencesRewriter {
    /// rewrite regular expression repeat
    ///
    /// This is the entry point for post-rewriting applications of re.repeat.
    /// Returns the rewritten form of node.
    fn rewriteRepeatRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_REPEAT);
        let nm = self.nodeManager();
        // ((_ re.^ n) R) --> ((_ re.loop n n) R)
        let r = utils::getRepeatAmount(node);
        let lop = nm.mkConst(&RegExpLoop::new(r, r));
        let retNode = nm.mkNode(Kind::REGEXP_LOOP, (&*lop, &node[0]));
        self.returnRewrite(node, retNode, Rewrite::RE_REPEAT_ELIM)
    }

    /// rewrite regular expression option
    ///
    /// This is the entry point for post-rewriting applications of re.opt.
    /// Returns the rewritten form of node.
    fn rewriteOptionRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_OPT);
        let nm = self.nodeManager();
        let retNode = nm.mkNode(
            Kind::REGEXP_UNION,
            (
                &*nm.mkNode(
                    Kind::STRING_TO_REGEXP,
                    nm.mkConst(&String::new_str("", None)),
                ),
                &node[0],
            ),
        );
        self.returnRewrite(node, retNode, Rewrite::RE_OPT_ELIM)
    }

    /// rewrite regular expression plus
    ///
    /// This is the entry point for post-rewriting applications of re.+.
    /// Returns the rewritten form of node.
    fn rewritePlusRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_PLUS);
        let nm = self.nodeManager();
        let retNode = nm.mkNode(
            Kind::REGEXP_CONCAT,
            (&node[0], &*nm.mkNode(Kind::REGEXP_STAR, &node[0])),
        );
        self.returnRewrite(node, retNode, Rewrite::RE_PLUS_ELIM)
    }

    /// rewrite regular expression difference
    ///
    /// This is the entry point for post-rewriting applications of re.diff.
    /// Returns the rewritten form of node.
    fn rewriteDifferenceRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_DIFF);
        let nm = self.nodeManager();
        let retNode = nm.mkNode(
            Kind::REGEXP_INTER,
            (&node[0], &*nm.mkNode(Kind::REGEXP_COMPLEMENT, &node[1])),
        );
        self.returnRewrite(node, retNode, Rewrite::RE_DIFF_ELIM)
    }

    /// rewrite regular expression range
    ///
    /// This is the entry point for post-rewriting applications of re.range.
    /// Returns the rewritten form of node.
    fn rewriteRangeRegExp(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::REGEXP_RANGE);
        let nm = self.nodeManager();
        let mut ch = [0; 2];
        let mut hasNonConst = false;
        for i in 0..2 {
            if !node[i].isConst() {
                hasNonConst = true;
                continue;
            } else if node[i].getConst::<String>().size() != 1 {
                // non-singleton means empty
                let retNode = nm.mkNode(Kind::REGEXP_NONE, ());
                return self.returnRewrite(node, retNode, Rewrite::RE_RANGE_NON_SINGLETON);
            }
            ch[i] = node[i].getConst::<String>().front();
        }
        if hasNonConst {
            // not applied to characters, it is not handled
            return Node::from(node);
        }

        if node[0] == node[1] {
            let retNode = nm.mkNode(Kind::STRING_TO_REGEXP, &node[0]);
            // re.range( "A", "A" ) ---> str.to_re( "A" )
            return self.returnRewrite(node, retNode, Rewrite::RE_RANGE_SINGLE);
        }

        if ch[0] > ch[1] {
            // re.range( "B", "A" ) ---> re.none
            let retNode = nm.mkNode(Kind::REGEXP_NONE, ());
            return self.returnRewrite(node, retNode, Rewrite::RE_RANGE_EMPTY);
        }
        Node::from(node)
    }

    /// Rewrite based on STR_IN_RE_CONSUME
    fn rewriteViaStrInReConsume(&self, node: &TNode) -> Node {
        if node.getKind() != Kind::STRING_IN_REGEXP {
            return Node::null();
        }
        let nm = self.nodeManager();
        // if star, we consider the body of the star
        let isStar = node[1].getKind() == Kind::REGEXP_STAR;
        let dirs: &[i32] = if isStar { &[0, 1] } else { &[-1] };
        for &dir in dirs {
            let r = if isStar { &node[1][0] } else { &node[1] };
            let mut children: Vec<Node> = Vec::new();
            utils::getConcat(r, &mut children);
            let mut mchildren: Vec<Node> = Vec::new();
            utils::getConcat(&node[0], &mut mchildren);
            let scn =
                RegExpEntail::simpleRegexpConsume(nm, &mut mchildren, &mut children, Some(dir));
            if !scn.isNull() {
                return scn;
            } else if !isStar || children.is_empty() {
                // Given a membership (str.++ x1 ... xn) in (re.++ r1 ... rm),
                // above, we strip components to construct an equivalent membership:
                // (str.++ xi .. xj) in (re.++ rk ... rl).
                let xn = utils::mkConcat(&mchildren, &node[0].getType(None));
                // if we considered the body of the star, we revert to the original RE
                let rn = if isStar {
                    Node::from(&node[1])
                } else {
                    utils::mkConcat(&children, &node[1].getType(None))
                };
                // construct the updated regular expression
                let newMem = nm.mkNode(Kind::STRING_IN_REGEXP, (&xn, &rn));
                if newMem != *node {
                    return newMem;
                }
            }
        }
        Node::null()
    }

    /// rewrite regular expression membership
    ///
    /// This is the entry point for post-rewriting applications of str.in.re
    /// Returns the rewritten form of node.
    fn rewriteMembership(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_IN_REGEXP);
        let nm = self.nodeManager();
        let x = &node[0];
        let r = &node[1];

        if r.getKind() == Kind::REGEXP_NONE {
            let retNode = nm.mkConst(&false);
            return self.returnRewrite(node, retNode, Rewrite::RE_IN_EMPTY);
        }
        // test for constant evaluation
        let eval = self.rewriteViaStrInReEval(node);
        if !eval.isNull() {
            return self.returnRewrite(node, eval, Rewrite::RE_IN_EVAL);
        } else if r.getKind() == Kind::REGEXP_ALLCHAR {
            let one = nm.mkConstInt(&Rational::from(1));
            let retNode = one.eqNode(&nm.mkNode(Kind::STRING_LENGTH, x));
            return self.returnRewrite(node, retNode, Rewrite::RE_IN_SIGMA);
        } else if r.getKind() == Kind::REGEXP_STAR {
            if x.isConst() {
                let xlen = Word::getLength(x);
                if xlen == 1 && r[0].getKind() == Kind::STRING_TO_REGEXP {
                    let retNode = r[0][0].eqNode(x);
                    // e.g. (str.in.re "A" (re.* (str.to.re x))) ----> "A" = x
                    return self.returnRewrite(node, retNode, Rewrite::RE_CHAR_IN_STR_STAR);
                }
            } else if x.getKind() == Kind::STRING_CONCAT {
                // (str.in.re (str.++ x1 ... xn) (re.* R)) -->
                //   (str.in.re x1 (re.* R)) AND ... AND (str.in.re xn (re.* R))
                //     if the length of all strings in R is one.
                let flr = RegExpEntail::getFixedLengthForRegexp(&r[0]);
                if !flr.isNull() {
                    let one = nm.mkConstInt(&Rational::from(1));
                    if flr == one {
                        let mut nb = NodeBuilder::new(nm, Some(Kind::AND));
                        for xc in x {
                            nb.append(nm.mkNode(Kind::STRING_IN_REGEXP, (xc, r)));
                        }
                        return self.returnRewrite(
                            node,
                            nb.constructNode(),
                            Rewrite::RE_IN_DIST_CHAR_STAR,
                        );
                    }
                }
            }
            if r[0].getKind() == Kind::REGEXP_ALLCHAR {
                return self.returnRewrite(node, self.d_true.clone(), Rewrite::RE_IN_SIGMA_STAR);
            } else if r[0].getKind() == Kind::REGEXP_CONCAT {
                let isAllchar = (&r[0])
                    .into_iter()
                    .all(|rc| rc.getKind() == Kind::REGEXP_ALLCHAR);
                if isAllchar {
                    // For example:
                    // (str.in_re x (re.* re.allchar re.allchar)) --->
                    // (= (mod (str.len x) 2) 0)
                    let zero = nm.mkConstInt(&Rational::from(0));
                    let factor = nm.mkConstInt(&Rational::from(r[0].getNumChildren() as u64));
                    let t = nm.mkNode(
                        Kind::INTS_MODULUS,
                        (&nm.mkNode(Kind::STRING_LENGTH, x), &factor),
                    );
                    let retNode = t.eqNode(&zero);
                    return self.returnRewrite(node, retNode, Rewrite::RE_IN_CHAR_MODULUS_STAR);
                }
            }
        } else if r.getKind() == Kind::REGEXP_CONCAT {
            let mut allSigma = true;
            let mut allSigmaStrict = true;
            let mut allSigmaMinSize: u32 = 0;
            let mut constStr = Node::null();
            let mut constIdx = 0;
            let nchildren = r.getNumChildren();
            for i in 0..nchildren {
                let rc = &r[i];
                Assert!(rc.getKind() != Kind::REGEXP_NONE);
                if rc.getKind() == Kind::REGEXP_ALLCHAR {
                    allSigmaMinSize += 1;
                } else if rc.getKind() == Kind::REGEXP_STAR
                    && rc[0].getKind() == Kind::REGEXP_ALLCHAR
                {
                    allSigmaStrict = false;
                } else if rc.getKind() == Kind::STRING_TO_REGEXP && constStr.isNull() {
                    constStr = Node::from(&rc[0]);
                    constIdx = i;
                } else {
                    allSigma = false;
                    break;
                }
            }
            if allSigma {
                if constStr.isNull() {
                    // x in re.++(_*, _, _) ---> str.len(x) >= 2
                    let num = nm.mkConstInt(&Rational::from(allSigmaMinSize));
                    let lenx = nm.mkNode(Kind::STRING_LENGTH, x);
                    let k = if allSigmaStrict {
                        Kind::EQUAL
                    } else {
                        Kind::GEQ
                    };
                    let retNode = nm.mkNode(k, (&lenx, &num));
                    return self.returnRewrite(node, retNode, Rewrite::RE_CONCAT_PURE_ALLCHAR);
                } else if allSigmaMinSize == 0
                    && nchildren >= 3
                    && constIdx != 0
                    && constIdx != nchildren - 1
                {
                    // x in re.++(_*, "abc", _*) ---> str.contains(x, "abc")
                    let retNode = nm.mkNode(Kind::STRING_CONTAINS, (x, &*constStr));
                    return self.returnRewrite(node, retNode, Rewrite::RE_CONCAT_TO_CONTAINS);
                }
            }
        } else if r.getKind() == Kind::REGEXP_INTER || r.getKind() == Kind::REGEXP_UNION {
            let mvec: Vec<Node> = r
                .into_iter()
                .map(|rc| nm.mkNode(Kind::STRING_IN_REGEXP, (x, rc)))
                .collect();
            let k = if r.getKind() == Kind::REGEXP_INTER {
                Kind::AND
            } else {
                Kind::OR
            };
            let retNode = nm.mkNode(k, &mvec);
            return self.returnRewrite(node, retNode, Rewrite::RE_IN_ANDOR);
        } else if r.getKind() == Kind::STRING_TO_REGEXP {
            let retNode = x.eqNode(&r[0]);
            return self.returnRewrite(node, retNode, Rewrite::RE_IN_CSTRING);
        } else if r.getKind() == Kind::REGEXP_RANGE {
            // x in re.range( char_i, char_j ) ---> i <= str.code(x) <= j
            // we do not do this if the arguments are not constant
            if RegExpEntail::isConstRegExp(r) {
                let xcode = nm.mkNode(Kind::STRING_TO_CODE, x);
                let retNode = nm.mkNode(
                    Kind::AND,
                    (
                        &nm.mkNode(Kind::LEQ, (&nm.mkNode(Kind::STRING_TO_CODE, &r[0]), &xcode)),
                        &nm.mkNode(Kind::LEQ, (&xcode, &nm.mkNode(Kind::STRING_TO_CODE, &r[1]))),
                    ),
                );
                return self.returnRewrite(node, retNode, Rewrite::RE_IN_RANGE);
            }
        } else if r.getKind() == Kind::REGEXP_COMPLEMENT {
            let retNode = nm.mkNode(Kind::STRING_IN_REGEXP, (x, &r[0])).negate();
            return self.returnRewrite(node, retNode, Rewrite::RE_IN_COMPLEMENT);
        }

        // do simple consumes
        let retNode = self.rewriteViaStrInReConsume(node);
        if !retNode.isNull() {
            return self.returnRewrite(node, retNode, Rewrite::RE_SIMPLE_CONSUME);
        }
        // check regular expression inclusion
        // This makes a regular expression that contains all possible model values
        // for x, and checks whether r includes this regular expression. If so,
        // the membership rewrites to true.
        let ret = self.rewriteViaMacroStrInReInclusion(node);
        if !ret.isNull() {
            return self.returnRewrite(node, ret, Rewrite::RE_IN_INCLUSION);
        }
        Node::from(node)
    }

    /// rewrite seq.nth
    /// This is the entry point for post-rewriting terms n of the form
    ///   seq.nth(s, i)
    /// Returns the rewritten form of node.
    pub fn rewriteSeqNth(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::SEQ_NTH);
        let s = &node[0];
        let mut i = Node::from(&node[1]);
        if s.isConst() && i.isConst() {
            let len = Word::getLength(s);
            if i.getConst::<Rational>().sgn() != -1 {
                let posInt = i.getConst::<Rational>().getNumerator();
                if posInt.fitsUnsignedInt() && posInt < len as u64 {
                    let pos = posInt.toUnsignedInt() as usize;
                    let ret = Word::getNth(s, pos);
                    return self.returnRewrite(node, ret, Rewrite::SEQ_NTH_EVAL);
                }
            }
        }

        let mut prefix: Vec<Node> = Vec::new();
        let mut suffix: Vec<Node> = Vec::new();
        utils::getConcat(s, &mut suffix);
        if ((i.isConst() && i.getConst::<Rational>().isZero())
            || self.d_stringsEntail.stripSymbolicLength(
                &mut suffix,
                &mut prefix,
                1,
                &mut i,
                Some(true),
            ))
            && !suffix.is_empty()
            && suffix[0].getKind() == Kind::SEQ_UNIT
        {
            // (seq.nth (seq.++ prefix (seq.unit x) suffix) n) ---> x
            // if len(prefix) = n
            let ret = Node::from(&suffix[0][0]);
            return self.returnRewrite(node, ret, Rewrite::SEQ_NTH_EVAL_SYM);
            // TODO: STRING_UNIT?
        }

        Node::from(node)
    }

    /// rewrite character at
    /// This is the entry point for post-rewriting terms node of the form
    ///   str.charat( s, i1 )
    /// Returns the rewritten form of node.
    pub fn rewriteCharAt(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_CHARAT);
        let nm = self.nodeManager();
        let one = nm.mkConstInt(&Rational::from(1));
        let retNode = nm.mkNode(Kind::STRING_SUBSTR, (&node[0], &node[1], &*one));
        self.returnRewrite(node, retNode, Rewrite::CHARAT_ELIM)
    }

    /// rewrite substr
    /// This is the entry point for post-rewriting terms node of the form
    ///   str.substr( s, i1, i2 )
    /// Returns the rewritten form of node.
    pub fn rewriteSubstr(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_SUBSTR);

        let nm = self.nodeManager();
        let emptyWord = || Word::mkEmptyWord(&node.getType(None));
        if node[0].isConst() {
            if Word::isEmpty(&node[0]) {
                let ret = Node::from(&node[0]);
                return self.returnRewrite(node, ret, Rewrite::SS_EMPTYSTR);
            }
            // rewriting for constant arguments
            if node[1].isConst() && node[2].isConst() {
                let s = &node[0];
                let n1 = node[1].getConst::<Rational>();
                let n2 = node[2].getConst::<Rational>();
                let rMaxInt = Rational::from(String::maxSize() as u64);
                let start;
                if *n1 > rMaxInt {
                    // start beyond the maximum size of strings
                    // thus, it must be beyond the end point of this string
                    return self.returnRewrite(node, emptyWord(), Rewrite::SS_CONST_START_MAX_OOB);
                } else if n1.sgn() < 0 {
                    // start before the beginning of the string
                    return self.returnRewrite(node, emptyWord(), Rewrite::SS_CONST_START_NEG);
                } else {
                    start = n1.getNumerator().toUnsignedInt() as usize;
                    if start >= Word::getLength(s) {
                        // start beyond the end of the string
                        return self.returnRewrite(node, emptyWord(), Rewrite::SS_CONST_START_OOB);
                    }
                }
                let endPt = &*n1 + &*n2;
                if endPt > rMaxInt {
                    // take up to the end of the string
                    let lenS = Word::getLength(s);
                    let ret = Word::suffix(s, lenS - start);
                    return self.returnRewrite(node, ret, Rewrite::SS_CONST_LEN_MAX_OOB);
                } else if n2.sgn() <= 0 {
                    return self.returnRewrite(node, emptyWord(), Rewrite::SS_CONST_LEN_NON_POS);
                } else {
                    // eikon: usize, where start + len cannot overflow
                    let len = n2.getNumerator().toUnsignedInt() as usize;
                    if start + len > Word::getLength(s) {
                        // take up to the end of the string
                        let lenS = Word::getLength(s);
                        let ret = Word::suffix(s, lenS - start);
                        return self.returnRewrite(node, ret, Rewrite::SS_CONST_END_OOB);
                    }
                    // compute the substr using the constant string
                    let ret = Word::substr(s, start, Some(len));
                    return self.returnRewrite(node, ret, Rewrite::SS_CONST_SS);
                }
            }
        }
        let zero = nm.mkConstInt(&Rational::from(0));

        // if entailed non-positive length or negative start point
        if self.d_arithEntail.check(&zero, &node[1], Some(true), None) {
            return self.returnRewrite(node, emptyWord(), Rewrite::SS_START_NEG);
        } else if self.d_arithEntail.check(&zero, &node[2], None, None) {
            return self.returnRewrite(node, emptyWord(), Rewrite::SS_LEN_NON_POS);
        }

        if node[0].getKind() == Kind::STRING_SUBSTR {
            // (str.substr (str.substr x a b) c d) ---> "" if c >= b
            //
            // Note that this rewrite can be generalized to:
            //
            // (str.substr x a b) ---> "" if a >= (str.len x)
            //
            // This can be done when we generalize our entailment methods to
            // accept an optional context. Then we could conjecture that
            // (str.substr x a b) rewrites to "" and do a case analysis:
            //
            // - a < 0 or b < 0 (the result is trivially empty in these cases)
            // - a >= (str.len x) assuming that { a >= 0, b >= 0 }
            //
            // For example, for (str.substr (str.substr x a a) a a), we could
            // then deduce that under those assumptions, "a" is an
            // over-approximation of the length of (str.substr x a a), which
            // then allows us to reason that the result of the whole term must
            // be empty.
            if self.d_arithEntail.check(&node[1], &node[0][2], None, None) {
                return self.returnRewrite(node, emptyWord(), Rewrite::SS_START_GEQ_LEN);
            }
        } else if node[0].getKind() == Kind::STRING_REPLACE {
            // (str.substr (str.replace x y z) 0 n)
            // 	 ---> (str.replace (str.substr x 0 n) y z)
            // if (str.len y) = 1 and (str.len z) = 1
            if node[1] == zero
                && self.d_stringsEntail.checkLengthOne(&node[0][1], Some(true))
                && self.d_stringsEntail.checkLengthOne(&node[0][2], Some(true))
            {
                let ret = nm.mkNode(
                    Kind::STRING_REPLACE,
                    (
                        &*nm.mkNode(Kind::STRING_SUBSTR, (&node[0][0], &node[1], &node[2])),
                        &node[0][1],
                        &node[0][2],
                    ),
                );
                return self.returnRewrite(node, ret, Rewrite::SUBSTR_REPL_SWAP);
            }
        }

        // (str.substr s x x) ---> "" if (str.len s) <= 1
        if node[1] == node[2] && self.d_stringsEntail.checkLengthOne(&node[0], None) {
            return self.returnRewrite(node, emptyWord(), Rewrite::SS_LEN_ONE_Z_Z);
        }

        let slenRew = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
        // make strict to avoid infinite loops
        if self
            .d_arithEntail
            .check(&node[2], &slenRew, Some(true), None)
        {
            // end point beyond end point of string, map to slenRew
            let ret = nm.mkNode(Kind::STRING_SUBSTR, (&node[0], &node[1], &*slenRew));
            return self.returnRewrite(node, ret, Rewrite::SS_END_PT_NORM);
        }

        // Rewrite based on symbolic length analysis, using the strings entailment
        // utility that is owned by this rewriter. This handles three rewrite rules
        // that are also included as part of the macro proof rewrite rule
        // MACRO_SUBSTR_STRIP_SYM_LENGTH.
        let mut ruleSymLen = Rewrite::NONE;
        let retSymLen =
            self.rewriteViaMacroSubstrStripSymLength(node, &mut ruleSymLen, &self.d_stringsEntail);
        if !retSymLen.isNull() {
            return self.returnRewrite(node, retSymLen, ruleSymLen);
        }
        // combine substr
        if node[0].getKind() == Kind::STRING_SUBSTR {
            let start_inner = &node[0][1];
            let start_outer = &node[1];
            if self.d_arithEntail.check_zero(start_outer, None, None)
                && self.d_arithEntail.check_zero(start_inner, None, None)
            {
                // both are positive
                // thus, start point is definitely start_inner+start_outer.
                // We can rewrite if it for certain what the length is

                // the length of a string from the inner substr subtracts the start point
                // of the outer substr
                let len_from_inner = nm.mkNode(Kind::SUB, (&node[0][2], start_outer));
                let len_from_outer = Node::from(&node[2]);
                let mut new_len = Node::null();
                let mut rule = Rewrite::NONE;
                // take quantity that is for sure smaller than the other
                if len_from_inner == len_from_outer {
                    new_len = len_from_inner;
                    rule = Rewrite::SS_COMBINE_EQ;
                } else if self
                    .d_arithEntail
                    .check(&len_from_inner, &len_from_outer, None, None)
                {
                    new_len = len_from_outer;
                    rule = Rewrite::SS_COMBINE_GEQ_INNER;
                } else if self
                    .d_arithEntail
                    .check(&len_from_outer, &len_from_inner, None, None)
                {
                    new_len = len_from_inner;
                    rule = Rewrite::SS_COMBINE_GEQ_OUTER;
                }
                if !new_len.isNull() {
                    let new_start = nm.mkNode(Kind::ADD, (start_inner, start_outer));
                    let ret = nm.mkNode(Kind::STRING_SUBSTR, (&node[0][0], &*new_start, &*new_len));
                    return self.returnRewrite(node, ret, rule);
                }
            }
        }
        Node::from(node)
    }

    /// rewrite update
    /// This is the entry point for post-rewriting terms node of the form
    ///   str.update( s, i1, i2 )
    /// Returns the rewritten form of node.
    pub fn rewriteUpdate(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_UPDATE);
        let s = &node[0];
        let mut i = Node::from(&node[1]);
        let x = &node[2];
        if s.isConst() {
            if Word::isEmpty(s) {
                return self.returnRewrite(node, Node::from(s), Rewrite::UPD_EMPTYSTR);
            }
            // rewriting for constant arguments
            if node[1].isConst() {
                let n1 = node[1].getConst::<Rational>();
                let rMaxInt = Rational::from(String::maxSize() as u64);
                if *n1 > rMaxInt {
                    // start beyond the maximum size of strings
                    // thus, it must be beyond the end point of this string
                    return self.returnRewrite(
                        node,
                        Node::from(s),
                        Rewrite::UPD_CONST_INDEX_MAX_OOB,
                    );
                } else if n1.sgn() < 0 {
                    // start before the beginning of the string
                    return self.returnRewrite(node, Node::from(s), Rewrite::UPD_CONST_INDEX_NEG);
                }
                let start = n1.getNumerator().toUnsignedInt() as usize;
                let len = Word::getLength(s);
                if start >= len {
                    // start beyond the end of the string
                    return self.returnRewrite(node, Node::from(s), Rewrite::UPD_CONST_INDEX_OOB);
                }
                if node[2].isConst() {
                    let ret = Word::update(s, start, &node[2]);
                    return self.returnRewrite(node, ret, Rewrite::UPD_EVAL);
                }
            }
        }

        let nm = self.nodeManager();
        let zero = nm.mkConstInt(&Rational::from(0));
        let sLen = nm.mkNode(Kind::STRING_LENGTH, s);
        if self.d_arithEntail.check(&zero, &i, Some(true), None)
            || self.d_arithEntail.check(&i, &sLen, None, None)
        {
            // (seq.update s i x) ---> s if x < 0 or x >= len(s)
            return self.returnRewrite(node, Node::from(s), Rewrite::UPD_OOB);
        }

        let mut prefix: Vec<Node> = Vec::new();
        let mut suffix: Vec<Node> = Vec::new();
        utils::getConcat(s, &mut suffix);
        if (i.isConst() && i.getConst::<Rational>().isZero())
            || self.d_stringsEntail.stripSymbolicLength(
                &mut suffix,
                &mut prefix,
                1,
                &mut i,
                Some(true),
            )
        {
            let mut updateLen = nm.mkNode(Kind::STRING_LENGTH, x);
            let mut replaced: Vec<Node> = Vec::new();
            if self.d_stringsEntail.stripSymbolicLength(
                &mut suffix,
                &mut replaced,
                1,
                &mut updateLen,
                Some(true),
            ) {
                // (seq.update (seq.++ p r s) i x) ---> (seq.++ p x s)
                // if len(p) = i and len(r) = len(x)
                prefix.push(Node::from(x));
                prefix.append(&mut suffix);
                let ret = utils::mkConcat(&prefix, &node.getType(None));
                return self.returnRewrite(node, ret, Rewrite::UPD_EVAL_SYM);
            }
        }

        if s.getKind() == Kind::STRING_REV && self.d_stringsEntail.checkLengthOne(x, None) {
            // str.update(str.rev(s), n, t) --->
            //   str.rev(str.update(s, len(s) - (n + 1), t))
            let idx = nm.mkNode(
                Kind::SUB,
                (
                    &nm.mkNode(Kind::STRING_LENGTH, s),
                    &nm.mkNode(Kind::ADD, (&i, &nm.mkConstInt(&Rational::from(1)))),
                ),
            );
            let ret = nm.mkNode(
                Kind::STRING_REV,
                nm.mkNode(Kind::STRING_UPDATE, (&s[0], &*idx, x)),
            );
            return self.returnRewrite(node, ret, Rewrite::UPD_REV);
        }

        Node::from(node)
    }
}

impl SequencesRewriter {
    /// rewrite contains
    /// This is the entry point for post-rewriting terms node of the form
    ///   str.contains( t, s )
    /// Returns the rewritten form of node.
    ///
    /// For details on some of the basic rewrites done in this function, see Figure
    /// 7 of Reynolds et al "Scaling Up DPLL(T) String Solvers Using
    /// Context-Dependent Rewriting", CAV 2017.
    pub fn rewriteContains(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_CONTAINS);
        let nm = self.nodeManager();
        let isFalse = |n: &Node| !n.isNull() && !*n.getConst::<bool>();

        if node[0] == node[1] {
            return self.returnRewrite(node, self.d_true.clone(), Rewrite::CTN_EQ);
        }
        if node[0].isConst() {
            if node[1].isConst() {
                let ret = nm.mkConst(&(Word::find(&node[0], &node[1], None) != usize::MAX));
                return self.returnRewrite(node, ret, Rewrite::CTN_CONST);
            } else {
                let t = &node[1];
                if Word::isEmpty(&node[0]) {
                    let len1 = nm.mkNode(Kind::STRING_LENGTH, &node[1]);
                    if self.d_arithEntail.check_zero(&len1, Some(true), None) {
                        // we handle the false case here since the rewrite for equality
                        // uses this function, hence we want to conclude false if possible.
                        // len(x)>0 => contains( "", x ) ---> false
                        let ret = nm.mkConst(&false);
                        return self.returnRewrite(node, ret, Rewrite::CTN_LHS_EMPTYSTR);
                    }
                } else if self.d_stringsEntail.checkLengthOne(t, None) {
                    // str.contains("ABCabc", t) --->
                    // t = "" v t = "A" v t = "B" v t = "C" v t = "a" v t = "b" v t = "c"
                    // if len(t) <= 1
                    let ret = self.rewriteViaMacroStrCtnConstSplit(node);
                    Assert!(!ret.isNull());
                    return self.returnRewrite(node, ret, Rewrite::CTN_SPLIT);
                } else {
                    let ret = self.rewriteViaRule(
                        ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT,
                        &Node::from(node),
                    );
                    if !ret.isNull() {
                        return self.returnRewrite(node, ret, Rewrite::CTN_NCONST_CTN_CONCAT);
                    }
                }
            }
        }
        let mut maybeRew = Node::null();
        let mut maybeRule = Rewrite::NONE;
        if node[1].isConst() {
            let len = Word::getLength(&node[1]);
            if len == 0 {
                // contains( x, "" ) ---> true
                let ret = nm.mkConst(&true);
                return self.returnRewrite(node, ret, Rewrite::CTN_RHS_EMPTYSTR);
            } else if len == 1 {
                // The following rewrites are specific to a single character second
                // argument of contains, where we can reason that this character is
                // not split over multiple components in the first argument.
                if node[0].getKind() == Kind::STRING_CONCAT {
                    let mut nc1: Vec<Node> = Vec::new();
                    utils::getConcat(&node[0], &mut nc1);
                    let first = nc1.remove(0);
                    let rest = utils::mkConcat(&nc1, &node[0].getType(None));
                    let ret = nm.mkNode(
                        Kind::OR,
                        (
                            &nm.mkNode(Kind::STRING_CONTAINS, (&*first, &node[1])),
                            &nm.mkNode(Kind::STRING_CONTAINS, (&*rest, &node[1])),
                        ),
                    );
                    // str.contains( x ++ y ++ ... ++ z, "A" ) --->
                    //   str.contains( x, "A" ) OR str.contains( y ++ ... ++ z, "A" )
                    // We split off one component at a time, where the remainder is
                    // rewritten further. This matches the RARE rule
                    // str-contains-split-char.
                    // Remember the rewrite, we might find a better rule in following.
                    maybeRew = ret;
                    maybeRule = Rewrite::CTN_CONCAT_CHAR;
                } else if node[0].getKind() == Kind::STRING_REPLACE {
                    let rplDomain = self.d_stringsEntail.checkContains(&node[0][1], &node[1]);
                    if isFalse(&rplDomain) {
                        let d1 = nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[1]));
                        let d2 = nm.mkNode(
                            Kind::AND,
                            (
                                &nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[0][1])),
                                &nm.mkNode(Kind::STRING_CONTAINS, (&node[0][2], &node[1])),
                            ),
                        );
                        let ret = nm.mkNode(Kind::OR, (&d1, &d2));
                        // If str.contains( y, "A" ) ---> false, then:
                        // str.contains( str.replace( x, y, z ), "A" ) --->
                        //   str.contains( x, "A" ) OR
                        //   ( str.contains( x, y ) AND str.contains( z, "A" ) )
                        return self.returnRewrite(node, ret, Rewrite::CTN_REPL_CHAR);
                    }
                }
            }
        }
        let mut nc1: Vec<Node> = Vec::new();
        utils::getConcat(&node[0], &mut nc1);
        let mut nc2: Vec<Node> = Vec::new();
        utils::getConcat(&node[1], &mut nc2);

        // component-wise containment
        let cret =
            self.rewriteViaRule(ProofRewriteRule::MACRO_STR_COMPONENT_CTN, &Node::from(node));
        if !cret.isNull() {
            return self.returnRewrite(node, cret, Rewrite::CTN_COMPONENT);
        }
        let stype = node[0].getType(None);

        // (str.contains (str.++ ... s ...) (str.substr s n m)) ---> true
        if node[1].getKind() == Kind::STRING_SUBSTR && nc1.iter().any(|n| *n == node[1][0]) {
            let res = nm.mkConst(&true);
            return self.returnRewrite(node, res, Rewrite::CTN_CONCAT_CTN_SUBSTR);
        }

        // strip endpoints
        let retStr = self.rewriteViaRule(
            ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS,
            &Node::from(node),
        );
        if !retStr.isNull() {
            return self.returnRewrite(node, retStr, Rewrite::CTN_STRIP_ENDPT);
        }

        for n in &nc2 {
            if nc2.len() > 1 {
                let ctnConst = self.d_stringsEntail.checkContains(&node[0], n);
                if isFalse(&ctnConst) {
                    let res = nm.mkConst(&false);
                    return self.returnRewrite(node, res, Rewrite::CTN_CONCAT_COM_NON_CTN);
                }
            }
            if n.getKind() == Kind::STRING_REPLACE {
                // (str.contains x (str.replace y z w)) --> false
                // if (str.contains x y) = false and (str.contains x w) = false
                //
                // Reasoning: (str.contains x y) checks that x does not contain y if the
                // replacement does not change y. (str.contains x w) checks that if the
                // replacement changes anything in y, the w makes it impossible for it to
                // occur in x.
                let ctnConst = self.d_stringsEntail.checkContains(&node[0], &n[0]);
                if isFalse(&ctnConst) {
                    let ctnConst2 = self.d_stringsEntail.checkContains(&node[0], &n[2]);
                    if isFalse(&ctnConst2) {
                        let res = nm.mkConst(&false);
                        return self.returnRewrite(node, res, Rewrite::CTN_RPL_NON_CTN);
                    }
                }
            }
        }

        // length entailment
        let len_n1 = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
        let len_n2 = nm.mkNode(Kind::STRING_LENGTH, &node[1]);
        if self.d_arithEntail.check(&len_n2, &len_n1, Some(true), None) {
            // len( n2 ) > len( n1 ) => contains( n1, n2 ) ---> false
            let ret = nm.mkConst(&false);
            return self.returnRewrite(node, ret, Rewrite::CTN_LEN_INEQ);
        }

        // multi-set reasoning
        //   For example, contains( str.++( x, "b" ), str.++( "a", x ) ) ---> false
        //   since the number of a's in the second argument is greater than the number
        //   of a's in the first argument
        if StringsEntail::checkMultisetSubset(&Node::from(&node[0]), &Node::from(&node[1])) {
            let ret = nm.mkConst(&false);
            return self.returnRewrite(node, ret, Rewrite::CTN_MSET_NSS);
        }

        if self
            .d_arithEntail
            .check(&len_n2, &len_n1, Some(false), None)
        {
            // len( n2 ) >= len( n1 ) => contains( n1, n2 ) ---> n1 = n2
            let ret = node[0].eqNode(&node[1]);
            return self.returnRewrite(node, ret, Rewrite::CTN_LEN_INEQ_NSTRICT);
        }

        // splitting
        if node[0].getKind() == Kind::STRING_CONCAT {
            // e.g. (str.contains (str.++ x "AB" y) "C") -->
            // (or (str.contains x "C") (str.contains y "C")
            let ret = self.rewriteViaMacroStrSplitCtn(node);
            if !ret.isNull() {
                return self.returnRewrite(node, ret, Rewrite::CTN_SPLIT);
            }
        } else if node[0].getKind() == Kind::STRING_SUBSTR {
            // (str.contains (str.substr x n (str.len y)) y) --->
            //   (= (str.substr x n (str.len y)) y)
            //
            // TODO: Remove with under-/over-approximation
            if node[0][2] == nm.mkNode(Kind::STRING_LENGTH, &node[1]) {
                let ret = nm.mkNode(Kind::EQUAL, (&node[0], &node[1]));
                return self.returnRewrite(node, ret, Rewrite::CTN_SUBSTR);
            }
        } else if node[0].getKind() == Kind::STRING_REPLACE {
            if node[0][0] == node[0][2] {
                // (str.contains (str.replace x y x) y) ---> (str.contains x y)
                if node[0][1] == node[1] {
                    let ret = nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[1]));
                    return self.returnRewrite(node, ret, Rewrite::CTN_REPL_TO_CTN);
                }

                // (str.contains (str.replace x y x) z) ---> (str.contains x z)
                // if (str.len z) <= 1
                if self.d_stringsEntail.checkLengthOne(&node[1], None) {
                    let ret = nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[1]));
                    return self.returnRewrite(node, ret, Rewrite::CTN_REPL_LEN_ONE_TO_CTN);
                }
            }

            // (str.contains (str.replace x y z) z) --->
            //   (or (str.contains x y) (str.contains x z))
            if node[0][2] == node[1] {
                let ret = nm.mkNode(
                    Kind::OR,
                    (
                        &nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[0][1])),
                        &nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[0][2])),
                    ),
                );
                return self.returnRewrite(node, ret, Rewrite::CTN_REPL_TO_CTN_DISJ);
            }
        } else if node[0].getKind() == Kind::STRING_ITOS && node[1].isConst() {
            let isNumber = node[1].getConst::<String>().isNumber();
            if !isNumber {
                let ret = nm.mkConst(&false);
                return self.returnRewrite(node, ret, Rewrite::CTN_ITOS_NON_DIGIT);
            }
        }

        if node[1].getKind() == Kind::STRING_REPLACE {
            // (str.contains x (str.replace y x y)) --->
            //   (str.contains x y)
            if node[0] == node[1][1] && node[1][0] == node[1][2] {
                let ret = nm.mkNode(Kind::STRING_CONTAINS, (&node[0], &node[1][0]));
                return self.returnRewrite(node, ret, Rewrite::CTN_REPL);
            }

            // (str.contains x (str.replace "" x y)) --->
            //   (= "" (str.replace "" x y))
            //
            // Note: Length-based reasoning is not sufficient to get this rewrite. We
            // can neither show that str.len(str.replace("", x, y)) - str.len(x) >= 0
            // nor str.len(x) - str.len(str.replace("", x, y)) >= 0
            let emp = Word::mkEmptyWord(&stype);
            if node[0] == node[1][1] && node[1][0] == emp {
                let ret = nm.mkNode(Kind::EQUAL, (&*emp, &node[1]));
                return self.returnRewrite(node, ret, Rewrite::CTN_REPL_EMPTY);
            }
        }
        // If we marked a rewrite but did not yet return it.
        if !maybeRew.isNull() {
            return self.returnRewrite(node, maybeRew, maybeRule);
        }

        Node::from(node)
    }

    /// rewrite indexof
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.indexof( s, t, n )
    /// Returns the rewritten form of node.
    pub fn rewriteIndexof(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_INDEXOF);
        let nm = self.nodeManager();

        if node[2].isConst() && node[2].getConst::<Rational>().sgn() < 0 {
            // z<0  implies  str.indexof( x, y, z ) --> -1
            let negone = nm.mkConstInt(&Rational::from(-1));
            return self.returnRewrite(node, negone, Rewrite::IDOF_NEG);
        }

        // the string type
        let stype = node[0].getType(None);

        // evaluation and simple cases
        let mut children0: Vec<Node> = Vec::new();
        utils::getConcat(&node[0], &mut children0);
        if children0[0].isConst() && node[1].isConst() && node[2].isConst() {
            let rMaxInt = Rational::from(String::maxSize() as u64);
            let n2 = node[2].getConst::<Rational>();
            if *n2 > rMaxInt {
                if node[0].isConst() {
                    // We know that, due to limitations on the size of string constants
                    // in our implementation, that accessing a position greater than
                    // rMaxInt is guaranteed to be out of bounds.
                    let negone = nm.mkConstInt(&Rational::from(-1));
                    return self.returnRewrite(node, negone, Rewrite::IDOF_MAX);
                }
            } else {
                Assert!(n2.sgn() >= 0);
                let s = &children0[0];
                let t = &node[1];
                let start = n2.getNumerator().toUnsignedInt() as usize;
                let ret = Word::find(s, t, Some(start));
                if ret != usize::MAX {
                    let retv = nm.mkConstInt(&Rational::from(ret as u32));
                    return self.returnRewrite(node, retv, Rewrite::IDOF_FIND);
                } else if children0.len() == 1 {
                    let negone = nm.mkConstInt(&Rational::from(-1));
                    return self.returnRewrite(node, negone, Rewrite::IDOF_NFIND);
                }
            }
        }

        if node[0] == node[1] {
            if node[2].isConst() && node[2].getConst::<Rational>().sgn() == 0 {
                // indexof( x, x, 0 ) --> 0
                let zero = nm.mkConstInt(&Rational::from(0));
                return self.returnRewrite(node, zero, Rewrite::IDOF_EQ_CST_START);
            }
            if self.d_arithEntail.check_zero(&node[2], Some(true), None) {
                // y>0  implies  indexof( x, x, y ) --> -1
                let negone = nm.mkConstInt(&Rational::from(-1));
                return self.returnRewrite(node, negone, Rewrite::IDOF_EQ_NSTART);
            }
            let emp = Word::mkEmptyWord(&stype);
            if node[0] != emp {
                // indexof( x, x, z ) ---> indexof( "", "", z )
                let ret = nm.mkNode(Kind::STRING_INDEXOF, (&*emp, &*emp, &node[2]));
                return self.returnRewrite(node, ret, Rewrite::IDOF_EQ_NORM);
            }
        }

        let len0 = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
        let len1 = nm.mkNode(Kind::STRING_LENGTH, &node[1]);
        let len0m2 = nm.mkNode(Kind::SUB, (&*len0, &node[2]));

        if node[1].isConst()
            && Word::isEmpty(&node[1])
            && self.d_arithEntail.check(&len0, &node[2], None, None)
            && self.d_arithEntail.check_zero(&node[2], None, None)
        {
            // len(x)>=z ^ z >=0 implies indexof( x, "", z ) ---> z
            return self.returnRewrite(node, Node::from(&node[2]), Rewrite::IDOF_EMP_IDOF);
        }

        if self.d_arithEntail.check(&len1, &len0m2, Some(true), None) {
            // len(x)-z < len(y)  implies  indexof( x, y, z ) ----> -1
            let negone = nm.mkConstInt(&Rational::from(-1));
            return self.returnRewrite(node, negone, Rewrite::IDOF_LEN);
        }

        let fstr = self.mkSuffixFrom(&node[0], &node[2]);
        let cmp_conr = self.d_stringsEntail.checkContains(&fstr, &node[1]);
        let mut children1: Vec<Node> = Vec::new();
        utils::getConcat(&node[1], &mut children1);
        if !cmp_conr.isNull() {
            if *cmp_conr.getConst::<bool>() {
                if node[2].isConst() && node[2].getConst::<Rational>().sgn() == 0 {
                    // past the first position in node[0] that contains node[1], we can drop
                    let mut nb: Vec<Node> = Vec::new();
                    let mut ne: Vec<Node> = Vec::new();
                    let cc = self.d_stringsEntail.componentContains(
                        &mut children0,
                        &children1,
                        &mut nb,
                        &mut ne,
                        Some(true),
                        Some(1),
                    );
                    if cc != -1 && !ne.is_empty() {
                        // For example:
                        // str.indexof(str.++(x,y,z),y,0) ---> str.indexof(str.++(x,y),y,0)
                        let nn = utils::mkConcat(&children0, &stype);
                        let ret = nm.mkNode(Kind::STRING_INDEXOF, (&*nn, &node[1], &node[2]));
                        return self.returnRewrite(node, ret, Rewrite::IDOF_DEF_CTN);
                    }

                    // Strip components from the beginning that are guaranteed not to match
                    if children0[0].isConst() {
                        // If the first component is a constant, we strip only (a prefix
                        // of) it, e.g.
                        // str.indexof(str.++("AB", x, "C"), "C", 0) --->
                        // str.len("AB") + str.indexof(str.++(x, "C"), "C", 0)
                        let ret = self.rewriteViaMacroStrIndexofStripConstPrefix(node, Some(false));
                        if !ret.isNull() {
                            return self.returnRewrite(node, ret, Rewrite::IDOF_STRIP_CNST_ENDPTS);
                        }
                    }
                    if StringsEntail::stripConstantEndpoints(
                        &mut children0,
                        &children1,
                        &mut nb,
                        &mut ne,
                        Some(1),
                    ) {
                        // str.indexof(str.++(str.from_int(n), "AB", x, "C"), "C", 0) --->
                        // str.len(str.++(str.from_int(n), "AB")) +
                        //   str.indexof(str.++(x, "C"), "C", 0)
                        let ret = nm.mkNode(
                            Kind::ADD,
                            (
                                &nm.mkNode(Kind::STRING_LENGTH, utils::mkConcat(&nb, &stype)),
                                &nm.mkNode(
                                    Kind::STRING_INDEXOF,
                                    (&*utils::mkConcat(&children0, &stype), &node[1], &node[2]),
                                ),
                            ),
                        );
                        return self.returnRewrite(node, ret, Rewrite::IDOF_STRIP_CNST_ENDPTS);
                    }
                }
                // strip symbolic length, where note the containment was checked above
                let mut ch1: Vec<Node> = Vec::new();
                let mut ch2: Vec<Node> = Vec::new();
                let ret = self.rewriteViaMacroStrIndexofStripSymLength(
                    node,
                    &mut ch1,
                    &mut ch2,
                    Some(false),
                );
                if !ret.isNull() {
                    return self.returnRewrite(node, ret, Rewrite::IDOF_STRIP_SYM_LEN);
                }
            } else {
                // str.contains( x, y ) --> false  implies  str.indexof(x,y,z) --> -1
                let negone = nm.mkConstInt(&Rational::from(-1));
                return self.returnRewrite(node, negone, Rewrite::IDOF_NCTN);
            }
        }

        if node[2].isConst() && node[2].getConst::<Rational>().sgn() == 0 {
            let retStr = self.rewriteViaRule(
                ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS,
                &Node::from(node),
            );
            if !retStr.isNull() {
                // For example:
                // str.indexof( str.++( x, "A" ), "B", 0 ) ---> str.indexof( x, "B", 0 )
                return self.returnRewrite(node, retStr, Rewrite::RPL_PULL_ENDPT);
            }
        }

        Node::from(node)
    }

    /// rewrite indexof regular expression match
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.indexof_re( s, r, n )
    /// Returns the rewritten form of node.
    pub fn rewriteIndexofRe(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_INDEXOF_RE);
        let nm = self.nodeManager();
        let s = &node[0];
        let r = &node[1];
        let n = &node[2];
        let zero = nm.mkConstInt(&Rational::from(0));
        let slen = nm.mkNode(Kind::STRING_LENGTH, s);

        if self.d_arithEntail.check(&zero, n, Some(true), None)
            || self.d_arithEntail.check(n, &slen, Some(true), None)
        {
            let ret = nm.mkConstInt(&Rational::from(-1));
            return self.returnRewrite(node, ret, Rewrite::INDEXOF_RE_INVALID_INDEX);
        }

        if RegExpEntail::isConstRegExp(r) {
            let neval = self.rewriteViaStrIndexofReEval(node);
            if !neval.isNull() {
                return self.returnRewrite(node, neval, Rewrite::INDEXOF_RE_EVAL);
            }
            if self.d_arithEntail.check(n, &zero, None, None)
                && self.d_arithEntail.check(&slen, n, None, None)
            {
                let emptyStr = String::new_str("", None);
                if RegExpEntail::testConstStringInRegExp(&emptyStr, r) {
                    return self.returnRewrite(node, Node::from(n), Rewrite::INDEXOF_RE_EMP_RE);
                }
            }
            if r.getKind() == Kind::REGEXP_NONE {
                let ret = nm.mkConstInt(&Rational::from(-1));
                return self.returnRewrite(node, ret, Rewrite::INDEXOF_RE_NONE);
            }
        }
        Node::from(node)
    }

    /// rewrite replace
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.replace( s, t, r )
    /// Returns the rewritten form of node.
    pub fn rewriteReplace(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_REPLACE);
        let nm = self.nodeManager();
        let isFalse = |n: &Node| !n.isNull() && !*n.getConst::<bool>();

        // the string type
        let stype = node.getType(None);

        let mut children0: Vec<Node> = Vec::new();
        utils::getConcat(&node[0], &mut children0);

        if node[1].isConst() && children0[0].isConst() {
            let s = &children0[0];
            let t = &node[1];
            let p = Word::find(s, t, None);
            if p == usize::MAX {
                if children0.len() == 1 {
                    return self.returnRewrite(
                        node,
                        Node::from(&node[0]),
                        Rewrite::RPL_CONST_NFIND,
                    );
                }
            } else {
                let s1 = Word::substr(s, 0, Some(p));
                let s3 = Word::substr(s, p + Word::getLength(t), None);
                let mut children: Vec<Node> = Vec::new();
                if !Word::isEmpty(&s1) {
                    children.push(s1);
                }
                children.push(Node::from(&node[2]));
                if !Word::isEmpty(&s3) {
                    children.push(s3);
                }
                children.extend_from_slice(&children0[1..]);
                let ret = if children0.len() == 1 && node[2].isConst() {
                    // evaluate the constant, this ensures that we always immediately
                    // evaluate constants immediately, which is important for proof
                    // reconstruction.
                    Word::mkWordFlatten(&children)
                } else {
                    utils::mkConcat(&children, &stype)
                };
                return self.returnRewrite(node, ret, Rewrite::RPL_CONST_FIND);
            }
        }

        if node[1].isConst() && Word::isEmpty(&node[1]) {
            let ret = nm.mkNode(Kind::STRING_CONCAT, (&node[2], &node[0]));
            return self.returnRewrite(node, ret, Rewrite::RPL_RPL_EMPTY);
        }

        // rewrites that apply to both replace and replaceall
        let rri = self.rewriteReplaceInternal(node);
        if !rri.isNull() {
            // printing of the rewrite managed by the call above
            return rri;
        }

        if node[0] == node[2] {
            // ( len( y )>=len(x) ) => str.replace( x, y, x ) ---> x
            let l0 = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
            let l1 = nm.mkNode(Kind::STRING_LENGTH, &node[1]);
            if self.d_arithEntail.check(&l1, &l0, None, None) {
                return self.returnRewrite(node, Node::from(&node[0]), Rewrite::RPL_RPL_LEN_ID);
            }
        }

        let mut children1: Vec<Node> = Vec::new();
        utils::getConcat(&node[1], &mut children1);

        // check if contains definitely does (or does not) hold
        let cmp_conr = self.d_stringsEntail.checkContains(&node[0], &node[1]);
        if !cmp_conr.isNull() {
            Assert!(cmp_conr.isConst());
            if *cmp_conr.getConst::<bool>() {
                // component-wise containment
                let mut cb: Vec<Node> = Vec::new();
                let mut ce: Vec<Node> = Vec::new();
                let cc = self.d_stringsEntail.componentContains(
                    &mut children0,
                    &children1,
                    &mut cb,
                    &mut ce,
                    Some(true),
                    Some(1),
                );
                if cc != -1 {
                    if cc == 0 && children0[0] == children1[0] {
                        // definitely a prefix, can do the replace
                        // for example,
                        //   str.replace( str.++( x, "ab" ), str.++( x, "a" ), y )  --->
                        //   str.++( y, "b" )
                        let mut cres: Vec<Node> = vec![Node::from(&node[2])];
                        cres.append(&mut ce);
                        let ret = utils::mkConcat(&cres, &stype);
                        return self.returnRewrite(node, ret, Rewrite::RPL_CCTN_RPL);
                    } else if !ce.is_empty() {
                        // we can pull remainder past first definite containment
                        // for example,
                        //   str.replace( str.++( x, "ab" ), "a", y ) --->
                        //   str.++( str.replace( str.++( x, "a" ), "a", y ), "b" )
                        // this is independent of whether the second argument may be empty
                        let mut scc: Vec<Node> = vec![nm.mkNode(
                            Kind::STRING_REPLACE,
                            (&*utils::mkConcat(&children0, &stype), &node[1], &node[2]),
                        )];
                        scc.append(&mut ce);
                        let ret = utils::mkConcat(&scc, &stype);
                        return self.returnRewrite(node, ret, Rewrite::RPL_CCTN);
                    }
                }
            } else {
                // ~contains( t, s ) => ( replace( t, s, r ) ----> t )
                return self.returnRewrite(node, Node::from(&node[0]), Rewrite::RPL_NCTN);
            }
        }

        if self.d_stringsEntail.checkNonEmpty(&node[1]) {
            // pull endpoints that can be stripped
            // for example,
            //   str.replace( str.++( "b", x, "b" ), "a", y ) --->
            //   str.++( "b", str.replace( x, "a", y ), "b" )
            let retStr = self.rewriteViaRule(
                ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS,
                &Node::from(node),
            );
            if !retStr.isNull() {
                return self.returnRewrite(node, retStr, Rewrite::RPL_PULL_ENDPT);
            }
        }

        children1.clear();
        utils::getConcat(&node[1], &mut children1);
        let lastChild1 = children1[children1.len() - 1].clone();
        if lastChild1.getKind() == Kind::STRING_SUBSTR {
            // (str.replace x (str.++ t (str.substr y i j)) z) --->
            // (str.replace x (str.++ t
            //                  (str.substr y i (+ (str.len x) 1 (- (str.len t))))) z)
            // if j > len(x)
            //
            // Reasoning: If the string to be replaced is longer than x, then it does
            // not matter how much longer it is, the result is always x. Thus, it is
            // fine to only look at the prefix of length len(x) + 1 - len(t).

            children1.pop();
            // Length of the non-substr components in the second argument
            let partLen1 = nm.mkNode(Kind::STRING_LENGTH, utils::mkConcat(&children1, &stype));
            let maxLen1 = nm.mkNode(Kind::ADD, (&*partLen1, &lastChild1[2]));

            // eikon: cvc5 also makes the constant zero, unused, which has its
            // place in the order of terms.
            let _zero = nm.mkConstInt(&Rational::from(0));
            let one = nm.mkConstInt(&Rational::from(1));
            let len0 = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
            let len0_1 = nm.mkNode(Kind::ADD, (&len0, &one));
            // Check len(t) + j > len(x) + 1
            if self
                .d_arithEntail
                .check(&maxLen1, &len0_1, Some(true), None)
            {
                // if there are no other components, we omit the length of the empty
                // string
                let newLen = if children1.is_empty() {
                    len0_1
                } else {
                    nm.mkNode(Kind::ADD, (&len0, &one, &nm.mkNode(Kind::NEG, &partLen1)))
                };
                children1.push(nm.mkNode(
                    Kind::STRING_SUBSTR,
                    (&lastChild1[0], &lastChild1[1], &*newLen),
                ));
                let res = nm.mkNode(
                    Kind::STRING_REPLACE,
                    (&node[0], &*utils::mkConcat(&children1, &stype), &node[2]),
                );
                return self.returnRewrite(node, res, Rewrite::REPL_SUBST_IDX);
            }
        }

        if node[0].getKind() == Kind::STRING_REPLACE {
            let x = &node[0];
            let y = &node[1];
            let z = &node[2];
            if x[0] == x[2] && x[0] == *y {
                // (str.replace (str.replace y w y) y z) -->
                //   (str.replace (str.replace y w z) y z)
                // if (str.len w) >= (str.len z) and w != z
                //
                // Reasoning: There are two cases: (1) w does not appear in y and (2) w
                // does appear in y.
                //
                // Case (1): In this case, the reasoning is trivial. The
                // inner replace does not do anything, so we can just replace its third
                // argument with any string.
                //
                // Case (2): After the inner replace, we are guaranteed to have a string
                // that contains y at the index of w in the original string y. The outer
                // replace then replaces that y with z, so we can short-circuit that
                // replace by directly replacing w with z in the inner replace. We can
                // only do that if the result of the new inner replace does not contain
                // y, otherwise we end up doing two replaces that are different from the
                // original expression. We enforce that by requiring that the length of w
                // has to be greater or equal to the length of z and that w and z have to
                // be different. This makes sure that an inner replace changes a string
                // to a string that is shorter than y, making it impossible for the outer
                // replace to match.
                let w = &x[1];

                // (str.len w) >= (str.len z)
                let wlen = nm.mkNode(Kind::STRING_LENGTH, w);
                let zlen = nm.mkNode(Kind::STRING_LENGTH, z);
                // w != z
                if self.d_arithEntail.check(&wlen, &zlen, None, None)
                    && w != z
                    && w.isConst()
                    && z.isConst()
                {
                    let ret = nm.mkNode(
                        Kind::STRING_REPLACE,
                        (&*nm.mkNode(Kind::STRING_REPLACE, (y, w, z)), y, z),
                    );
                    return self.returnRewrite(node, ret, Rewrite::REPL_REPL_SHORT_CIRCUIT);
                }
            }
        }

        if node[1].getKind() == Kind::STRING_REPLACE {
            if node[1][0] == node[0] {
                if node[1][0] == node[1][2] && node[1][0] == node[2] {
                    // str.replace( x, str.replace( x, y, x ), x ) ---> x
                    return self.returnRewrite(
                        node,
                        Node::from(&node[0]),
                        Rewrite::REPL_REPL2_INV_ID,
                    );
                }
                // str.contains( x, z ) ---> false
                //   implies
                // str.replace( x, str.replace( x, y, z ), w ) --->
                // ite( str.contains( x, y ), x, w )
                let mut dualReplIteSuccess =
                    isFalse(&self.d_stringsEntail.checkContains(&node[1][0], &node[1][2]));
                if !dualReplIteSuccess {
                    // str.contains( y, z ) ---> false and str.contains( z, y ) ---> false
                    //   implies
                    // str.replace( x, str.replace( x, y, z ), w ) --->
                    // ite( str.contains( x, y ), x, w )
                    dualReplIteSuccess =
                        isFalse(&self.d_stringsEntail.checkContains(&node[1][1], &node[1][2]))
                            && isFalse(
                                &self.d_stringsEntail.checkContains(&node[1][2], &node[1][1]),
                            );
                }
                if dualReplIteSuccess {
                    let res = nm.mkNode(
                        Kind::ITE,
                        (
                            &*nm.mkNode(Kind::STRING_CONTAINS, (&node[0], &node[1][1])),
                            &node[0],
                            &node[2],
                        ),
                    );
                    return self.returnRewrite(node, res, Rewrite::REPL_DUAL_REPL_ITE);
                }
            }

            let mut invSuccess = false;
            if node[1][1] == node[0] {
                if node[1][0] == node[1][2] {
                    // str.replace(x, str.replace(y, x, y), w) ---> str.replace(x, y, w)
                    invSuccess = true;
                } else if node[1][1] == node[2] || node[1][0] == node[2] {
                    // str.contains(y, z) ----> false and ( y == w or x == w ) implies
                    //   implies
                    // str.replace(x, str.replace(y, x, z), w) ---> str.replace(x, y, w)
                    invSuccess =
                        isFalse(&self.d_stringsEntail.checkContains(&node[1][0], &node[1][2]));
                }
            } else {
                // str.contains(x, z) ----> false and str.contains(x, w) ----> false
                //   implies
                // str.replace(x, str.replace(y, z, w), u) ---> str.replace(x, y, u)
                invSuccess = isFalse(&self.d_stringsEntail.checkContains(&node[0], &node[1][1]))
                    && isFalse(&self.d_stringsEntail.checkContains(&node[0], &node[1][2]));
            }
            if invSuccess {
                let res = nm.mkNode(Kind::STRING_REPLACE, (&node[0], &node[1][0], &node[2]));
                return self.returnRewrite(node, res, Rewrite::REPL_REPL2_INV);
            }
        }
        if node[2].getKind() == Kind::STRING_REPLACE {
            if node[2][1] == node[0] {
                // str.contains( z, w ) ----> false implies
                // str.replace( x, w, str.replace( z, x, y ) ) ---> str.replace( x, w, z )
                let cmp_con2 = self.d_stringsEntail.checkContains(&node[2][0], &node[1]);
                if isFalse(&cmp_con2) {
                    let res = nm.mkNode(Kind::STRING_REPLACE, (&node[0], &node[1], &node[2][0]));
                    return self.returnRewrite(node, res, Rewrite::REPL_REPL3_INV);
                }
            }
            if node[2][0] == node[1] {
                let success = if node[2][0] == node[2][2] && node[2][1] == node[0] {
                    // str.replace( x, y, str.replace( y, x, y ) ) ---> x
                    true
                } else {
                    // str.contains( x, z ) ----> false implies
                    // str.replace( x, y, str.replace( y, z, w ) ) ---> x
                    isFalse(&self.d_stringsEntail.checkContains(&node[0], &node[2][1]))
                };
                if success {
                    return self.returnRewrite(
                        node,
                        Node::from(&node[0]),
                        Rewrite::REPL_REPL3_INV_ID,
                    );
                }
            }
        }
        // miniscope based on components that do not contribute to contains
        // for example,
        //   str.replace( x ++ y ++ x ++ y, "A", z ) -->
        //   str.replace( x ++ y, "A", z ) ++ x ++ y
        // since if "A" occurs in x ++ y ++ x ++ y, then it must occur in x ++ y.
        if self.d_stringsEntail.checkLengthOne(&node[1], None) {
            let mut lastLhs = Node::null();
            let mut lastCheckIndex = 0;
            for i in 1..children0.len() {
                let checkIndex = children0.len() - i;
                let lhs = utils::mkConcat(&children0[..checkIndex], &stype);
                let rhs = &children0[checkIndex];
                let ctn = self.d_stringsEntail.checkContains(&lhs, rhs);
                if !ctn.isNull() && *ctn.getConst::<bool>() {
                    lastLhs = lhs;
                    lastCheckIndex = checkIndex;
                } else {
                    break;
                }
            }
            if !lastLhs.isNull() {
                let rem = utils::mkConcat(&children0[lastCheckIndex..], &stype);
                let mut rchildren: Vec<Node> =
                    vec![nm.mkNode(Kind::STRING_REPLACE, (&*lastLhs, &node[1], &node[2]))];
                // "inline" the components of concatenation, which makes RARE
                // reconstruction easier.
                utils::getConcat(&rem, &mut rchildren);
                let ret = utils::mkConcat(&rchildren, &lastLhs.getType(None));
                // for example:
                //   str.replace( x ++ x, "A", y ) ---> str.replace( x, "A", y ) ++ x
                // Since we know that the first occurrence of "A" cannot be in the
                // second occurrence of x. Notice this is specific to single characters
                // due to complications with finds that span multiple components for
                // non-characters.
                return self.returnRewrite(node, ret, Rewrite::REPL_CHAR_NCONTRIB_FIND);
            }
        }

        // TODO (#1180) incorporate these?
        // contains( t, s ) =>
        //   replace( replace( x, t, s ), s, r ) ----> replace( x, t, r )
        // contains( t, s ) =>
        //   contains( replace( t, s, r ), r ) ----> true

        Node::from(node)
    }

    /// rewrite replace all
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.replaceall( s, t, r )
    /// Returns the rewritten form of node.
    pub fn rewriteReplaceAll(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_REPLACE_ALL);

        let stype = node.getType(None);

        if node[0].isConst() && node[1].isConst() {
            let mut children: Vec<Node> = Vec::new();
            let s = &node[0];
            let t = &node[1];
            if Word::isEmpty(s) || Word::isEmpty(t) {
                return self.returnRewrite(node, Node::from(&node[0]), Rewrite::REPLALL_EMPTY_FIND);
            }
            let sizeS = Word::getLength(s);
            let sizeT = Word::getLength(t);
            let mut index = 0;
            loop {
                let curr = Word::find(s, t, Some(index));
                if curr != usize::MAX {
                    if curr > index {
                        children.push(Word::substr(s, index, Some(curr - index)));
                    }
                    children.push(Node::from(&node[2]));
                    index = curr + sizeT;
                } else {
                    children.push(Word::substr(s, index, Some(sizeS - index)));
                }
                if !(curr != usize::MAX && curr < sizeS) {
                    break;
                }
            }
            Assert!(!children.is_empty());
            // constant evaluation, construct the concatenation and flatten it.
            let res = if node[2].isConst() {
                Word::mkWordFlatten(&children)
            } else {
                utils::mkConcat(&children, &stype)
            };
            return self.returnRewrite(node, res, Rewrite::REPLALL_CONST);
        }

        // rewrites that apply to both replace and replaceall
        let rri = self.rewriteReplaceInternal(node);
        if !rri.isNull() {
            // printing of the rewrite managed by the call above
            return rri;
        }

        let cmp_conr = self.d_stringsEntail.checkContains(&node[0], &node[1]);
        if !cmp_conr.isNull() && !*cmp_conr.getConst::<bool>() {
            // ~contains( t, s ) => ( replace_all( t, s, r ) ----> t )
            return self.returnRewrite(node, Node::from(&node[0]), Rewrite::RPL_NCTN);
        }

        Node::from(node)
    }

    /// rewrite replace internal
    ///
    /// This method implements rewrite rules that apply to both str.replace and
    /// str.replaceall. If it returns a non-null ret, then node rewrites to ret.
    pub fn rewriteReplaceInternal(&self, node: &TNode) -> Node {
        let nk = node.getKind();
        Assert!(nk == Kind::STRING_REPLACE || nk == Kind::STRING_REPLACE_ALL);

        if node[1] == node[2] {
            return self.returnRewrite(node, Node::from(&node[0]), Rewrite::RPL_ID);
        }

        if node[0] == node[1] {
            // only holds for replaceall if non-empty
            if nk == Kind::STRING_REPLACE || self.d_stringsEntail.checkNonEmpty(&node[1]) {
                return self.returnRewrite(node, Node::from(&node[2]), Rewrite::RPL_REPLACE);
            }
        }

        Node::null()
    }

    /// rewrite regular expression replace
    ///
    /// This method implements rewrite rules that apply to terms of the form
    /// str.replace_re(s, r, t).
    pub fn rewriteReplaceRe(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_REPLACE_RE);
        let nm = self.nodeManager();
        let x = &node[0];
        let y = &node[1];
        let z = &node[2];

        if RegExpEntail::isConstRegExp(y) {
            let neval = self.rewriteViaStrReplaceReEval(node);
            if !neval.isNull() {
                return self.returnRewrite(node, neval, Rewrite::REPLACE_RE_EVAL);
            }
            // str.replace_re( x, y, z ) ---> z ++ x if "" in y ---> true
            let emptyStr = String::new_str("", None);
            if RegExpEntail::testConstStringInRegExp(&emptyStr, y) {
                let ret = nm.mkNode(Kind::STRING_CONCAT, (z, x));
                return self.returnRewrite(node, ret, Rewrite::REPLACE_RE_EMP_RE);
            }
            if y.getKind() == Kind::REGEXP_NONE {
                return self.returnRewrite(node, Node::from(x), Rewrite::REPLACE_RE_NONE);
            }
        }
        Node::from(node)
    }

    /// rewrite regular expression replace
    ///
    /// This method implements rewrite rules that apply to terms of the form
    /// str.replace_re_all(s, r, t).
    pub fn rewriteReplaceReAll(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_REPLACE_RE_ALL);
        let x = &node[0];
        let y = &node[1];

        if RegExpEntail::isConstRegExp(y) {
            let neval = self.rewriteViaStrReplaceReAllEval(node);
            if !neval.isNull() {
                return self.returnRewrite(node, neval, Rewrite::REPLACE_RE_ALL_EVAL);
            }
            if y.getKind() == Kind::REGEXP_NONE {
                return self.returnRewrite(node, Node::from(x), Rewrite::REPLACE_RE_ALL_NONE);
            }
        }

        Node::from(node)
    }

    /// Returns the first, shortest sequence in n that matches r: a pair holding
    /// the start position and the end position of the match or a pair of
    /// string::npos if r does not appear in n.
    pub fn firstMatch(&self, n: &TNode, r: &TNode) -> (usize, usize) {
        Assert!(n.isConst() && n.getType(None).isStringLike());
        Assert!(r.getType(None).isRegExp());
        let nm = self.nodeManager();

        let re = nm.mkNode(Kind::REGEXP_CONCAT, (r, &*self.d_sigmaStar));
        let s = n.getConst::<String>();

        if s.size() == 0 {
            return if RegExpEntail::testConstStringInRegExp(&s, r) {
                (0, 0)
            } else {
                (usize::MAX, usize::MAX)
            };
        }

        let size = s.size();
        for i in 0..size {
            let ss = s.substr(i, None);
            if RegExpEntail::testConstStringInRegExp(&ss, &re) {
                for j in i..=size {
                    let substr = s.substr(i, Some(j - i));
                    if RegExpEntail::testConstStringInRegExp(&substr, r) {
                        return (i, j);
                    }
                }
            }
        }

        (usize::MAX, usize::MAX)
    }

    /// rewrite string reverse
    ///
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.rev( s )
    /// Returns the rewritten form of node.
    pub fn rewriteStrReverse(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_REV);
        let nm = self.nodeManager();
        let x = &node[0];
        if x.isConst() {
            // reverse the characters in the constant
            let retNode = Word::reverse(x);
            return self.returnRewrite(node, retNode, Rewrite::STR_CONV_CONST);
        } else if x.getKind() == Kind::STRING_CONCAT {
            let mut children: Vec<Node> = x
                .into_iter()
                .map(|nc| nm.mkNode(Kind::STRING_REV, nc))
                .collect();
            children.reverse();
            // rev( x1 ++ x2 ) --> rev( x2 ) ++ rev( x1 )
            let retNode = nm.mkNode(Kind::STRING_CONCAT, &children);
            return self.returnRewrite(node, retNode, Rewrite::STR_REV_MINSCOPE_CONCAT);
        } else if x.getKind() == Kind::STRING_REV {
            // rev( rev( x ) ) --> x
            let retNode = Node::from(&x[0]);
            return self.returnRewrite(node, retNode, Rewrite::STR_REV_IDEM);
        } else if x.getKind() == Kind::STRING_UNIT || x.getKind() == Kind::SEQ_UNIT {
            // rev( str.unit( x ) ) --> str.unit( x )
            return self.returnRewrite(node, Node::from(x), Rewrite::STR_REV_UNIT);
        }
        Node::from(node)
    }

    /// rewrite prefix/suffix
    /// This is the entry point for post-rewriting terms n of the form
    ///   str.prefixof( s, t ) / str.suffixof( s, t )
    /// Returns the rewritten form of node.
    pub fn rewritePrefixSuffix(&self, n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::STRING_PREFIX || n.getKind() == Kind::STRING_SUFFIX);
        let nm = self.nodeManager();
        let isPrefix = n.getKind() == Kind::STRING_PREFIX;
        if n[0] == n[1] {
            let ret = nm.mkConst(&true);
            return self.returnRewrite(n, ret, Rewrite::SUF_PREFIX_EQ);
        }
        if n[0].isConst() && Word::isEmpty(&n[0]) {
            let ret = nm.mkConst(&true);
            return self.returnRewrite(n, ret, Rewrite::SUF_PREFIX_EMPTY_CONST);
        }
        if n[1].isConst() {
            let s = &n[1];
            let lenS = Word::getLength(s);
            if n[0].isConst() {
                let mut ret = nm.mkConst(&false);
                let t = &n[0];
                let lenT = Word::getLength(t);
                if lenS >= lenT
                    && ((isPrefix && *t == Word::prefix(s, lenT))
                        || (!isPrefix && *t == Word::suffix(s, lenT)))
                {
                    ret = nm.mkConst(&true);
                }
                return self.returnRewrite(n, ret, Rewrite::SUF_PREFIX_CONST);
            } else if lenS == 0 {
                let ret = n[0].eqNode(&n[1]);
                return self.returnRewrite(n, ret, Rewrite::SUF_PREFIX_EMPTY);
            } else if lenS == 1 {
                // (str.prefix x "A") and (str.suffix x "A") are equivalent to
                // (str.contains "A" x )
                let ret = nm.mkNode(Kind::STRING_CONTAINS, (&n[1], &n[0]));
                return self.returnRewrite(n, ret, Rewrite::SUF_PREFIX_CTN);
            }
        }
        let lens = nm.mkNode(Kind::STRING_LENGTH, &n[0]);
        let lent = nm.mkNode(Kind::STRING_LENGTH, &n[1]);

        // Check if we can turn the prefix/suffix into an equality by showing that the
        // prefix/suffix is at least as long as the string
        if self.d_arithEntail.check(&lens, &lent, None, None) {
            let retNode = n[0].eqNode(&n[1]);
            return self.returnRewrite(n, retNode, Rewrite::SUF_PREFIX_TO_EQS);
        }

        let val = if isPrefix {
            nm.mkConstInt(&Rational::from(0))
        } else {
            nm.mkNode(Kind::SUB, (&lent, &lens))
        };

        // general reduction to equality + substr
        let retNode = n[0].eqNode(&nm.mkNode(Kind::STRING_SUBSTR, (&n[1], &*val, &*lens)));

        self.returnRewrite(n, retNode, Rewrite::SUF_PREFIX_ELIM)
    }

    /// Normalize the prefix of the first argument of str.indexof that is before
    /// the start index, e.g.
    ///   str.indexof(str.++("ABCD", x), y, 3) ---> str.indexof(str.++("AAAD", x),
    /// y, 3) Returns node if this does not apply. This is not applied by the
    /// standard rewriter, since the introduced characters ("A") do not have a
    /// proof, and is instead applied by the extended rewriter.
    pub fn rewriteIndexofNormPrefix(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::STRING_INDEXOF);
        let nm = self.nodeManager();
        let stype = node[0].getType(None);
        let fstr = self.mkSuffixFrom(&node[0], &node[2]);
        // only applies if we cannot determine whether the substring starting at
        // the start index contains the second argument
        if !self.d_stringsEntail.checkContains(&fstr, &node[1]).isNull() {
            return Node::from(node);
        }
        let mut children0: Vec<Node> = Vec::new();
        utils::getConcat(&node[0], &mut children0);
        let mut new_len = Node::from(&node[2]);
        let mut nr: Vec<Node> = Vec::new();
        if self
            .d_stringsEntail
            .stripSymbolicLength(&mut children0, &mut nr, 1, &mut new_len, None)
        {
            // Normalize the string before the start index.
            //
            // For example:
            // str.indexof(str.++("ABCD", x), y, 3) --->
            // str.indexof(str.++("AAAD", x), y, 3)
            let nodeNr = utils::mkConcat(&nr, &stype);
            let normNr = self.lengthPreserveRewrite(&nodeNr);
            if normNr != nodeNr {
                let mut children: Vec<Node> = Vec::new();
                utils::getConcat(&normNr, &mut children);
                children.append(&mut children0);
                let nn = utils::mkConcat(&children, &stype);
                return nm.mkNode(Kind::STRING_INDEXOF, (&*nn, &node[1], &node[2]));
            }
        }
        Node::from(node)
    }

    /// length preserving rewrite
    ///
    /// Given input n, this returns a string n' whose length is equivalent to n.
    /// We apply certain normalizations to n', such as replacing all constants
    /// that are not relevant to length by "A".
    pub fn lengthPreserveRewrite(&self, n: &TNode) -> Node {
        let nm = self.nodeManager();
        let mut len = self
            .d_arithEntail
            .rewriteLengthIntro(&nm.mkNode(Kind::STRING_LENGTH, n), None);
        len = self.d_arithEntail.rewriteArith(&mut len.clone());
        let res = self.canonicalStrForSymbolicLength(&len, &n.getType(None));
        if res.isNull() { Node::from(n) } else { res }
    }

    /// Given a symbolic length n, returns the canonical string (of type stype)
    /// for that length. For example if n is constant, this function returns a
    /// string consisting of "A" repeated n times. Returns the null node if no such
    /// string exists.
    fn canonicalStrForSymbolicLength(&self, len: &TNode, stype: &TypeNode) -> Node {
        let nm = self.nodeManager();

        let mut res = Node::null();
        if len.isConst() {
            // c -> "A" repeated c times
            let ratLen = len.getConst::<Rational>();
            Assert!(ratLen.getDenominator() == 1);
            let intLen = ratLen.getNumerator();
            let u = intLen.getUnsignedInt();
            if stype.isString() {
                // string-only
                res = nm.mkConst(&String::new(vec!['A' as u32; u as usize]));
            }
            // we could do this for sequences, but we need to be careful: some
            // sorts do not permit values that the solver can handle (e.g. uninterpreted
            // sorts and arrays).
        } else if len.getKind() == Kind::ADD {
            // x + y -> norm(x) + norm(y)
            let mut concatBuilder = NodeBuilder::new(nm, Some(Kind::STRING_CONCAT));
            for n in len {
                let sn = self.canonicalStrForSymbolicLength(n, stype);
                if sn.isNull() {
                    return Node::null();
                }
                let mut snChildren: Vec<Node> = Vec::new();
                utils::getConcat(&sn, &mut snChildren);
                concatBuilder.append(&snChildren);
            }
            res = concatBuilder.constructNode();
        } else if len.getKind() == Kind::MULT && len.getNumChildren() == 2 && len[0].isConst() {
            // c * x -> norm(x) repeated c times
            let ratReps = len[0].getConst::<Rational>();
            Assert!(ratReps.getDenominator() == 1);
            let intReps = ratReps.getNumerator();

            let nRep = self.canonicalStrForSymbolicLength(&len[1], stype);
            if nRep.isNull() {
                return Node::null();
            }
            let mut nRepChildren: Vec<Node> = Vec::new();
            utils::getConcat(&nRep, &mut nRepChildren);
            let mut concatBuilder = NodeBuilder::new(nm, Some(Kind::STRING_CONCAT));
            for _ in 0..intReps.getUnsignedInt() {
                concatBuilder.append(&nRepChildren);
            }
            res = concatBuilder.constructNode();
        } else if len.getKind() == Kind::STRING_LENGTH {
            // len(x) -> x
            res = Node::from(&len[0]);
        }
        res
    }

    /// rewrite seq.unit
    /// This is the entry point for post-rewriting terms n of the form
    ///   seq.unit( t )
    /// Returns the rewritten form of node.
    pub fn rewriteSeqUnit(&self, node: &TNode) -> Node {
        Assert!(node.getKind() == Kind::SEQ_UNIT);
        let nm = self.nodeManager();
        if node[0].isConst() {
            let seq = [Node::from(&node[0])];
            // important to take the type according to the operator here, not the
            // type of the argument
            let stype = node.getType(None).getSequenceElementType();
            let ret = nm.mkConst(&Sequence::new(&stype, &seq));
            return self.returnRewrite(node, ret, Rewrite::SEQ_UNIT_EVAL);
        }
        Node::from(node)
    }

    /// Called when node rewrites to ret.
    ///
    /// The rewrite r indicates the justification for the rewrite, which is
    /// counted in the statistics. (cvc5 also prints node and ret, with the
    /// trace `strings-rewrite`.)
    pub(super) fn returnRewrite(&self, _node: &TNode, ret: Node, r: Rewrite) -> Node {
        if let Some(d_statistics) = &self.d_statistics {
            d_statistics.add(r);
        }
        ret
    }
}

impl TheoryRewriter for SequencesRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    /// Rewrite n based on the proof rewrite rule id.
    /// Returns the rewritten version of n based on id, or Node::null() if n
    /// cannot be rewritten.
    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        let nm = self.nodeManager();
        match id {
            ProofRewriteRule::RE_LOOP_ELIM => return self.rewriteViaReLoopElim(n),
            ProofRewriteRule::RE_EQ_ELIM => return self.rewriteViaReEqElim(n),
            ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION => {
                return self.rewriteViaMacroReInterUnionInclusion(n);
            }
            ProofRewriteRule::RE_INTER_INCLUSION | ProofRewriteRule::RE_UNION_INCLUSION => {
                return self.rewriteViaReInterUnionInclusion(id, n);
            }
            ProofRewriteRule::STR_IN_RE_EVAL => return self.rewriteViaStrInReEval(n),
            ProofRewriteRule::STR_IN_RE_CONSUME => return self.rewriteViaStrInReConsume(n),
            ProofRewriteRule::STR_IN_RE_CONCAT_STAR_CHAR => {
                return self.rewriteViaStrInReConcatStarChar(n);
            }
            ProofRewriteRule::STR_IN_RE_SIGMA => return self.rewriteViaStrInReSigma(n),
            ProofRewriteRule::STR_IN_RE_SIGMA_STAR => return self.rewriteViaStrInReSigmaStar(n),
            ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH => {
                let mut ch1 = Vec::new();
                let mut ch2 = Vec::new();
                return self.rewriteViaMacroStrIndexofStripSymLength(n, &mut ch1, &mut ch2, None);
            }
            ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX => {
                return self.rewriteViaMacroStrIndexofStripConstPrefix(n, None);
            }
            ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT => {
                return self.rewriteViaMacroStrCtnConstSplit(n);
            }
            ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH => {
                // Rewrite without using the rewriter as a subutility, which ensures
                // that we can reconstruct the reasoning in a proof.
                let mut rule = Rewrite::NONE;
                let ae = Rc::new(ArithEntail::new(nm, None, None));
                let sent = StringsEntail::new(None, &ae);
                return self.rewriteViaMacroSubstrStripSymLength(n, &mut rule, &sent);
            }
            ProofRewriteRule::STR_CTN_MULTISET_SUBSET => {
                // don't use this just for evaluation
                if n.getKind() == Kind::STRING_CONTAINS
                    && (!n[0].isConst() || !n[1].isConst())
                    && StringsEntail::checkMultisetSubset(&Node::from(&n[0]), &Node::from(&n[1]))
                {
                    return nm.mkConst(&false);
                }
            }
            ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX => {
                if n.getKind() == Kind::EQUAL {
                    return self.rewriteViaStrEqLenUnifyPrefix(n);
                }
            }
            ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY => {
                if n.getKind() == Kind::EQUAL {
                    let mut rule = Rewrite::NONE;
                    return self.rewriteViaStrEqLenUnify(n, &mut rule);
                }
            }
            ProofRewriteRule::STR_INDEXOF_RE_EVAL => return self.rewriteViaStrIndexofReEval(n),
            ProofRewriteRule::STR_REPLACE_RE_EVAL => return self.rewriteViaStrReplaceReEval(n),
            ProofRewriteRule::STR_REPLACE_RE_ALL_EVAL => {
                return self.rewriteViaStrReplaceReAllEval(n);
            }
            ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT => {
                if n.getKind() == Kind::STRING_CONTAINS && n[0].getKind() == Kind::CONST_STRING {
                    let re = RegExpEntail::new(nm, None);
                    let re2 = re.getGeneralizedConstRegExp(&Node::from(&n[1]));
                    if !re2.isNull() {
                        let re2s = nm.mkNode(
                            Kind::REGEXP_CONCAT,
                            (&self.d_sigmaStar, &re2, &self.d_sigmaStar),
                        );
                        let s = n[0].getConst::<String>();
                        if !RegExpEntail::testConstStringInRegExp(&s, &re2s) {
                            return nm.mkConst(&false);
                        }
                    }
                }
            }
            ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION => {
                return self.rewriteViaMacroStrInReInclusion(n);
            }
            ProofRewriteRule::MACRO_STR_COMPONENT_NCTN => {
                return self.rewriteViaMacroStrComponentNctn(n);
            }
            ProofRewriteRule::MACRO_STR_SPLIT_CTN => return self.rewriteViaMacroStrSplitCtn(n),
            ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS => {
                let mut nb = Vec::new();
                let mut nrem = Vec::new();
                let mut ne = Vec::new();
                return self.rewriteViaMacroStrStripEndpoints(n, &mut nb, &mut nrem, &mut ne);
            }
            ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM => {
                let mut conflict = Node::null();
                return self.rewriteViaMacroReInterUnionConstElim(n, &mut conflict);
            }
            ProofRewriteRule::MACRO_STR_COMPONENT_CTN => {
                if n.getKind() == Kind::STRING_CONTAINS {
                    let mut nc1: Vec<Node> = Vec::new();
                    utils::getConcat(&n[0], &mut nc1);
                    let mut nc2: Vec<Node> = Vec::new();
                    utils::getConcat(&n[1], &mut nc2);
                    // component-wise containment, note we do not use the extended version
                    let mut nc1rb: Vec<Node> = Vec::new();
                    let mut nc1re: Vec<Node> = Vec::new();
                    if self
                        .d_stringsEntail
                        .componentContains(&mut nc1, &nc2, &mut nc1rb, &mut nc1re, None, None)
                        != -1
                    {
                        return nm.mkConst(&true);
                    }
                }
            }
            ProofRewriteRule::SEQ_EVAL_OP => {
                // this is a catchall rule for evaluation of operations on constant
                // sequences
                let tn = utils::getOwnerStringType(n);
                if tn.isSequence() {
                    for nc in n.begin() {
                        if !nc.isConst() {
                            return Node::null();
                        }
                    }
                    let response = self.postRewrite(n);
                    let ret = response.d_node;
                    if ret.isConst() {
                        return ret;
                    }
                }
            }
            ProofRewriteRule::STR_OVERLAP_SPLIT_CTN
            | ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN
            | ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF
            | ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE => {
                return self.rewriteViaOverlap(id, n);
            }
            _ => {}
        }
        Node::null()
    }

    /// rewrite equality extended
    ///
    /// This method returns a formula that is equivalent to the equality between
    /// two terms s = t, given by node, where s and t are terms in the signature
    /// of the theory of strings. Notice that s and t may be of string type or
    /// of Int type.
    ///
    /// Specifically, this function performs rewrites whose conclusion is not
    /// necessarily one of { s = t, t = s, true, false }.
    fn rewriteEqualityExt(&self, node: &Node) -> Node {
        Assert!(node.getKind() == Kind::EQUAL);
        let tn = node[0].getType(None);
        if tn.isInteger() {
            return self.rewriteArithEqualityExt(node);
        }
        if tn.isStringLike() {
            return self.rewriteStrEqualityExt(node);
        }
        node.clone()
    }

    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        let retNode = match node.getKind() {
            Kind::STRING_CONCAT => self.rewriteConcat(node),
            Kind::EQUAL => self.rewriteEquality(node),
            Kind::STRING_LENGTH => self.rewriteLength(node),
            Kind::STRING_CHARAT => self.rewriteCharAt(node),
            Kind::STRING_SUBSTR => self.rewriteSubstr(node),
            Kind::STRING_UPDATE => self.rewriteUpdate(node),
            Kind::STRING_CONTAINS => self.rewriteContains(node),
            Kind::STRING_INDEXOF => self.rewriteIndexof(node),
            Kind::STRING_INDEXOF_RE => self.rewriteIndexofRe(node),
            Kind::STRING_REPLACE => self.rewriteReplace(node),
            Kind::STRING_REPLACE_ALL => self.rewriteReplaceAll(node),
            Kind::STRING_REPLACE_RE => self.rewriteReplaceRe(node),
            Kind::STRING_REPLACE_RE_ALL => self.rewriteReplaceReAll(node),
            Kind::STRING_REV => self.rewriteStrReverse(node),
            Kind::STRING_PREFIX | Kind::STRING_SUFFIX => self.rewritePrefixSuffix(node),
            Kind::STRING_IN_REGEXP => self.rewriteMembership(node),
            Kind::REGEXP_ALL => self.rewriteAllRegExp(node),
            Kind::REGEXP_CONCAT => self.rewriteConcatRegExp(node),
            Kind::REGEXP_UNION | Kind::REGEXP_INTER => self.rewriteAndOrRegExp(node),
            Kind::REGEXP_DIFF => self.rewriteDifferenceRegExp(node),
            Kind::REGEXP_STAR => self.rewriteStarRegExp(node),
            Kind::REGEXP_PLUS => self.rewritePlusRegExp(node),
            Kind::REGEXP_OPT => self.rewriteOptionRegExp(node),
            Kind::REGEXP_RANGE => self.rewriteRangeRegExp(node),
            Kind::REGEXP_LOOP => self.rewriteLoopRegExp(node),
            Kind::REGEXP_REPEAT => self.rewriteRepeatRegExp(node),
            Kind::SEQ_UNIT => self.rewriteSeqUnit(node),
            Kind::SEQ_NTH => self.rewriteSeqNth(node),
            _ => Node::from(node),
        };

        if *node != retNode {
            return RewriteResponse::new(REWRITE_AGAIN_FULL, retNode);
        }
        RewriteResponse::new(REWRITE_DONE, retNode)
    }

    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }
}
