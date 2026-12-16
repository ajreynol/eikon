//! Port of src/theory/arith/arith_rewriter.{h,cpp}.
//!
//! Safe arithmetic pre/post rewriting, integer and string-entailment named
//! rules. The operator elimination utility, which TheoryArith owns, is held
//! by a `Weak`; a rewriter made without TheoryArith (in tests) holds an
//! empty one and must not expand definitions.
//! Expert rewrites (POW, IAND,
//! transcendental functions), PIAND, STAR_CONTAINS and irrational algebraic
//! nodes are excluded in the safe build. d_expertEnabled is always false.
//! Tracing and its Rewrite enum arguments are omitted. Trait methods are
//! grouped together, with helpers in their source order.

use super::arith_utilities::isRelationOperator;
use super::rewriter::addition::{
    Sum, addMonomialToSum, addToSum, addToSumNoMixed, collectSum, distributeMultiplication,
    isIntegral,
};
use super::rewriter::node_utils::{
    ensureReal, getZeroChild, isAtom, maybeEnsureReal, mkConst, removeToReal,
};
use super::rewriter::rewrite_atom::{
    buildIntegerInequality, buildRealInequality, buildRelation, decomposeSum, normalizeEquality,
    tryEvaluateRelation, tryEvaluateRelationReflexive,
};
use crate::expr::algorithm::flatten::canFlatten;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasSubtermKinds;
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::theory::evaluator::Evaluator;
use crate::theory::strings::arith_entail::ArithEntail;
use crate::theory::theory_rewriter::*;
use crate::{
    Assert, Divisible, IntToBitVector, Integer, Kind, ProofRewriteRule, Rational,
    RealAlgebraicNumber, Unhandled,
};
use std::collections::BTreeMap;
use std::rc::Weak;

use crate::base::pointer::Pointer;
use crate::theory::arith::operator_elim::OperatorElim;
use crate::theory::skolem_lemma::SkolemLemma;

pub fn flattenAndCollectSum(
    t: &TNode,
    children: &mut Vec<(TNode, Rational)>,
    kinds: &[Kind],
) -> bool {
    if !canFlatten(t, kinds) {
        return false;
    }
    let mut countMap = BTreeMap::new();
    countMap.insert(t.clone(), Rational::from(1));
    let tk = t.getKind();
    while let Some((mut tc, mut coeff)) = countMap.pop_last() {
        let mut k = tc.getKind();
        while k == Kind::MULT && tc.getNumChildren() == 2 && tc[0].isConst() {
            coeff *= &*tc[0].getConst::<Rational>();
            tc = tc[1].clone();
            k = tc.getKind();
        }
        let recurse = if kinds.is_empty() {
            tk == k
        } else {
            kinds.contains(&k)
        };
        if recurse {
            for cc in &tc {
                *countMap.entry(cc.clone()).or_default() += &coeff;
            }
        } else {
            children.push((tc, coeff));
        }
    }
    true
}

pub struct ArithRewriter {
    pub base: TheoryRewriter_data,
    /// The operator elimination utility
    d_opElim: Weak<OperatorElim>,
}

impl ArithRewriter {
    pub fn new(nm: &NodeManager, oe: &Weak<OperatorElim>) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_opElim: oe.clone(),
        };
        for rule in [
            ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL,
            ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT,
            ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN,
        ] {
            ret.registerProofRewriteRule(rule, TheoryRewriteCtx::DSL_SUBCALL);
        }
        ret
    }
}

impl TheoryRewriter for ArithRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        let nm = self.nodeManager();
        match id {
            ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL => {
                if !n.getType(None).isBoolean()
                    || n.getNumChildren() != 2
                    || n[0] == n[1]
                    || !hasSubtermKinds(
                        &crate::util::hash::HashSet::from_iter([
                            Kind::STRING_LENGTH,
                            Kind::STRING_INDEXOF,
                            Kind::STRING_STOI,
                        ]),
                        n,
                    )
                {
                    return Node::null();
                }
                let ae = ArithEntail::new(nm, None, None);
                let tgt = if n.getKind() == Kind::EQUAL {
                    n.clone()
                } else {
                    ae.normalizeGeq(n)
                };
                if tgt.isNull() || !tgt[0].getType(None).isInteger() {
                    return Node::null();
                }
                let nexp = ae.rewriteLengthIntro(&tgt, None);
                return ae.rewritePredViaEntailment(&nexp, Some(true));
            }
            ProofRewriteRule::ARITH_STRING_PRED_ENTAIL
            | ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX => {
                if n.getKind() != Kind::GEQ
                    || !n[1].isConst()
                    || n[1].getConst::<Rational>().sgn() != 0
                {
                    return Node::null();
                }
                if id == ProofRewriteRule::ARITH_STRING_PRED_ENTAIL {
                    if ArithEntail::checkSimple(&Node::from(&n[0])) {
                        return nm.mkConst(&true);
                    }
                } else {
                    let ae = ArithEntail::new(nm, None, None);
                    let approx = ae.findApprox(&Node::from(&n[0]), Some(true));
                    // cvc5 builds GEQ with a null operand on failure. See
                    // "Arithmetic safe approximation builds a null operand"
                    // in cvc5-changes.md.
                    if !approx.isNull() && approx != n[0] {
                        return nm.mkNode(Kind::GEQ, (&approx, &n[1]));
                    }
                }
            }
            ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT
            | ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN => {
                let k = if id == ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT {
                    Kind::EQUAL
                } else {
                    Kind::GEQ
                };
                if n.getKind() == k && n[0] != n[1] {
                    let a = removeToReal(&n[0]);
                    let b = removeToReal(&n[1]);
                    let mut sum = Sum::default();
                    addToSumNoMixed(&mut sum, &a, Some(false));
                    addToSumNoMixed(&mut sum, &b, Some(true));
                    if isIntegral(&sum) {
                        if k == Kind::EQUAL {
                            let (_, c) = decomposeSum(nm, sum, None, None);
                            if !c.getConst::<Rational>().isIntegral() {
                                return nm.mkConst(&false);
                            }
                        } else {
                            let mut negated = false;
                            let (t, c) = decomposeSum(nm, sum, Some(&mut negated), Some(true));
                            let mut c = c.getConst::<Rational>().clone();
                            if !c.isIntegral() {
                                c = -c;
                                c = Rational::from(c.ceiling());
                                let mut ret = nm.mkNode(Kind::GEQ, (&t, &nm.mkConstInt(&c)));
                                if negated {
                                    ret = ret.notNode();
                                }
                                return ret;
                            }
                        }
                    }
                }
            }
            _ => (),
        }
        Node::null()
    }

    fn preRewrite(&self, t: &TNode) -> RewriteResponse {
        if isAtom(t) {
            self.preRewriteAtom(t)
        } else {
            self.preRewriteTerm(t)
        }
    }

    fn postRewrite(&self, t: &TNode) -> RewriteResponse {
        if isAtom(t) {
            self.postRewriteAtom(t)
        } else {
            self.postRewriteTerm(t)
        }
    }

    /// Expand definitions in node
    fn expandDefinition(&self, node: &Node) -> Node {
        // call eliminate operators, to eliminate partial operators only
        let mut lems: Vec<SkolemLemma> = Vec::new();
        let ret = self.d_opElim.get().eliminate(node, &mut lems, true);
        Assert!(lems.is_empty());
        if ret.isNull() {
            return Node::null();
        }
        ret.getNode()
    }

    fn rewriteEqualityExt(&self, node: &Node) -> Node {
        Assert!(node.getKind() == Kind::EQUAL);
        if !node[0].getType(None).isRealOrInt() {
            return node.clone();
        }
        normalizeEquality(self.nodeManager(), node, None)
    }
}

impl ArithRewriter {
    fn preRewriteAtom(&self, atom: &TNode) -> RewriteResponse {
        Assert!(isAtom(atom));
        let nm = self.nodeManager();
        let kind = atom.getKind();
        if atom.getNumChildren() == 2
            && let Some(response) = tryEvaluateRelationReflexive(kind, &atom[0], &atom[1])
        {
            return RewriteResponse::new(REWRITE_DONE, mkConst(nm, &response));
        }
        match kind {
            Kind::GT => {
                return RewriteResponse::new(
                    REWRITE_DONE,
                    buildRelation(
                        Kind::LEQ,
                        Node::from(&atom[0]),
                        Node::from(&atom[1]),
                        Some(true),
                    ),
                );
            }
            Kind::LT => {
                return RewriteResponse::new(
                    REWRITE_DONE,
                    buildRelation(
                        Kind::GEQ,
                        Node::from(&atom[0]),
                        Node::from(&atom[1]),
                        Some(true),
                    ),
                );
            }
            Kind::IS_INTEGER if atom[0].getType(None).isInteger() => {
                return RewriteResponse::new(REWRITE_DONE, mkConst(nm, &true));
            }
            Kind::DIVISIBLE if atom.getOperator().getConst::<Divisible>().k.isOne() => {
                return RewriteResponse::new(REWRITE_DONE, mkConst(nm, &true));
            }
            _ => (),
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(atom))
    }

    fn postRewriteAtom(&self, atom: &TNode) -> RewriteResponse {
        Assert!(isAtom(atom));
        let nm = self.nodeManager();
        if atom.getKind() == Kind::IS_INTEGER {
            return self.rewriteExtIntegerOp(atom);
        }
        if atom.getKind() == Kind::DIVISIBLE {
            let op = atom.getOperator();
            let k = &op.getConst::<Divisible>().k;
            if atom[0].isConst() {
                return RewriteResponse::new(
                    REWRITE_DONE,
                    mkConst(
                        nm,
                        &(&*atom[0].getConst::<Rational>() / Rational::from(k)).isIntegral(),
                    ),
                );
            }
            if k.isOne() {
                return RewriteResponse::new(REWRITE_DONE, mkConst(nm, &true));
            }
            return RewriteResponse::new(
                REWRITE_AGAIN_FULL,
                nm.mkNode(
                    Kind::EQUAL,
                    (
                        nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&atom[0], mkConst(nm, k))),
                        mkConst(nm, &Integer::from(0)),
                    ),
                ),
            );
        }
        let mut kind = atom.getKind();
        let left = Node::from(removeToReal(&atom[0]));
        let right = Node::from(removeToReal(&atom[1]));
        if let Some(response) = tryEvaluateRelationReflexive(kind, &left, &right) {
            return RewriteResponse::new(REWRITE_DONE, mkConst(nm, &response));
        }
        Assert!(isRelationOperator(kind));
        if let Some(response) = tryEvaluateRelation(kind, &left, &right) {
            return RewriteResponse::new(REWRITE_DONE, mkConst(nm, &response));
        }
        if kind == Kind::EQUAL {
            let mut negated = false;
            let norm = normalizeEquality(nm, atom, Some(&mut negated));
            if norm.isConst() {
                return RewriteResponse::new(REWRITE_DONE, norm);
            }
            if negated {
                return RewriteResponse::new(
                    REWRITE_DONE,
                    nm.mkNode(Kind::EQUAL, (&atom[1], &atom[0])),
                );
            }
            return RewriteResponse::new(REWRITE_DONE, Node::from(atom));
        }
        let mut negate = false;
        match kind {
            Kind::LEQ => {
                kind = Kind::GEQ;
                negate = true;
            }
            Kind::LT => {
                kind = Kind::GT;
                negate = true;
            }
            _ => (),
        }
        let mut sum = Sum::default();
        addToSum(&mut sum, &left, Some(negate));
        addToSum(&mut sum, &right, Some(!negate));
        let ret = if isIntegral(&sum) {
            buildIntegerInequality(nm, sum, kind)
        } else {
            buildRealInequality(nm, sum, kind)
        };
        RewriteResponse::new(REWRITE_DONE, ret)
    }

    fn preRewriteTerm(&self, t: &TNode) -> RewriteResponse {
        if t.isConst() {
            return RewriteResponse::new(REWRITE_DONE, Node::from(t));
        }
        if t.isVar() {
            return self.rewriteVariable(t);
        }
        match t.getKind() {
            Kind::SUB => self.rewriteSub(t),
            Kind::NEG => self.rewriteNeg(t, true),
            Kind::DIVISION | Kind::DIVISION_TOTAL => self.rewriteDiv(t, true),
            Kind::ADD => self.preRewritePlus(t),
            Kind::MULT | Kind::NONLINEAR_MULT => self.preRewriteMult(t),
            Kind::INTS_DIVISION | Kind::INTS_MODULUS => self.rewriteIntsDivMod(t),
            Kind::INTS_DIVISION_TOTAL | Kind::INTS_MODULUS_TOTAL => {
                self.rewriteIntsDivModTotal(t, true)
            }
            Kind::ABS => self.rewriteAbs(t),
            Kind::POW2
            | Kind::INTS_ISPOW2
            | Kind::INTS_LOG2
            | Kind::IS_INTEGER
            | Kind::TO_INTEGER
            | Kind::TO_REAL => RewriteResponse::new(REWRITE_DONE, Node::from(t)),
            _ => Unhandled!("{:?}", t.getKind()),
        }
    }

    fn postRewriteTerm(&self, t: &TNode) -> RewriteResponse {
        if t.isConst() {
            return RewriteResponse::new(REWRITE_DONE, Node::from(t));
        }
        if t.isVar() {
            return self.rewriteVariable(t);
        }
        match t.getKind() {
            Kind::SUB => self.rewriteSub(t),
            Kind::NEG => self.rewriteNeg(t, false),
            Kind::DIVISION | Kind::DIVISION_TOTAL => self.rewriteDiv(t, false),
            Kind::ADD => self.postRewritePlus(t),
            Kind::MULT | Kind::NONLINEAR_MULT => self.postRewriteMult(t),
            Kind::INTS_ISPOW2 => self.postRewriteIntsIsPow2(t),
            Kind::INTS_LOG2 => self.postRewriteIntsLog2(t),
            Kind::INTS_DIVISION | Kind::INTS_MODULUS => self.rewriteIntsDivMod(t),
            Kind::INTS_DIVISION_TOTAL | Kind::INTS_MODULUS_TOTAL => {
                self.rewriteIntsDivModTotal(t, false)
            }
            Kind::ABS => self.rewriteAbs(t),
            Kind::TO_REAL => self.rewriteToReal(t),
            Kind::TO_INTEGER => self.rewriteExtIntegerOp(t),
            Kind::POW2 => self.postRewritePow2(t),
            _ => Unhandled!("{:?}", t.getKind()),
        }
    }

    fn rewriteVariable(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.isVar());
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn rewriteNeg(&self, t: &TNode, pre: bool) -> RewriteResponse {
        Assert!(t.getKind() == Kind::NEG);
        let nm = self.nodeManager();
        if t[0].isConst() {
            return RewriteResponse::new(
                REWRITE_DONE,
                NodeManager::mkConstRealOrInt_type(
                    &t.getType(None),
                    &-&*t[0].getConst::<Rational>(),
                ),
            );
        }
        let noUminus = nm.mkNode(Kind::MULT, (mkConst(nm, &Rational::from(-1)), &t[0]));
        RewriteResponse::new(if pre { REWRITE_DONE } else { REWRITE_AGAIN }, noUminus)
    }

    fn rewriteSub(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::SUB);
        Assert!(t.getNumChildren() == 2);
        let nm = self.nodeManager();
        if t[0] == t[1] {
            return RewriteResponse::new(
                REWRITE_DONE,
                NodeManager::mkConstRealOrInt_type(&t.getType(None), &Rational::from(0)),
            );
        }
        RewriteResponse::new(
            REWRITE_AGAIN_FULL,
            nm.mkNode(
                Kind::ADD,
                (
                    &t[0],
                    nm.mkNode(
                        Kind::MULT,
                        (
                            NodeManager::mkConstRealOrInt_type(
                                &t[1].getType(None),
                                &Rational::from(-1),
                            ),
                            &t[1],
                        ),
                    ),
                ),
            ),
        )
    }

    fn preRewritePlus(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::ADD);
        let mut children = Vec::new();
        if !flattenAndCollectSum(t, &mut children, &[Kind::ADD]) {
            return RewriteResponse::new(REWRITE_DONE, Node::from(t));
        }
        let nm = self.nodeManager();
        let mut nb = NodeBuilder::new(nm, Some(Kind::ADD));
        let mut coeff = Rational::from(0);
        for (n, c) in &children {
            if n.isConst() {
                coeff += &*n.getConst::<Rational>() * c;
            } else if c.isOne() {
                nb <<= n;
            } else {
                nb <<= &nm.mkNode(Kind::MULT, (nm.mkConstRealOrInt(c), n));
            }
        }
        if !coeff.isZero() || nb.getNumChildren() == 0 {
            nb <<= &NodeManager::mkConstRealOrInt_type(&t.getType(None), &coeff);
        }
        let ret = if nb.getNumChildren() == 1 {
            Node::from(&nb[0])
        } else {
            nb.constructNode()
        };
        RewriteResponse::new(REWRITE_DONE, maybeEnsureReal(&t.getType(None), &ret))
    }

    fn postRewritePlus(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::ADD);
        Assert!(t.getNumChildren() > 1);
        let nm = self.nodeManager();
        let mut sum = Sum::default();
        let mut children = Vec::new();
        if !flattenAndCollectSum(t, &mut children, &[Kind::ADD, Kind::TO_REAL]) {
            addToSum(&mut sum, t, None);
        } else {
            let mut coeff = Rational::from(0);
            for (n, c) in &children {
                if n.isConst() {
                    coeff += &*n.getConst::<Rational>() * c;
                } else if c.isOne() {
                    addToSum(&mut sum, n, None);
                } else {
                    addMonomialToSum(&mut sum, n, &mut RealAlgebraicNumber::from(c));
                }
            }
            if !coeff.isZero() {
                addToSum(&mut sum, &nm.mkConstRealOrInt(&coeff), None);
            }
        }
        let retSum = collectSum(nm, &sum);
        RewriteResponse::new(REWRITE_DONE, maybeEnsureReal(&t.getType(None), &retSum))
    }

    fn preRewriteMult(&self, node: &TNode) -> RewriteResponse {
        Assert!(matches!(node.getKind(), Kind::MULT | Kind::NONLINEAR_MULT));
        if let Some(res) = getZeroChild(node) {
            return RewriteResponse::new(REWRITE_DONE, maybeEnsureReal(&node.getType(None), &res));
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn postRewriteMult(&self, t: &TNode) -> RewriteResponse {
        Assert!(matches!(t.getKind(), Kind::MULT | Kind::NONLINEAR_MULT));
        Assert!(t.getNumChildren() >= 2);
        let nm = self.nodeManager();
        let mut children = Vec::new();
        t.flatten(
            &mut children,
            &[Kind::MULT, Kind::NONLINEAR_MULT, Kind::TO_REAL],
        );
        if let Some(res) = getZeroChild(&children) {
            return RewriteResponse::new(REWRITE_DONE, maybeEnsureReal(&t.getType(None), &res));
        }
        let (rs, ret) = if children.iter().any(|c| c.getKind() == Kind::ADD) {
            (REWRITE_AGAIN_FULL, distributeMultiplication(nm, &children))
        } else {
            let mut ran = RealAlgebraicNumber::from(Integer::from(1));
            let mut leafs = Vec::new();
            for child in &children {
                if child.isConst() {
                    if child.getConst::<Rational>().isZero() {
                        return RewriteResponse::new(
                            REWRITE_DONE,
                            maybeEnsureReal(&t.getType(None), child),
                        );
                    }
                    ran *= RealAlgebraicNumber::from(&*child.getConst::<Rational>());
                } else {
                    leafs.push(Node::from(child));
                }
            }
            (REWRITE_DONE, nm.mkMultTerm(&ran, leafs))
        };
        RewriteResponse::new(rs, maybeEnsureReal(&t.getType(None), &ret))
    }

    fn rewriteDiv(&self, t: &TNode, pre: bool) -> RewriteResponse {
        Assert!(matches!(t.getKind(), Kind::DIVISION | Kind::DIVISION_TOTAL));
        Assert!(t.getNumChildren() == 2);
        let nm = self.nodeManager();
        if t[1].getKind() == Kind::TO_REAL && t[1][0].isConst() {
            return RewriteResponse::new(
                REWRITE_AGAIN,
                nm.mkNode(
                    t.getKind(),
                    (&t[0], nm.mkConstReal(&t[1][0].getConst::<Rational>())),
                ),
            );
        }
        let left = Node::from(removeToReal(&t[0]));
        let right = Node::from(removeToReal(&t[1]));
        if right.isConst() {
            let den = right.getConst::<Rational>();
            if den.isZero() {
                if t.getKind() == Kind::DIVISION_TOTAL {
                    return RewriteResponse::new(REWRITE_DONE, nm.mkConstReal(&Rational::from(0)));
                }
                let ret = nm.mkNode(t.getKind(), (ensureReal(&t[0]), ensureReal(&t[1])));
                let status = if ret != *t {
                    REWRITE_AGAIN_FULL
                } else {
                    REWRITE_DONE
                };
                return RewriteResponse::new(status, ret);
            }
            if left.isConst() {
                return RewriteResponse::new(
                    REWRITE_DONE,
                    nm.mkConstReal(&(&*left.getConst::<Rational>() / &*den)),
                );
            }
            let result = nm.mkConstReal(&den.inverse());
            let mult = ensureReal(&nm.mkNode(Kind::MULT, (&left, &result)));
            return RewriteResponse::new(
                if pre {
                    REWRITE_DONE
                } else {
                    REWRITE_AGAIN_FULL
                },
                mult,
            );
        }
        let left = ensureReal(&t[0]);
        let right = ensureReal(&t[1]);
        if left != t[0] || right != t[1] {
            return RewriteResponse::new(
                REWRITE_AGAIN_FULL,
                nm.mkNode(t.getKind(), (&left, &right)),
            );
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn rewriteToReal(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::TO_REAL);
        if !t[0].getType(None).isInteger() {
            return RewriteResponse::new(REWRITE_DONE, Node::from(&t[0]));
        }
        if t[0].isConst() {
            return RewriteResponse::new(
                REWRITE_DONE,
                self.nodeManager().mkConstReal(&t[0].getConst::<Rational>()),
            );
        }
        if t[0].getKind() == Kind::TO_REAL {
            return RewriteResponse::new(REWRITE_DONE, Node::from(&t[0]));
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn rewriteAbs(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::ABS);
        Assert!(t.getNumChildren() == 1);
        if t[0].isConst() {
            let rat = t[0].getConst::<Rational>();
            if rat.sgn() >= 0 {
                return RewriteResponse::new(REWRITE_DONE, Node::from(&t[0]));
            }
            return RewriteResponse::new(
                REWRITE_DONE,
                NodeManager::mkConstRealOrInt_type(&t[0].getType(None), &-&*rat),
            );
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn rewriteIntsDivMod(&self, t: &TNode) -> RewriteResponse {
        let k = t.getKind();
        if matches!(k, Kind::INTS_MODULUS | Kind::INTS_DIVISION)
            && t[1].isConst()
            && !t[1].getConst::<Rational>().isZero()
        {
            let ret = self.nodeManager().mkNode(
                if k == Kind::INTS_MODULUS {
                    Kind::INTS_MODULUS_TOTAL
                } else {
                    Kind::INTS_DIVISION_TOTAL
                },
                (&t[0], &t[1]),
            );
            return self.returnRewrite(t, ret);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn rewriteIntsDivModTotal(&self, t: &TNode, pre: bool) -> RewriteResponse {
        if pre {
            return RewriteResponse::new(REWRITE_DONE, Node::from(t));
        }
        let nm = self.nodeManager();
        let k = t.getKind();
        Assert!(matches!(
            k,
            Kind::INTS_MODULUS_TOTAL | Kind::INTS_DIVISION_TOTAL
        ));
        let (n, d) = (&t[0], &t[1]);
        let dIsConstant = d.isConst();
        if dIsConstant && d.getConst::<Rational>().isZero() {
            let ret = if k == Kind::INTS_MODULUS_TOTAL {
                Node::from(n)
            } else {
                nm.mkConstInt(&Rational::from(0))
            };
            return self.returnRewrite(t, ret);
        } else if dIsConstant && d.getConst::<Rational>().isOne() {
            let ret = if k == Kind::INTS_MODULUS_TOTAL {
                nm.mkConstInt(&Rational::from(0))
            } else {
                Node::from(n)
            };
            return self.returnRewrite(t, ret);
        } else if dIsConstant && d.getConst::<Rational>().sgn() < 0 {
            let nn = nm.mkNode(k, (n, nm.mkConstInt(&-&*d.getConst::<Rational>())));
            let ret = if k == Kind::INTS_DIVISION_TOTAL {
                nm.mkNode(Kind::NEG, &nn)
            } else {
                nn
            };
            return self.returnRewrite(t, ret);
        } else if dIsConstant && n.isConst() {
            Assert!(d.getConst::<Rational>().isIntegral());
            Assert!(n.getConst::<Rational>().isIntegral());
            Assert!(!d.getConst::<Rational>().isZero());
            let di = d.getConst::<Rational>().getNumerator();
            let ni = n.getConst::<Rational>().getNumerator();
            let result = if k == Kind::INTS_DIVISION_TOTAL {
                ni.euclidianDivideQuotient(&di)
            } else {
                ni.euclidianDivideRemainder(&di)
            };
            return self.returnRewrite(t, nm.mkConstInt(&Rational::from(result)));
        }
        if k == Kind::INTS_MODULUS_TOTAL {
            let k0 = n.getKind();
            if k0 == Kind::INTS_MODULUS_TOTAL && n[1] == *d {
                return self.returnRewrite(t, Node::from(n));
            } else if matches!(k0, Kind::NONLINEAR_MULT | Kind::MULT | Kind::ADD) {
                let mut newChildren = Vec::new();
                let mut childChanged = false;
                for tc in n {
                    if tc.getKind() == Kind::INTS_MODULUS_TOTAL && tc[1] == *d {
                        newChildren.push(Node::from(&tc[0]));
                        childChanged = true;
                    } else {
                        newChildren.push(Node::from(tc));
                    }
                }
                if childChanged {
                    let ret = nm.mkNode(k0, &newChildren);
                    let ret = nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&ret, d));
                    return self.returnRewrite(t, ret);
                }
            }
        } else if n.getKind() == Kind::INTS_MODULUS_TOTAL && n[1] == *d {
            return self.returnRewrite(t, nm.mkConstInt(&Rational::from(0)));
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn rewriteExtIntegerOp(&self, t: &TNode) -> RewriteResponse {
        Assert!(matches!(t.getKind(), Kind::TO_INTEGER | Kind::IS_INTEGER));
        let isPred = t.getKind() == Kind::IS_INTEGER;
        let nm = self.nodeManager();
        if t[0].isConst() {
            let ret = if isPred {
                nm.mkConst(&t[0].getConst::<Rational>().isIntegral())
            } else {
                nm.mkConstInt(&Rational::from(t[0].getConst::<Rational>().floor()))
            };
            return self.returnRewrite(t, ret);
        }
        if t[0].getType(None).isInteger() {
            let ret = if isPred {
                nm.mkConst(&true)
            } else {
                Node::from(&t[0])
            };
            return self.returnRewrite(t, ret);
        }
        if t[0].getKind() == Kind::TO_REAL {
            return self.returnRewrite(t, nm.mkNode(t.getKind(), &t[0][0]));
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn postRewritePow2(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::POW2);
        if t[0].isConst() {
            Assert!(t[0].getType(None).isInteger());
            let ret = Evaluator::new(None, None).eval(t, &[], &[], None);
            if !ret.isNull() {
                return RewriteResponse::new(REWRITE_DONE, ret);
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn postRewriteIntsIsPow2(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::INTS_ISPOW2);
        if t[0].isConst() {
            Assert!(t[0].getType(None).isInteger());
            let i = t[0].getConst::<Rational>().getNumerator();
            return RewriteResponse::new(
                REWRITE_DONE,
                mkConst(self.nodeManager(), &(i.isPow2() != 0)),
            );
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn postRewriteIntsLog2(&self, t: &TNode) -> RewriteResponse {
        Assert!(t.getKind() == Kind::INTS_LOG2);
        if t[0].isConst() {
            Assert!(t[0].getType(None).isInteger());
            let r = t[0].getConst::<Rational>();
            if r.sgn() < 0 {
                return RewriteResponse::new(
                    REWRITE_DONE,
                    mkConst(self.nodeManager(), &Integer::from(0)),
                );
            }
            let length = r.getNumerator().length();
            return RewriteResponse::new(
                REWRITE_DONE,
                mkConst(self.nodeManager(), &Integer::from((length - 1) as u64)),
            );
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(t))
    }

    fn returnRewrite(&self, _t: &TNode, ret: Node) -> RewriteResponse {
        RewriteResponse::new(REWRITE_AGAIN_FULL, ret)
    }

    pub fn rewriteIneqToBv(&self, ineq: &Node) -> Node {
        Assert!(ineq.getKind() == Kind::GEQ);
        let left = Node::from(removeToReal(&ineq[0]));
        let right = Node::from(removeToReal(&ineq[1]));
        let mut sum = Sum::default();
        addToSum(&mut sum, &left, Some(false));
        addToSum(&mut sum, &right, Some(true));
        self.rewriteIneqToBv_sum(Kind::GEQ, &sum, ineq)
    }

    fn rewriteIneqToBv_sum(&self, kind: Kind, sum: &Sum, ineq: &Node) -> Node {
        let mut convertible = true;
        let mut bv2natTerm = Node::null();
        let mut bv2natPol = false;
        let mut otherSum = Vec::new();
        let nm = self.nodeManager();
        for (n, c) in sum.iter() {
            if c.isRational() {
                let r = c.toRational();
                let mk = n.getKind();
                if mk == Kind::BITVECTOR_UBV_TO_INT {
                    if bv2natTerm.isNull() {
                        if r.abs().isOne() {
                            bv2natPol = r.sgn() == 1;
                            bv2natTerm = n.0.clone();
                            continue;
                        }
                    } else {
                        convertible = false;
                        break;
                    }
                } else if mk == Kind::CONST_INTEGER && c.isRational() && r.isIntegral() {
                    otherSum.push(nm.mkConstInt(&r));
                    continue;
                }
            }
            convertible = false;
            break;
        }
        if convertible && !bv2natTerm.isNull() {
            let zero = nm.mkConstInt(&Rational::from(0));
            let bvKind = match (kind == Kind::GT, bv2natPol) {
                (true, true) => Kind::BITVECTOR_UGT,
                (true, false) => Kind::BITVECTOR_ULT,
                (false, true) => Kind::BITVECTOR_UGE,
                (false, false) => Kind::BITVECTOR_ULE,
            };
            let bvt = Node::from(&bv2natTerm[0]);
            let bvsize = bvt.getType(None).getBitVectorSize();
            let w = nm.mkConstInt(&Rational::from(Integer::from(2).pow(bvsize)));
            let osum = match otherSum.len() {
                0 => zero.clone(),
                1 => otherSum[0].clone(),
                _ => nm.mkNode(Kind::ADD, &otherSum),
            };
            let o = if bv2natPol {
                if osum.getKind() == Kind::NEG {
                    Node::from(&osum[0])
                } else {
                    nm.mkNode(Kind::NEG, &osum)
                }
            } else {
                osum
            };
            let ub = nm.mkNode(Kind::GEQ, (&o, &w));
            let lb = nm.mkNode(Kind::LT, (&o, &zero));
            let iToBvop = nm.mkConst(&IntToBitVector::new(bvsize));
            return nm.mkNode(
                Kind::ITE,
                (
                    &ub,
                    nm.mkConst(&!bv2natPol),
                    nm.mkNode(
                        Kind::ITE,
                        (
                            &lb,
                            nm.mkConst(&bv2natPol),
                            nm.mkNode(bvKind, (&bvt, nm.mkNode(&iToBvop, &o))),
                        ),
                    ),
                ),
            );
        }
        ineq.clone()
    }
}
