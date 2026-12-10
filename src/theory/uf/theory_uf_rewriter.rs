//! Port of src/theory/uf/theory_uf_rewriter.{h,cpp}.
//!
//! Theory UF rewriter
//!
use crate::expr::elim_shadow_converter::ElimShadowNodeConverter;
use crate::expr::function_array_const::FunctionArrayConst;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_converter::NodeConverter;
use crate::expr::node_manager::NodeManager;
use crate::theory::arith::arith_utilities as arith;
use crate::theory::bv::utils;
use crate::theory::theory_rewriter::{
    REWRITE_AGAIN_FULL, REWRITE_DONE, RewriteResponse, TheoryRewriteCtx, TheoryRewriter,
    TheoryRewriter_data,
};
use crate::theory::uf::function_const::FunctionConst;
use crate::util::hash::HashSet;
use crate::{Assert, AssertEqual, BitVector, IntToBitVector, Integer, ProofRewriteRule, Rational};

pub struct TheoryUfRewriter {
    pub base: TheoryRewriter_data,
}

impl TheoryUfRewriter {
    pub fn new(nm: &NodeManager) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
        };
        for rule in [
            ProofRewriteRule::BETA_REDUCE,
            ProofRewriteRule::LAMBDA_ELIM,
            ProofRewriteRule::UBV_TO_INT_ELIM,
            ProofRewriteRule::INT_TO_BV_ELIM,
            ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID,
            ProofRewriteRule::DISTINCT_CARD_CONFLICT,
            ProofRewriteRule::DISTINCT_ELIM,
            ProofRewriteRule::DISTINCT_FALSE,
            ProofRewriteRule::DISTINCT_TRUE,
        ] {
            ret.registerProofRewriteRule(rule, TheoryRewriteCtx::PRE_DSL);
        }
        ret
    }
}

impl TheoryRewriter for TheoryUfRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        let k = node.getKind();
        if k == Kind::EQUAL {
            if node[0] == node[1] {
                return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
            } else if node[0].isConst() && node[1].isConst() {
                return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&false));
            }
            if node[0] > node[1] {
                return RewriteResponse::new(REWRITE_DONE, nm.mkNode(k, (&node[1], &node[0])));
            }
        }
        if k == Kind::APPLY_UF {
            let lambda = FunctionConst::toLambda(&node.getOperator());
            if !lambda.isNull() {
                let nes = self.rewriteViaRule(
                    ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID,
                    &Node::from(node),
                );
                if !nes.isNull() {
                    return RewriteResponse::new(REWRITE_AGAIN_FULL, nes);
                }
                let vars: Vec<TNode> = (&lambda[0]).into_iter().cloned().collect();
                let subs: Vec<TNode> = node.into_iter().cloned().collect();
                let ret = lambda[1].substitute_iter(&vars, &subs, None);
                return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
            }
            // Normalize nonstandard operators and partially applied APPLY_UF.
            if !Self::canUseAsApplyUfOperator(&node.getOperator())
                || node.getType(None).isFunction()
            {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, Self::getHoApplyForApplyUf(node));
            }
        } else if k == Kind::HO_APPLY {
            let lambda = FunctionConst::toLambda(&node[0]);
            if !lambda.isNull() {
                let nes = self.rewriteViaRule(
                    ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID,
                    &Node::from(node),
                );
                if !nes.isNull() {
                    return RewriteResponse::new(REWRITE_AGAIN_FULL, nes);
                }
                let mut new_body = Node::from(&lambda[1]);
                if lambda[0].getNumChildren() > 1 {
                    let new_vars: Vec<TNode> = (&lambda[0]).into_iter().skip(1).cloned().collect();
                    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, new_vars);
                    new_body = nm.mkNode(Kind::LAMBDA, (&bvl, &new_body));
                }
                new_body = new_body.substitute(&lambda[0][0], &node[1], None);
                return RewriteResponse::new(REWRITE_AGAIN_FULL, new_body);
            }
        } else if k == Kind::LAMBDA {
            let ret = self.rewriteLambda(&Node::from(node));
            if ret != *node {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
            }
        } else if k == Kind::BITVECTOR_UBV_TO_INT {
            return self.rewriteBVToInt(node);
        } else if k == Kind::INT_TO_BITVECTOR {
            return self.rewriteIntToBV(node);
        } else if k == Kind::BITVECTOR_SBV_TO_INT {
            let r = nm.mkNode(Kind::BITVECTOR_UBV_TO_INT, &node[0]);
            let size = node[0].getType(None).getBitVectorSize();
            let ttm = nm.mkConstInt(&Rational::from(Integer::from(2).pow(size)));
            let ex = utils::mkExtract(&node[0], size - 1, size - 1);
            let cond = nm.mkNode(Kind::EQUAL, (&ex, &utils::mkZero(nm, 1)));
            let rite = nm.mkNode(Kind::ITE, (&cond, &r, &nm.mkNode(Kind::SUB, (&r, &ttm))));
            return RewriteResponse::new(REWRITE_AGAIN_FULL, rite);
        } else if k == Kind::DISTINCT {
            return self.rewriteDistinct(node);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn preRewrite(&self, node: &TNode) -> RewriteResponse {
        let k = node.getKind();
        if k == Kind::EQUAL {
            if node[0] == node[1] {
                return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&true));
            } else if node[0].isConst() && node[1].isConst() {
                return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&false));
            }
        } else if k == Kind::DISTINCT {
            return self.rewriteDistinct(node);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        let nm = self.nodeManager();
        match id {
            ProofRewriteRule::BETA_REDUCE => {
                let k = n.getKind();
                let lambda = if k == Kind::APPLY_UF {
                    FunctionConst::toLambda(&n.getOperator())
                } else if k == Kind::HO_APPLY {
                    FunctionConst::toLambda(&n[0])
                } else {
                    Node::null()
                };
                if lambda.isNull() {
                    return Node::null();
                }
                let mut body = Node::from(&lambda[1]);
                let (vars, subs): (Vec<TNode>, Vec<TNode>) = if k == Kind::APPLY_UF {
                    let vars: Vec<TNode> = (&lambda[0]).into_iter().cloned().collect();
                    let subs: Vec<TNode> = n.into_iter().cloned().collect();
                    if vars.len() != subs.len() {
                        return Node::null();
                    }
                    (vars, subs)
                } else {
                    Assert!(k == Kind::HO_APPLY);
                    if lambda[0].getNumChildren() > 1 {
                        let newVars: Vec<TNode> =
                            (&lambda[0]).into_iter().skip(1).cloned().collect();
                        let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, newVars);
                        body = nm.mkNode(Kind::LAMBDA, (&bvl, &body));
                    }
                    (vec![lambda[0][0].clone()], vec![n[1].clone()])
                };
                // This rule expresses valid beta instances; capture avoidance
                // is a separate macro rule, as in cvc5.
                return body.substitute_iter(&vars, &subs, None);
            }
            ProofRewriteRule::LAMBDA_ELIM => {
                if n.getKind() == Kind::LAMBDA {
                    let felim = Self::canEliminateLambda(nm, n);
                    if !felim.isNull() {
                        return felim;
                    }
                }
            }
            ProofRewriteRule::UBV_TO_INT_ELIM => {
                if n.getKind() == Kind::BITVECTOR_UBV_TO_INT {
                    return arith::eliminateBv2Nat(n);
                }
            }
            ProofRewriteRule::INT_TO_BV_ELIM => {
                if n.getKind() == Kind::INT_TO_BITVECTOR {
                    return arith::eliminateInt2Bv(n);
                }
            }
            ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID => {
                let k = n.getKind();
                let mut lambda = Node::null();
                let mut args: Vec<TNode> = Vec::new();
                if k == Kind::APPLY_UF {
                    lambda = FunctionConst::toLambda(&n.getOperator());
                    args.extend(n.into_iter().cloned());
                    if !lambda.isNull() {
                        let lambdaElimS = ElimShadowNodeConverter::eliminateShadow(&lambda);
                        if lambdaElimS != lambda {
                            let mut newChildren = vec![lambdaElimS];
                            newChildren.extend(n.into_iter().map(Node::from));
                            return nm.mkNode(Kind::APPLY_UF, newChildren);
                        }
                    }
                } else if k == Kind::HO_APPLY {
                    lambda = FunctionConst::toLambda(&n[0]);
                    args.push(n[1].clone());
                }
                if lambda.isNull() {
                    return Node::null();
                }
                let mut body = Node::from(&lambda[1]);
                if k == Kind::HO_APPLY && lambda[0].getNumChildren() > 1 {
                    let nvars: Vec<TNode> = (&lambda[0]).into_iter().skip(1).cloned().collect();
                    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, nvars);
                    body = nm.mkNode(Kind::LAMBDA, (&bvl, &body));
                }
                let mut fvs = HashSet::default();
                for a in &args {
                    expr::getFreeVariables(a, &mut fvs);
                }
                if !fvs.is_empty() {
                    let esnc = ElimShadowNodeConverter::new_vars(nm, n, &fvs);
                    let bodyc = esnc.convert(&body, None);
                    if bodyc != body {
                        let lambdac = if k == Kind::HO_APPLY && lambda[0].getNumChildren() > 1 {
                            Assert!(bodyc.getKind() == Kind::LAMBDA);
                            let mut nvars = vec![lambda[0][0].clone()];
                            nvars.extend((&bodyc[0]).into_iter().cloned());
                            let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, nvars);
                            nm.mkNode(Kind::LAMBDA, (&bvl, &bodyc[1]))
                        } else {
                            nm.mkNode(Kind::LAMBDA, (&lambda[0], &bodyc))
                        };
                        Assert!(lambdac != lambda);
                        let mut aargs = vec![lambdac];
                        aargs.extend(args.iter().map(Node::from));
                        return nm.mkNode(k, aargs);
                    }
                }
            }
            ProofRewriteRule::DISTINCT_CARD_CONFLICT => {
                if n.getKind() == Kind::DISTINCT {
                    let tn = n[0].getType(None);
                    if (tn.isBoolean() || tn.isBitVector())
                        && tn.isCardinalityLessThan(n.getNumChildren())
                    {
                        return nm.mkConst(&false);
                    }
                }
            }
            ProofRewriteRule::DISTINCT_FALSE => {
                if n.getKind() == Kind::DISTINCT {
                    let mut children = HashSet::default();
                    for c in n {
                        if !children.insert(Node::from(c)) {
                            return nm.mkConst(&false);
                        }
                    }
                }
            }
            ProofRewriteRule::DISTINCT_TRUE => {
                if n.getKind() == Kind::DISTINCT {
                    let mut allDistinctConst = true;
                    let mut children = HashSet::default();
                    for c in n {
                        if !c.isConst() || !children.insert(Node::from(c)) {
                            allDistinctConst = false;
                            break;
                        }
                    }
                    if allDistinctConst {
                        return nm.mkConst(&true);
                    }
                }
            }
            ProofRewriteRule::DISTINCT_ELIM if n.getKind() == Kind::DISTINCT => {
                return Self::blastDistinct(nm, n);
            }
            _ => {}
        }
        Node::null()
    }
}

impl TheoryUfRewriter {
    // conversion between HO_APPLY AND APPLY_UF
    /// converts an APPLY_UF to a curried HO_APPLY e.g.
    /// (f a b) becomes (@ (@ f a) b).
    pub fn getHoApplyForApplyUf(n: &TNode) -> Node {
        Assert!(n.getKind() == Kind::APPLY_UF);
        let mut curr = n.getOperator();
        for i in 0..n.getNumChildren() {
            curr = n.getNodeManager().mkNode(Kind::HO_APPLY, (&curr, &n[i]));
        }
        curr
    }

    /// Converts a curried HO_APPLY into an APPLY_UF e.g.
    /// (@ (@ f a) b) becomes (f a b).
    /// Returns null if f cannot be used as an operator for APPLY_UF (see
    /// canUseAsApplyUfOperator).
    pub fn getApplyUfForHoApply(n: &TNode) -> Node {
        let mut children: Vec<TNode> = Vec::new();
        let curr = Self::decomposeHoApply(n, &mut children, Some(true));
        // if operator is standard
        if Self::canUseAsApplyUfOperator(&curr) {
            return n.getNodeManager().mkNode(Kind::APPLY_UF, &children);
        }
        // cannot construct APPLY_UF if operator is partially applied or is
        // not standard
        Node::null()
    }

    /// Given a curried HO_APPLY term n, this method adds its arguments into
    /// args and returns its operator. If the argument opInArgs is true, then
    /// we add its operator to args.
    pub fn decomposeHoApply(n: &TNode, args: &mut Vec<TNode>, opInArgs: Option<bool>) -> Node {
        let opInArgs = opInArgs.unwrap_or(false);
        let mut curr = n.clone();
        while curr.getKind() == Kind::HO_APPLY {
            args.push(curr[1].clone());
            curr = curr[0].clone();
        }
        if opInArgs {
            args.push(curr.clone());
        }
        args.reverse();
        Node::from(curr)
    }

    /// returns true if this node can be used as an operator of an APPLY_UF
    /// node. In higher-order logic, terms can have function types and not
    /// just variables. Currently, we want only free variables to be used as
    /// operators of APPLY_UF nodes. This is motivated by E-matching,
    /// ite-lifting among other things.  For example: f: Int -> Int, g : Int
    /// -> Int forall x : ( Int -> Int ), y : Int. (x y) = (f 0) Then, f and g
    /// can be used as APPLY_UF operators, but (ite C f g), (lambda x1. (f
    /// x1)) as well as the variable x above are not.
    pub fn canUseAsApplyUfOperator(n: &TNode) -> bool {
        n.isVar()
    }

    fn rewriteLambda(&self, node: &Node) -> Node {
        Assert!(node.getKind() == Kind::LAMBDA);
        let retElimShadow = ElimShadowNodeConverter::eliminateShadow(node);
        if retElimShadow != *node {
            return retElimShadow;
        }
        let anode = FunctionConst::toArrayConst(node);
        if !anode.isNull() && anode.isConst() {
            Assert!(anode.getType(None).isArray());
            let retNode = self
                .nodeManager()
                .mkConst(&FunctionArrayConst::new(&node.getType(None), &anode));
            AssertEqual!(anode.isConst(), retNode.isConst());
            AssertEqual!(retNode.getType(None), node.getType(None));
            Assert!(expr::hasFreeVar(node) == expr::hasFreeVar(&retNode));
            return retNode;
        }
        let felim = Self::canEliminateLambda(self.nodeManager(), node);
        if !felim.isNull() && felim.isVar() {
            return felim;
        }
        node.clone()
    }

    fn rewriteBVToInt(&self, node: &TNode) -> RewriteResponse {
        Assert!(node.getKind() == Kind::BITVECTOR_UBV_TO_INT);
        let nm = self.nodeManager();
        if node[0].isConst() {
            let resultNode =
                nm.mkConstInt(&Rational::from(node[0].getConst::<BitVector>().toInteger()));
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        } else if node[0].getKind() == Kind::INT_TO_BITVECTOR {
            let size = node[0].getOperator().getConst::<IntToBitVector>().d_size;
            let sn = nm.mkConstInt(&Rational::from(Integer::from(2).pow(size)));
            let resultNode = nm.mkNode(Kind::INTS_MODULUS_TOTAL, (&node[0][0], &sn));
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    fn rewriteIntToBV(&self, node: &TNode) -> RewriteResponse {
        Assert!(node.getKind() == Kind::INT_TO_BITVECTOR);
        let nm = self.nodeManager();
        if node[0].isConst() {
            let size = node.getOperator().getConst::<IntToBitVector>().d_size;
            let resultNode = nm.mkConst(&BitVector::new(
                size,
                node[0].getConst::<Rational>().getNumerator(),
            ));
            return RewriteResponse::new(REWRITE_AGAIN_FULL, resultNode);
        } else if node[0].getKind() == Kind::BITVECTOR_UBV_TO_INT {
            let otype = node.getType(None);
            let itype = node[0][0].getType(None);
            if otype == itype {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, Node::from(&node[0][0]));
            }
            let osize = otype.getBitVectorSize();
            let isize = itype.getBitVectorSize();
            if osize > isize {
                let zero = utils::mkZero(nm, osize - isize);
                let concat = nm.mkNode(Kind::BITVECTOR_CONCAT, (&zero, &node[0][0]));
                return RewriteResponse::new(REWRITE_AGAIN_FULL, concat);
            } else {
                Assert!(osize < isize);
                let extract = utils::mkExtract(&node[0][0], osize - 1, 0);
                return RewriteResponse::new(REWRITE_AGAIN_FULL, extract);
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    pub fn canEliminateLambda(nm: &NodeManager, node: &Node) -> Node {
        Assert!(node.getKind() == Kind::LAMBDA);
        if node[1].getKind() == Kind::APPLY_UF {
            let nvar = node[0].getNumChildren();
            let nargs = node[1].getNumChildren();
            if nargs >= nvar {
                let mut matchesList = true;
                for i in 0..nvar {
                    if node[0][nvar - 1 - i] != node[1][nargs - 1 - i] {
                        matchesList = false;
                        break;
                    }
                }
                if matchesList {
                    let mut ret = node[1].getOperator();
                    if nargs > nvar {
                        for i in 0..nargs - nvar {
                            ret = nm.mkNode(Kind::HO_APPLY, (&ret, &node[1][i]));
                        }
                        let vars: Vec<Node> = (&node[0]).into_iter().map(Node::from).collect();
                        if expr::hasSubterm_nodes(&ret, &vars, None) {
                            return Node::null();
                        }
                    }
                    return ret;
                }
            }
        }
        Node::null()
    }

    fn rewriteDistinct(&self, node: &TNode) -> RewriteResponse {
        let ret = self.rewriteViaRule(ProofRewriteRule::DISTINCT_CARD_CONFLICT, &Node::from(node));
        if !ret.isNull() {
            return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&false));
        }
        let mut allConst = true;
        let mut children = HashSet::default();
        for c in node {
            allConst = allConst && c.isConst();
            if !children.insert(Node::from(c)) {
                return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&false));
            }
        }
        if allConst {
            return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&true));
        }
        if node.getNumChildren() <= 10 {
            return RewriteResponse::new(
                REWRITE_DONE,
                Self::blastDistinct(self.nodeManager(), node),
            );
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(node))
    }

    pub fn blastDistinct(nm: &NodeManager, input: &TNode) -> Node {
        Assert!(input.getKind() == Kind::DISTINCT);
        if input.getNumChildren() == 2 {
            return nm.mkNode(Kind::NOT, nm.mkNode(Kind::EQUAL, (&input[0], &input[1])));
        }
        let mut diseqs = Vec::new();
        for i in 0..input.getNumChildren() {
            for j in i + 1..input.getNumChildren() {
                let eq = nm.mkNode(Kind::EQUAL, (&input[i], &input[j]));
                diseqs.push(nm.mkNode(Kind::NOT, &eq));
            }
        }
        nm.mkNode(Kind::AND, diseqs)
    }
}
