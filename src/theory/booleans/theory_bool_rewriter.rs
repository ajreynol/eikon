//! Port of src/theory/booleans/theory_bool_rewriter.{h,cpp}.
//!
//! Ported: ordinary pre/post rewriting, NNF normalization (with its optional
//! conversion proof generator), the independent Boolean named rules and
//! safe equality inversion (with its optional proof).
//! Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;

use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::node_value::NodeValue;
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::trust_id::TrustId;
use crate::theory::quantifiers::bv_inverter::BvInverter;
use crate::theory::theory_rewriter::*;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, ProofRewriteRule, ProofRule, attribute};

struct NnfAttributeId;
attribute!(NnfAttribute = Attribute<NnfAttributeId, Node>);

pub struct TheoryBoolRewriter {
    pub base: TheoryRewriter_data,
    d_true: Node,
    d_false: Node,
}

impl TheoryBoolRewriter {
    pub fn new(nm: &NodeManager) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
        };
        ret.registerProofRewriteRule(
            ProofRewriteRule::MACRO_BOOL_NNF_NORM,
            TheoryRewriteCtx::PRE_DSL,
        );
        ret.registerProofRewriteRule(
            ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE,
            TheoryRewriteCtx::POST_DSL,
        );
        ret.registerProofRewriteRule(
            ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ,
            TheoryRewriteCtx::PRE_DSL,
        );
        ret
    }

    fn addNnfNormChild(
        children: &mut Vec<Node>,
        c: &Node,
        k: Kind,
        lit_pol: &mut BTreeMap<Node, bool>,
        childrenChanged: &mut bool,
    ) -> bool {
        if k == Kind::OR || k == Kind::AND {
            let lit = if c.getKind() == Kind::NOT {
                Node::from(&c[0])
            } else {
                c.clone()
            };
            let pol = c.getKind() != Kind::NOT;
            if let Some(previous) = lit_pol.get(&lit) {
                *childrenChanged = true;
                if *previous != pol {
                    return false;
                }
            } else {
                lit_pol.insert(lit, pol);
                children.push(c.clone());
            }
        } else {
            children.push(c.clone());
        }
        true
    }

    /// Eliminate IMPLIES/XOR, deduplicate/flatten AND/OR, and compute NNF.
    /// Only the propositional skeleton is traversed. If pg is provided, the
    /// small-step rewrites are added to it.
    pub fn computeNnfNorm(nm: &NodeManager, n: &Node, pg: Option<&TConvProofGenerator>) -> Node {
        let nnfa = NnfAttribute;
        let mut preKind: HashMap<TNode, Kind> = HashMap::default();
        let mut preChildren: HashMap<TNode, Vec<Node>> = HashMap::default();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            if !visited.contains_key(&cur) {
                if pg.is_none() && cur.hasAttribute(nnfa) {
                    visited.insert(cur.clone(), cur.getAttribute(nnfa));
                    continue;
                }
                let mut k = cur.getKind();
                let mut negAllCh = false;
                let mut negCh1 = false;
                let mut ncur = cur.clone();
                let mut preCur = Node::null();
                if k == Kind::IMPLIES {
                    k = Kind::OR;
                    negCh1 = true;
                } else if k == Kind::XOR {
                    k = Kind::EQUAL;
                    negCh1 = true;
                } else if k == Kind::NOT {
                    if cur[0].getKind() == Kind::NOT {
                        preCur = Node::from(&cur[0][0]);
                    } else if cur[0].getKind() == Kind::OR || cur[0].getKind() == Kind::IMPLIES {
                        k = Kind::AND;
                        negAllCh = true;
                        negCh1 = cur[0].getKind() == Kind::IMPLIES;
                    } else if cur[0].getKind() == Kind::AND {
                        k = Kind::OR;
                        negAllCh = true;
                    } else if cur[0].getKind() == Kind::XOR
                        || (cur[0].getKind() == Kind::EQUAL && cur[0][0].getType(None).isBoolean())
                    {
                        k = Kind::EQUAL;
                        negCh1 = cur[0].getKind() == Kind::EQUAL;
                    } else if cur[0].getKind() == Kind::ITE {
                        k = cur[0].getKind();
                        negAllCh = true;
                        negCh1 = true;
                    } else {
                        visited.insert(cur.clone(), Node::from(&cur));
                        continue;
                    }
                    ncur = cur[0].clone();
                } else if (k != Kind::EQUAL || !cur[0].getType(None).isBoolean())
                    && k != Kind::ITE
                    && k != Kind::AND
                    && k != Kind::OR
                {
                    visited.insert(cur.clone(), Node::from(&cur));
                    continue;
                }
                let pc = preChildren.entry(cur.clone()).or_default();
                if preCur.isNull() {
                    preKind.insert(cur.clone(), k);
                    visited.insert(cur.clone(), Node::null());
                    visit.push(cur.clone());
                    for (i, child) in ncur.begin().enumerate() {
                        let c = if (i == 0 && negCh1) != negAllCh {
                            child.negate()
                        } else {
                            Node::from(child)
                        };
                        pc.push(c.clone());
                        visit.push(TNode::from(&c));
                    }
                    if pg.is_some() {
                        preCur = nm.mkNode(k, &pc[..]);
                    }
                } else {
                    // double negation visits the child
                    // we set the preKind to UNDEFINED_KIND, which indicates a no-op when
                    // reconstructing the node at post-rewrite.
                    preKind.insert(cur.clone(), Kind::UNDEFINED_KIND);
                    visited.insert(cur.clone(), Node::null());
                    visit.push(cur.clone());
                    visit.push(TNode::from(&preCur));
                    pc.push(preCur.clone());
                }
                // if proof producing, possibly add a pre-rewrite step
                if let Some(pg) = pg
                    && preCur != cur
                {
                    pg.addRewriteStep(
                        &Node::from(&cur),
                        &preCur,
                        None,
                        Some(true),
                        Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                        None,
                        None,
                    );
                }
            } else if visited[&cur].isNull() {
                let ok = cur.getKind();
                Assert!(preKind.contains_key(&cur));
                let k = preKind[&cur];
                Assert!(cur.getMetaKind() != metakind::PARAMETERIZED);
                let mut childChanged = false;
                let mut children = Vec::new();
                let pc = &preChildren[&cur];
                let mut lit_pol = BTreeMap::new();
                let mut success = true;
                for cn in pc {
                    Assert!(visited.contains_key(&TNode::from(cn)));
                    let c = &visited[&TNode::from(cn)];
                    Assert!(!c.isNull());
                    if c.getKind() == k && (k == Kind::OR || k == Kind::AND) {
                        childChanged = true;
                        for cc in c {
                            if !Self::addNnfNormChild(
                                &mut children,
                                &Node::from(cc),
                                k,
                                &mut lit_pol,
                                &mut childChanged,
                            ) {
                                success = false;
                                break;
                            }
                        }
                    } else {
                        success = Self::addNnfNormChild(
                            &mut children,
                            c,
                            k,
                            &mut lit_pol,
                            &mut childChanged,
                        );
                    }
                    if !success {
                        break;
                    }
                    childChanged = childChanged || c != cn;
                }
                let mut ret = Node::from(&cur);
                if !success {
                    Assert!(k == Kind::OR || k == Kind::AND);
                    ret = nm.mkConst(&(k == Kind::OR));
                } else if k == Kind::UNDEFINED_KIND {
                    Assert!(children.len() == 1);
                    ret = children[0].clone();
                } else if childChanged || k != ok {
                    ret = if children.len() == 1 && k != Kind::NOT {
                        children[0].clone()
                    } else {
                        nm.mkNode(k, children)
                    };
                }
                // if proof producing, possibly add a post-rewrite step
                if let Some(pg) = pg {
                    let mut pcc = Vec::new();
                    for cn in pc {
                        Assert!(visited.contains_key(&TNode::from(cn)));
                        Assert!(!visited[&TNode::from(cn)].isNull());
                        pcc.push(visited[&TNode::from(cn)].clone());
                    }
                    let pcpc = if k == Kind::UNDEFINED_KIND {
                        Assert!(pcc.len() == 1);
                        pcc[0].clone()
                    } else {
                        nm.mkNode(k, pcc)
                    };
                    if pcpc != ret {
                        pg.addRewriteStep(
                            &pcpc,
                            &ret,
                            None,
                            Some(false),
                            Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                            None,
                            None,
                        );
                    }
                }
                visited.insert(cur.clone(), ret.clone());
                cur.setAttribute(nnfa, ret);
            }
        }
        Assert!(visited.contains_key(&TNode::from(n)));
        Assert!(!visited[&TNode::from(n)].isNull());
        visited[&TNode::from(n)].clone()
    }

    /// Get BV invert solve. This is used for solving equalities of the form
    /// t1 = t2 to the form x = r for x, where x = r is equivalent to t1 = t2.
    ///
    /// @param nm Pointer to node manager.
    /// @param lit The node to rewrite.
    /// @param var The variable to solve for.
    /// @param disallowedKinds The set of kinds we are not allowed to traverse on
    /// the path to var.
    /// @param cdp If provided, we add a proof of (= lit ret) to cdp, where ret is
    /// the equality returned by this method.
    /// @return The right hand side r corresponding to the solved form for var in
    /// lit, or null if we fail.
    pub fn getBvInvertSolve(
        nm: &NodeManager,
        lit: &Node,
        var: &Node,
        disallowedKinds: &mut HashSet<Kind>,
        cdp: Option<&CDProof>,
    ) -> Node {
        let mut binv = BvInverter::new();
        // solve for the variable on this path using the inverter
        let mut path = Vec::new();
        let mut slit = binv.getPathToPv(lit, var, &mut path);
        // check if the path had a kind that does not preserve equivalence of the
        // overall literal
        if !disallowedKinds.is_empty() {
            let mut curr = lit.clone();
            for i in 0..path.len() {
                if disallowedKinds.contains(&curr.getKind()) {
                    slit = Node::null();
                    break;
                }
                curr = Node::from(&curr[path[path.len() - i - 1] as usize]);
            }
            Assert!(slit.isNull() || curr == *var);
        }
        if slit.isNull() {
            return Node::null();
        }
        let mut ts: Vec<Node> = Vec::new();
        if cdp.is_some() {
            let mut curr = lit.clone();
            for i in 0..path.len() {
                curr = Node::from(&curr[path[path.len() - i - 1] as usize]);
                ts.push(curr.clone());
            }
            Assert!(ts.last() == Some(var));
            ts.pop();
            ts.reverse();
        }
        let ret = binv.solveBvLit(var, lit, &mut path);
        if let Some(cdp) = cdp {
            let slvEq = var.eqNode(&ret);
            let mut curr = slvEq.clone();
            // Each of the steps below can either be handled by BV_POLY_NORM_EQ,
            // or the RARE rules bv-eq-xor-solve or bv-eq-not-solve.
            let mut transEq: Vec<Node> = Vec::new();
            for t in &ts {
                // The right hand side of curr is the inversion term that solveBvLit
                // constructed for the operator of t. For most operators (NOT, NEG,
                // ADD->SUB, XOR) the previously solved term is the first child of this
                // inversion term. For multiplication by an odd constant, however,
                // solveBvLit builds (bvmul inv t), so the previously solved term
                // is the second child.
                let innerIndex = if t.getKind() == Kind::BITVECTOR_MULT {
                    1
                } else {
                    0
                };
                let next = t.eqNode(&curr[1][innerIndex]);
                let mut eqc = next.eqNode(&curr);
                if t.getKind() == Kind::BITVECTOR_XOR && curr[0] != t[0] {
                    // flip to match the expected pattern of RARE rule bv-eq-xor-solve.
                    let tf = nm.mkNode(Kind::BITVECTOR_XOR, (t[1].clone(), t[0].clone()));
                    let nextf = tf.eqNode(&curr[1][0]);
                    let eqcf = nextf.eqNode(&curr);
                    transEq.push(eqcf.clone());
                    cdp.addTrustedStep(
                        &eqcf,
                        TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                        &[],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    eqc = next.eqNode(&nextf);
                }
                transEq.push(eqc.clone());
                cdp.addTrustedStep(
                    &eqc,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                curr = next;
            }
            if curr != *lit {
                // likely symmetry
                let eqc = lit.eqNode(&curr);
                transEq.push(eqc.clone());
                cdp.addTrustedStep(
                    &eqc,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            let eqf = lit.eqNode(&slvEq);
            if transEq.len() > 1 {
                transEq.reverse();
                cdp.addStep(
                    &eqf,
                    ProofRule::TRANS,
                    &transEq,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                Assert!(transEq[0] == eqf);
            }
        }
        ret
    }

    fn flattenNode(&self, n: &TNode, trivialNode: &TNode, skipNode: &TNode) -> RewriteResponse {
        let mut visited = HashSet::default();
        visited.insert(skipNode.clone());
        let mut toProcess = vec![n.clone()];
        let k = n.getKind();
        let mut childList = Vec::new();
        let mut i = 0;
        while i < toProcess.len() {
            let current = toProcess[i].clone();
            for child in &current {
                if visited.contains(child) {
                    continue;
                } else if child == trivialNode {
                    return RewriteResponse::new(REWRITE_DONE, Node::from(trivialNode));
                } else {
                    visited.insert(child.clone());
                    if child.getKind() == k {
                        toProcess.push(child.clone());
                    } else {
                        childList.push(child.clone());
                    }
                }
            }
            i += 1;
        }
        if childList.is_empty() {
            return RewriteResponse::new(REWRITE_DONE, Node::from(skipNode));
        }
        if childList.len() == 1 {
            return RewriteResponse::new(REWRITE_AGAIN, Node::from(&childList[0]));
        }
        let nm = self.nodeManager();
        if childList.len() < NodeValue::MAX_CHILDREN as usize {
            RewriteResponse::new(REWRITE_DONE, nm.mkNode(k, &childList))
        } else {
            Assert!(
                childList.len()
                    < NodeValue::MAX_CHILDREN as usize * NodeValue::MAX_CHILDREN as usize
            );
            let mut nb = NodeBuilder::new(nm, Some(k));
            for chunk in childList.chunks(NodeValue::MAX_CHILDREN as usize) {
                let _ = &mut nb << &nm.mkNode(k, chunk);
            }
            RewriteResponse::new(REWRITE_DONE, nb.constructNode())
        }
    }

    fn makeNegation(&self, n: &TNode) -> Node {
        let mut n = n.clone();
        let mut even = false;
        while n.getKind() == Kind::NOT {
            n = n[0].clone();
            even = !even;
        }
        if even {
            Node::from(&n)
        } else if n.isConst() {
            self.nodeManager().mkConst(&!*n.getConst::<bool>())
        } else {
            n.notNode()
        }
    }

    fn rewriteViaEqConstEq(&self, n: &TNode) -> Node {
        if n[0].getKind() == Kind::EQUAL && n[1].getKind() == Kind::EQUAL {
            let mut t = TNode::default();
            let mut c = TNode::default();
            if n[0][0].isConst() {
                c = n[0][0].clone();
                t = n[0][1].clone();
            } else if n[0][1].isConst() {
                c = n[0][1].clone();
                t = n[0][0].clone();
            }
            let mut matchesForm = false;
            let mut constantsEqual = false;
            if !c.isNull() {
                if n[1][0] == t && n[1][1].isConst() {
                    matchesForm = true;
                    constantsEqual = n[1][1] == c;
                } else if n[1][1] == t && n[1][0].isConst() {
                    matchesForm = true;
                    constantsEqual = n[1][0] == c;
                }
            }
            if matchesForm {
                if constantsEqual {
                    return self.d_true.clone();
                }
                Assert!(!t.getType(None).isCardinalityLessThan(2));
                return n[0].notNode().andNode(&n[1].notNode());
            }
        }
        Node::null()
    }
}

impl Drop for TheoryBoolRewriter {
    fn drop(&mut self) {
        drop(std::mem::take(&mut self.d_false));
        drop(std::mem::take(&mut self.d_true));
    }
}

fn equalityParity(a: &TNode, b: &TNode) -> u32 {
    if a == b {
        1
    } else if a.getKind() == Kind::NOT && a[0] == *b {
        2
    } else if b.getKind() == Kind::NOT && b[0] == *a {
        3
    } else {
        0
    }
}

// Keep the separate complement cases in cvc5's order.
#[allow(clippy::if_same_then_else)]
impl TheoryRewriter for TheoryBoolRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }
    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        match id {
            ProofRewriteRule::MACRO_BOOL_NNF_NORM => {
                let nn = Self::computeNnfNorm(self.nodeManager(), n, None);
                if nn != *n {
                    return nn;
                }
            }
            ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE => {
                if n.getKind() != Kind::EQUAL
                    || n[0].getKind() != Kind::EQUAL
                    || n[1].getKind() != Kind::EQUAL
                {
                    return Node::null();
                }
                let v = Node::from(&n[1][0]);
                let tn = v.getType(None);
                if !v.isVar() || !tn.isBitVector() {
                    return Node::null();
                }
                let mut disallowedKinds = HashSet::default();
                disallowedKinds.insert(Kind::BITVECTOR_CONCAT);
                let slv = Self::getBvInvertSolve(
                    self.nodeManager(),
                    &Node::from(&n[0]),
                    &v,
                    &mut disallowedKinds,
                    None,
                );
                if slv == n[1][1] {
                    return self.nodeManager().mkConst(&true);
                }
            }
            ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ if n.getKind() == Kind::EQUAL => {
                return self.rewriteViaEqConstEq(n);
            }
            _ => {}
        }
        Node::null()
    }
    fn postRewrite(&self, node: &TNode) -> RewriteResponse {
        self.preRewrite(node)
    }
    fn preRewrite(&self, n: &TNode) -> RewriteResponse {
        let nm = self.nodeManager();
        let d_true = &*self.d_true;
        let d_false = &*self.d_false;
        match n.getKind() {
            Kind::NOT => {
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                }
                if n[0] == *d_false {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                }
                if n[0].getKind() == Kind::NOT {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0][0]));
                }
            }
            Kind::OR => {
                let mut done = true;
                for child in n {
                    if child == d_true {
                        return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                    }
                    if child == d_false || child.getKind() == Kind::OR {
                        done = false;
                    }
                }
                if !done {
                    return self.flattenNode(n, d_true, d_false);
                }
                if (0..n.getNumChildren() - 1).all(|i| n[i] == n[i + 1]) {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                }
            }
            Kind::AND => {
                let mut done = true;
                for child in n {
                    if child == d_false {
                        return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                    }
                    if child == d_true || child.getKind() == Kind::AND {
                        done = false;
                    }
                }
                if !done {
                    return self.flattenNode(n, d_false, d_true);
                }
                if (0..n.getNumChildren() - 1).all(|i| n[i] == n[i + 1]) {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                }
            }
            Kind::IMPLIES => {
                if n[0] == *d_false || n[1] == *d_true {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                }
                if n[0] == *d_true && n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                }
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                }
                if n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                }
            }
            Kind::EQUAL => {
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                } else if n[1] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                } else if n[0] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[1]));
                } else if n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                } else if n[0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                } else if n[0].getKind() == Kind::NOT && n[0][0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                } else if n[1].getKind() == Kind::NOT && n[1][0] == n[0] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                }
                let ret = self.rewriteViaEqConstEq(n);
                if !ret.isNull() {
                    return RewriteResponse::new(
                        if ret.isConst() {
                            REWRITE_DONE
                        } else {
                            REWRITE_AGAIN
                        },
                        ret,
                    );
                }
                if n[0].getId() > n[1].getId() {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        nm.mkNode(Kind::EQUAL, (&n[1], &n[0])),
                    );
                }
                return RewriteResponse::new(REWRITE_DONE, Node::from(n));
            }
            Kind::XOR => {
                if n[0] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[1]));
                } else if n[1] == *d_true {
                    return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                } else if n[0] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                } else if n[1] == *d_false {
                    return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                } else if n[0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_false.clone());
                } else if n[0].getKind() == Kind::NOT && n[0][0] == n[1] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                } else if n[1].getKind() == Kind::NOT && n[1][0] == n[0] {
                    return RewriteResponse::new(REWRITE_DONE, self.d_true.clone());
                }
            }
            Kind::ITE => {
                if n[0].isConst() {
                    if n[0] == *d_true {
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[1]));
                    } else {
                        Assert!(n[0] == *d_false);
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[2]));
                    }
                } else if n[1].isConst() {
                    if n[1] == *d_true && n[2] == *d_false {
                        return RewriteResponse::new(REWRITE_AGAIN, Node::from(&n[0]));
                    } else if n[1] == *d_false && n[2] == *d_true {
                        return RewriteResponse::new(REWRITE_AGAIN, self.makeNegation(&n[0]));
                    }
                }
                if n[0].getKind() == Kind::NOT {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        nm.mkNode(Kind::ITE, (&n[0][0], &n[2], &n[1])),
                    );
                }
                let parityTmp = equalityParity(&n[1], &n[2]);
                if parityTmp != 0 {
                    let resp = if parityTmp == 1 {
                        Node::from(&n[1])
                    } else {
                        n[0].eqNode(&n[1])
                    };
                    return RewriteResponse::new(REWRITE_AGAIN, resp);
                }
                let parityTmp = equalityParity(&n[0], &n[1]);
                if !n[1].isConst() && parityTmp != 0 {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        n[0].iteNode(if parityTmp == 1 { d_true } else { d_false }, &n[2]),
                    );
                }
                let parityTmp = equalityParity(&n[0], &n[2]);
                if !n[2].isConst() && parityTmp != 0 {
                    return RewriteResponse::new(
                        REWRITE_AGAIN,
                        n[0].iteNode(&n[1], if parityTmp == 1 { d_false } else { d_true }),
                    );
                }
                if n[1].getKind() == Kind::ITE {
                    let parityTmp = equalityParity(&n[0], &n[1][0]);
                    if parityTmp != 0 {
                        return RewriteResponse::new(
                            REWRITE_AGAIN,
                            n[0].iteNode(if parityTmp == 1 { &n[1][1] } else { &n[1][2] }, &n[2]),
                        );
                    }
                }
                if n[2].getKind() == Kind::ITE {
                    let parityTmp = equalityParity(&n[0], &n[2][0]);
                    if parityTmp != 0 {
                        return RewriteResponse::new(
                            REWRITE_AGAIN,
                            n[0].iteNode(&n[1], if parityTmp == 1 { &n[2][2] } else { &n[2][1] }),
                        );
                    }
                }
                if n[1].isConst() && (n[1] == *d_true || n[1] == *d_false) {
                    let resp = if n[1] == *d_true {
                        n[0].orNode(&n[2])
                    } else {
                        n[0].negate().andNode(&n[2])
                    };
                    return RewriteResponse::new(REWRITE_AGAIN, resp);
                } else if n[2].isConst() && (n[2] == *d_true || n[2] == *d_false) {
                    let resp = if n[2] == *d_true {
                        n[0].negate().orNode(&n[1])
                    } else {
                        n[0].andNode(&n[1])
                    };
                    return RewriteResponse::new(REWRITE_AGAIN, resp);
                }
            }
            _ => return RewriteResponse::new(REWRITE_DONE, Node::from(n)),
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(n))
    }
}
