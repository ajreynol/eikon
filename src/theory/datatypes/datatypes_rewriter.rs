//! Port of src/theory/datatypes/datatypes_rewriter.{h,cpp}.
//!
//! Inductive datatype rewriting, named rules, definition expansion and SyGuS
//! evaluation. Safe mode excludes codatatypes (and their normalization and
//! de Bruijn helpers), match and nullable operators and their helpers.
//! Tracing is omitted. Trait overrides are grouped together in source order.
//! The evaluator is shared, as are the entailment utilities of the string
//! rewriter; its optional link back to the rewriter is already weak.

use std::cell::RefCell;
use std::rc::Rc;

use crate::expr::dtype::DTypeConsIndexAttr;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::options::options::Options;
use crate::theory::datatypes::project_op::ProjectOp;
use crate::theory::datatypes::tuple_utils::TupleUtils;
use crate::theory::datatypes::utils;
use crate::theory::evaluator::Evaluator;
use crate::theory::theory_rewriter::*;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, AssertEqual, Kind, ProofRewriteRule, Rational, SkolemId};

pub struct DatatypesRewriter {
    pub base: TheoryRewriter_data,
    d_sygusEval: Option<Rc<Evaluator>>,
    d_opts: Rc<RefCell<Options>>,
}

impl DatatypesRewriter {
    pub fn new(
        nm: &NodeManager,
        sygusEval: Option<&Rc<Evaluator>>,
        opts: &Rc<RefCell<Options>>,
    ) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_sygusEval: sygusEval.cloned(),
            d_opts: opts.clone(),
        };
        for rule in [
            ProofRewriteRule::MACRO_DT_INST,
            ProofRewriteRule::DT_COLLAPSE_SELECTOR,
            ProofRewriteRule::DT_COLLAPSE_TESTER,
            ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON,
            ProofRewriteRule::MACRO_DT_CONS_EQ,
            ProofRewriteRule::DT_COLLAPSE_UPDATER,
            ProofRewriteRule::DT_UPDATER_ELIM,
            ProofRewriteRule::DT_TUPLE_PROJECT_ELIM,
            ProofRewriteRule::DT_CYCLE,
        ] {
            ret.registerProofRewriteRule(rule, TheoryRewriteCtx::PRE_DSL);
        }
        ret
    }

    fn rewriteConstructor(&self, r#in: &TNode) -> RewriteResponse {
        if r#in.isConst() {
            let inn = Self::normalizeConstant(&Node::from(r#in));
            if !inn.isNull() && inn != *r#in {
                return RewriteResponse::new(REWRITE_DONE, inn);
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(r#in))
    }

    fn rewriteSelector(&self, r#in: &TNode) -> RewriteResponse {
        Assert!(r#in.getKind() == Kind::APPLY_SELECTOR);
        if r#in[0].getKind() == Kind::APPLY_CONSTRUCTOR {
            let selector = r#in.getOperator();
            let constructor = r#in[0].getOperator();
            let constructorIndex = utils::indexOf(&constructor);
            let dt = utils::datatypeOf(&selector);
            let c = dt.index(constructorIndex);
            let selectorIndex = c.getSelectorIndexInternal(&selector);
            if selectorIndex >= 0 {
                Assert!((selectorIndex as usize) < c.getNumArgs());
                return RewriteResponse::new(
                    REWRITE_DONE,
                    Node::from(&r#in[0][selectorIndex as usize]),
                );
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(r#in))
    }

    fn rewriteTester(&self, r#in: &TNode) -> RewriteResponse {
        let i = utils::indexOf(&r#in.getOperator());
        if r#in[0].getKind() == Kind::APPLY_CONSTRUCTOR {
            let result = i == utils::indexOf(&r#in[0].getOperator());
            return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&result));
        }
        let tn = r#in[0].getType(None);
        let dt = tn.getDType();
        if !dt.isSygus() {
            if dt.index(i).getNumArgs() == 0 {
                let cc = utils::mkApplyCons(&tn, &dt, i, &[]);
                let eq = self.nodeManager().mkNode(Kind::EQUAL, (&r#in[0], &cc));
                return RewriteResponse::new(REWRITE_AGAIN_FULL, eq);
            }
            if dt.getNumConstructors() == 1 {
                return RewriteResponse::new(REWRITE_DONE, self.nodeManager().mkConst(&true));
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(r#in))
    }

    fn rewriteUpdater(&self, r#in: &TNode) -> RewriteResponse {
        Assert!(r#in.getKind() == Kind::APPLY_UPDATER);
        if r#in[0].getKind() == Kind::APPLY_CONSTRUCTOR {
            let op = r#in.getOperator();
            let cindex = utils::indexOf(&r#in[0].getOperator());
            let cuindex = utils::cindexOf(&op);
            if cindex == cuindex {
                let updateIndex = utils::indexOf(&op);
                let mut children: Vec<Node> = r#in[0].begin().map(Node::from).collect();
                children[updateIndex] = Node::from(&r#in[1]);
                children.insert(0, r#in[0].getOperator());
                return RewriteResponse::new(
                    REWRITE_DONE,
                    self.nodeManager()
                        .mkNode(Kind::APPLY_CONSTRUCTOR, &children),
                );
            }
            return RewriteResponse::new(REWRITE_DONE, Node::from(&r#in[0]));
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(r#in))
    }

    pub fn normalizeConstant(n: &Node) -> Node {
        let tn = n.getType(None);
        if tn.isDatatype() {
            let mut children = Vec::new();
            let mut childrenChanged = false;
            for i in 0..n.getNumChildren() {
                let nc = Self::normalizeConstant(&Node::from(&n[i]));
                children.push(nc.clone());
                childrenChanged = childrenChanged || *nc != n[i];
            }
            if childrenChanged {
                return n.getNodeManager().mkNode(n.getKind(), &children);
            }
        }
        n.clone()
    }

    pub fn expandApplySelector(n: &Node, sharedSel: bool) -> Node {
        Assert!(n.getKind() == Kind::APPLY_SELECTOR);
        let selector = n.getOperator();
        if !sharedSel || !selector.hasAttribute(DTypeConsIndexAttr) {
            return n.clone();
        }
        let cindex = utils::cindexOf(&selector);
        let dt = utils::datatypeOf(&selector);
        let c = dt.index(cindex);
        let ndt = n[0].getType(None);
        let selectorIndex = utils::indexOf(&selector);
        Assert!(selectorIndex < c.getNumArgs());
        // Preserve the source's type lookup before shared-selector creation.
        let _ = ndt;
        utils::applySelector(&c, selectorIndex, true, &Node::from(&n[0]))
    }

    pub fn expandUpdater(&self, n: &Node) -> Node {
        let nm = self.nodeManager();
        let tn = n.getType(None);
        Assert!(tn.isDatatype());
        let dt = tn.getDType();
        let op = n.getOperator();
        let updateIndex = utils::indexOf(&op);
        let cindex = utils::cindexOf(&op);
        let dc = dt.index(cindex);
        let mut b = NodeBuilder::new(nm, Some(Kind::APPLY_CONSTRUCTOR));
        if tn.isParametricDatatype() {
            b.append(dc.getInstantiatedConstructor(&n[0].getType(None)));
        } else {
            b.append(dc.getConstructor());
        }
        for i in 0..dc.getNumArgs() {
            if i == updateIndex {
                b.append(&n[1]);
            } else {
                b.append(utils::applySelector(&dc, i, false, &Node::from(&n[0])));
            }
        }
        let ret = b.constructNode();
        if tn.isTuple() {
            return ret;
        }
        let tester = nm.mkNode(Kind::APPLY_TESTER, (&dc.getTester(), &n[0]));
        nm.mkNode(Kind::ITE, (&tester, &ret, &n[0]))
    }

    fn sygusToBuiltinEval(&self, n: &Node, args: &[Node]) -> Node {
        Assert!(self.d_sygusEval.is_some());
        Assert!(n.getType(None).isDatatype());
        Assert!(n.getType(None).getDType().isSygus());
        Assert!(
            n.getType(None)
                .getDType()
                .getSygusVarList()
                .getNumChildren()
                == args.len()
        );
        let nm = self.nodeManager();
        let constArgs = args.iter().all(|a| a.isConst());
        let mut eargs = Vec::new();
        let mut svarsInit = false;
        let mut svars = Vec::new();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit = vec![(**n).clone()];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur) {
                None => {
                    let tn = cur.getType(None);
                    if !tn.isDatatype() || !tn.getDType().isSygus() {
                        visited.insert(cur.clone(), Node::from(&cur));
                    } else if cur.isConst() {
                        let bt = utils::sygusToBuiltin(&Node::from(&cur), None);
                        if !svarsInit {
                            svarsInit = true;
                            let ty = cur.getType(None);
                            let varList = ty.getDType().getSygusVarList();
                            svars.extend(varList.begin().map(Node::from));
                        }
                        Assert!(args.len() == svars.len());
                        let mut ret = if constArgs {
                            self.d_sygusEval
                                .as_ref()
                                .expect("SyGuS rewriting needs an evaluator")
                                .eval(&bt, &svars, args, None)
                        } else {
                            Node::null()
                        };
                        if ret.isNull() {
                            ret = bt.substitute_iter(&svars, args, None);
                        }
                        visited.insert(cur.clone(), ret);
                    } else if cur.getKind() == Kind::APPLY_CONSTRUCTOR {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        visit.extend(cur.begin().cloned());
                    } else {
                        if eargs.is_empty() {
                            eargs.push(Node::from(&cur));
                            eargs.extend_from_slice(args);
                        } else {
                            eargs[0] = Node::from(&cur);
                        }
                        let eval = nm.mkNode(Kind::DT_SYGUS_EVAL, &eargs);
                        visited.insert(cur.clone(), eval);
                    }
                }
                Some(value) if value.isNull() => {
                    let mut ret = Node::from(&cur);
                    Assert!(cur.getKind() == Kind::APPLY_CONSTRUCTOR);
                    let dt = cur.getType(None).getDType();
                    if dt.isSygus() {
                        let mut children = Vec::new();
                        for cn in &cur {
                            let value = visited.get(cn).expect("visited SyGuS child");
                            Assert!(!value.isNull());
                            children.push(value.clone());
                        }
                        let index = utils::indexOf(&cur.getOperator());
                        ret = utils::mkSygusTerm(&dt, index as u32, &children, None, None);
                        ret = utils::applySygusArgs(&dt, &dt.index(index).getSygusOp(), &ret, args);
                    }
                    visited.insert(cur.clone(), ret);
                }
                _ => {}
            }
        }
        Assert!(visited.contains_key(&**n));
        Assert!(!visited[&**n].isNull());
        visited[&**n].clone()
    }
}

impl TheoryRewriter for DatatypesRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        let nm = self.nodeManager();
        match id {
            ProofRewriteRule::MACRO_DT_INST => {
                if n.getKind() != Kind::APPLY_TESTER || n[0].getType(None).isTuple() {
                    return Node::null();
                }
                let eq = utils::mkDtInst(n, &Node::from(&n[0]));
                if eq.isNull() {
                    return Node::null();
                }
                return Node::from(&eq[1]);
            }
            ProofRewriteRule::DT_COLLAPSE_SELECTOR => {
                if n.getKind() != Kind::APPLY_SELECTOR || n[0].getKind() != Kind::APPLY_CONSTRUCTOR
                {
                    return Node::null();
                }
                let selector = n.getOperator();
                if selector.getSkolemId() == SkolemId::SHARED_SELECTOR {
                    return Node::null();
                }
                let constructorIndex = utils::indexOf(&n[0].getOperator());
                let dt = utils::datatypeOf(&selector);
                let c = dt.index(constructorIndex);
                let selectorIndex = c.getSelectorIndexInternal(&selector);
                if selectorIndex >= 0 {
                    Assert!((selectorIndex as usize) < c.getNumArgs());
                    return Node::from(&n[0][selectorIndex as usize]);
                }
            }
            ProofRewriteRule::DT_COLLAPSE_TESTER => {
                if n.getKind() != Kind::APPLY_TESTER || n[0].getKind() != Kind::APPLY_CONSTRUCTOR {
                    return Node::null();
                }
                let result =
                    utils::indexOf(&n.getOperator()) == utils::indexOf(&n[0].getOperator());
                return nm.mkConst(&result);
            }
            ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON => {
                if n.getKind() != Kind::APPLY_TESTER {
                    return Node::null();
                }
                let dt = n[0].getType(None).getDType();
                if dt.getNumConstructors() == 1 {
                    return nm.mkConst(&true);
                }
            }
            ProofRewriteRule::MACRO_DT_CONS_EQ => {
                if n.getKind() == Kind::EQUAL {
                    let mut rew = Vec::new();
                    let nn = if utils::checkClash(
                        &Node::from(&n[0]),
                        &Node::from(&n[1]),
                        &mut rew,
                        None,
                    ) {
                        nm.mkConst(&false)
                    } else if !rew.is_empty() {
                        nm.mkAnd(&rew)
                    } else {
                        return Node::null();
                    };
                    if nn != *n {
                        return nn;
                    }
                }
            }
            ProofRewriteRule::DT_CONS_EQ => {
                if n.getKind() != Kind::EQUAL
                    || n[0].getKind() != Kind::APPLY_CONSTRUCTOR
                    || n[1].getKind() != Kind::APPLY_CONSTRUCTOR
                {
                    return Node::null();
                }
                if n[0].getOperator() == n[1].getOperator() {
                    Assert!(n[0].getNumChildren() == n[1].getNumChildren());
                    let mut children = Vec::new();
                    for i in 0..n[0].getNumChildren() {
                        children.push(n[0][i].eqNode(&n[1][i]));
                    }
                    return nm.mkAnd(&children);
                }
            }
            ProofRewriteRule::DT_CONS_EQ_CLASH => {
                if n.getKind() != Kind::EQUAL
                    || n[0].getKind() != Kind::APPLY_CONSTRUCTOR
                    || n[1].getKind() != Kind::APPLY_CONSTRUCTOR
                {
                    return Node::null();
                }
                let mut rew = Vec::new();
                if utils::checkClash(
                    &Node::from(&n[0]),
                    &Node::from(&n[1]),
                    &mut rew,
                    Some(false),
                ) {
                    return nm.mkConst(&false);
                }
            }
            ProofRewriteRule::DT_UPDATER_ELIM => {
                if n.getKind() == Kind::APPLY_UPDATER {
                    return self.expandUpdater(n);
                }
            }
            ProofRewriteRule::DT_COLLAPSE_UPDATER => {
                if n.getKind() != Kind::APPLY_UPDATER || n[0].getKind() != Kind::APPLY_CONSTRUCTOR {
                    return Node::null();
                }
                let op = n.getOperator();
                let cindex = utils::indexOf(&n[0].getOperator());
                let cuindex = utils::cindexOf(&op);
                if cindex == cuindex {
                    let updateIndex = utils::indexOf(&op);
                    let mut children: Vec<Node> = n[0].begin().map(Node::from).collect();
                    children[updateIndex] = Node::from(&n[1]);
                    children.insert(0, n[0].getOperator());
                    return nm.mkNode(Kind::APPLY_CONSTRUCTOR, &children);
                }
                return Node::from(&n[0]);
            }
            ProofRewriteRule::DT_TUPLE_PROJECT_ELIM => {
                if n.getKind() == Kind::TUPLE_PROJECT {
                    let op = n.getOperator().getConst::<ProjectOp>().clone();
                    return TupleUtils::getTupleProjection(op.getIndices(), &Node::from(&n[0]));
                }
            }
            ProofRewriteRule::DT_CYCLE if n.getKind() == Kind::EQUAL && n[0] != n[1] => {
                let mut visited = HashSet::default();
                let mut visit = vec![n[1].clone()];
                while let Some(cur) = visit.pop() {
                    if visited.insert(cur.clone()) {
                        if cur == n[0] {
                            return nm.mkConst(&false);
                        }
                        if cur.getKind() == Kind::APPLY_CONSTRUCTOR {
                            visit.extend(cur.begin().cloned());
                        }
                    }
                }
            }
            _ => {}
        }
        Node::null()
    }

    fn postRewrite(&self, r#in: &TNode) -> RewriteResponse {
        let kind = r#in.getKind();
        let nm = self.nodeManager();
        match kind {
            Kind::APPLY_CONSTRUCTOR => return self.rewriteConstructor(r#in),
            Kind::APPLY_SELECTOR => return self.rewriteSelector(r#in),
            Kind::APPLY_TESTER => return self.rewriteTester(r#in),
            Kind::APPLY_UPDATER => return self.rewriteUpdater(r#in),
            Kind::DT_SIZE if r#in[0].getKind() == Kind::APPLY_CONSTRUCTOR => {
                let mut children = Vec::new();
                for i in 0..r#in[0].getNumChildren() {
                    if r#in[0][i].getType(None).isDatatype() {
                        children.push(nm.mkNode(Kind::DT_SIZE, &r#in[0][i]));
                    }
                }
                let constructor = r#in[0].getOperator();
                let constructorIndex = utils::indexOf(&constructor);
                let dt = utils::datatypeOf(&constructor);
                let c = dt.index(constructorIndex);
                let weight = c.getWeight();
                children.push(nm.mkConstInt(&Rational::from(weight)));
                let res = if children.len() == 1 {
                    children[0].clone()
                } else {
                    nm.mkNode(Kind::ADD, &children)
                };
                return RewriteResponse::new(REWRITE_AGAIN_FULL, res);
            }
            Kind::DT_HEIGHT_BOUND if r#in[0].getKind() == Kind::APPLY_CONSTRUCTOR => {
                let mut children = Vec::new();
                let mut res = Node::null();
                let r = r#in[1].getConst::<Rational>().clone();
                let rmo = &r - &Rational::from(1);
                for i in 0..r#in[0].getNumChildren() {
                    if r#in[0][i].getType(None).isDatatype() {
                        if r.isZero() {
                            res = nm.mkConst(&false);
                            break;
                        }
                        let bound = nm.mkConstInt(&rmo);
                        children.push(nm.mkNode(Kind::DT_HEIGHT_BOUND, (&r#in[0][i], &bound)));
                    }
                }
                if res.isNull() {
                    res = match children.len() {
                        0 => nm.mkConst(&true),
                        1 => children[0].clone(),
                        _ => nm.mkNode(Kind::AND, &children),
                    };
                }
                return RewriteResponse::new(REWRITE_AGAIN_FULL, res);
            }
            Kind::DT_SIZE_BOUND if r#in[0].isConst() => {
                let size = nm.mkNode(Kind::DT_SIZE, &r#in[0]);
                let res = nm.mkNode(Kind::LEQ, (&size, &r#in[1]));
                return RewriteResponse::new(REWRITE_AGAIN_FULL, res);
            }
            Kind::DT_SYGUS_EVAL => {
                let ev = Node::from(&r#in[0]);
                if ev.getKind() == Kind::APPLY_CONSTRUCTOR {
                    let args: Vec<Node> = r#in.begin().skip(1).map(Node::from).collect();
                    let ret = self.sygusToBuiltinEval(&ev, &args);
                    AssertEqual!(r#in.getType(None), ret.getType(None));
                    return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
                }
            }
            Kind::TUPLE_PROJECT => {
                let ret =
                    self.rewriteViaRule(ProofRewriteRule::DT_TUPLE_PROJECT_ELIM, &Node::from(r#in));
                return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
            }
            _ => {}
        }
        if kind == Kind::EQUAL {
            if r#in[0] == r#in[1] {
                return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&true));
            }
            let mut rew = Vec::new();
            if utils::checkClash(&Node::from(&r#in[0]), &Node::from(&r#in[1]), &mut rew, None) {
                return RewriteResponse::new(REWRITE_DONE, nm.mkConst(&false));
            } else if r#in[1] < r#in[0] {
                let ins = nm.mkNode(kind, (&r#in[1], &r#in[0]));
                return RewriteResponse::new(REWRITE_DONE, ins);
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(r#in))
    }

    fn preRewrite(&self, r#in: &TNode) -> RewriteResponse {
        if r#in.getKind() == Kind::APPLY_CONSTRUCTOR {
            let tn = r#in.getType(None);
            if tn.isParametricDatatype()
                && r#in.getOperator().getKind() != Kind::APPLY_TYPE_ASCRIPTION
            {
                let op = r#in.getOperator();
                let opIndex = utils::indexOf(&op);
                let dtc = utils::datatypeOf(&op).index(opIndex);
                let op_new = dtc.getInstantiatedConstructor(&tn);
                let mut children = vec![op_new];
                children.extend(r#in.begin().map(Node::from));
                let inr = self
                    .nodeManager()
                    .mkNode(Kind::APPLY_CONSTRUCTOR, &children);
                return RewriteResponse::new(REWRITE_DONE, inr);
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(r#in))
    }

    fn expandDefinition(&self, n: &Node) -> Node {
        let ret = match n.getKind() {
            Kind::APPLY_SELECTOR => {
                let sharedSel = self.d_opts.borrow().datatypes().dtSharedSelectors;
                Self::expandApplySelector(n, sharedSel)
            }
            Kind::APPLY_UPDATER => self.expandUpdater(n),
            _ => Node::null(),
        };
        if !ret.isNull() && *n != ret {
            ret
        } else {
            Node::null()
        }
    }
}
