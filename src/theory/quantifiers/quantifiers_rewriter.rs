//! Port of src/theory/quantifiers/quantifiers_rewriter.{h,cpp}.
//!
//! Safe-mode quantifier rewriting and named rules. Proofs are produced where
//! cvc5 produces them for the elaboration of macro rewrites: the term
//! conversion steps of `computeRewriteBody` and the solved literals of
//! `getVarElim`.
//! Safe mode excludes extended body rewriting, entailed string/BV elimination,
//! Leibniz elimination, tester-ITE splitting and aggressive/global prenexing
//! (including its marked mkForall helpers). SIMPLE and NONE prenexing remain:
//! bounded finite-model finding sets NONE internally. Tracing is omitted.
//! Trait overrides are grouped together in source order.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fmt;
use std::rc::Rc;

use crate::expr::bound_var_id::BoundVarId;
use crate::expr::bound_var_manager::BoundVarManager;
use crate::expr::elim_shadow_converter::ElimShadowNodeConverter;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_converter::NodeConverter;
use crate::expr::node_manager::NodeManager;
use crate::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use crate::options::options::Options;
use crate::options::quantifiers_options::{
    IteLiftQuantMode, MiniscopeQuantMode, PrenexQuantMode, UserPatMode,
};
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::trust_id::TrustId;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use crate::theory::quantifiers::quant_split::QuantDSplit;
use crate::theory::quantifiers::quant_util::QuantPhaseReq;
use crate::theory::quantifiers::quantifiers_attributes::{QAttributes, QuantAttributes};
use crate::theory::theory_rewriter::*;
use crate::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use crate::util::hash::HashSet;
use crate::{Assert, AssertEqual, Kind, ProofRewriteRule, ProofRule, Rational};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RewriteStep {
    COMPUTE_ELIM_SHADOW,
    COMPUTE_ELIM_SYMBOLS,
    COMPUTE_MINISCOPING,
    COMPUTE_AGGRESSIVE_MINISCOPING,
    COMPUTE_PROCESS_TERMS,
    COMPUTE_PRENEX,
    COMPUTE_VAR_ELIMINATION,
    COMPUTE_DT_VAR_EXPAND,
    COMPUTE_COND_SPLIT,
    COMPUTE_LAST,
}
use RewriteStep::*;

impl fmt::Display for RewriteStep {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if *self == COMPUTE_LAST {
            out.write_str("UnknownRewriteStep")
        } else {
            write!(out, "{self:?}")
        }
    }
}

pub struct QuantifiersRewriter {
    pub base: TheoryRewriter_data,
    d_opts: Rc<RefCell<Options>>,
}

impl QuantifiersRewriter {
    pub fn new(nm: &NodeManager, opts: &Rc<RefCell<Options>>) -> Self {
        let ret = Self {
            base: TheoryRewriter_data::new(nm),
            d_opts: opts.clone(),
        };
        for rule in [
            ProofRewriteRule::EXISTS_ELIM,
            ProofRewriteRule::QUANT_UNUSED_VARS,
            ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW,
            ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX,
            ProofRewriteRule::MACRO_QUANT_PRENEX,
            ProofRewriteRule::MACRO_QUANT_MINISCOPE,
            ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV,
            ProofRewriteRule::MACRO_QUANT_AGG_MINISCOPE,
            ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ,
            ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ,
            ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND,
            ProofRewriteRule::MACRO_QUANT_REWRITE_BODY,
        ] {
            ret.registerProofRewriteRule(rule, TheoryRewriteCtx::PRE_DSL);
        }
        ret
    }

    pub fn isLiteral(n: &Node) -> bool {
        match n.getKind() {
            Kind::NOT => n[0].getKind() != Kind::NOT && Self::isLiteral(&Node::from(&n[0])),
            Kind::OR | Kind::AND | Kind::IMPLIES | Kind::XOR | Kind::ITE => false,
            Kind::EQUAL => !n[0].getType(None).isBoolean(),
            _ => true,
        }
    }

    fn computeArgs(
        args: &[Node],
        activeMap: &mut BTreeMap<Node, bool>,
        n: &Node,
        visited: &mut BTreeMap<Node, bool>,
    ) {
        if visited.insert(n.clone(), true).is_none() {
            if n.getKind() == Kind::BOUND_VARIABLE {
                if args.contains(n) {
                    activeMap.insert(n.clone(), true);
                }
            } else {
                if n.hasOperator() {
                    Self::computeArgs(args, activeMap, &n.getOperator(), visited);
                }
                for nc in n {
                    Self::computeArgs(args, activeMap, &Node::from(nc), visited);
                }
            }
        }
    }

    fn computeArgVec(args: &[Node], activeArgs: &mut Vec<Node>, n: &Node) {
        Assert!(activeArgs.is_empty());
        let mut activeMap = BTreeMap::new();
        Self::computeArgs(args, &mut activeMap, n, &mut BTreeMap::new());
        for v in args {
            if activeMap.remove(v).is_some() {
                activeArgs.push(v.clone());
            }
        }
    }

    fn computeArgVec2(args: &[Node], activeArgs: &mut Vec<Node>, n: &Node, ipl: &Node) {
        Assert!(activeArgs.is_empty());
        let mut activeMap = BTreeMap::new();
        let mut visited = BTreeMap::new();
        Self::computeArgs(args, &mut activeMap, n, &mut visited);
        let varComputePatList = !activeMap.is_empty()
            || ipl.begin().any(|ip| {
                matches!(
                    ip.getKind(),
                    Kind::INST_ADD_TO_POOL | Kind::SKOLEM_ADD_TO_POOL
                )
            });
        if varComputePatList {
            Self::computeArgs(args, &mut activeMap, ipl, &mut visited);
        }
        activeArgs.extend(args.iter().filter(|a| activeMap.contains_key(*a)).cloned());
    }

    fn mergePrenex(q: &Node, checkStd: bool, rmDup: bool) -> Node {
        Assert!(matches!(q.getKind(), Kind::FORALL | Kind::EXISTS));
        let k = q.getKind();
        let mut boundVars = Vec::new();
        let mut body = q.clone();
        let mut combineQuantifiers = false;
        loop {
            for v in &body[0] {
                let v = Node::from(v);
                if !rmDup || !boundVars.contains(&v) {
                    boundVars.push(v);
                } else {
                    combineQuantifiers = true;
                }
            }
            if body.getNumChildren() != 2 || body[1].getKind() != k {
                break;
            }
            if checkStd {
                let mut qa = QAttributes::new();
                QuantAttributes::computeQuantAttributes(&Node::from(&body[1]), &mut qa);
                if !qa.isStandard() {
                    break;
                }
            }
            body = Node::from(&body[1]);
            combineQuantifiers = true;
        }
        if !combineQuantifiers {
            return q.clone();
        }
        let nm = q.getNodeManager();
        let mut children = vec![
            nm.mkNode(Kind::BOUND_VAR_LIST, boundVars),
            Node::from(&body[1]),
        ];
        if body.getNumChildren() == 3 {
            children.push(Node::from(&body[2]));
        }
        nm.mkNode(k, children)
    }

    fn computeProcessTerms(
        &self,
        _q: &Node,
        _args: &[Node],
        body: &Node,
        qa: &QAttributes,
        pg: Option<&TConvProofGenerator>,
    ) -> Node {
        let iteLiftMode = if qa.isStandard() {
            self.d_opts.borrow().quantifiers().iteLiftQuant
        } else {
            IteLiftQuantMode::NONE
        };
        self.computeProcessTerms2(body, &mut BTreeMap::new(), iteLiftMode, pg)
    }

    fn computeProcessTerms2(
        &self,
        body: &Node,
        cache: &mut BTreeMap<Node, Node>,
        iteLiftMode: IteLiftQuantMode,
        pg: Option<&TConvProofGenerator>,
    ) -> Node {
        if let Some(n) = cache.get(body) {
            return n.clone();
        }
        let nm = self.nodeManager();
        let mut changed = false;
        let mut children = Vec::new();
        for bc in body {
            let nn = self.computeProcessTerms2(&Node::from(bc), cache, iteLiftMode, pg);
            changed |= nn != *bc;
            children.push(nn);
        }
        let mut ret = if changed {
            if body.getMetaKind() == metakind::PARAMETERIZED {
                children.insert(0, body.getOperator());
            }
            nm.mkNode(body.getKind(), children)
        } else {
            body.clone()
        };
        let retOrig = ret.clone();
        if ret.getKind() == Kind::EQUAL && iteLiftMode != IteLiftQuantMode::NONE {
            for i in 0..2 {
                if ret[i].getKind() != Kind::ITE {
                    continue;
                }
                let no = Node::from(&ret[1 - i]);
                if no.getKind() != Kind::ITE {
                    let mut doRewrite = iteLiftMode == IteLiftQuantMode::ALL;
                    let mut childrenIte = vec![Node::from(&ret[i][0])];
                    for j in 1..=2 {
                        childrenIte.push(nm.mkNode(Kind::EQUAL, (&no, &ret[i][j])));
                        doRewrite |= no == ret[i][j] || (no.isConst() && ret[i][j].isConst());
                    }
                    if doRewrite {
                        ret = nm.mkNode(Kind::ITE, childrenIte);
                        break;
                    }
                }
            }
        } else if ret.getKind() == Kind::SELECT && ret[0].getKind() == Kind::STORE {
            let mut st = Node::from(&ret[0]);
            let index = Node::from(&ret[1]);
            let mut iconds = Vec::new();
            let mut elements = Vec::new();
            while st.getKind() == Kind::STORE {
                iconds.push(index.eqNode(&st[1]));
                elements.push(Node::from(&st[2]));
                st = Node::from(&st[0]);
            }
            ret = nm.mkNode(Kind::SELECT, (&st, &index));
            for i in (0..iconds.len()).rev() {
                ret = nm.mkNode(Kind::ITE, (&iconds[i], &elements[i], &ret));
            }
        } else if ret.getKind() == Kind::HO_APPLY && !ret.getType(None).isFunction() {
            let fullApp = TheoryUfRewriter::getApplyUfForHoApply(&ret);
            if !fullApp.isNull() {
                ret = fullApp;
            }
        }
        if let Some(pg) = pg
            && retOrig != ret
        {
            pg.addRewriteStep(
                &retOrig,
                &ret,
                None,
                Some(false),
                Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                None,
                None,
            );
        }
        cache.insert(body.clone(), ret.clone());
        ret
    }

    fn computeCondSplit(&self, body: &Node, args: &[Node], qa: &QAttributes) -> Node {
        if !Self::doMiniscopeConj(&self.d_opts.borrow()) || !qa.isStandard() {
            return body.clone();
        }
        let nm = self.nodeManager();
        if body.getKind() == Kind::ITE {
            let mut tmpArgs = args.to_vec();
            if self.hasVarElim(&Node::from(&body[0]), true, &mut tmpArgs)
                || self.hasVarElim(&Node::from(&body[0]), false, &mut tmpArgs)
            {
                let pos = nm.mkNode(Kind::OR, (&body[0].negate(), &body[1]));
                let neg = nm.mkNode(Kind::OR, (&body[0], &body[2]));
                return nm.mkNode(Kind::AND, (&pos, &neg));
            }
        }
        if body.getKind() == Kind::OR {
            let size = body.getNumChildren();
            let mut split_index = None;
            for (i, b) in body.begin().enumerate() {
                if b.getKind() == Kind::AND {
                    let mut vars = Vec::new();
                    let mut subs = Vec::new();
                    let mut tmpArgs = args.to_vec();
                    for bj in b {
                        let pol = bj.getKind() == Kind::NOT;
                        let batom = Node::from(if pol { &bj[0] } else { bj });
                        if self.getVarElimLit(
                            body,
                            &batom,
                            pol,
                            &mut tmpArgs,
                            &mut vars,
                            &mut subs,
                            None,
                        ) {
                            if size == 2 {
                                split_index = Some(i);
                                break;
                            }
                            vars.clear();
                            subs.clear();
                            tmpArgs = args.to_vec();
                        }
                    }
                }
                if split_index.is_some() {
                    break;
                }
            }
            if let Some(index) = split_index {
                let mut splitChildren = Vec::new();
                if index != 0 {
                    splitChildren.push(Node::from(&body[index]));
                    splitChildren.extend(
                        body.begin()
                            .enumerate()
                            .filter(|(i, _)| *i != index)
                            .map(|(_, c)| Node::from(c)),
                    );
                    return nm.mkNode(Kind::OR, splitChildren);
                }
                let mut children: Vec<Node> = body.begin().map(Node::from).collect();
                for bci in &body[index] {
                    children[index] = Node::from(bci);
                    splitChildren.push(nm.mkNode(Kind::OR, &children));
                }
                return nm.mkNode(Kind::AND, splitChildren);
            }
        }
        body.clone()
    }

    pub fn isVarElim(v: &Node, s: &Node) -> bool {
        Assert!(v.getKind() == Kind::BOUND_VARIABLE);
        !expr::hasSubterm(s, v, None) && s.getType(None) == v.getType(None)
    }

    pub fn isSafeSubsTerm(body: &Node, s: &Node) -> bool {
        let mut fvs = HashSet::default();
        expr::getFreeVariables(s, &mut fvs);
        !expr::hasBoundVar_fvs(body, &fvs)
    }

    pub fn getVarElimEq(
        &self,
        lit: &Node,
        args: &[Node],
        var: &mut Node,
        cdp: Option<&CDProof>,
    ) -> Node {
        Assert!(lit.getKind() == Kind::EQUAL);
        let tt = lit[0].getType(None);
        if tt.isRealOrInt() {
            self.getVarElimEqReal(lit, args, var, cdp)
        } else if tt.isBitVector() {
            self.getVarElimEqBv(lit, args, var, cdp)
        } else {
            Node::null()
        }
    }

    pub fn getVarElimEqReal(
        &self,
        lit: &Node,
        args: &[Node],
        var: &mut Node,
        cdp: Option<&CDProof>,
    ) -> Node {
        let mut msum = BTreeMap::new();
        if ArithMSum::getMonomialSumLit(lit, &mut msum) {
            for v in msum.keys() {
                if !v.isNull() && args.contains(v) {
                    let mut veq_c = Node::null();
                    let mut val = Node::null();
                    let ires = ArithMSum::isolate(v, &msum, &mut veq_c, &mut val, Kind::EQUAL);
                    if ires != 0 && veq_c.isNull() && Self::isVarElim(v, &val) {
                        *var = v.clone();
                        if let Some(cdp) = cdp {
                            let eq = var.eqNode(&val);
                            let eqslv = lit.eqNode(&eq);
                            cdp.addTrustedStep(
                                &eqslv,
                                TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                                &[],
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                        }
                        return val;
                    }
                }
            }
        }
        Node::null()
    }

    pub fn getVarElimEqBv(
        &self,
        lit: &Node,
        args: &[Node],
        var: &mut Node,
        cdp: Option<&CDProof>,
    ) -> Node {
        Assert!(lit.getKind() == Kind::EQUAL);
        let mut disallowedKinds = HashSet::default();
        disallowedKinds.insert(Kind::BITVECTOR_CONCAT);
        let mut active_args = Vec::new();
        Self::computeArgVec(args, &mut active_args, lit);
        for cvar in &active_args {
            let slv = TheoryBoolRewriter::getBvInvertSolve(
                self.nodeManager(),
                lit,
                cvar,
                &mut disallowedKinds,
                None,
            );
            if !slv.isNull() && Self::isVarElim(cvar, &slv) {
                *var = cvar.clone();
                // If we require a proof...
                if let Some(cdp) = cdp {
                    let eq = var.eqNode(&slv);
                    let eqslv = lit.eqNode(&eq);
                    // usually just arith poly norm, e.g. if
                    //   (= (bvadd x s) t) = (= x (bvsub t s))
                    let mut rx = Rational::from(0);
                    let mut ry = Rational::from(0);
                    if PolyNorm::isArithPolyNormRel(lit, &eq, &mut rx, &mut ry) {
                        // will elaborate with BV_POLY_NORM_EQ
                        cdp.addTrustedStep(
                            &eqslv,
                            TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                            &[],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    } else {
                        // Otherwise we add (= (= t s) (= x r)) = true as a
                        // step with MACRO_BOOL_BV_INVERT_SOLVE. This ensures
                        // that further elaboration can replay the proof,
                        // knowing which variable we solved for. This is used
                        // if arith poly norm does not suffice, e.g.
                        // (= t (bvxor x s)) = (= x (bvxor t s)).
                        let truen = self.nodeManager().mkConst(&true);
                        let eqslvti = eqslv.eqNode(&truen);
                        // use trusted step, will elaborate
                        cdp.addTrustedStep(
                            &eqslvti,
                            TrustId::MACRO_THEORY_REWRITE_RCONS,
                            &[],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        cdp.addStep(
                            &eqslv,
                            ProofRule::TRUE_ELIM,
                            &[eqslvti],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                }
                return slv;
            }
        }
        Node::null()
    }

    #[allow(clippy::too_many_arguments)]
    pub fn getVarElimLit(
        &self,
        body: &Node,
        lit: &Node,
        pol: bool,
        args: &mut Vec<Node>,
        vars: &mut Vec<Node>,
        subs: &mut Vec<Node>,
        cdp: Option<&CDProof>,
    ) -> bool {
        Assert!(lit.getKind() != Kind::NOT);
        if !self.d_opts.borrow().quantifiers().varElimQuant {
            return false;
        }
        if lit.getKind() == Kind::EQUAL && (pol || lit[0].getType(None).isBoolean()) {
            let mut solvedVar = Node::null();
            let mut solvedSubs = Node::null();
            for i in 0..2 {
                let mut tpol = pol;
                let mut v_slv = Node::from(&lit[i]);
                if v_slv.getKind() == Kind::NOT {
                    v_slv = Node::from(&v_slv[0]);
                    tpol = !tpol;
                }
                if !solvedVar.isNull() && v_slv > solvedVar {
                    break;
                }
                if args.contains(&v_slv) && Self::isVarElim(&v_slv, &Node::from(&lit[1 - i])) {
                    solvedVar = v_slv;
                    solvedSubs = Node::from(&lit[1 - i]);
                    if !tpol {
                        Assert!(solvedSubs.getType(None).isBoolean());
                        solvedSubs = solvedSubs.negate();
                    }
                }
            }
            if !solvedVar.isNull() && Self::isSafeSubsTerm(body, &solvedSubs) {
                if let Some(cdp) = cdp {
                    let eq = solvedVar.eqNode(&solvedSubs);
                    let litn = if pol { lit.clone() } else { lit.notNode() };
                    let eqslv = litn.eqNode(&eq);
                    cdp.addTrustedStep(
                        &eqslv,
                        TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                        &[],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
                args.remove(args.iter().position(|a| *a == solvedVar).unwrap());
                vars.push(solvedVar);
                subs.push(solvedSubs);
                return true;
            }
        }
        if lit.getKind() == Kind::BOUND_VARIABLE
            && let Some(i) = args.iter().position(|a| a == lit)
        {
            let c = self.nodeManager().mkConst(&pol);
            if let Some(cdp) = cdp {
                // x = (x=true) or (not x) = (x = false)
                let eq = lit.eqNode(&c);
                let litn = if pol { lit.clone() } else { lit.notNode() };
                let eqslv = litn.eqNode(&eq);
                cdp.addTrustedStep(
                    &eqslv,
                    TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE,
                    &[],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            vars.push(lit.clone());
            subs.push(c);
            args.remove(i);
            return true;
        }
        if lit.getKind() == Kind::EQUAL && pol {
            let mut var = Node::null();
            let slv = self.getVarElimEq(lit, args, &mut var, cdp);
            if !slv.isNull() && Self::isSafeSubsTerm(body, &slv) {
                Assert!(!var.isNull());
                Assert!(!expr::hasSubterm(&slv, &var, None));
                AssertEqual!(slv.getType(None), var.getType(None));
                args.remove(args.iter().position(|a| *a == var).unwrap());
                vars.push(var);
                subs.push(slv);
                return true;
            }
        }
        false
    }

    pub fn getVarElim(
        &self,
        body: &Node,
        args: &mut Vec<Node>,
        vars: &mut Vec<Node>,
        subs: &mut Vec<Node>,
        lits: &mut Vec<Node>,
        cdp: Option<&CDProof>,
    ) -> bool {
        self.getVarElimInternal(body, body, false, args, vars, subs, lits, cdp)
    }

    #[allow(clippy::too_many_arguments)]
    fn getVarElimInternal(
        &self,
        body: &Node,
        n: &Node,
        mut pol: bool,
        args: &mut Vec<Node>,
        vars: &mut Vec<Node>,
        subs: &mut Vec<Node>,
        lits: &mut Vec<Node>,
        cdp: Option<&CDProof>,
    ) -> bool {
        let mut n = n.clone();
        while n.getKind() == Kind::NOT {
            n = Node::from(&n[0]);
            pol = !pol;
        }
        let nk = n.getKind();
        if (nk == Kind::AND && pol) || (nk == Kind::OR && !pol) {
            for cn in &n {
                if self.getVarElimInternal(body, &Node::from(cn), pol, args, vars, subs, lits, cdp)
                {
                    return true;
                }
            }
            return false;
        }
        if self.getVarElimLit(body, &n, pol, args, vars, subs, cdp) {
            lits.push(if pol { n } else { n.notNode() });
            return true;
        }
        false
    }

    pub fn hasVarElim(&self, n: &Node, pol: bool, args: &mut Vec<Node>) -> bool {
        self.getVarElimInternal(
            n,
            n,
            pol,
            args,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            None,
        )
    }

    pub fn getVarElimIneq(&self, body: &Node, args: &mut Vec<Node>, qa: &QAttributes) -> Node {
        let mut num_bounds: BTreeMap<Node, BTreeMap<i32, BTreeMap<Node, bool>>> = BTreeMap::new();
        let mut ineligVars = HashSet::default();
        let lits = if body.getKind() == Kind::OR {
            body.begin().map(Node::from).collect()
        } else {
            vec![body.clone()]
        };
        for l in &lits {
            let pol = l.getKind() == Kind::NOT;
            let lit = if pol { Node::from(&l[0]) } else { l.clone() };
            let mut msum = BTreeMap::new();
            let canSolve = lit.getKind() == Kind::GEQ
                || (lit.getKind() == Kind::EQUAL && lit[0].getType(None).isRealOrInt() && !pol);
            if !canSolve || !ArithMSum::getMonomialSumLit(&lit, &mut msum) {
                expr::getFreeVariables(&lit, &mut ineligVars);
                continue;
            }
            for m in msum.keys() {
                if m.isNull() || ineligVars.contains(m) {
                    continue;
                }
                if args.contains(m) {
                    let mut veq_c = Node::null();
                    let mut val = Node::null();
                    let ires = ArithMSum::isolate(m, &msum, &mut veq_c, &mut val, lit.getKind());
                    if ires != 0 && veq_c.isNull() {
                        let index = if lit.getKind() == Kind::GEQ {
                            if pol != (ires == 1) { 1 } else { -1 }
                        } else {
                            0
                        };
                        num_bounds
                            .entry(m.clone())
                            .or_default()
                            .entry(index)
                            .or_default()
                            .insert(lit.clone(), pol);
                    } else {
                        num_bounds.remove(m);
                        ineligVars.insert(m.clone());
                    }
                } else {
                    expr::getFreeVariables(m, &mut ineligVars);
                }
            }
        }
        if !qa.d_ipl.isNull() {
            expr::getFreeVariables(&qa.d_ipl, &mut ineligVars);
        }
        let mut variable = None;
        for (v, nb) in &num_bounds {
            if ineligVars.contains(v) {
                continue;
            }
            if !nb.contains_key(&1) {
                variable = Some((v.clone(), -1));
                break;
            }
            if !nb.contains_key(&-1) {
                variable = Some((v.clone(), 1));
                break;
            }
        }
        let Some((v, direction)) = variable else {
            return Node::null();
        };
        let nbv = num_bounds.get_mut(&v).unwrap();
        let mut boundLits = HashSet::default();
        for index in [direction, 0] {
            boundLits.extend(nbv.entry(index).or_default().keys().cloned());
        }
        args.remove(args.iter().position(|a| *a == v).unwrap());
        let remLits: Vec<Node> = lits
            .into_iter()
            .filter(|l| {
                !boundLits.contains(&if l.getKind() == Kind::NOT {
                    Node::from(&l[0])
                } else {
                    l.clone()
                })
            })
            .collect();
        self.nodeManager().mkOr(&remLits)
    }

    fn computeVarElimination(
        &self,
        body: &Node,
        args: &mut Vec<Node>,
        qa: &mut QAttributes,
    ) -> Node {
        if !self.d_opts.borrow().quantifiers().varElimQuant
            && !self.d_opts.borrow().quantifiers().varIneqElimQuant
        {
            return body.clone();
        }
        let mut vars = Vec::new();
        let mut subs = Vec::new();
        if self.d_opts.borrow().quantifiers().varElimQuant {
            self.getVarElim(body, args, &mut vars, &mut subs, &mut Vec::new(), None);
        }
        if vars.is_empty() && self.d_opts.borrow().quantifiers().varIneqElimQuant {
            let vibBody = self.getVarElimIneq(body, args, qa);
            if !vibBody.isNull() {
                return vibBody;
            }
        }
        if vars.is_empty() {
            return body.clone();
        }
        Assert!(vars.len() == subs.len());
        body.substitute_iter(&vars, &subs, None)
    }

    pub fn computeDtVarExpand(nm: &NodeManager, q: &Node, index: &mut usize) -> Node {
        let lits = if q[1].getKind() == Kind::OR {
            q[1].begin().map(Node::from).collect()
        } else {
            vec![Node::from(&q[1])]
        };
        for lit in lits {
            if lit.getKind() == Kind::NOT
                && lit[0].getKind() == Kind::APPLY_TESTER
                && lit[0][0].getKind() == Kind::BOUND_VARIABLE
            {
                for (i, v) in q[0].begin().enumerate() {
                    if *v == lit[0][0] {
                        *index = i;
                        return QuantDSplit::split(nm, q, i);
                    }
                }
            }
        }
        q.clone()
    }

    // Safe callers always pass prenexAgg=false, so the negative-variable output
    // and the aggressive ITE/equality expansion are omitted.
    pub fn computePrenex(&self, q: &Node, body: &Node, args: &mut Vec<Node>, pol: bool) -> Node {
        if !expr::hasClosure(body) {
            return body.clone();
        }
        let nm = self.nodeManager();
        let k = body.getKind();
        if k == Kind::FORALL {
            if pol
                && (self.d_opts.borrow().quantifiers().prenexQuantUser
                    || !QuantAttributes::hasPattern(body))
            {
                let mut terms = Vec::new();
                let mut subs = Vec::new();
                let bvm = nm.getBoundVarManager();
                let senc = SubtypeElimNodeConverter::new(nm);
                for v in &body[0] {
                    let v = Node::from(v);
                    terms.push(v.clone());
                    let vt = v.getType(None);
                    let vv = if !q.isNull() {
                        let mut index = 0;
                        loop {
                            let ii = nm.mkConstInt(&Rational::from(index as u64));
                            let cacheVal = nm.mkNode(Kind::SEXPR, (q, body, &v, &ii));
                            let cacheVal = senc.convert(&cacheVal, None);
                            let vv = bvm.mkBoundVar(BoundVarId::QUANT_REW_PRENEX, &cacheVal, &vt);
                            index += 1;
                            if !args.contains(&vv) {
                                break vv;
                            }
                        }
                    } else {
                        NodeManager::mkBoundVar_type(&vt)
                    };
                    subs.push(vv);
                }
                args.extend(subs.iter().cloned());
                return body[1].substitute_iter(&terms, &subs, None);
            }
        } else if body.getType(None).isBoolean() {
            Assert!(k != Kind::EXISTS);
            let mut childrenChanged = false;
            let mut newChildren = Vec::new();
            for (i, bc) in body.begin().enumerate() {
                let mut newHasPol = false;
                let mut newPol = false;
                QuantPhaseReq::getPolarity(body, i, true, pol, &mut newHasPol, &mut newPol);
                let n = if newHasPol {
                    self.computePrenex(q, &Node::from(bc), args, newPol)
                } else {
                    Node::from(bc)
                };
                childrenChanged |= n != *bc;
                newChildren.push(n);
            }
            if childrenChanged {
                if k == Kind::NOT && newChildren[0].getKind() == Kind::NOT {
                    return Node::from(&newChildren[0][0]);
                }
                return nm.mkNode(k, newChildren);
            }
        }
        body.clone()
    }

    pub fn computeSplit(&self, args: &[Node], body: &Node) -> Node {
        Assert!(body.getKind() == Kind::OR);
        let mut eqc_count = 0;
        let mut eqc_active = 0;
        let mut var_to_eqc = BTreeMap::new();
        let mut eqc_to_var: BTreeMap<usize, Vec<Node>> = BTreeMap::new();
        let mut eqc_to_lit: BTreeMap<usize, Vec<Node>> = BTreeMap::new();
        let mut lits = Vec::new();
        for n in body {
            let n = Node::from(n);
            let mut lit_args = Vec::new();
            Self::computeArgVec(args, &mut lit_args, &n);
            if lit_args.is_empty() {
                lits.push(n);
                continue;
            }
            let mut eqcs = Vec::new();
            let mut lit_new_args = Vec::new();
            for v in lit_args {
                if let Some(eqc) = var_to_eqc.get(&v) {
                    if !eqcs.contains(eqc) {
                        eqcs.push(*eqc);
                    }
                } else {
                    lit_new_args.push(v);
                }
            }
            if eqcs.is_empty() {
                eqcs.push(eqc_count);
                eqc_count += 1;
                eqc_active += 1;
            }
            let eqcz = eqcs[0];
            for eqc in &eqcs[1..] {
                for v in eqc_to_var.remove(eqc).unwrap_or_default() {
                    var_to_eqc.insert(v.clone(), eqcz);
                    eqc_to_var.entry(eqcz).or_default().push(v);
                }
                let moved = eqc_to_lit.remove(eqc).unwrap_or_default();
                eqc_to_lit.entry(eqcz).or_default().extend(moved);
                eqc_active -= 1;
            }
            for v in lit_new_args {
                var_to_eqc.insert(v.clone(), eqcz);
                eqc_to_var.entry(eqcz).or_default().push(v);
            }
            eqc_to_lit.entry(eqcz).or_default().push(n);
        }
        if eqc_active > 1 || !lits.is_empty() || var_to_eqc.len() != args.len() {
            let nm = self.nodeManager();
            for (eqc, ls) in &eqc_to_lit {
                let evars = &eqc_to_var[eqc];
                let ovars: Vec<Node> = args.iter().filter(|v| evars.contains(v)).cloned().collect();
                let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, ovars);
                let bd = if ls.len() == 1 {
                    ls[0].clone()
                } else {
                    nm.mkNode(Kind::OR, ls)
                };
                lits.push(nm.mkNode(Kind::FORALL, (&bvl, &bd)));
            }
            Assert!(!lits.is_empty());
            return nm.mkOr(&lits);
        }
        Node::null()
    }

    pub fn mkForAll(&self, args: &[Node], body: &Node, qa: &QAttributes) -> Node {
        if args.is_empty() {
            return body.clone();
        }
        let nm = self.nodeManager();
        let mut children = vec![nm.mkNode(Kind::BOUND_VAR_LIST, args), body.clone()];
        if !qa.d_ipl.isNull() {
            children.push(qa.d_ipl.clone());
        }
        nm.mkNode(Kind::FORALL, children)
    }

    pub fn computeMiniscoping(
        &self,
        q: &Node,
        qa: &QAttributes,
        miniscopeConj: bool,
        miniscopeFv: bool,
    ) -> Node {
        let nm = self.nodeManager();
        let args: Vec<Node> = q[0].begin().map(Node::from).collect();
        let body = Node::from(&q[1]);
        let k = body.getKind();
        if k == Kind::AND || k == Kind::ITE {
            let doRewrite =
                miniscopeConj && (k != Kind::ITE || !expr::hasSubterm_nodes(&body[0], &args, None));
            if doRewrite {
                let bvm = nm.getBoundVarManager();
                let mut children = Vec::new();
                let mut argsc = Vec::new();
                let senc = SubtypeElimNodeConverter::new(nm);
                for (i, b) in body.begin().enumerate() {
                    if argsc.is_empty() {
                        for v in &q[0] {
                            let vt = v.getType(None);
                            let cacheVal = BoundVarManager::getCacheValue_pair_index(q, v, i);
                            let cacheVal = senc.convert(&cacheVal, None);
                            argsc.push(bvm.mkBoundVar(
                                BoundVarId::QUANT_REW_MINISCOPE,
                                &cacheVal,
                                &vt,
                            ));
                        }
                    }
                    let bodyc = b.substitute_iter(&args, &argsc, None);
                    if bodyc == *b {
                        children.push(Node::from(b));
                    } else {
                        let cbvl = nm.mkNode(Kind::BOUND_VAR_LIST, &argsc);
                        children.push(nm.mkNode(Kind::FORALL, (&cbvl, &bodyc)));
                        argsc.clear();
                    }
                }
                return nm.mkNode(k, children);
            }
        } else if k == Kind::OR && miniscopeFv {
            let ret = self.computeSplit(&args, &body);
            if !ret.isNull() {
                return ret;
            }
        } else if k == Kind::NOT {
            Assert!(Self::isLiteral(&Node::from(&body[0])));
        }
        let mut activeArgs = Vec::new();
        Self::computeArgVec2(&args, &mut activeArgs, &body, &qa.d_ipl);
        self.mkForAll(&activeArgs, &body, qa)
    }

    /// Computes one step of aggressive miniscoping of the quantified formula with
    /// variables args and body, where body is a disjunction. If this returns
    /// true, then args is partitioned into qvsh, qvl1 and qvl2, and the
    /// disjuncts of body are partitioned into qlitsh, qlit1 and qlit2, where
    /// qvl1 and qlit1 are non-empty, the disjuncts in qlit1 have no free
    /// variable in qvl2, the disjuncts in qlit2 have no free variable in qvl1,
    /// the disjuncts in qlitsh have no free variable in qvl1 or qvl2, and qlit2
    /// is empty iff qvl2 is empty. Aggressive miniscoping then returns
    ///   (forall qvsh (or qlitsh M1 M2))
    /// where M1 (resp. M2) is the result of aggressive miniscoping on
    /// (forall qvl1 (or qlit1)) (resp. (forall qvl2 (or qlit2))), and M2 is
    /// omitted if qlit2 is empty, and the outer quantifier is omitted if qvsh
    /// is empty. All output vectors should be empty when this method is called.
    #[allow(clippy::too_many_arguments)]
    pub fn getAggressiveMiniscopeSplit(
        &self,
        args: &[Node],
        body: &Node,
        qvsh: &mut Vec<Node>,
        qlitsh: &mut Vec<Node>,
        qvl1: &mut Vec<Node>,
        qlit1: &mut Vec<Node>,
        qvl2: &mut Vec<Node>,
        qlit2: &mut Vec<Node>,
    ) -> bool {
        let mut varLits: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut litVars: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        if body.getKind() == Kind::OR {
            for bc in body {
                let bc = Node::from(bc);
                let mut activeArgs = Vec::new();
                Self::computeArgVec(args, &mut activeArgs, &bc);
                for v in &activeArgs {
                    varLits.entry(v.clone()).or_default().push(bc.clone());
                }
                litVars.entry(bc).or_default().splice(0..0, activeArgs);
            }
            let mut bestVar = Node::null();
            for (v, ls) in &varLits {
                if bestVar.isNull() || varLits[&bestVar].len() > ls.len() {
                    bestVar = v.clone();
                }
            }
            if !bestVar.isNull() && varLits[&bestVar].len() < body.getNumChildren() {
                qlit1.splice(0..0, varLits[&bestVar].iter().cloned());
                let qlitt: Vec<Node> = body
                    .begin()
                    .map(Node::from)
                    .filter(|l| !qlit1.contains(l))
                    .collect();
                for v in args {
                    let mut found1 = false;
                    let mut found2 = false;
                    for l in varLits.entry(v.clone()).or_default().iter() {
                        if !found1 && qlit1.contains(l) {
                            found1 = true;
                        } else if !found2 && qlitt.contains(l) {
                            found2 = true;
                        }
                        if found1 && found2 {
                            break;
                        }
                    }
                    if found1 {
                        if found2 {
                            qvsh.push(v.clone());
                        } else {
                            qvl1.push(v.clone());
                        }
                    } else {
                        Assert!(found2);
                        qvl2.push(v.clone());
                    }
                }
                Assert!(!qvl1.is_empty());
                for l in qlitt {
                    if litVars[&l].iter().any(|v| qvl2.contains(v)) {
                        qlit2.push(l);
                    } else {
                        qlitsh.push(l);
                    }
                }
                return true;
            }
        }
        false
    }

    /// Compute aggressive miniscoping of the quantified formula with variables
    /// args and body.
    pub fn computeAggressiveMiniscoping(&self, args: &[Node], body: &Node) -> Node {
        let (mut qvsh, mut qlitsh, mut qvl1, mut qlit1, mut qvl2, mut qlit2) = (
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        if self.getAggressiveMiniscopeSplit(
            args,
            body,
            &mut qvsh,
            &mut qlitsh,
            &mut qvl1,
            &mut qlit1,
            &mut qvl2,
            &mut qlit2,
        ) {
            let nm = self.nodeManager();
            let mut n1 = if qlit1.len() == 1 {
                qlit1[0].clone()
            } else {
                nm.mkNode(Kind::OR, qlit1)
            };
            n1 = self.computeAggressiveMiniscoping(&qvl1, &n1);
            qlitsh.push(n1);
            if !qlit2.is_empty() {
                let mut n2 = if qlit2.len() == 1 {
                    qlit2[0].clone()
                } else {
                    nm.mkNode(Kind::OR, qlit2)
                };
                n2 = self.computeAggressiveMiniscoping(&qvl2, &n2);
                qlitsh.push(n2);
            }
            let mut n = nm.mkNode(Kind::OR, qlitsh);
            if !qvsh.is_empty() {
                let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, qvsh);
                n = nm.mkNode(Kind::FORALL, (&bvl, &n));
            }
            return n;
        }
        self.mkForAll(args, body, &QAttributes::new())
    }

    pub fn isStandard(q: &Node, opts: &Options) -> bool {
        let mut qa = QAttributes::new();
        QuantAttributes::computeQuantAttributes(q, &mut qa);
        Self::isStandard_qa(&qa, opts)
    }

    pub fn isStandard_qa(qa: &QAttributes, opts: &Options) -> bool {
        qa.isStandard()
            && !(qa.d_hasPattern && opts.quantifiers().userPatternsQuant == UserPatMode::STRICT)
    }

    pub fn computeRewriteBody(&self, n: &Node, pg: Option<&TConvProofGenerator>) -> Node {
        Assert!(n.getKind() == Kind::FORALL);
        let mut qa = QAttributes::new();
        QuantAttributes::computeQuantAttributes(n, &mut qa);
        let args: Vec<Node> = n[0].begin().map(Node::from).collect();
        let body = self.computeProcessTerms(n, &args, &Node::from(&n[1]), &qa, pg);
        if body == n[1] {
            return n.clone();
        }
        let mut children: Vec<Node> = n.begin().map(Node::from).collect();
        children[1] = body;
        self.nodeManager().mkNode(Kind::FORALL, children)
    }

    fn doOperation(&self, q: &Node, computeOption: RewriteStep, qa: &QAttributes) -> bool {
        let opts = self.d_opts.borrow();
        let is_strict_trigger =
            qa.d_hasPattern && opts.quantifiers().userPatternsQuant == UserPatMode::STRICT;
        let is_std = Self::isStandard_qa(qa, &opts);
        match computeOption {
            COMPUTE_ELIM_SHADOW | COMPUTE_ELIM_SYMBOLS => true,
            COMPUTE_MINISCOPING | COMPUTE_AGGRESSIVE_MINISCOPING => {
                if !expr::hasBoundVar(&q[1]) {
                    return qa.isStandard();
                }
                if !is_std || (!opts.quantifiers().miniscopeQuantUser && qa.d_hasPattern) {
                    return false;
                }
                computeOption != COMPUTE_AGGRESSIVE_MINISCOPING
                    || opts.quantifiers().miniscopeQuant == MiniscopeQuantMode::AGG
            }
            COMPUTE_PROCESS_TERMS => true,
            COMPUTE_COND_SPLIT => !is_strict_trigger,
            COMPUTE_PRENEX => {
                (opts.quantifiers().prenexQuantUser || !qa.d_hasPattern)
                    && !qa.d_hasPool
                    && opts.quantifiers().prenexQuant != PrenexQuantMode::NONE
                    && opts.quantifiers().miniscopeQuant != MiniscopeQuantMode::AGG
                    && is_std
            }
            COMPUTE_VAR_ELIMINATION => {
                opts.quantifiers().varElimQuant && is_std && !is_strict_trigger
            }
            COMPUTE_DT_VAR_EXPAND => is_std && !is_strict_trigger,
            COMPUTE_LAST => false,
        }
    }

    fn computeOperation(&self, f: &Node, computeOption: RewriteStep, qa: &mut QAttributes) -> Node {
        if computeOption == COMPUTE_ELIM_SHADOW {
            let qr = self.rewriteViaRule(ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW, f);
            return if qr.isNull() { f.clone() } else { qr };
        }
        if computeOption == COMPUTE_MINISCOPING {
            let opts = self.d_opts.borrow();
            return self.computeMiniscoping(
                f,
                qa,
                Self::doMiniscopeConj(&opts),
                Self::doMiniscopeFv(&opts),
            );
        }
        let mut args: Vec<Node> = f[0].begin().map(Node::from).collect();
        let mut n = Node::from(&f[1]);
        match computeOption {
            COMPUTE_ELIM_SYMBOLS => {
                n = TheoryBoolRewriter::computeNnfNorm(self.nodeManager(), &n, None)
            }
            COMPUTE_AGGRESSIVE_MINISCOPING => return self.computeAggressiveMiniscoping(&args, &n),
            COMPUTE_PROCESS_TERMS => n = self.computeProcessTerms(f, &args, &n, qa, None),
            COMPUTE_COND_SPLIT => n = self.computeCondSplit(&n, &args, qa),
            COMPUTE_PRENEX => {
                let mut argsSet = Vec::new();
                n = self.computePrenex(f, &n, &mut argsSet, true);
                args.extend(argsSet);
            }
            COMPUTE_VAR_ELIMINATION => n = self.computeVarElimination(&n, &mut args, qa),
            COMPUTE_DT_VAR_EXPAND => {
                return Self::computeDtVarExpand(self.nodeManager(), f, &mut 0);
            }
            _ => {}
        }
        if args.len() == f[0].getNumChildren() {
            return if f[1] == n {
                f.clone()
            } else {
                self.mkForAll(&args, &n, qa)
            };
        }
        if args.is_empty() {
            return n;
        }
        // If the body still needs a quantifier, keep its user patterns intact.
        // Substituting into a pattern can make it unusable, e.g. replacing y by
        // x - 1 in the multi-trigger {f(x), f(y)}.
        if computeOption == COMPUTE_VAR_ELIMINATION
            && qa.d_hasPattern
            && self.d_opts.borrow().quantifiers().userPatternsQuant != UserPatMode::IGNORE
            && expr::hasSubterm_nodes(&n, &args, None)
        {
            let remaining: HashSet<Node> = args.iter().cloned().collect();
            for v in &f[0] {
                if !remaining.contains(&*v) && expr::hasSubterm(&qa.d_ipl, v, None) {
                    // Retry only with variables absent from the entire annotation,
                    // including :no-pattern, as in getVarElimIneq.
                    let mut ineligVars = HashSet::default();
                    expr::getFreeVariables(&qa.d_ipl, &mut ineligVars);
                    let mut candidates: Vec<Node> = args
                        .iter()
                        .filter(|a| !ineligVars.contains(*a))
                        .cloned()
                        .collect();
                    if candidates.is_empty() {
                        return f.clone();
                    }
                    n = self.computeVarElimination(&Node::from(&f[1]), &mut candidates, qa);
                    if n == f[1] {
                        return f.clone();
                    }
                    args.clear();
                    let fvars: Vec<Node> = f[0].begin().map(Node::from).collect();
                    Self::computeArgVec2(&fvars, &mut args, &n, &qa.d_ipl);
                    break;
                }
            }
            return self.mkForAll(&args, &n, qa);
        }
        let empty = QAttributes::new();
        self.mkForAll(&args, &n, &empty)
    }

    fn doMiniscopeConj(opts: &Options) -> bool {
        matches!(
            opts.quantifiers().miniscopeQuant,
            MiniscopeQuantMode::CONJ_AND_FV | MiniscopeQuantMode::CONJ | MiniscopeQuantMode::AGG
        )
    }
    fn doMiniscopeFv(opts: &Options) -> bool {
        matches!(
            opts.quantifiers().miniscopeQuant,
            MiniscopeQuantMode::CONJ_AND_FV | MiniscopeQuantMode::FV | MiniscopeQuantMode::AGG
        )
    }
}

impl TheoryRewriter for QuantifiersRewriter {
    fn TheoryRewriter_data(&self) -> &TheoryRewriter_data {
        &self.base
    }

    fn rewriteViaRule(&self, id: ProofRewriteRule, n: &Node) -> Node {
        let nm = self.nodeManager();
        match id {
            ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW if n.isClosure() => {
                let ns = ElimShadowNodeConverter::eliminateShadow(n);
                if ns != *n {
                    return ns;
                }
            }
            ProofRewriteRule::EXISTS_ELIM if n.getKind() == Kind::EXISTS => {
                let mut children = vec![Node::from(&n[0]), n[1].notNode()];
                if n.getNumChildren() == 3 {
                    children.push(Node::from(&n[2]));
                }
                return nm.mkNode(Kind::NOT, nm.mkNode(Kind::FORALL, children));
            }
            ProofRewriteRule::QUANT_UNUSED_VARS if n.isClosure() => {
                let vars: Vec<Node> = n[0].begin().map(Node::from).collect();
                let mut activeVars = Vec::new();
                Self::computeArgVec(&vars, &mut activeVars, &Node::from(&n[1]));
                if activeVars.len() < vars.len() {
                    if activeVars.is_empty() {
                        return Node::from(&n[1]);
                    }
                    return nm.mkNode(
                        n.getKind(),
                        (&nm.mkNode(Kind::BOUND_VAR_LIST, activeVars), &n[1]),
                    );
                }
            }
            ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX | ProofRewriteRule::QUANT_MERGE_PRENEX
                if n.isClosure() =>
            {
                let mut nq = n.clone();
                // The non-macro version drops the instantiation attributes of the outer
                // quantified formula, which is required for proving prenexing of
                // quantified formulas with attributes, see MACRO_QUANT_PRENEX.
                if id == ProofRewriteRule::QUANT_MERGE_PRENEX && n.getNumChildren() == 3 {
                    nq = nm.mkNode(n.getKind(), (&n[0], &n[1]));
                }
                let q =
                    Self::mergePrenex(&nq, false, id == ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX);
                if q != nq {
                    return q;
                }
            }
            ProofRewriteRule::MACRO_QUANT_PRENEX if n.getKind() == Kind::FORALL => {
                let mut args = Vec::new();
                let nn = self.computePrenex(n, &Node::from(&n[1]), &mut args, true);
                if !args.is_empty() {
                    let mut qargs: Vec<Node> = n[0].begin().map(Node::from).collect();
                    qargs.extend(args);
                    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, qargs);
                    return nm.mkNode(Kind::FORALL, (&bvl, &nn));
                }
            }
            ProofRewriteRule::MACRO_QUANT_MINISCOPE
                if n.getKind() == Kind::FORALL
                    && matches!(n[1].getKind(), Kind::AND | Kind::ITE) =>
            {
                let args: Vec<Node> = n[0].begin().map(Node::from).collect();
                if n[1].getKind() == Kind::ITE && expr::hasSubterm_nodes(&n[1][0], &args, None) {
                    return Node::null();
                }
                let mut qa = QAttributes::new();
                QuantAttributes::computeQuantAttributes(n, &mut qa);
                let nret = self.computeMiniscoping(n, &qa, true, false);
                if nret != *n {
                    return nret;
                }
            }
            ProofRewriteRule::QUANT_MINISCOPE_AND
                if n.getKind() == Kind::FORALL && n[1].getKind() == Kind::AND =>
            {
                let conj: Vec<Node> = n[1]
                    .begin()
                    .map(|nc| nm.mkNode(Kind::FORALL, (&n[0], nc)))
                    .collect();
                return nm.mkAnd(&conj);
            }
            ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV
                if n.getKind() == Kind::FORALL && n[1].getKind() == Kind::OR =>
            {
                let mut qa = QAttributes::new();
                QuantAttributes::computeQuantAttributes(n, &mut qa);
                let vars: Vec<Node> = n[0].begin().map(Node::from).collect();
                let nret = self.computeSplit(&vars, &Node::from(&n[1]));
                if !nret.isNull() && nret.getKind() == Kind::OR {
                    return nret;
                }
            }
            ProofRewriteRule::MACRO_QUANT_AGG_MINISCOPE
                if n.getKind() == Kind::FORALL && n[1].getKind() == Kind::OR =>
            {
                let vars: Vec<Node> = n[0].begin().map(Node::from).collect();
                // computing the split assumes that all variables occur in the body
                let mut activeVars = Vec::new();
                Self::computeArgVec(&vars, &mut activeVars, &Node::from(&n[1]));
                if activeVars.len() != vars.len() {
                    return Node::null();
                }
                let nret = self.computeAggressiveMiniscoping(&vars, &Node::from(&n[1]));
                // only applies if a split was computed, otherwise nret is the
                // quantified formula n without its annotation (if any)
                if nret.getKind() != Kind::FORALL || nret[0] != n[0] || nret[1] != n[1] {
                    return nret;
                }
            }
            ProofRewriteRule::QUANT_MINISCOPE_OR
                if n.getKind() == Kind::FORALL && n[1].getKind() == Kind::OR =>
            {
                let nvars = n[0].getNumChildren();
                let mut disj = Vec::new();
                let mut varsUsed = HashSet::default();
                let mut varIndex = 0;
                for d in &n[1] {
                    let mut fvs = HashSet::default();
                    expr::getFreeVariables(d, &mut fvs);
                    let prevVarIndex = varIndex;
                    while varIndex < nvars && fvs.contains(&Node::from(&n[0][varIndex])) {
                        if !varsUsed.insert(Node::from(&n[0][varIndex])) {
                            return Node::null();
                        }
                        varIndex += 1;
                    }
                    let dvs: Vec<Node> = n[0]
                        .begin()
                        .skip(prevVarIndex)
                        .take(varIndex - prevVarIndex)
                        .map(Node::from)
                        .collect();
                    if dvs.is_empty() {
                        disj.push(Node::from(d));
                    } else {
                        let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, dvs);
                        disj.push(nm.mkNode(Kind::FORALL, (&bvl, d)));
                    }
                }
                if varIndex != nvars {
                    return Node::null();
                }
                let ret = nm.mkOr(&disj);
                let mut fvs = HashSet::default();
                expr::getFreeVariables(&ret, &mut fvs);
                if n[0].begin().any(|v| fvs.contains(&Node::from(v))) {
                    return Node::null();
                }
                return ret;
            }
            ProofRewriteRule::QUANT_MINISCOPE_ITE
                if n.getKind() == Kind::FORALL && n[1].getKind() == Kind::ITE =>
            {
                let args: Vec<Node> = n[0].begin().map(Node::from).collect();
                let body = &n[1];
                if !expr::hasSubterm_nodes(&body[0], &args, None) {
                    return nm.mkNode(
                        Kind::ITE,
                        (
                            &body[0],
                            &nm.mkNode(Kind::FORALL, (&n[0], &body[1])),
                            &nm.mkNode(Kind::FORALL, (&n[0], &body[2])),
                        ),
                    );
                }
            }
            ProofRewriteRule::QUANT_DT_SPLIT
                if n.getKind() == Kind::FORALL && n[0][0].getType(None).isDatatype() =>
            {
                return QuantDSplit::split(nm, n, 0);
            }
            ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND if n.getKind() == Kind::FORALL => {
                let nn = Self::computeDtVarExpand(nm, n, &mut 0);
                if nn != *n {
                    return nn;
                }
            }
            ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ
            | ProofRewriteRule::QUANT_VAR_ELIM_EQ
            | ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ
                if n.getKind() == Kind::FORALL && n.getNumChildren() == 2 =>
            {
                let mut args: Vec<Node> = n[0].begin().map(Node::from).collect();
                let mut vars = Vec::new();
                let mut subs = Vec::new();
                let mut body = Node::from(&n[1]);
                if id == ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ {
                    self.getVarElim(
                        &body,
                        &mut args,
                        &mut vars,
                        &mut subs,
                        &mut Vec::new(),
                        None,
                    );
                } else if id == ProofRewriteRule::QUANT_VAR_ELIM_EQ {
                    if args.len() != 1 {
                        return Node::null();
                    }
                    let lits: Vec<Node> = if body.getKind() == Kind::OR {
                        body.begin().map(Node::from).collect()
                    } else {
                        vec![body.clone()]
                    };
                    if lits[0].getKind() != Kind::NOT || lits[0][0].getKind() != Kind::EQUAL {
                        return Node::null();
                    }
                    let eq = &lits[0][0];
                    if args[0] != eq[0] || expr::hasSubterm(&eq[1], &eq[0], None) {
                        return Node::null();
                    }
                    vars.push(Node::from(&eq[0]));
                    subs.push(Node::from(&eq[1]));
                    args.clear();
                    body = nm.mkOr(&lits[1..]);
                } else {
                    let ret =
                        self.getVarElimIneq(&Node::from(&n[1]), &mut args, &QAttributes::new());
                    return if !ret.isNull() && !args.is_empty() {
                        nm.mkNode(Kind::FORALL, (&nm.mkNode(Kind::BOUND_VAR_LIST, args), &ret))
                    } else {
                        ret
                    };
                }
                if !vars.is_empty() {
                    if subs.iter().any(|s| !Self::isSafeSubsTerm(&body, s)) {
                        return Node::null();
                    }
                    Assert!(vars.len() == subs.len());
                    let mut qc: Vec<Node> = n.begin().map(Node::from).collect();
                    qc[1] = body.substitute_iter(&vars, &subs, None);
                    if args.is_empty() {
                        return qc[1].clone();
                    }
                    qc[0] = nm.mkNode(Kind::BOUND_VAR_LIST, args);
                    return nm.mkNode(Kind::FORALL, qc);
                }
            }
            ProofRewriteRule::MACRO_QUANT_REWRITE_BODY if n.getKind() == Kind::FORALL => {
                let nr = self.computeRewriteBody(n, None);
                if nr != *n {
                    return nr;
                }
            }
            _ => {}
        }
        Node::null()
    }

    fn preRewrite(&self, q: &TNode) -> RewriteResponse {
        if matches!(q.getKind(), Kind::FORALL | Kind::EXISTS) {
            let qm = Self::mergePrenex(&Node::from(q), true, true);
            if qm != *q {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, qm);
            }
        }
        RewriteResponse::new(REWRITE_DONE, Node::from(q))
    }

    fn postRewrite(&self, n: &TNode) -> RewriteResponse {
        let q = Node::from(n);
        if q.getKind() == Kind::EXISTS {
            let mut children = vec![Node::from(&q[0]), q[1].notNode()];
            if q.getNumChildren() == 3 {
                children.push(Node::from(&q[2]));
            }
            return RewriteResponse::new(
                REWRITE_AGAIN_FULL,
                self.nodeManager().mkNode(Kind::FORALL, children).negate(),
            );
        }
        if q.getKind() == Kind::FORALL {
            let ret = Self::mergePrenex(&q, true, true);
            if ret != q {
                return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
            }
            if q[1].isConst() && q.getNumChildren() == 2 {
                return RewriteResponse::new(REWRITE_DONE, Node::from(&q[1]));
            }
            let mut qa = QAttributes::new();
            QuantAttributes::computeQuantAttributes(&q, &mut qa);
            for op in [
                COMPUTE_ELIM_SHADOW,
                COMPUTE_ELIM_SYMBOLS,
                COMPUTE_MINISCOPING,
                COMPUTE_AGGRESSIVE_MINISCOPING,
                COMPUTE_PROCESS_TERMS,
                COMPUTE_PRENEX,
                COMPUTE_VAR_ELIMINATION,
                COMPUTE_DT_VAR_EXPAND,
                COMPUTE_COND_SPLIT,
            ] {
                if self.doOperation(&q, op, &qa) {
                    let ret = self.computeOperation(&q, op, &mut qa);
                    if ret != q {
                        return RewriteResponse::new(REWRITE_AGAIN_FULL, ret);
                    }
                }
            }
        }
        RewriteResponse::new(REWRITE_DONE, q)
    }
}
