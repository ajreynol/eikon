//! Port of src/theory/builtin/proof_checker.{h,cpp}.
//!
//! The rewriter, the environment and the rewrite database are non-owning
//! (docs/porting.md, "Mutual references"); the database, which registerTo
//! takes from the proof checker, is in a `RefCell`.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::aci_norm::{getZeroElement, isACINorm};
use crate::expr::nary_term_util::narySubstitute;
use crate::expr::node_converter::NodeConverter;
use crate::expr::skolem_manager::SkolemManager;
use crate::proof::annotation_id::getAnnotationId;
use crate::proof::method_id::{MethodId, getMethodId, getMethodIds};
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::rewriter::rewrite_db::RewriteDb;
use crate::rewriter::rewrite_db_term_process::{
    IndexedOpFoldNodeConverter, RewriteDbNodeConverter,
};
use crate::rewriter::rewrites::getRewriteRule;
use crate::smt::env::Env;
use crate::smt::term_formula_removal::RemoveTermFormulas;
use crate::theory::rewriter::Rewriter;
use crate::theory::substitutions::SubstitutionMap;
use crate::theory::theory_id::TheoryId;
use crate::{
    AnnotationId, Assert, AssertEqual, DebugUnhandled, Kind, Node, NodeManager, ProofRewriteRule,
    ProofRule, Rational, TNode,
};

/// A checker for builtin proofs
pub struct BuiltinProofRuleChecker {
    base: ProofRuleChecker_data,
    d_rewriter: Weak<Rewriter>,
    /// Reference to the environment.
    d_env: Weak<Env>,
    /// Pointer to the rewrite database
    d_rdb: RefCell<Option<Weak<RewriteDb>>>,
}

impl BuiltinProofRuleChecker {
    /// Constructor.
    pub fn new(nm: &NodeManager, r: &Rc<Rewriter>, env: &Rc<Env>) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
            d_rewriter: Rc::downgrade(r),
            d_env: Rc::downgrade(env),
            d_rdb: RefCell::new(None),
        }
    }

    /// Get substitution for literal exp. Updates vars/subs to the
    /// substitution specified by exp for the substitution method ids.
    pub fn getSubstitutionForLit(
        exp: &Node,
        var: &mut TNode,
        subs: &mut TNode,
        ids: Option<MethodId>,
    ) -> bool {
        let ids = ids.unwrap_or(MethodId::SB_DEFAULT);
        let nm = exp.getNodeManager();
        if ids == MethodId::SB_DEFAULT {
            if exp.getKind() != Kind::EQUAL {
                return false;
            }
            *var = exp[0].clone();
            *subs = exp[1].clone();
        } else if ids == MethodId::SB_LITERAL {
            let polarity = exp.getKind() != Kind::NOT;
            *var = if polarity {
                TNode::from(exp)
            } else {
                exp[0].clone()
            };
            *subs = TNode::from(&nm.mkConst(&polarity));
        } else if ids == MethodId::SB_FORMULA {
            *var = TNode::from(exp);
            *subs = TNode::from(&nm.mkConst(&true));
        } else {
            DebugUnhandled!(
                "BuiltinProofRuleChecker::applySubstitution: no substitution for {ids}"
            );
            return false;
        }
        true
    }

    /// Get substitution for formula exp. Adds to vars/subs to the
    /// substitution specified by exp for the substitution method ids, which
    /// may be multiple substitutions if exp is of kind AND and ids is
    /// SB_DEFAULT (note the other substitution types always interpret
    /// applications of AND as a formula). The vector "from" are the literals
    /// from exp that each substitution in vars/subs are based on. For
    /// example, if exp is (and (= x t) (= y s)), then vars = { x, y },
    /// subs = { t, s }, from = { (= x y), (= y s) }.
    pub fn getSubstitutionFor(
        exp: &Node,
        vars: &mut Vec<TNode>,
        subs: &mut Vec<TNode>,
        from: &mut Vec<TNode>,
        ids: Option<MethodId>,
    ) -> bool {
        let ids = ids.unwrap_or(MethodId::SB_DEFAULT);
        let mut v = TNode::null();
        let mut s = TNode::null();
        if exp.getKind() == Kind::AND && ids == MethodId::SB_DEFAULT {
            for ec in exp {
                // non-recursive, do not use nested AND
                if !Self::getSubstitutionForLit(&Node::from(ec), &mut v, &mut s, Some(ids)) {
                    return false;
                }
                vars.push(v.clone());
                subs.push(s.clone());
                from.push(ec.clone());
            }
            return true;
        }
        let ret = Self::getSubstitutionForLit(exp, &mut v, &mut s, Some(ids));
        vars.push(v);
        subs.push(s);
        from.push(TNode::from(exp));
        ret
    }

    /// Apply substitution on n in skolem form. This encapsulates the exact
    /// behavior of a SUBS step in a proof.
    ///
    /// eikon: the overload with one formula exp.
    pub fn applySubstitution_node(
        n: &Node,
        exp: &Node,
        ids: Option<MethodId>,
        ida: Option<MethodId>,
    ) -> Node {
        let expv = vec![exp.clone()];
        Self::applySubstitution(n, &expv, ids, ida)
    }

    /// Same as above, with a vector of formulas exp.
    pub fn applySubstitution(
        n: &Node,
        exp: &[Node],
        ids: Option<MethodId>,
        ida: Option<MethodId>,
    ) -> Node {
        let ids = ids.unwrap_or(MethodId::SB_DEFAULT);
        let ida = ida.unwrap_or(MethodId::SBA_SEQUENTIAL);
        let mut vars: Vec<TNode> = Vec::new();
        let mut subs: Vec<TNode> = Vec::new();
        let mut from: Vec<TNode> = Vec::new();
        for e in exp {
            if e.isNull() {
                return Node::null();
            }
            if !Self::getSubstitutionFor(e, &mut vars, &mut subs, &mut from, Some(ids)) {
                return Node::null();
            }
        }
        if ida == MethodId::SBA_SIMUL {
            // simply apply the simultaneous substitution now
            return n.substitute_iter(&vars, &subs, None);
        } else if ida == MethodId::SBA_FIXPOINT {
            let sm = SubstitutionMap::new(None);
            for (v, s) in vars.iter().zip(&subs) {
                sm.addSubstitution(v, s, None);
            }
            let ns = sm.apply(&TNode::from(n), None);
            return ns;
        }
        Assert!(ida == MethodId::SBA_SEQUENTIAL);
        // we prefer n traversals of the term to n^2/2 traversals of range terms
        let mut ns = n.clone();
        for i in 0..vars.len() {
            let v = &vars[(vars.len() - 1) - i];
            let s = &subs[(vars.len() - 1) - i];
            ns = ns.substitute(v, s, None);
        }
        ns
    }

    /// Apply substitution + rewriting.
    ///
    /// Combines the above two steps.
    pub fn applySubstitutionRewrite(
        &self,
        n: &Node,
        exp: &[Node],
        ids: Option<MethodId>,
        ida: Option<MethodId>,
        idr: Option<MethodId>,
    ) -> Node {
        let nks = Self::applySubstitution(n, exp, ids, ida);
        if nks.isNull() {
            return nks;
        }
        self.d_env
            .get()
            .rewriteViaMethod(&TNode::from(&nks), idr.unwrap_or(MethodId::RW_REWRITE))
    }

    /// get a TheoryId from a node, return false if we fail
    pub fn getTheoryId(n: &TNode, tid: &mut TheoryId) -> bool {
        let mut i = 0;
        if !<dyn ProofRuleChecker>::getUInt32(n, &mut i) {
            return false;
        }
        *tid = TheoryId(i);
        true
    }

    /// Make a TheoryId into a node
    pub fn mkTheoryIdNode(nm: &NodeManager, tid: TheoryId) -> Node {
        nm.mkConstInt(&Rational::from(tid.0))
    }

    /// @param nm The node manager.
    /// @param n The term to rewrite via ENCODE_EQ_INTRO.
    /// @return The right hand side of the equality concluded by ENCODE_EQ_INTRO
    /// for n.
    pub fn getEncodeEqIntro(nm: &NodeManager, n: &Node) -> Node {
        let rconv = RewriteDbNodeConverter::new(nm, None, None, None);
        // run a single (small) step conversion
        rconv.postConvert(n)
    }
}

impl ProofRuleChecker for BuiltinProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker into pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        pc.registerChecker(ProofRule::ASSUME, Some(self.clone()));
        pc.registerChecker(ProofRule::SCOPE, Some(self.clone()));
        pc.registerChecker(ProofRule::SUBS, Some(self.clone()));
        pc.registerChecker(ProofRule::EVALUATE, Some(self.clone()));
        pc.registerChecker(ProofRule::DISTINCT_VALUES, Some(self.clone()));
        pc.registerChecker(ProofRule::ACI_NORM, Some(self.clone()));
        pc.registerChecker(ProofRule::ABSORB, Some(self.clone()));
        pc.registerChecker(ProofRule::ITE_EQ, Some(self.clone()));
        pc.registerChecker(ProofRule::ENCODE_EQ_INTRO, Some(self.clone()));
        pc.registerChecker(ProofRule::DSL_REWRITE, Some(self.clone()));
        pc.registerChecker(ProofRule::THEORY_REWRITE, Some(self.clone()));
        pc.registerChecker(ProofRule::ANNOTATE, Some(self.clone()));
        // rules depending on the rewriter
        pc.registerTrustedChecker(ProofRule::MACRO_REWRITE, Some(self.clone()), 4);
        pc.registerTrustedChecker(ProofRule::MACRO_SR_EQ_INTRO, Some(self.clone()), 4);
        pc.registerTrustedChecker(ProofRule::MACRO_SR_PRED_INTRO, Some(self.clone()), 4);
        pc.registerTrustedChecker(ProofRule::MACRO_SR_PRED_ELIM, Some(self.clone()), 4);
        pc.registerTrustedChecker(ProofRule::MACRO_SR_PRED_TRANSFORM, Some(self.clone()), 4);
        pc.registerTrustedChecker(ProofRule::TRUST_THEORY_REWRITE, Some(self.clone()), 4);
        // trusted rules
        pc.registerTrustedChecker(ProofRule::TRUST, Some(self.clone()), 1);

        *self.d_rdb.borrow_mut() = pc.getRewriteDatabase().map(|rdb| Rc::downgrade(&rdb));
    }

    /// Return the conclusion of the given proof step, or null if it is
    /// invalid.
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        let nm = self.nodeManager();
        // compute what was proven
        if id == ProofRule::ASSUME {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            Assert!(args[0].getType(None).isBoolean());
            return args[0].clone();
        } else if id == ProofRule::SCOPE {
            Assert!(children.len() == 1);
            if args.is_empty() {
                // no antecedant
                return children[0].clone();
            }
            let ant = nm.mkAnd(args);
            // if the conclusion is false, its the negated antencedant only
            //
            // eikon: only a Boolean constant is read as one, where cvc5 reads
            // the value of any constant as a Boolean (docs/cvc5-changes.md,
            // "The builtin proof checker reads other constants as Booleans").
            if children[0].isConst()
                && children[0].getType(None).isBoolean()
                && !*children[0].getConst::<bool>()
            {
                return ant.notNode();
            }
            return nm.mkNode(Kind::IMPLIES, (&ant, &children[0]));
        } else if id == ProofRule::SUBS {
            Assert!(!children.is_empty());
            Assert!(!args.is_empty() && args.len() <= 3, "Args: {args:?}");
            let mut ids = MethodId::SB_DEFAULT;
            if args.len() >= 2 {
                match getMethodId(&TNode::from(&args[1])) {
                    Some(i) => ids = i,
                    None => return Node::null(),
                }
            }
            let mut ida = MethodId::SBA_SEQUENTIAL;
            if args.len() >= 3 {
                match getMethodId(&TNode::from(&args[2])) {
                    Some(i) => ida = i,
                    None => return Node::null(),
                }
            }
            let exp: Vec<Node> = children.to_vec();
            let res = Self::applySubstitution(&args[0], &exp, Some(ids), Some(ida));
            if res.isNull() {
                return Node::null();
            }
            return args[0].eqNode(&res);
        } else if id == ProofRule::MACRO_REWRITE {
            Assert!(children.is_empty());
            Assert!(!args.is_empty() && args.len() <= 2);
            let mut idr = MethodId::RW_REWRITE;
            if args.len() == 2 {
                match getMethodId(&TNode::from(&args[1])) {
                    Some(i) => idr = i,
                    None => return Node::null(),
                }
            }
            let res = self
                .d_env
                .get()
                .rewriteViaMethod(&TNode::from(&args[0]), idr);
            if res.isNull() {
                return Node::null();
            }
            return args[0].eqNode(&res);
        } else if id == ProofRule::EVALUATE {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            let res = self
                .d_env
                .get()
                .rewriteViaMethod(&TNode::from(&args[0]), MethodId::RW_EVALUATE);
            if res.isNull() {
                return Node::null();
            }
            return args[0].eqNode(&res);
        } else if id == ProofRule::DISTINCT_VALUES {
            Assert!(children.is_empty());
            Assert!(args.len() == 2);
            AssertEqual!(args[0].getType(None), args[1].getType(None));
            if !args[0].isConst() || !args[1].isConst() || args[0] == args[1] {
                return Node::null();
            }
            // note we don't check for illegal (non-first-class) types here
            return args[0].eqNode(&args[1]).notNode();
        } else if id == ProofRule::ACI_NORM {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            if args[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            if !isACINorm(&Node::from(&args[0][0]), &Node::from(&args[0][1])) {
                return Node::null();
            }
            return args[0].clone();
        } else if id == ProofRule::ABSORB {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            if args[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            if getZeroElement(nm, args[0][0].getKind(), &args[0][0].getType(None)) != args[0][1] {
                return Node::null();
            }
            if !Node::from(&args[0][0]).isAbsorb(&Node::from(&args[0][1])) {
                return Node::null();
            }
            return args[0].clone();
        } else if id == ProofRule::MACRO_SR_EQ_INTRO {
            Assert!(!args.is_empty() && args.len() <= 4);
            let Some((ids, ida, idr)) = getMethodIds(args, 1) else {
                return Node::null();
            };
            let res =
                self.applySubstitutionRewrite(&args[0], children, Some(ids), Some(ida), Some(idr));
            if res.isNull() {
                return Node::null();
            }
            return args[0].eqNode(&res);
        } else if id == ProofRule::MACRO_SR_PRED_INTRO {
            Assert!(!args.is_empty() && args.len() <= 4);
            let Some((ids, ida, idr)) = getMethodIds(args, 1) else {
                return Node::null();
            };
            let mut res =
                self.applySubstitutionRewrite(&args[0], children, Some(ids), Some(ida), Some(idr));
            if res.isNull() {
                return Node::null();
            }
            // **** NOTE: can rewrite the witness form here. This enables certain
            // lemmas to be provable, e.g. (= k t) where k is a purification
            // Skolem for t.
            res = self
                .d_rewriter
                .get()
                .rewrite(&TNode::from(&SkolemManager::getOriginalForm(&res)));
            // eikon: as for SCOPE, a constant of another type is not true.
            if !res.isConst() || !res.getType(None).isBoolean() || !*res.getConst::<bool>() {
                return Node::null();
            }
            return args[0].clone();
        } else if id == ProofRule::MACRO_SR_PRED_ELIM {
            Assert!(!children.is_empty());
            Assert!(args.len() <= 3);
            let exp: Vec<Node> = children[1..].to_vec();
            let Some((ids, ida, idr)) = getMethodIds(args, 0) else {
                return Node::null();
            };
            let res1 =
                self.applySubstitutionRewrite(&children[0], &exp, Some(ids), Some(ida), Some(idr));
            return res1;
        } else if id == ProofRule::MACRO_SR_PRED_TRANSFORM {
            Assert!(!children.is_empty());
            Assert!(!args.is_empty() && args.len() <= 4);
            Assert!(args[0].getType(None).isBoolean());
            let Some((ids, ida, idr)) = getMethodIds(args, 1) else {
                return Node::null();
            };
            let exp: Vec<Node> = children[1..].to_vec();
            let mut res1 =
                self.applySubstitutionRewrite(&children[0], &exp, Some(ids), Some(ida), Some(idr));
            let mut res2 =
                self.applySubstitutionRewrite(&args[0], &exp, Some(ids), Some(ida), Some(idr));
            if res1.isNull() || res2.isNull() {
                return Node::null();
            }
            // if not already equal, do rewriting
            if res1 != res2 {
                // can rewrite the witness forms
                let rewriter = self.d_rewriter.get();
                res1 = rewriter.rewrite(&TNode::from(&SkolemManager::getOriginalForm(&res1)));
                res2 = rewriter.rewrite(&TNode::from(&SkolemManager::getOriginalForm(&res2)));
                if res1.isNull() || res1 != res2 {
                    return Node::null();
                }
            }
            return args[0].clone();
        } else if id == ProofRule::ITE_EQ {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            return RemoveTermFormulas::getAxiomFor(&args[0]);
        } else if id == ProofRule::TRUST {
            Assert!(args.len() >= 2);
            return args[1].clone();
        } else if id == ProofRule::ANNOTATE {
            let mut tid = TheoryId(0);
            Assert!(children.len() == 1);
            Assert!(!args.is_empty());
            let Some(aid) = getAnnotationId(&TNode::from(&args[0])) else {
                return Node::null();
            };
            if aid == AnnotationId::THEORY_LEMMA {
                Assert!(args.len() >= 2);
                if !Self::getTheoryId(&TNode::from(&args[1]), &mut tid) {
                    return Node::null();
                }
            }
            return children[0].clone();
        } else if id == ProofRule::TRUST_THEORY_REWRITE {
            // "trusted" rules
            Assert!(!args.is_empty());
            Assert!(args[0].getType(None).isBoolean());
            return args[0].clone();
        } else if id == ProofRule::ENCODE_EQ_INTRO {
            Assert!(children.is_empty());
            Assert!(args.len() == 1);
            let ac = Self::getEncodeEqIntro(nm, &args[0]);
            return args[0].eqNode(&ac);
        } else if id == ProofRule::DSL_REWRITE {
            // consult rewrite db, apply args[1]...args[n] as a substitution
            // to variable list and prove equality between LHS and RHS.
            Assert!(self.d_rdb.borrow().is_some());
            let mut di = ProofRewriteRule::NONE;
            if !getRewriteRule(&args[0], &mut di) {
                return Node::null();
            }
            let rdb = self
                .d_rdb
                .borrow()
                .as_ref()
                .expect("DSL_REWRITE is checked with a rewrite database")
                .get();
            let rpr = rdb.getRule(di);
            let varList = rpr.getVarList();
            let conds = rpr.getConditions();
            let subs = &args[1..];
            if varList.len() != subs.len() {
                return Node::null();
            }
            // check whether child proof match
            if conds.len() != children.len() {
                return Node::null();
            }
            // Note that we fold applications of indexed operators whose indices are
            // given as explicit arguments, which is a no-op for the (common) case of
            // rules that do not mention indexed operators.
            for (cond, child) in conds.iter().zip(children) {
                let mut scond = narySubstitute(cond, varList, subs);
                scond = IndexedOpFoldNodeConverter::fold(nm, &scond);
                if scond != *child {
                    return Node::null();
                }
            }
            let conc = rpr.getConclusionFor(subs);
            return IndexedOpFoldNodeConverter::fold(nm, &conc);
        } else if id == ProofRule::THEORY_REWRITE {
            Assert!(args.len() == 2);
            let mut di = ProofRewriteRule::NONE;
            if !getRewriteRule(&args[0], &mut di) {
                return Node::null();
            }
            if args[1].getKind() != Kind::EQUAL {
                return Node::null();
            }
            let rhs = self
                .d_rewriter
                .get()
                .rewriteViaRule(di, &Node::from(&args[1][0]));
            if rhs.isNull() || rhs != args[1][1] {
                return Node::null();
            }
            return args[1].clone();
        }
        // no rule
        Node::null()
    }
}
