//! Port of src/proof/proof_node_algorithm.{h,cpp}: proof DAG queries,
//! congruence rule selection, proveCong and proveEqualityWithRewriteSteps.
//! The ordering callback (`EqualityNodeLessCallback`, a `std::function`) is
//! an optional closure; `std::sort` with it is a sort by it, which is the
//! same for an ordering that is strict and total. Safe mode excludes
//! floating-point, nullable and star-containment congruence cases. No tracing.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::method_id::MethodId;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::{Pf, ProofNode, ProofNodeKey};
use crate::rewriter::rewrites::mkRewriteRuleNode;
use crate::smt::env::Env;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, ProofRewriteRule, ProofRule};

/// An ordering of nodes, a less-than predicate.
pub type EqualityNodeLessCallback<'a> = Option<&'a dyn Fn(&Node, &Node) -> bool>;

/// Get the rewrite rule that swaps the two children of a binary commutative
/// term of kind k, or ProofRewriteRule::NONE if no such rule is available.
fn getCommRule(k: Kind) -> ProofRewriteRule {
    match k {
        Kind::EQUAL => ProofRewriteRule::EQ_SYMM,
        Kind::XOR => ProofRewriteRule::BOOL_XOR_COMM,
        _ => ProofRewriteRule::NONE,
    }
}

/// Reorder the children of an n-ary AC term, or of a binary commutative term
/// for which getCommRule returns a rule, using the provided ordering.
///
/// This is used by proveEqualityWithRewriteSteps to make its pre-rewrite
/// normalization align with a desired ordering. If the ordering does not
/// apply, or the reordered term is not related to the original by ACI
/// normalization (resp. by the commutativity rule), this returns n
/// unchanged.
fn getOrderedACITerm(n: &Node, orderChildren: EqualityNodeLessCallback) -> Node {
    let Some(orderChildren) = orderChildren else {
        return n.clone();
    };
    if n.getNumChildren() < 2 {
        return n.clone();
    }
    if n.getNumChildren() == 2 && getCommRule(n.getKind()) != ProofRewriteRule::NONE {
        let (n0, n1) = (Node::from(&n[0]), Node::from(&n[1]));
        if orderChildren(&n1, &n0) {
            return n.getNodeManager().mkNode(n.getKind(), &[n1, n0]);
        }
        return n.clone();
    }
    if !TermUtil::isAssoc(n.getKind(), Some(true)) || !TermUtil::isComm(n.getKind(), Some(true)) {
        return n.clone();
    }
    let mut children: Vec<Node> = n.begin().map(Node::from).collect();
    children.sort_by(|a, b| {
        if orderChildren(a, b) {
            std::cmp::Ordering::Less
        } else if orderChildren(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let changed = children.iter().enumerate().any(|(i, c)| *c != n[i]);
    if !changed {
        return n.clone();
    }
    let sn = n.getNodeManager().mkNode(n.getKind(), &children);
    if crate::expr::aci_norm::isACINorm(n, &sn) {
        sn
    } else {
        n.clone()
    }
}

/// Add a step to cdp for eq, which is an equality between a term and its
/// reordering computed by getOrderedACITerm (or vice versa). For binary
/// commutative terms, we use the commutativity rewrite rule if the rewrite
/// database is available, or MACRO_SR_PRED_INTRO otherwise, if eq rewrites to
/// true. For AC terms we use ACI_NORM. Returns true if a step was added.
fn addOrderedTermStep(env: &Env, cdp: &CDProof, eq: &Node) -> bool {
    Assert!(eq.getKind() == Kind::EQUAL);
    let lhs = &eq[0];
    let prr = getCommRule(lhs.getKind());
    if prr == ProofRewriteRule::NONE || lhs.getNumChildren() != 2 {
        cdp.addStep(
            eq,
            ProofRule::ACI_NORM,
            &[],
            std::slice::from_ref(eq),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        return true;
    }
    let pc = env
        .getProofNodeManager()
        .expect("addOrderedTermStep without a proof node manager")
        .getChecker();
    if pc.getRewriteDatabase().is_some() {
        let nm = lhs.getNodeManager();
        cdp.addStep(
            eq,
            ProofRule::DSL_REWRITE,
            &[],
            &[
                mkRewriteRuleNode(&nm, prr),
                Node::from(&lhs[0]),
                Node::from(&lhs[1]),
            ],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        return true;
    }
    // otherwise, we use rewriting
    let eqr = env.rewriteViaMethod(eq, MethodId::RW_REWRITE);
    if !eqr.isConst() || !*eqr.getConst::<bool>() {
        return false;
    }
    cdp.addStep(
        eq,
        ProofRule::MACRO_SR_PRED_INTRO,
        &[],
        std::slice::from_ref(eq),
        false,
        CDPOverwrite::ASSUME_ONLY,
    );
    true
}

pub fn getFreeAssumptions(pn: &ProofNode, assump: &mut Vec<Node>) {
    let mut amap = BTreeMap::new();
    let spn = Rc::new(ProofNode::new(
        pn.getRule(),
        &pn.getChildren(),
        &pn.getArguments(),
    ));
    getFreeAssumptionsMap(&spn, &mut amap);
    assump.extend(amap.into_keys());
}

pub fn getFreeAssumptionsMap(pn: &Pf, amap: &mut BTreeMap<Node, Vec<Pf>>) {
    let mut visited = HashSet::default();
    let mut visit = vec![pn.clone()];
    while let Some(cur) = visit.pop() {
        if !visited.insert(Rc::as_ptr(&cur)) {
            continue;
        }
        let args = cur.getArguments();
        if cur.getRule() == ProofRule::ASSUME {
            Assert!(args.len() == 1);
            amap.entry(args[0].clone()).or_default().push(cur.clone());
        } else if cur.getRule() == ProofRule::SCOPE {
            let mut tmp = BTreeMap::new();
            getFreeAssumptionsMap(&cur.getChildren()[0], &mut tmp);
            for (a, pfs) in tmp {
                if !args.contains(&a) {
                    amap.entry(a).or_default().extend(pfs);
                }
            }
        } else {
            visit.extend(cur.getChildren().iter().cloned());
        }
    }
}

pub fn getSubproofRule(pn: &Pf, r: ProofRule, pfs: &mut Vec<Pf>) {
    let mut rs = HashSet::default();
    rs.insert(r);
    getSubproofRules(pn, &rs, pfs);
}

pub fn getSubproofRules(pn: &Pf, rs: &HashSet<ProofRule>, pfs: &mut Vec<Pf>) {
    let mut visited = HashSet::default();
    let mut visit = vec![pn.clone()];
    while let Some(cur) = visit.pop() {
        if visited.insert(Rc::as_ptr(&cur)) {
            if rs.contains(&cur.getRule()) {
                pfs.push(cur);
            } else {
                visit.extend(cur.getChildren().iter().cloned());
            }
        }
    }
}

/// Weak references reserve each identity if post-processing replaces a subtree.
pub type AssumptionCache = HashMap<ProofNodeKey, (Weak<ProofNode>, bool)>;

/// The cache must describe the same DAG and allowed set on reuse, as in cvc5.
pub fn containsAssumption_cached(
    pn: &Pf,
    caMap: &mut AssumptionCache,
    allowed: &HashSet<Node>,
) -> bool {
    let mut visited: HashMap<ProofNodeKey, bool> = HashMap::default();
    let mut visit = vec![pn.clone()];
    let mut foundAssumption = false;
    while let Some(cur) = visit.pop() {
        let key = Rc::as_ptr(&cur);
        if let Some((_, val)) = caMap.get(&key) {
            if *val {
                foundAssumption = true;
            }
            continue;
        }
        if let Some(done) = visited.get_mut(&key) {
            if !*done {
                *done = true;
                caMap.insert(key, (Rc::downgrade(&cur), foundAssumption));
            }
        } else if cur.getRule() == ProofRule::ASSUME {
            let ret = !allowed.contains(&cur.getArguments()[0]);
            visited.insert(key, ret);
            caMap.insert(key, (Rc::downgrade(&cur), ret));
            if ret {
                foundAssumption = true;
            }
        } else if !foundAssumption {
            visited.insert(key, false);
            visit.push(cur.clone());
            visit.extend(cur.getChildren().iter().cloned());
        }
    }
    caMap[&Rc::as_ptr(pn)].1
}

pub fn containsAssumption(pn: &Pf) -> bool {
    containsAssumption_cached(pn, &mut HashMap::default(), &HashSet::default())
}

pub fn containsSubproof(pn: &Pf, pnc: &Pf) -> bool {
    containsSubproof_visited(pn, pnc, &mut HashSet::default())
}

pub fn containsSubproof_visited(pn: &Pf, pnc: &Pf, visited: &mut HashSet<ProofNodeKey>) -> bool {
    let mut visit = vec![pn.clone()];
    while let Some(cur) = visit.pop() {
        if visited.insert(Rc::as_ptr(&cur)) {
            if Rc::ptr_eq(&cur, pnc) {
                return true;
            }
            visit.extend(cur.getChildren().iter().cloned());
        }
    }
    false
}

pub fn getCongRule(n: &Node, args: &mut Vec<Node>) -> ProofRule {
    let k = n.getKind();
    let r = match k {
        Kind::DISTINCT => ProofRule::PAIRWISE_CONG,
        Kind::APPLY_UF | Kind::APPLY_INDEXED_SYMBOLIC => ProofRule::CONG,
        Kind::HO_APPLY => ProofRule::HO_CONG,
        Kind::APPLY_CONSTRUCTOR if !n.getType(None).isTuple() => ProofRule::CONG,
        Kind::APPLY_CONSTRUCTOR => ProofRule::NARY_CONG,
        _ if NodeManager::isNAryKind(k) => ProofRule::NARY_CONG,
        _ => ProofRule::CONG,
    };
    if r != ProofRule::HO_CONG {
        args.push(n.clone());
    }
    r
}

/// Prove congruence for left hand side term n.
/// If n is a term of the form (f t1 ... tn), this proves
///  (= (f t1 ... sn) (f s1 .... sn))
/// where si is different from ti iff premises[i] is the equality (= ti si).
/// Note that we permit providing null premises[i] in which case si is ti
/// and we prove (= ti ti) by REFL. For example, given
///   n = (f b a c) and premises = { null, a=b, null }
/// we prove:
///   ----- REFL        ---- REFL
///   b = b      a = b  c = c
///   ------------------------ CONG
///   (f b a c) = (f b b c)
pub fn proveCong(env: &Env, cdp: &CDProof, n: &Node, premises: &[Node]) -> Node {
    let mut cpremises: Vec<Node> = premises.to_vec();
    let mut cargs: Vec<Node> = Vec::new();
    let cr = getCongRule(n, &mut cargs);
    cpremises.resize(n.getNumChildren(), Node::null());
    // congruence on closures omit the first argument
    let mut offset = 0;
    if n.isClosure() {
        cpremises.remove(0);
        offset = 1;
    }
    // add REFL if a premise is not provided
    for (i, premise) in cpremises.iter_mut().enumerate() {
        if premise.isNull() {
            let ii = i + offset;
            let refl = n[ii].eqNode(&n[ii]);
            cdp.addStep(
                &refl,
                ProofRule::REFL,
                &[],
                &[Node::from(&n[ii])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            *premise = refl;
        }
    }
    let pc = env
        .getProofNodeManager()
        .expect("proveCong without a proof node manager")
        .getChecker();
    let eq = pc.checkDebug(cr, &cpremises, &cargs, &Node::null());
    if !eq.isNull() {
        cdp.addStep(
            &eq,
            cr,
            &cpremises,
            &cargs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
    }
    eq
}

/// Prove an equality by recursively applying congruence and pre-rewrite
/// normalization steps: REFL, ACI_NORM (or, when orderChildren is provided,
/// symmetry of equality and commutativity of XOR), ARITH_POLY_NORM,
/// BV_POLY_NORM, CONG, and, if allowPredIntro is true, MACRO_SR_PRED_INTRO.
///
/// @param env The environment.
/// @param cdp The proof to extend with the derived steps.
/// @param a The left-hand side of the equality to prove.
/// @param b The right-hand side of the equality to prove.
/// @param allowPredIntro Whether this method may use MACRO_SR_PRED_INTRO when
/// the equality rewrites directly to true.
/// @param orderChildren An optional ordering used during pre-rewrite
/// normalization to reorder commutative terms before recursively proving
/// equalities between their children.
/// @return true if a proof of (= a b) was added to cdp.
pub fn proveEqualityWithRewriteSteps(
    env: &Env,
    cdp: &CDProof,
    a: &Node,
    b: &Node,
    allowPredIntro: Option<bool>,
    orderChildren: EqualityNodeLessCallback,
) -> bool {
    let allowPredIntro = allowPredIntro.unwrap_or(true);
    let add = |eq: &Node, r: ProofRule, children: &[Node], args: &[Node]| -> bool {
        cdp.addStep(eq, r, children, args, false, CDPOverwrite::ASSUME_ONLY)
    };
    // the set of equalities we have visited
    let mut visited: HashSet<Node> = HashSet::default();
    // equalities that have a pending pre-rewrite normalization proof
    let mut visitedNorm: HashSet<Node> = HashSet::default();
    // the list of equalities to visit
    let mut visit: Vec<Node> = vec![a.eqNode(b)];
    while let Some(eq) = visit.pop() {
        if cdp.hasStep(&eq) {
            // already proven, skip
            continue;
        }
        let lhs = Node::from(&eq[0]);
        let rhs = Node::from(&eq[1]);
        if visited.insert(eq.clone()) {
            // We first check if lhs == rhs is directly provable by refl, aci
            // norm, or arith/bv poly norm.
            if lhs == rhs {
                add(&eq, ProofRule::REFL, &[], std::slice::from_ref(&lhs));
                continue;
            }
            if crate::expr::aci_norm::isACINorm(&lhs, &rhs) {
                add(&eq, ProofRule::ACI_NORM, &[], std::slice::from_ref(&eq));
                continue;
            }
            let lhsTn = lhs.getType(None);
            if lhsTn == rhs.getType(None) {
                if lhsTn.isBitVector() && PolyNorm::isArithPolyNorm(&lhs, &rhs) {
                    add(&eq, ProofRule::BV_POLY_NORM, &[], std::slice::from_ref(&eq));
                    continue;
                }
                if lhsTn.isRealOrInt() && PolyNorm::isArithPolyNorm(&lhs, &rhs) {
                    add(
                        &eq,
                        ProofRule::ARITH_POLY_NORM,
                        &[],
                        std::slice::from_ref(&eq),
                    );
                    continue;
                }
            }
            // otherwise, we normalize based on AC reasoning and optionally
            // reorder commutative children using the provided ordering, which
            // may allow us to align children before recursing.
            let an = getOrderedACITerm(&lhs, orderChildren);
            let bn = getOrderedACITerm(&rhs, orderChildren);
            if lhs != an || rhs != bn {
                visitedNorm.insert(eq.clone());
                visit.push(eq.clone());
                if an != bn {
                    visit.push(an.eqNode(&bn));
                }
                continue;
            }
            // if AC reasoning is not available, we attempt to recurse on
            // children and reconstruct via congruence.
            let mut childrenMatch = lhs.getKind() == rhs.getKind()
                && lhs.getNumChildren() == rhs.getNumChildren()
                && lhs.getNumChildren() > 0;
            // the children must also have the same types, so that the
            // equalities between them are well-typed (e.g. this may fail for
            // applications of different functions)
            let nchild = lhs.getNumChildren();
            let mut i = 0;
            while childrenMatch && i < nchild {
                let lt = lhs[i].getType(None);
                let rt = rhs[i].getType(None);
                childrenMatch = lt == rt;
                i += 1;
            }
            if !childrenMatch {
                let eqr = env.rewriteViaMethod(&eq, MethodId::RW_REWRITE);
                if allowPredIntro && eqr.isConst() && *eqr.getConst::<bool>() {
                    add(
                        &eq,
                        ProofRule::MACRO_SR_PRED_INTRO,
                        &[],
                        std::slice::from_ref(&eq),
                    );
                    continue;
                }
                return false;
            }
            if lhs.isClosure() && lhs[0] != rhs[0] {
                // closures do not work if their variable lists are different.
                let eqr = env.rewriteViaMethod(&eq, MethodId::RW_REWRITE);
                if allowPredIntro && eqr.isConst() && *eqr.getConst::<bool>() {
                    add(
                        &eq,
                        ProofRule::MACRO_SR_PRED_INTRO,
                        &[],
                        std::slice::from_ref(&eq),
                    );
                    continue;
                }
                return false;
            }
            visit.push(eq.clone());
            for index in (0..lhs.getNumChildren()).rev() {
                if lhs[index] != rhs[index] {
                    visit.push(lhs[index].eqNode(&rhs[index]));
                }
            }
            continue;
        }
        if visitedNorm.contains(&eq) {
            let an = getOrderedACITerm(&lhs, orderChildren);
            let bn = getOrderedACITerm(&rhs, orderChildren);
            // if so, we put together a proof of transitivity
            // ----------------- ACI_NORM                   ---------------- ACI_NORM
            // lhs = sorted(lhs)  sorted(lhs) = sorted(rhs) sorted(rhs)=rhs
            // --------------------------------------------------------------- TRANS
            //             lhs = rhs
            let mut transEq: Vec<Node> = Vec::new();
            if lhs != an {
                let aeq = lhs.eqNode(&an);
                if !addOrderedTermStep(env, cdp, &aeq) {
                    return false;
                }
                transEq.push(aeq);
            }
            if an != bn {
                transEq.push(an.eqNode(&bn));
            }
            if rhs != bn {
                // prove reverse by ACI_NORM, skips need for SYMM
                let beq = bn.eqNode(&rhs);
                if !addOrderedTermStep(env, cdp, &beq) {
                    return false;
                }
                transEq.push(beq);
            }
            Assert!(!transEq.is_empty());
            if transEq.len() == 1 {
                if transEq[0] != eq {
                    return false;
                }
            } else if !add(&eq, ProofRule::TRANS, &transEq, &[]) {
                return false;
            }
            continue;
        }
        // otherwise, we are reconstructing a proof of congruence from proven
        // equalities of children.
        let mut premises: Vec<Node> = vec![Node::null(); lhs.getNumChildren()];
        Assert!(lhs.getNumChildren() > 0);
        for (i, premise) in premises.iter_mut().enumerate() {
            if lhs[i] == rhs[i] {
                continue;
            }
            *premise = lhs[i].eqNode(&rhs[i]);
        }
        let eqc = proveCong(env, cdp, &lhs, &premises);
        if eqc != eq {
            let eqr = env.rewriteViaMethod(&eq, MethodId::RW_REWRITE);
            if allowPredIntro && eqr.isConst() && *eqr.getConst::<bool>() {
                add(
                    &eq,
                    ProofRule::MACRO_SR_PRED_INTRO,
                    &[],
                    std::slice::from_ref(&eq),
                );
                continue;
            }
            return false;
        }
    }
    true
}
