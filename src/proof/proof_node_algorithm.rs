//! Port of src/proof/proof_node_algorithm.{h,cpp}: proof DAG queries,
//! congruence rule selection and proveCong. proveEqualityWithRewriteSteps
//! waits for its callers. Safe mode excludes
//! floating-point, nullable and star-containment congruence cases. No tracing.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::{Pf, ProofNode, ProofNodeKey};
use crate::smt::env::Env;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, ProofRule};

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
