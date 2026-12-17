//! Proof DAG/framework regressions; no upstream test-file counterpart.
use eikon::options::options::Options;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node::{Pf, ProofNode, ProofNodeHashFunction};
use eikon::proof::proof_node_algorithm as pa;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use eikon::util::hash::HashSet;
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{Kind, Node, NodeManager, ProofRule, Rational};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

pub(super) fn rewriter(nm: &NodeManager) -> Rc<eikon::theory::rewriter::Rewriter> {
    use eikon::theory::theory_id::*;
    let rr = eikon::theory::rewriter::Rewriter::new(nm);
    let builtin =
        Rc::new(eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter::new(nm));
    for i in 0..THEORY_LAST.0 {
        rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
    }
    rr.registerTheoryRewriter(
        THEORY_BOOL,
        Some(Rc::new(
            eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter::new(nm),
        )),
    );
    rr.registerTheoryRewriter(
        THEORY_UF,
        Some(Rc::new(
            eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter::new(nm),
        )),
    );
    rr.registerTheoryRewriter(
        THEORY_ARITH,
        Some(Rc::new(
            eikon::theory::arith::arith_rewriter::ArithRewriter::new(nm, &std::rc::Weak::new()),
        )),
    );
    rr
}

struct Echo {
    base: ProofRuleChecker_data,
    calls: Cell<usize>,
    fail: bool,
}
impl ProofRuleChecker for Echo {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }
    fn checkInternal(&self, _: ProofRule, _: &[Node], args: &[Node]) -> Node {
        self.calls.set(self.calls.get() + 1);
        if self.fail || args.len() != 1 {
            Node::null()
        } else {
            args[0].clone()
        }
    }
}
fn echo(nm: &NodeManager, fail: bool) -> Rc<Echo> {
    Rc::new(Echo {
        base: ProofRuleChecker_data::new(nm),
        calls: Cell::new(0),
        fail,
    })
}
fn symbol(nm: &NodeManager, name: &str) -> Node {
    NodeManager::mkDummySkolem(name, &nm.booleanType(), None)
}
fn node(
    pnm: &ProofNodeManager,
    r: ProofRule,
    children: &[Pf],
    args: &[Node],
    conclusion: &Node,
) -> Pf {
    pnm.mkNode(r, children, args, conclusion).unwrap()
}

#[test]
fn clone_preserves_sharing_and_isolates_mutation() {
    let nm = NodeManager::new();
    let opts = Rc::default();
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(Some(true), Some(true), Some(false));
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::NONE, None));
    let m = ProofNodeManager::new(&nm, &opts, &rr, &pc);
    let p = symbol(&nm, "p");
    let a = m.mkAssume(&p);
    let root = node(&m, ProofRule::CONG, &[a.clone(), a.clone()], &[], &p);
    let cloned = ProofNode::clone(&root);
    assert!(!Rc::ptr_eq(&root, &cloned));
    assert!(Rc::ptr_eq(
        &cloned.getChildren()[0],
        &cloned.getChildren()[1]
    ));
    assert!(!Rc::ptr_eq(&a, &cloned.getChildren()[0]));
    assert_eq!(
        ProofNodeHashFunction::hash_node(&root),
        ProofNodeHashFunction::hash_node(&cloned)
    );
    let snapshot = root.getChildren();
    let args = a.getArguments();
    let replacement = node(&m, ProofRule::REFL, &[], &[], &p);
    assert!(m.updateNode_proof(&a, &replacement));
    assert_eq!(snapshot[0].getRule(), ProofRule::REFL);
    assert_eq!(args, vec![p.clone()]);
    assert_eq!(cloned.getChildren()[0].getRule(), ProofRule::ASSUME);
    assert_eq!(a.getResult(), p);
    assert!(root.isClosed());
    assert!(!cloned.isClosed());
    assert!(!pa::containsSubproof(&root, &cloned));
    assert!(pa::containsSubproof(&root, &a));
}

#[test]
fn free_assumptions_distinguish_scope_sharing_and_matching_subtrees() {
    let nm = NodeManager::new();
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(None, None, None);
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::NONE, None));
    let m = ProofNodeManager::new(&nm, &Rc::default(), &rr, &pc);
    let p = symbol(&nm, "p");
    let q = symbol(&nm, "q");
    let ap = m.mkAssume(&p);
    let aq = m.mkAssume(&q);
    let sub = node(
        &m,
        ProofRule::CONG,
        &[ap.clone(), aq.clone(), ap.clone()],
        &[],
        &p,
    );
    let scope = node(
        &m,
        ProofRule::SCOPE,
        std::slice::from_ref(&sub),
        std::slice::from_ref(&p),
        &q,
    );
    let root = node(
        &m,
        ProofRule::TRANS,
        &[scope.clone(), sub.clone(), scope.clone()],
        &[],
        &p,
    );
    let mut map = BTreeMap::new();
    pa::getFreeAssumptionsMap(&root, &mut map);
    assert_eq!(map[&p].len(), 1);
    assert_eq!(map[&q].len(), 2);
    assert!(map[&q].iter().all(|a| Rc::ptr_eq(a, &aq)));
    let closed = node(
        &m,
        ProofRule::SCOPE,
        std::slice::from_ref(&root),
        &[p.clone(), q.clone()],
        &p,
    );
    assert!(closed.isClosed());
    assert!(pa::containsAssumption(&closed));
    let mut allowed = HashSet::default();
    allowed.insert(p);
    allowed.insert(q);
    assert!(!pa::containsAssumption_cached(
        &closed,
        &mut Default::default(),
        &allowed
    ));
    let mut found = Vec::new();
    pa::getSubproofRule(&root, ProofRule::SCOPE, &mut found);
    assert_eq!(found.len(), 1);
    assert!(Rc::ptr_eq(&found[0], &scope));
    let mut rules = HashSet::default();
    rules.insert(ProofRule::CONG);
    rules.insert(ProofRule::ASSUME);
    found.clear();
    pa::getSubproofRules(&root, &rules, &mut found);
    assert_eq!(found.len(), 1);
    assert!(Rc::ptr_eq(&found[0], &sub));
}

#[test]
fn checker_modes_registration_reset_and_statistics() {
    let nm = NodeManager::new();
    let sr = StatisticsRegistry::new(Some(true), Some(true), Some(false));
    let pc = ProofChecker::new(&sr, ProofCheckMode::EAGER_SIMPLE, None);
    let a = echo(&nm, false);
    let b = echo(&nm, true);
    let p = symbol(&nm, "p");
    let q = symbol(&nm, "q");
    pc.registerChecker(ProofRule::REFL, Some(a.clone()));
    pc.registerChecker(ProofRule::REFL, Some(b));
    assert_eq!(
        pc.checkDebug(
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&p),
            &Node::null()
        ),
        p
    );
    assert_eq!(a.calls.get(), 1);
    assert!(
        pc.checkDebug(ProofRule::REFL, &[], std::slice::from_ref(&p), &q)
            .isNull()
    );
    pc.setProofCheckMode(ProofCheckMode::NONE);
    assert_eq!(pc.checkDebug(ProofRule::REFL, &[], &[], &q), q);
    assert_eq!(a.calls.get(), 2);
    pc.registerTrustedChecker(ProofRule::CONG, None, 4);
    assert!(pc.checkDebug(ProofRule::CONG, &[], &[], &p).isNull());
    assert_eq!(pc.check_rule(ProofRule::CONG, &[], &[], &p), p);
    assert_eq!(pc.getPedanticLevel(ProofRule::CONG), 4);
    assert!(!pc.isPedanticFailure(ProofRule::CONG));
    pc.registerTrustedChecker(ProofRule::CONG, Some(a), 7);
    assert!(pc.getCheckerFor(ProofRule::CONG).is_none());
    assert_eq!(pc.getPedanticLevel(ProofRule::CONG), 7);
    assert_aborts("level");
    pc.reset();
    assert_eq!(pc.getPedanticLevel(ProofRule::CONG), 0);
    assert!(pc.getCheckerFor(ProofRule::REFL).is_none());
    assert!(pc.checkDebug(ProofRule::REFL, &[], &[], &p).isNull());
    assert!(sr.to_string().contains("totalRuleChecks = 1"));
}

#[test]
fn lazy_conclusions_are_checked_once_and_failed_updates_preserve_state() {
    let nm = NodeManager::new();
    let opts = Rc::new(RefCell::new(Options::default()));
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::LAZY;
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(None, None, None);
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::EAGER_SIMPLE, None));
    let e = echo(&nm, false);
    pc.registerChecker(ProofRule::REFL, Some(e.clone()));
    let m = ProofNodeManager::new(&nm, &opts, &rr, &pc);
    let p = symbol(&nm, "p");
    let q = symbol(&nm, "q");
    let pn = node(&m, ProofRule::REFL, &[], std::slice::from_ref(&p), &p);
    assert_eq!(e.calls.get(), 0);
    m.ensureChecked(&pn);
    m.ensureChecked(&pn);
    m.ensureChecked(&ProofNode::clone(&pn));
    assert_eq!(e.calls.get(), 1);
    let wrong = node(&m, ProofRule::CONG, &[], &[], &q);
    assert!(!m.updateNode_proof(&pn, &wrong));
    assert_eq!(pn.getRule(), ProofRule::REFL);
    assert_eq!(pn.getResult(), p);
    assert!(m.updateNode_proof(&pn, &pn));
    assert_eq!(e.calls.get(), 1);
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER_SIMPLE;
    assert_aborts("mismatch");
    assert_eq!(pn.getArguments(), vec![p.clone()]);
    assert_eq!(pn.getResult(), p);
}

#[test]
fn scope_repair_reorients_equalities_and_rewrites_assumptions() {
    let nm = NodeManager::new();
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(None, None, None);
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::NONE, None));
    let m = ProofNodeManager::new(&nm, &Rc::default(), &rr, &pc);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let y = NodeManager::mkBoundVar("y", &nm.integerType());
    let xy = x.eqNode(&y);
    let yx = y.eqNode(&x);
    let a = m.mkAssume(&xy);
    let mut assumptions = vec![yx.clone(), yx.clone()];
    let scoped = m
        .mkScope(&a, &mut assumptions, true, true, &Node::null())
        .unwrap();
    assert_eq!(assumptions, vec![yx.clone()]);
    assert!(scoped.isClosed());
    assert_eq!(scoped.getResult(), nm.mkNode(Kind::IMPLIES, (&yx, &xy)));
    assert_eq!(a.getRule(), ProofRule::SYMM);
    assert_eq!(a.getChildren()[0].getResult(), yx);
    assert_eq!(a.getResult(), xy);
    let t = m.mkAssume(&x.eqNode(&x));
    let ret = m
        .mkScope(&t, &mut Vec::new(), true, true, &Node::null())
        .unwrap();
    assert!(Rc::ptr_eq(&t, &ret));
    assert!(t.isClosed());
    assert_eq!(t.getRule(), ProofRule::MACRO_SR_PRED_INTRO);
    let p = symbol(&nm, "p");
    let peq = p.eqNode(&nm.mkConst(&true));
    let a = m.mkAssume(&peq);
    let closed = m
        .mkScope(&a, &mut vec![p.clone()], true, false, &Node::null())
        .unwrap();
    assert!(closed.isClosed());
    assert_eq!(closed.getResult(), nm.mkNode(Kind::IMPLIES, (&p, &peq)));
    let falsen = nm.mkConst(&false);
    let af = m.mkAssume(&falsen);
    let neg = m
        .mkScope(&af, &mut vec![falsen.clone()], true, false, &Node::null())
        .unwrap();
    assert_eq!(neg.getResult(), falsen.notNode());
    assert_eq!(a.getRule(), ProofRule::MACRO_SR_PRED_TRANSFORM);
    assert_eq!(a.getResult(), peq);
    assert_aborts("scope");
}

#[test]
fn eager_cycle_detection_rejects_the_update_before_mutation() {
    let nm = NodeManager::new();
    let opts = Rc::new(RefCell::new(Options::default()));
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(None, None, None);
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::NONE, None));
    let m = ProofNodeManager::new(&nm, &opts, &rr, &pc);
    let p = symbol(&nm, "p");
    let a = m.mkAssume(&p);
    let parent = node(&m, ProofRule::CONG, std::slice::from_ref(&a), &[], &p);
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
    assert!(pa::containsSubproof(&parent, &a));
    assert_aborts("cycle");
    assert_eq!(a.getRule(), ProofRule::ASSUME);
    assert!(a.getChildren().is_empty());
}

#[test]
fn primitive_arguments_keep_outputs_on_failure_and_check_kind_range() {
    let nm = NodeManager::new();
    for (s, expected) in [
        ("0", Some(0)),
        ("4294967295", Some(u32::MAX)),
        ("-1", None),
        ("4294967296", None),
    ] {
        let n = nm.mkConstInt(&Rational::new_str(s, None));
        let mut out = 83;
        assert_eq!(
            <dyn ProofRuleChecker>::getUInt32(&n, &mut out),
            expected.is_some()
        );
        assert_eq!(out, expected.unwrap_or(83));
    }
    let real = nm.mkConstReal(&Rational::from(1));
    let mut out = 17;
    assert!(!<dyn ProofRuleChecker>::getUInt32(&real, &mut out));
    assert_eq!(out, 17);
    let mut b = false;
    assert!(<dyn ProofRuleChecker>::getBool(&nm.mkConst(&true), &mut b));
    assert!(b);
    assert!(!<dyn ProofRuleChecker>::getBool(&real, &mut b));
    assert!(b);
    for k in [Kind::NULL_EXPR, Kind::EQUAL, Kind::LAST_KIND] {
        let n = <dyn ProofRuleChecker>::mkKindNode(&nm, k);
        let mut got = Kind::UNDEFINED_KIND;
        assert!(<dyn ProofRuleChecker>::getKind(&n, &mut got));
        assert_eq!(got, k);
    }
    assert!(<dyn ProofRuleChecker>::mkKindNode(&nm, Kind::UNDEFINED_KIND).isNull());
    let mut k = Kind::AND;
    assert!(!<dyn ProofRuleChecker>::getKind(
        &nm.mkConstInt(&Rational::from(u32::MAX)),
        &mut k
    ));
    assert_eq!(k, Kind::AND);
}

fn assert_aborts(case: &str) {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "proof_foundations::fatal_failure_child",
            "--nocapture",
        ])
        .env("EIKON_PROOF_FATAL_CASE", case)
        .output()
        .unwrap();
    assert!(!out.status.success(), "fatal {case} returned");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("Fatal failure"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
#[test]
fn fatal_failure_child() {
    let Ok(case) = std::env::var("EIKON_PROOF_FATAL_CASE") else {
        return;
    };
    let nm = NodeManager::new();
    let opts = Rc::new(RefCell::new(Options::default()));
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(None, None, None);
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::EAGER_SIMPLE, None));
    pc.registerChecker(ProofRule::REFL, Some(echo(&nm, false)));
    let m = ProofNodeManager::new(&nm, &opts, &rr, &pc);
    let p = symbol(&nm, "p");
    let q = symbol(&nm, "q");
    match case.as_str() {
        "level" => pc.registerTrustedChecker(ProofRule::CONG, None, 11),
        "mismatch" => {
            let pn = node(&m, ProofRule::REFL, &[], std::slice::from_ref(&p), &p);
            opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER_SIMPLE;
            m.updateNode(&pn, ProofRule::REFL, &[], std::slice::from_ref(&q));
        }
        "scope" => {
            m.mkScope(&m.mkAssume(&p), &mut Vec::new(), true, false, &Node::null());
        }
        "cycle" => {
            let a = m.mkAssume(&p);
            let parent = node(&m, ProofRule::CONG, std::slice::from_ref(&a), &[], &p);
            opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
            m.updateNode(&a, ProofRule::CONG, std::slice::from_ref(&parent), &[]);
        }
        _ => panic!("unknown fatal case"),
    }
}

#[test]
fn proof_sexpr_shares_premises_and_decodes_argument_roles() {
    use eikon::proof::annotation_id::mkAnnotationId;
    use eikon::proof::proof_node_to_sexpr::ProofNodeToSExpr;
    use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
    use eikon::theory::theory_id::THEORY_BOOL;

    let nm = NodeManager::new();
    let opts = Rc::default();
    let rr = rewriter(&nm);
    let sr = StatisticsRegistry::new(Some(true), Some(true), Some(false));
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::NONE, None));
    let m = ProofNodeManager::new(&nm, &opts, &rr, &pc);
    let p = symbol(&nm, "p");
    let a = m.mkAssume(&p);
    let conj = nm.mkAnd(&[p.clone(), p.clone()]);
    let root = node(&m, ProofRule::AND_INTRO, &[a.clone(), a], &[], &conj);
    let mut converter = ProofNodeToSExpr::new(&nm);
    let printed = converter.convertToSExpr(&root, true);
    assert_eq!(printed[0].getName(), "AND_INTRO");
    assert_eq!(printed[1].getName(), ":conclusion");
    assert_eq!(printed[2], conj);
    assert_eq!(printed[3], printed[4]);
    assert_eq!(printed[3][3].getName(), ":args");
    assert_eq!(printed[3][4][0], p);

    // Both identifiers are encoded by the same numeral.
    let args = [
        mkAnnotationId(&nm, eikon::AnnotationId::THEORY_LEMMA),
        BuiltinProofRuleChecker::mkTheoryIdNode(&nm, THEORY_BOOL),
    ];
    assert_eq!(args[0], args[1]);
    let annotated = node(&m, ProofRule::ANNOTATE, &[root], &args, &conj);
    let printed = converter.convertToSExpr(&annotated, false);
    assert_eq!(printed[1][0].getName(), "AND_INTRO");
    assert_eq!(printed[3][0].getName(), "THEORY_LEMMA");
    assert_eq!(printed[3][1].getName(), "THEORY_BOOL");
}

#[test]
fn pathos_reconstruction_preserves_requested_proof_granularity() {
    use eikon::include::cvc5::cvc5::{Solver, TermManager};
    use eikon::include::cvc5::cvc5_kind::Kind as ApiKind;
    use eikon::include::cvc5::cvc5_types::modes::ProofFormat;

    for (mode, rule) in [
        ("macro", ProofRule::MACRO_SR_EQ_INTRO),
        ("rewrite", ProofRule::MACRO_REWRITE),
        ("theory-rewrite", ProofRule::TRUST_THEORY_REWRITE),
    ] {
        let tm = TermManager::new();
        let slv = Solver::new(&tm);
        slv.setOption("sat-solver", "minisat");
        slv.setOption("check-proofs", "true");
        slv.setOption("proof-granularity", mode);
        slv.setLogic("QF_LIA");
        slv.assertFormula(&tm.mkTerm(ApiKind::EQUAL, &[tm.mkInteger("0"), tm.mkInteger("1")]));
        assert!(slv.checkSat().isUnsat());
        let mut proof = slv.getProof(None);
        let printed = slv.proofToString(proof[0].clone(), Some(ProofFormat::NONE), None);
        assert!(printed.contains(rule.toString()), "{printed}");
        let mut found = false;
        while let Some(pn) = proof.pop() {
            if pn.getRule() == rule {
                if rule == ProofRule::TRUST_THEORY_REWRITE {
                    assert_eq!(pn.getArgumentToString(1), "THEORY_ARITH");
                }
                found = true;
                break;
            }
            proof.extend(pn.getChildren());
        }
        assert!(found);
    }
}

#[test]
fn subsolver_expands_macros_before_eliminating_arithmetic_subtypes() {
    use eikon::include::cvc5::cvc5::{Solver, TermManager};
    use eikon::include::cvc5::cvc5_kind::Kind as ApiKind;

    // issue12630-timeout-core-mixed-arith with coarse proof output.
    let tm = TermManager::new();
    let slv = Solver::new(&tm);
    slv.setOption("sat-solver", "minisat");
    slv.setOption("check-proofs", "true");
    slv.setOption("produce-unsat-cores", "true");
    slv.setOption("proof-granularity", "macro");
    slv.setLogic("ALL");
    let x = tm.mkConst(&tm.getIntegerSort(), Some("x"));
    let bound = tm.mkInteger("564838384999");
    slv.assertFormula(&tm.mkTerm(ApiKind::GEQ, &[x.clone(), bound.clone()]));
    let quotient = tm.mkTerm(ApiKind::DIVISION, &[x.clone(), x.clone()]);
    let real_x = tm.mkTerm(ApiKind::TO_REAL, &[x]);
    let result = tm.mkTerm(ApiKind::DIVISION, &[quotient, real_x]);
    let real_bound = tm.mkTerm(ApiKind::TO_REAL, &[bound]);
    slv.assertFormula(&tm.mkTerm(ApiKind::EQUAL, &[result, real_bound]));
    assert!(slv.getTimeoutCore().0.isUnsat());
}
