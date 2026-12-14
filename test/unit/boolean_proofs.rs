//! Boolean proof-rule regressions; no upstream unit-test counterpart.
use std::rc::Rc;

use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{Kind, Node, NodeManager, ProofRule, Rational, TNode};

fn atoms(nm: &NodeManager) -> [Node; 3] {
    ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None))
}

fn eval(n: &TNode, atoms: &[Node], assignment: usize) -> bool {
    if let Some(i) = atoms.iter().position(|a| a == n) {
        return assignment & (1 << i) != 0;
    }
    let child = |i| eval(&n[i], atoms, assignment);
    match n.getKind() {
        Kind::CONST_BOOLEAN => *n.getConst::<bool>(),
        Kind::NOT => !child(0),
        Kind::AND => n.begin().all(|c| eval(c, atoms, assignment)),
        Kind::OR => n.begin().any(|c| eval(c, atoms, assignment)),
        Kind::IMPLIES => !child(0) || child(1),
        Kind::XOR => child(0) != child(1),
        Kind::EQUAL => child(0) == child(1),
        Kind::ITE => {
            if child(0) {
                child(1)
            } else {
                child(2)
            }
        }
        k => panic!("unexpected Boolean term {k:?}"),
    }
}

fn sound(
    checker: &BoolProofRuleChecker,
    rule: ProofRule,
    children: &[Node],
    args: &[Node],
    atoms: &[Node],
) {
    let conclusion = checker.check(rule, children, args);
    assert!(!conclusion.isNull(), "{rule}");
    for assignment in 0..1 << atoms.len() {
        if children.iter().all(|c| eval(c, atoms, assignment)) {
            assert!(
                eval(&conclusion, atoms, assignment),
                "{rule}: assignment {assignment}"
            );
        }
    }
}

#[test]
fn natural_deductions_and_cnf_clauses_are_sound_on_every_assignment() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let checker = BoolProofRuleChecker::new(&nm);
    let a = atoms(&nm);
    let [p, q, r] = &a;
    let and = nm.mkNode(Kind::AND, &a);
    let or = nm.mkNode(Kind::OR, &a);
    let implies = nm.mkNode(Kind::IMPLIES, (p, q));
    let equiv = p.eqNode(q);
    let xor = nm.mkNode(Kind::XOR, (p, q));
    let ite = nm.mkNode(Kind::ITE, (p, q, r));
    for (premise, rules) in [
        (implies.clone(), vec![IMPLIES_ELIM]),
        (
            implies.notNode(),
            vec![NOT_IMPLIES_ELIM1, NOT_IMPLIES_ELIM2],
        ),
        (equiv.clone(), vec![EQUIV_ELIM1, EQUIV_ELIM2]),
        (equiv.notNode(), vec![NOT_EQUIV_ELIM1, NOT_EQUIV_ELIM2]),
        (xor.clone(), vec![XOR_ELIM1, XOR_ELIM2]),
        (xor.notNode(), vec![NOT_XOR_ELIM1, NOT_XOR_ELIM2]),
        (ite.clone(), vec![ITE_ELIM1, ITE_ELIM2]),
        (ite.notNode(), vec![NOT_ITE_ELIM1, NOT_ITE_ELIM2]),
        (and.notNode(), vec![NOT_AND]),
        (p.notNode().notNode(), vec![NOT_NOT_ELIM]),
    ] {
        for rule in rules {
            sound(&checker, rule, std::slice::from_ref(&premise), &[], &a);
            assert!(
                checker.check(rule, std::slice::from_ref(p), &[]).isNull(),
                "{rule}"
            );
        }
    }
    for (formula, rules) in [
        (and.clone(), vec![CNF_AND_NEG]),
        (or.clone(), vec![CNF_OR_POS]),
        (
            implies.clone(),
            vec![CNF_IMPLIES_POS, CNF_IMPLIES_NEG1, CNF_IMPLIES_NEG2],
        ),
        (
            equiv.clone(),
            vec![
                CNF_EQUIV_POS1,
                CNF_EQUIV_POS2,
                CNF_EQUIV_NEG1,
                CNF_EQUIV_NEG2,
            ],
        ),
        (
            xor,
            vec![CNF_XOR_POS1, CNF_XOR_POS2, CNF_XOR_NEG1, CNF_XOR_NEG2],
        ),
        (
            ite,
            vec![
                CNF_ITE_POS1,
                CNF_ITE_POS2,
                CNF_ITE_POS3,
                CNF_ITE_NEG1,
                CNF_ITE_NEG2,
                CNF_ITE_NEG3,
            ],
        ),
    ] {
        for rule in rules {
            sound(&checker, rule, &[], std::slice::from_ref(&formula), &a);
            assert!(
                checker.check(rule, &[], std::slice::from_ref(p)).isNull(),
                "{rule}"
            );
        }
    }
    for i in 0..3 {
        let index = nm.mkConstInt(&Rational::from(i));
        sound(
            &checker,
            AND_ELIM,
            std::slice::from_ref(&and),
            std::slice::from_ref(&index),
            &a,
        );
        sound(
            &checker,
            NOT_OR_ELIM,
            &[or.notNode()],
            std::slice::from_ref(&index),
            &a,
        );
        sound(
            &checker,
            CNF_AND_POS,
            &[],
            &[and.clone(), index.clone()],
            &a,
        );
        sound(&checker, CNF_OR_NEG, &[], &[or.clone(), index], &a);
    }
    sound(&checker, AND_INTRO, &a, &[], &a);
    sound(&checker, SPLIT, &[], std::slice::from_ref(p), &a);
    sound(&checker, CONTRA, &[p.clone(), p.notNode()], &[], &a);
    sound(&checker, EQ_RESOLVE, &[p.clone(), equiv], &[], &a);
    sound(&checker, MODUS_PONENS, &[p.clone(), implies], &[], &a);
}

#[test]
fn resolution_distinguishes_first_occurrence_and_all_occurrences() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let c = BoolProofRuleChecker::new(&nm);
    let [p, q, r] = atoms(&nm);
    let yes = nm.mkConst(&true);
    let pols = nm.mkNode(Kind::SEXPR, &yes);
    let lits = nm.mkNode(Kind::SEXPR, &p);
    let children = [
        nm.mkOr(&[p.clone(), p.clone(), q.clone()]),
        nm.mkOr(&[p.notNode(), r.clone(), p.notNode()]),
    ];
    let expected = nm.mkOr(&[p.clone(), q.clone(), r.clone(), p.notNode()]);
    assert_eq!(
        c.check(RESOLUTION, &children, &[yes.clone(), p.clone()]),
        expected
    );
    assert_eq!(
        c.check(CHAIN_RESOLUTION, &children, &[pols.clone(), lits.clone()]),
        expected
    );
    let macro_expected = nm.mkOr(&[r.clone(), q.clone(), r.clone()]);
    assert_eq!(
        c.check(
            CHAIN_M_RESOLUTION,
            &children,
            &[macro_expected.clone(), pols.clone(), lits.clone()]
        ),
        macro_expected
    );
    assert!(
        c.check(CHAIN_M_RESOLUTION, &children, &[p.clone(), pols, lits])
            .isNull()
    );

    let disjunction = p.orNode(&q);
    for (polarity, children) in [
        (yes.clone(), [disjunction.clone(), disjunction.notNode()]),
        (
            nm.mkConst(&false),
            [disjunction.notNode(), disjunction.clone()],
        ),
    ] {
        let pols = nm.mkNode(Kind::SEXPR, &polarity);
        let lits = nm.mkNode(Kind::SEXPR, &disjunction);
        let no = nm.mkConst(&false);
        assert_eq!(
            c.check(RESOLUTION, &children, &[polarity, disjunction.clone()]),
            no
        );
        assert_eq!(
            c.check(CHAIN_RESOLUTION, &children, &[pols.clone(), lits.clone()]),
            no
        );
        assert_eq!(
            c.check(CHAIN_M_RESOLUTION, &children, &[no.clone(), pols, lits]),
            no
        );
    }
    let children = [p.orNode(&q), p.notNode().orNode(&r), q.notNode()];
    let pols = nm.mkNode(Kind::SEXPR, (&yes, &yes));
    let lits = nm.mkNode(Kind::SEXPR, (&p, &q));
    assert_eq!(
        c.check(CHAIN_RESOLUTION, &children, &[pols.clone(), lits.clone()]),
        r
    );
    assert_eq!(
        c.check(CHAIN_M_RESOLUTION, &children, &[r.clone(), pols, lits]),
        r
    );
}

#[test]
fn clause_sets_indices_and_ordered_premises_follow_the_rule_contracts() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let c = BoolProofRuleChecker::new(&nm);
    let [p, q, r] = atoms(&nm);
    let pp = p.orNode(&p);
    assert_eq!(c.check(FACTORING, std::slice::from_ref(&pp), &[]), p);
    assert!(c.check(FACTORING, &[p.orNode(&q)], &[]).isNull());
    assert!(c.check(FACTORING, std::slice::from_ref(&p), &[]).isNull());
    assert_eq!(
        c.check(
            REORDERING,
            std::slice::from_ref(&p),
            std::slice::from_ref(&pp)
        ),
        pp
    );
    assert_eq!(
        c.check(REORDERING, &[p.orNode(&q)], &[q.orNode(&p)]),
        q.orNode(&p)
    );
    assert!(
        c.check(REORDERING, &[p.orNode(&q)], &[p.orNode(&r)])
            .isNull()
    );
    assert_eq!(c.check(AND_INTRO, std::slice::from_ref(&p), &[]), p);
    assert!(c.check(CONTRA, &[p.notNode(), p.clone()], &[]).isNull());
    assert!(
        c.check(EQ_RESOLVE, &[q.clone(), p.eqNode(&q)], &[])
            .isNull()
    );
    assert!(
        c.check(
            MODUS_PONENS,
            &[q.clone(), nm.mkNode(Kind::IMPLIES, (&p, &q))],
            &[]
        )
        .isNull()
    );
    let and = p.andNode(&q);
    let or = p.orNode(&q);
    for bad in [
        nm.mkConstInt(&Rational::from(-1)),
        nm.mkConstInt(&Rational::from(2)),
        nm.mkConstInt(&Rational::from(1u64 << 32)),
        nm.mkConst(&true),
    ] {
        assert!(
            c.check(
                AND_ELIM,
                std::slice::from_ref(&and),
                std::slice::from_ref(&bad)
            )
            .isNull()
        );
        assert!(
            c.check(NOT_OR_ELIM, &[or.notNode()], std::slice::from_ref(&bad))
                .isNull()
        );
        assert!(
            c.check(CNF_AND_POS, &[], &[and.clone(), bad.clone()])
                .isNull()
        );
        assert!(c.check(CNF_OR_NEG, &[], &[or.clone(), bad]).isNull());
    }
}

#[test]
fn production_registration_dispatches_and_marks_trusted_placeholders() {
    use ProofRule::*;
    let nm = NodeManager::new();
    let sr = StatisticsRegistry::new(Some(true), Some(true), Some(false));
    let pc = ProofChecker::new(&sr, ProofCheckMode::EAGER, None);
    let c = Rc::new(BoolProofRuleChecker::new(&nm));
    c.clone().registerTo(&pc);
    let [p, _, _] = atoms(&nm);
    assert_eq!(
        pc.checkDebug(SPLIT, &[], std::slice::from_ref(&p), &Node::null()),
        p.orNode(&p.notNode())
    );
    for rule in [RESOLUTION, CNF_AND_POS, CNF_ITE_NEG3] {
        assert!(pc.getCheckerFor(rule).is_some());
        assert_eq!(pc.getPedanticLevel(rule), 0);
    }
    // These registrations retain cvc5's trust contract, not certificate checking.
    for (rule, args) in [
        (SAT_REFUTATION, vec![]),
        (DRAT_REFUTATION, vec![p.clone(), p.clone()]),
        (SAT_EXTERNAL_PROVE, vec![p]),
    ] {
        assert!(pc.getCheckerFor(rule).is_some());
        assert_eq!(pc.getPedanticLevel(rule), 1);
        assert_eq!(
            pc.checkDebug(rule, &[], &args, &Node::null()),
            nm.mkConst(&false)
        );
    }
}

/// The macro resolution step of cvc5's comment on `eliminateCrowdingLits`
/// (proof/resolution_proofs_util.h), and one whose unit eliminator can move
/// to the end of the chain, expanded with and without moving eliminators.
/// The steps are those of cvc5's function, with the correction of
/// docs/cvc5-changes.md ("Eliminating crowding literals resolves a single
/// premise"), on the same clauses: the first case is where cvc5 crashes,
/// and its expansion is the figure (4) of the comment.
#[test]
fn crowding_literals_are_eliminated_by_resolution_and_factoring() {
    use ProofRule::{ASSUME, CHAIN_RESOLUTION, FACTORING};
    use eikon::proof::proof::CDProof;
    use eikon::proof::proof_node_manager::ProofNodeManager;
    use eikon::proof::resolution_proofs_util::eliminateCrowdingLits;
    let nm = NodeManager::new();
    let sr = StatisticsRegistry::new(None, None, None);
    let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::EAGER, None));
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    let rr = super::proof_foundations::rewriter(&nm);
    let pnm = Rc::new(ProofNodeManager::new(&nm, &Rc::default(), &rr, &pc));
    let l: Vec<Node> = (0..5)
        .map(|i| NodeManager::mkDummySkolem(&format!("l{i}"), &nm.booleanType(), None))
        .collect();
    let or = |lits: &[&Node]| {
        nm.mkNode(
            Kind::OR,
            lits.iter().map(|n| (*n).clone()).collect::<Vec<_>>(),
        )
    };
    let tt = nm.mkConst(&true);
    let (nl0, nl1, nl3) = (l[0].notNode(), l[1].notNode(), l[3].notNode());
    let first = or(&[&l[0], &l[0], &l[0], &l[1], &l[2]]);
    let second = or(&[&l[0], &l[0], &l[2], &l[3]]);
    let l2l4 = or(&[&l[2], &l[4]]);
    // (premises, pivots with positive polarity, conclusion of the macro
    // step, conclusion of the chain, steps without and with moving, in the
    // order of the probe: from the conclusion, the last premise first)
    let cases = [
        (
            vec![first.clone(), or(&[&nl0, &l[1]]), nl1.clone()],
            vec![l[0].clone(), l[1].clone()],
            l[2].clone(),
            or(&[&l[0], &l[0], &l[2], &l[1]]),
            [
                vec![
                    (CHAIN_RESOLUTION, l[2].clone()),
                    (ASSUME, nl1.clone()),
                    (FACTORING, or(&[&l[1], &l[2]])),
                    (CHAIN_RESOLUTION, or(&[&l[1], &l[2], &l[1]])),
                    (ASSUME, or(&[&nl0, &l[1]])),
                    (FACTORING, or(&[&l[0], &l[1], &l[2]])),
                    (ASSUME, first.clone()),
                ],
                vec![
                    (CHAIN_RESOLUTION, l[2].clone()),
                    (ASSUME, nl1.clone()),
                    (FACTORING, or(&[&l[1], &l[2]])),
                    (CHAIN_RESOLUTION, or(&[&l[1], &l[2], &l[1]])),
                    (ASSUME, or(&[&nl0, &l[1]])),
                    (FACTORING, or(&[&l[0], &l[1], &l[2]])),
                    (ASSUME, first.clone()),
                ],
            ],
        ),
        (
            vec![
                second.clone(),
                or(&[&nl3, &l[4], &l[1]]),
                nl0.clone(),
                nl1.clone(),
            ],
            vec![l[3].clone(), l[0].clone(), l[1].clone()],
            l2l4.clone(),
            or(&[&l[0], &l[2], &l[4]]),
            [
                vec![
                    (CHAIN_RESOLUTION, l2l4.clone()),
                    (ASSUME, nl1.clone()),
                    (ASSUME, nl0.clone()),
                    (FACTORING, or(&[&l[0], &l[2], &l[4], &l[1]])),
                    (CHAIN_RESOLUTION, or(&[&l[0], &l[0], &l[2], &l[4], &l[1]])),
                    (ASSUME, or(&[&nl3, &l[4], &l[1]])),
                    (ASSUME, second.clone()),
                ],
                vec![
                    (CHAIN_RESOLUTION, l2l4.clone()),
                    (ASSUME, nl0.clone()),
                    (FACTORING, or(&[&l[0], &l[2], &l[4]])),
                    (CHAIN_RESOLUTION, or(&[&l[0], &l[0], &l[2], &l[4]])),
                    (ASSUME, nl1.clone()),
                    (ASSUME, or(&[&nl3, &l[4], &l[1]])),
                    (ASSUME, second.clone()),
                ],
            ],
        ),
    ];
    for (children, pivots, conclusion, chainConclusion, expected) in cases {
        let pols = vec![tt.clone(); pivots.len()];
        let chain = pc.checkDebug(
            CHAIN_RESOLUTION,
            &children,
            &[
                nm.mkNode(Kind::SEXPR, &pols),
                nm.mkNode(Kind::SEXPR, &pivots),
            ],
            &Node::null(),
        );
        assert_eq!(chain, chainConclusion);
        let clauseLits: Vec<Node> = chain.begin().map(Node::from).collect();
        let targetLits: Vec<Node> = if conclusion.getKind() == Kind::OR {
            conclusion.begin().map(Node::from).collect()
        } else {
            vec![conclusion.clone()]
        };
        // the arguments interleave polarities and pivots after the conclusion
        let mut args = vec![conclusion.clone()];
        for p in &pivots {
            args.push(tt.clone());
            args.push(p.clone());
        }
        for (reorder, steps) in [false, true].into_iter().zip(expected) {
            let cdp = CDProof::new(&pnm, None, "crowding", false);
            let res = eliminateCrowdingLits(
                &nm,
                reorder,
                &clauseLits,
                &targetLits,
                &children,
                &args,
                &cdp,
                &pnm,
            );
            assert_eq!(res, conclusion, "reorder {reorder}");
            let mut got = Vec::new();
            let mut visit = vec![cdp.getProofFor(&res)];
            while let Some(cur) = visit.pop() {
                got.push((cur.getRule(), cur.getResult()));
                visit.extend(cur.getChildren());
            }
            assert_eq!(got, steps, "reorder {reorder}");
        }
    }
}

/// `isSingletonClause` tells a disjunction that is a literal of the
/// resolvent from the resolvent of its disjuncts (the case cvc5's comment on
/// CHAIN_M_RESOLUTION's expansion describes).
#[test]
fn a_disjunction_is_a_singleton_clause_when_a_premise_brings_it_whole() {
    use eikon::proof::resolution_proofs_util::isSingletonClause;
    let nm = NodeManager::new();
    let [a, b, c] = atoms(&nm);
    let bc = b.orNode(&c);
    let tt = nm.mkConst(&true);
    let args = [tt.clone(), a.clone()];
    // (or (or b c) a), (not a) |- (or b c), a singleton
    let children = [bc.orNode(&a), a.notNode()];
    assert!(isSingletonClause(&TNode::from(&bc), &children, &args));
    // (or b a), (or (not a) c) |- (or b c), not a singleton
    let children = [b.orNode(&a), a.notNode().orNode(&c)];
    assert!(!isSingletonClause(&TNode::from(&bc), &children, &args));
    // a literal that is not a disjunction is always a singleton
    assert!(isSingletonClause(&TNode::from(&b), &children, &args));
}
