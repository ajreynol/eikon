//! Native tests of the reconstruction of rewrite proofs from the RARE rules
//! (rewriter/rewrite_db_proof_cons, smt/proof_post_processor_dsl), of the
//! builtin rules that check them (DSL_REWRITE, ENCODE_EQ_INTRO), of rewriting
//! with proofs (theory/rewriter) and of the proof postprocessor that expands
//! macro steps (smt/proof_post_processor). cvc5 tests these only through its
//! regressions; this file has no cvc5 counterpart.

use std::collections::{BTreeSet, HashSet};
use std::rc::Rc;

use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::trust_id::{TrustId, getTrustId, mkTrustId};
use eikon::rewriter::basic_rewrite_rcons::TheoryRewriteMode;
use eikon::rewriter::rewrite_db::RewriteDb;
use eikon::rewriter::rewrite_db_proof_cons::RewriteDbProofCons;
use eikon::rewriter::rewrites::{getRewriteRule, mkRewriteRuleNode};
use eikon::smt::env::Env;
use eikon::smt::proof_post_processor::ProofPostprocess;
use eikon::smt::proof_post_processor_dsl::ProofPostprocessDsl;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::{Kind, Node, NodeManager, ProofRewriteRule, ProofRule};

/// cvc5's defaults for --proof-rewrite-rcons-rec-limit and
/// --proof-rewrite-rcons-step-limit, which ProofPostprocessDsl passes.
const REC_LIMIT: i64 = 5;
const STEP_LIMIT: i64 = 1000;

struct Fixture {
    nm: Rc<NodeManager>,
    env: Rc<Env>,
    pc: Rc<ProofChecker>,
    pnm: Rc<ProofNodeManager>,
    rdb: Rc<RewriteDb>,
}

/// An environment for Boolean and equality terms, whose proof checker has the
/// rewrite database, as the proof manager makes it, and checks every step
/// when it is made.
fn fixture() -> Fixture {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let opts = env.getOptions();
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
    let rew = env.getRewriter();
    rew.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
    rew.registerTheoryRewriter(
        THEORY_BUILTIN,
        Some(Rc::new(TheoryBuiltinRewriter::new(&nm))),
    );
    rew.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(&nm))));
    let rdb = Rc::new(RewriteDb::new(&nm));
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        ProofCheckMode::EAGER,
        Some(&rdb),
    ));
    Rc::new(BuiltinProofRuleChecker::new(&nm, &env.getRewriter(), &env)).registerTo(&pc);
    Rc::new(BoolProofRuleChecker::new(&nm)).registerTo(&pc);
    Rc::new(UfProofRuleChecker::new(&nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(&nm, &opts, &env.getRewriter(), &pc));
    env.finishInit_pnm(Some(&pnm));
    Fixture {
        nm,
        env,
        pc,
        pnm,
        rdb,
    }
}

fn boolVar(nm: &NodeManager, name: &str) -> Node {
    NodeManager::mkDummySkolem(name, &nm.booleanType(), None)
}

/// Prove a = b into a fresh CDProof; return its proof of (= a b), or None.
fn proveIn(
    f: &Fixture,
    rdpc: &mut RewriteDbProofCons,
    a: &Node,
    b: &Node,
    tmode: TheoryRewriteMode,
) -> Option<Pf> {
    let cdp = CDProof::new(&f.pnm, None, "rewrite_proofs", true);
    if !rdpc.prove(&cdp, a, b, REC_LIMIT, STEP_LIMIT, tmode) {
        return None;
    }
    Some(cdp.getProofFor(&a.eqNode(b)))
}

/// Prove a = b with the RARE rules alone, as ProofPostprocessDsl does for the
/// subgoals that theory rewrites leave (MACRO_THEORY_REWRITE_RCONS_SIMPLE).
fn prove(f: &Fixture, rdpc: &mut RewriteDbProofCons, a: &Node, b: &Node) -> Option<Pf> {
    proveIn(f, rdpc, a, b, TheoryRewriteMode::NEVER)
}

/// The conclusions of the trusted steps of pf, with their trust ids.
fn trustedSteps(pf: &Pf) -> Vec<(Node, Node)> {
    let mut steps = Vec::new();
    let mut visit = vec![pf.clone()];
    while let Some(cur) = visit.pop() {
        if cur.getRule() == ProofRule::TRUST {
            steps.push((cur.getArguments()[0].clone(), cur.getResult()));
        }
        visit.extend(cur.getChildren());
    }
    steps
}

/// Check that pf proves eq without assumptions or trusted steps, check each
/// of its steps again, and return the DSL rewrites it uses, with their
/// substitutions.
fn checkClosed(f: &Fixture, pf: &Pf, eq: &Node) -> Vec<(ProofRewriteRule, Vec<Node>)> {
    assert_eq!(pf.getResult(), *eq);
    let mut free = Vec::new();
    getFreeAssumptions(pf, &mut free);
    assert!(free.is_empty(), "open proof of {eq:?}: {free:?}");
    let mut dsl = Vec::new();
    let mut seen = HashSet::new();
    let mut visit = vec![pf.clone()];
    while let Some(cur) = visit.pop() {
        if !seen.insert(Rc::as_ptr(&cur)) {
            continue;
        }
        let res = cur.getResult();
        assert_ne!(cur.getRule(), ProofRule::TRUST, "trusted step");
        assert_eq!(f.pc.check(&cur, &res), res, "{:?}", cur.getRule());
        if cur.getRule() == ProofRule::DSL_REWRITE {
            let args = cur.getArguments();
            let mut id = ProofRewriteRule::NONE;
            assert!(getRewriteRule(&args[0], &mut id));
            dsl.push((id, args[1..].to_vec()));
        }
        visit.extend(cur.getChildren());
    }
    dsl
}

/// The safe binary proves the rewrite (not (not p)) = p by
/// bool-double-not-elim with the argument p (cvc5 --dump-proofs
/// --proof-granularity=dsl-rewrite on an input asserting (not (not (not (not
/// p))))).
#[test]
fn a_single_rare_rule_proves_double_negation() {
    let f = fixture();
    let mut rdpc = RewriteDbProofCons::new(&f.env, &f.rdb);
    let p = boolVar(&f.nm, "p");
    let a = p.notNode().notNode();
    let pf = prove(&f, &mut rdpc, &a, &p).expect("proved");
    let dsl = checkClosed(&f, &pf, &a.eqNode(&p));
    assert_eq!(
        dsl,
        vec![(ProofRewriteRule::BOOL_DOUBLE_NOT_ELIM, vec![p.clone()])]
    );
}

/// Two applications of the rule, found by matching the left hand side and
/// proving the rest by transitivity.

#[test]
fn rules_chain_through_transitivity() {
    let f = fixture();
    let mut rdpc = RewriteDbProofCons::new(&f.env, &f.rdb);
    let p = boolVar(&f.nm, "p");
    let a = p.notNode().notNode().notNode().notNode();
    let pf = prove(&f, &mut rdpc, &a, &p).expect("proved");
    let dsl = checkClosed(&f, &pf, &a.eqNode(&p));
    assert!(!dsl.is_empty());
    assert!(
        dsl.iter()
            .all(|(id, _)| *id == ProofRewriteRule::BOOL_DOUBLE_NOT_ELIM)
    );
}

/// Rules of the builtin theory and of equality, and the builtin tactics.
#[test]
fn builtin_and_equality_rules_and_tactics() {
    let f = fixture();
    let nm = &f.nm;
    let mut rdpc = RewriteDbProofCons::new(&f.env, &f.rdb);
    let (p, q) = (boolVar(nm, "p"), boolVar(nm, "q"));
    let tt = nm.mkConst(&true);

    // (= p p) = true, by eq-refl
    let refl = p.eqNode(&p);
    let pf = prove(&f, &mut rdpc, &refl, &tt).expect("proved");
    let dsl = checkClosed(&f, &pf, &refl.eqNode(&tt));
    assert_eq!(dsl, vec![(ProofRewriteRule::EQ_REFL, vec![p.clone()])]);

    // (ite true p q) = p
    let ite = nm.mkNode(Kind::ITE, &[tt.clone(), p.clone(), q.clone()]);
    let pf = prove(&f, &mut rdpc, &ite, &p).expect("proved");
    checkClosed(&f, &pf, &ite.eqNode(&p));

    // (and p q p) = (and p q), by ACI normalization
    let and3 = nm.mkNode(Kind::AND, &[p.clone(), q.clone(), p.clone()]);
    let and2 = nm.mkNode(Kind::AND, &[p.clone(), q.clone()]);
    let pf = prove(&f, &mut rdpc, &and3, &and2).expect("proved");
    assert!(checkClosed(&f, &pf, &and3.eqNode(&and2)).is_empty());
}

/// bool-or-de-morgan is a fixed-point rule: its steps are assembled by a
/// term conversion, whose generator holds the proofs of the steps.
#[test]
fn a_fixed_point_rule_is_applied_along_its_context() {
    let f = fixture();
    let nm = &f.nm;
    let mut rdpc = RewriteDbProofCons::new(&f.env, &f.rdb);
    let xs: Vec<Node> = ["a", "b", "c", "d"]
        .iter()
        .map(|n| boolVar(nm, n))
        .collect();
    let a = nm.mkNode(Kind::OR, &xs).notNode();
    let negs: Vec<Node> = xs.iter().map(|x| x.notNode()).collect();
    let b = nm.mkNode(Kind::AND, &negs);
    let pf = prove(&f, &mut rdpc, &a, &b).expect("proved");
    let dsl = checkClosed(&f, &pf, &a.eqNode(&b));
    let steps = dsl
        .iter()
        .filter(|(id, _)| *id == ProofRewriteRule::BOOL_OR_DE_MORGAN)
        .count();
    assert_eq!(steps, 3, "{dsl:?}");
}

/// With theory rewrites allowed (STANDARD), the Boolean NNF macro, a pre-DSL
/// theory rewrite, proves double negation, and leaves its own steps trusted
/// (MACRO_THEORY_REWRITE_RCONS_SIMPLE); proving those again with the RARE
/// rules gives the proof of the safe binary above.
#[test]
fn theory_rewrites_leave_subgoals_for_the_rare_rules() {
    let f = fixture();
    let mut rdpc = RewriteDbProofCons::new(&f.env, &f.rdb);
    let p = boolVar(&f.nm, "p");
    let a = p.notNode().notNode();
    let pf = proveIn(&f, &mut rdpc, &a, &p, TheoryRewriteMode::STANDARD).expect("proved");
    assert_eq!(pf.getResult(), a.eqNode(&p));
    let simple = mkTrustId(&f.nm, TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE);
    let subgoals = trustedSteps(&pf);
    assert!(!subgoals.is_empty());
    for (id, goal) in subgoals {
        assert_eq!(id, simple);
        let sub = prove(&f, &mut rdpc, &Node::from(&goal[0]), &Node::from(&goal[1]))
            .expect("subgoal proved");
        let dsl = checkClosed(&f, &sub, &goal);
        assert_eq!(
            dsl,
            vec![(ProofRewriteRule::BOOL_DOUBLE_NOT_ELIM, vec![p.clone()])]
        );
    }
}

/// What does not hold is not proven, and the search ends.
#[test]
fn false_equalities_are_not_proven() {
    let f = fixture();
    let mut rdpc = RewriteDbProofCons::new(&f.env, &f.rdb);
    let (p, q) = (boolVar(&f.nm, "p"), boolVar(&f.nm, "q"));
    assert!(prove(&f, &mut rdpc, &p, &q).is_none());
    assert!(prove(&f, &mut rdpc, &p.notNode(), &p).is_none());
}

/// The builtin checker checks a DSL_REWRITE step against the database: the
/// rule's conclusion under the substitution, with its conditions as
/// premises; and ENCODE_EQ_INTRO against the RARE term converter.
#[test]
fn the_builtin_checker_consults_the_rewrite_database() {
    let f = fixture();
    let nm = &f.nm;
    let p = boolVar(nm, "p");
    let rule = mkRewriteRuleNode(nm, ProofRewriteRule::BOOL_DOUBLE_NOT_ELIM);
    let a = p.notNode().notNode();
    let res = f.pc.checkDebug(
        ProofRule::DSL_REWRITE,
        &[],
        &[rule.clone(), p.clone()],
        &Node::null(),
    );
    assert_eq!(res, a.eqNode(&p));
    // wrong number of arguments for the rule's variables
    let res = f.pc.checkDebug(
        ProofRule::DSL_REWRITE,
        &[],
        std::slice::from_ref(&rule),
        &Node::null(),
    );
    assert!(res.isNull());
    // a premise the rule does not have
    let res = f.pc.checkDebug(
        ProofRule::DSL_REWRITE,
        std::slice::from_ref(&p),
        &[rule, p.clone()],
        &Node::null(),
    );
    assert!(res.isNull());
    // a term the converter leaves alone is equal to itself
    let res = f.pc.checkDebug(
        ProofRule::ENCODE_EQ_INTRO,
        &[],
        std::slice::from_ref(&a),
        &Node::null(),
    );
    assert_eq!(res, a.eqNode(&a));
}

/// ProofPostprocessDsl replaces the trusted steps of a proof in place: a
/// rewrite left by a theory rewrite, proven by the RARE rules alone; a
/// formula, proven equal to true and concluded by TRUE_ELIM; and a step it
/// cannot prove, which stays.
#[test]
fn the_dsl_postprocessor_replaces_trusted_steps_in_place() {
    let f = fixture();
    let nm = &f.nm;
    let (p, q) = (boolVar(nm, "p"), boolVar(nm, "q"));
    let dneg = p.notNode().notNode().eqNode(&p);
    let taut = nm.mkNode(Kind::OR, &[p.clone(), p.notNode()]);
    let unproven = p.eqNode(&q);
    let trusted = |id, conc: &Node| f.pnm.mkTrustedNode(id, &[], &[], conc).unwrap();
    let pfs = vec![
        trusted(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE, &dneg),
        trusted(TrustId::NONE, &taut),
        trusted(TrustId::NONE, &unproven),
    ];
    let mut ppdsl = ProofPostprocessDsl::new(&f.env, &f.rdb);
    ppdsl.reconstruct(&pfs);

    let dsl = checkClosed(&f, &pfs[0], &dneg);
    assert_eq!(
        dsl,
        vec![(ProofRewriteRule::BOOL_DOUBLE_NOT_ELIM, vec![p.clone()])]
    );
    assert_eq!(pfs[1].getRule(), ProofRule::TRUE_ELIM);
    let dsl = checkClosed(&f, &pfs[1], &taut);
    assert!(
        dsl.iter()
            .any(|(id, _)| *id == ProofRewriteRule::BOOL_OR_TAUT),
        "{dsl:?}"
    );
    assert_eq!(pfs[2].getRule(), ProofRule::TRUST);
    assert_eq!(pfs[2].getResult(), unproven);
}

/// A trusted rewrite that theory rewrites may prove (STANDARD) goes through
/// the Boolean NNF macro, whose own trusted steps the updater visits again
/// and proves by the RARE rules. The safe binary's proof of this rewrite
/// (cvc5 --dump-proofs --proof-granularity=dsl-rewrite, on an input that
/// asserts (not (not (not (not p))))) has two steps of bool-double-not-elim
/// with argument p, two of cong and one of trans.
#[test]
fn the_dsl_postprocessor_revisits_what_a_theory_rewrite_leaves() {
    let f = fixture();
    let p = boolVar(&f.nm, "p");
    let eq = p.notNode().notNode().notNode().notNode().eqNode(&p);
    let pf = f.pnm.mkTrustedNode(TrustId::NONE, &[], &[], &eq).unwrap();
    let mut ppdsl = ProofPostprocessDsl::new(&f.env, &f.rdb);
    ppdsl.reconstruct(std::slice::from_ref(&pf));
    let dsl = checkClosed(&f, &pf, &eq);
    assert!(!dsl.is_empty());
    assert!(
        dsl.iter()
            .all(|step| *step == (ProofRewriteRule::BOOL_DOUBLE_NOT_ELIM, vec![p.clone()])),
        "{dsl:?}"
    );
    let mut rules = Vec::new();
    let mut visit = vec![pf.clone()];
    while let Some(cur) = visit.pop() {
        rules.push(cur.getRule());
        visit.extend(cur.getChildren());
    }
    assert!(rules.contains(&ProofRule::CONG), "{rules:?}");
    assert!(rules.contains(&ProofRule::TRANS), "{rules:?}");
}

/// Check every step of pf again, and that none is trusted or a macro that
/// the postprocessor expands; return the rules used and the free
/// assumptions.
fn checkExpanded(f: &Fixture, pf: &Pf) -> (BTreeSet<ProofRule>, BTreeSet<Node>) {
    let mut rules = BTreeSet::new();
    let mut seen = HashSet::new();
    let mut visit = vec![pf.clone()];
    while let Some(cur) = visit.pop() {
        if !seen.insert(Rc::as_ptr(&cur)) {
            continue;
        }
        let id = cur.getRule();
        rules.insert(id);
        assert!(
            !matches!(
                id,
                ProofRule::TRUST
                    | ProofRule::TRUST_THEORY_REWRITE
                    | ProofRule::MACRO_SR_EQ_INTRO
                    | ProofRule::MACRO_SR_PRED_INTRO
                    | ProofRule::MACRO_SR_PRED_ELIM
                    | ProofRule::MACRO_SR_PRED_TRANSFORM
                    | ProofRule::MACRO_REWRITE
                    | ProofRule::SUBS
                    | ProofRule::CHAIN_M_RESOLUTION
            ),
            "{id:?} proving {:?} is left",
            cur.getResult()
        );
        if id != ProofRule::ASSUME {
            let res = cur.getResult();
            assert_eq!(f.pc.check(&cur, &res), res, "{id:?}");
        }
        visit.extend(cur.getChildren());
    }
    let mut free = Vec::new();
    getFreeAssumptions(pf, &mut free);
    (rules, free.into_iter().collect())
}

/// The postprocessor as the proof manager configures it at the granularity
/// of RARE rewrites, also expanding CHAIN_M_RESOLUTION
/// (--proof-chain-m-res=false).
fn postprocessor(f: &Fixture) -> ProofPostprocess {
    let mut pp = ProofPostprocess::new(&f.env, Some(&f.rdb), None);
    for r in [
        ProofRule::MACRO_SR_EQ_INTRO,
        ProofRule::MACRO_SR_PRED_INTRO,
        ProofRule::MACRO_SR_PRED_ELIM,
        ProofRule::MACRO_SR_PRED_TRANSFORM,
        ProofRule::CHAIN_M_RESOLUTION,
        ProofRule::MACRO_ARITH_SCALE_SUM_UB,
        ProofRule::SUBS,
        ProofRule::MACRO_REWRITE,
    ] {
        pp.setEliminateRule(r);
    }
    pp.setEliminateAllTrustedRules();
    pp.setEliminateRule(ProofRule::MACRO_STRING_INFERENCE);
    pp.setEliminateRule(ProofRule::MACRO_BV_BITBLAST);
    pp.setEliminateRule(ProofRule::TRUST);
    pp
}

/// Postprocess pf as above, with a preprocessing proof generator that has no
/// steps, so that every assumption stays one.
fn postprocess(f: &Fixture, pf: &Pf) {
    let pppg: Rc<dyn ProofGenerator> =
        Rc::new(CDProof::new(&f.pnm, None, "no preprocessing", false));
    postprocessor(f).process(pf, Some(&pppg));
}

/// Rewriting with proofs gives the rewritten form of rewriting without them,
/// and a proof of the rewrite made of the theory rewriter's steps, also for
/// a term rewritten before without proofs.
#[test]
fn rewriting_with_proofs_records_the_theory_rewrites() {
    let f = fixture();
    let nm = &f.nm;
    let rr = f.env.getRewriter();
    let (p, q) = (boolVar(nm, "p"), boolVar(nm, "q"));
    for (i, n) in [
        nm.mkNode(Kind::AND, &[p.clone(), q.notNode().notNode()]),
        nm.mkNode(Kind::OR, &[p.clone(), p.notNode().notNode()]),
    ]
    .into_iter()
    .enumerate()
    {
        if i == 1 {
            // in the caches without proofs first
            rr.rewrite(&n);
        }
        let ret = rr.rewrite(&n);
        let trn = rr.rewriteWithProof(&n, None);
        assert_eq!(trn.getNode(), ret);
        assert_eq!(trn.getProven(), n.eqNode(&ret));
        let pf = trn.toProofNode().expect("a proof of the rewrite");
        assert_eq!(pf.getResult(), n.eqNode(&ret));
        let mut free = Vec::new();
        getFreeAssumptions(&pf, &mut free);
        assert!(free.is_empty(), "{free:?}");
        let mut rules = BTreeSet::new();
        let mut visit = vec![pf];
        while let Some(cur) = visit.pop() {
            rules.insert(cur.getRule());
            visit.extend(cur.getChildren());
        }
        assert!(
            rules.contains(&ProofRule::TRUST_THEORY_REWRITE),
            "{rules:?}"
        );
    }
}

/// A transformation by rewriting becomes equality resolution with a proof of
/// the rewrite in RARE rules.
#[test]
fn the_postprocessor_expands_a_transformation_by_rewriting() {
    let f = fixture();
    let nm = &f.nm;
    let (p, q) = (boolVar(nm, "p"), boolVar(nm, "q"));
    let a = nm.mkNode(Kind::AND, &[p.clone(), q.notNode().notNode()]);
    let b = nm.mkNode(Kind::AND, &[p.clone(), q.clone()]);
    let pf = f
        .pnm
        .mkNode(
            ProofRule::MACRO_SR_PRED_TRANSFORM,
            &[f.pnm.mkAssume(&a)],
            std::slice::from_ref(&b),
            &b,
        )
        .unwrap();
    postprocess(&f, &pf);
    assert_eq!(pf.getResult(), b);
    assert_eq!(pf.getRule(), ProofRule::EQ_RESOLVE);
    let (rules, free) = checkExpanded(&f, &pf);
    assert_eq!(free, BTreeSet::from([a]));
    assert!(rules.contains(&ProofRule::DSL_REWRITE), "{rules:?}");
}

/// A trusted step whose conclusion rewrites to true is proven by rewriting.
#[test]
fn the_postprocessor_proves_a_trusted_tautology_by_rewriting() {
    let f = fixture();
    let nm = &f.nm;
    let p = boolVar(nm, "p");
    let taut = nm.mkNode(Kind::OR, &[p.clone(), p.notNode()]);
    let pf = f
        .pnm
        .mkTrustedNode(TrustId::THEORY_LEMMA, &[], &[], &taut)
        .unwrap();
    postprocess(&f, &pf);
    assert_eq!(pf.getResult(), taut);
    assert_eq!(pf.getRule(), ProofRule::TRUE_ELIM);
    let (_, free) = checkExpanded(&f, &pf);
    assert!(free.is_empty(), "{free:?}");
}

/// A substitution whose later entry mentions the variable of an earlier one
/// is proven by congruence, after proving the updated entry.
#[test]
fn the_postprocessor_expands_substitutions_by_congruence() {
    let f = fixture();
    let nm = &f.nm;
    let fty = nm.mkFunctionType(&nm.booleanType(), &nm.booleanType());
    let fun = NodeManager::mkDummySkolem("f", &fty, None);
    let h = NodeManager::mkDummySkolem("h", &fty, None);
    let app = |g: &Node, x: &Node| nm.mkNode(Kind::APPLY_UF, &[g.clone(), x.clone()]);
    let (x, y, a) = (boolVar(nm, "x"), boolVar(nm, "y"), boolVar(nm, "a"));
    let xa = x.eqNode(&a);
    let yhx = y.eqNode(&app(&h, &x));
    let t = nm.mkNode(Kind::AND, &[app(&fun, &x), app(&fun, &y)]);
    let ts = nm.mkNode(Kind::AND, &[app(&fun, &a), app(&fun, &app(&h, &a))]);
    let eq = t.eqNode(&ts);
    let pf = f
        .pnm
        .mkNode(
            ProofRule::SUBS,
            &[f.pnm.mkAssume(&xa), f.pnm.mkAssume(&yhx)],
            std::slice::from_ref(&t),
            &eq,
        )
        .unwrap();
    postprocess(&f, &pf);
    assert_eq!(pf.getResult(), eq);
    let (rules, free) = checkExpanded(&f, &pf);
    assert_eq!(free, BTreeSet::from([xa, yhx]));
    assert!(rules.contains(&ProofRule::CONG), "{rules:?}");
    assert!(rules.contains(&ProofRule::TRANS), "{rules:?}");
}

/// Assumptions are connected to their proofs from preprocessing; one that
/// has none stays an assumption.
#[test]
fn the_postprocessor_connects_preprocessing_proofs() {
    let f = fixture();
    let nm = &f.nm;
    let (p, q) = (boolVar(nm, "p"), boolVar(nm, "q"));
    let pq = nm.mkNode(Kind::AND, &[p.clone(), q.clone()]);
    let pppg = Rc::new(CDProof::new(&f.pnm, None, "preprocessing", false));
    pppg.addStep(
        &p,
        ProofRule::AND_ELIM,
        std::slice::from_ref(&pq),
        &[nm.mkConstInt(&0.into())],
        false,
        CDPOverwrite::ASSUME_ONLY,
    );
    let pppg: Rc<dyn ProofGenerator> = pppg;
    let falsity = nm.mkConst(&false);
    let pf = f
        .pnm
        .mkNode(
            ProofRule::CONTRA,
            &[f.pnm.mkAssume(&p), f.pnm.mkAssume(&p.notNode())],
            &[],
            &falsity,
        )
        .unwrap();
    postprocessor(&f).process(&pf, Some(&pppg));
    let (rules, free) = checkExpanded(&f, &pf);
    assert_eq!(free, BTreeSet::from([pq, p.notNode()]));
    assert!(rules.contains(&ProofRule::AND_ELIM), "{rules:?}");
}

/// Multiset resolution whose clause has the literals of the conclusion in
/// another order becomes resolution and reordering.
#[test]
fn the_postprocessor_expands_multiset_resolution() {
    let f = fixture();
    let nm = &f.nm;
    let (a, b, c) = (boolVar(nm, "a"), boolVar(nm, "b"), boolVar(nm, "c"));
    let tt = nm.mkConst(&true);
    let abc = nm.mkNode(Kind::OR, &[a.clone(), b.clone(), c.clone()]);
    let conc = nm.mkNode(Kind::OR, &[c.clone(), b.clone()]);
    let pols = nm.mkNode(Kind::SEXPR, std::slice::from_ref(&tt));
    let lits = nm.mkNode(Kind::SEXPR, std::slice::from_ref(&a));
    let pf = f
        .pnm
        .mkNode(
            ProofRule::CHAIN_M_RESOLUTION,
            &[f.pnm.mkAssume(&abc), f.pnm.mkAssume(&a.notNode())],
            &[conc.clone(), pols, lits],
            &conc,
        )
        .unwrap();
    postprocess(&f, &pf);
    assert_eq!(pf.getRule(), ProofRule::REORDERING);
    assert_eq!(pf.getChildren()[0].getRule(), ProofRule::CHAIN_RESOLUTION);
    let (_, free) = checkExpanded(&f, &pf);
    assert_eq!(free, BTreeSet::from([abc, a.notNode()]));
}

/// pf as an indented tree of rule, conclusion and arguments, the first
/// argument of a trusted step or a RARE rewrite by name, since eikon numbers
/// those identifiers without what safe mode deletes.
fn printTree(pf: &Pf, indent: usize, out: &mut String) {
    let r = pf.getRule();
    out.push_str(&format!(
        "{}{r} {}",
        " ".repeat(indent),
        pf.getResult().toString()
    ));
    let args = pf.getArguments();
    if !args.is_empty() {
        out.push_str(" :args");
        for (i, a) in args.iter().enumerate() {
            out.push(' ');
            let mut tid = TrustId::NONE;
            let mut prr = ProofRewriteRule::NONE;
            if i == 0 && r == ProofRule::TRUST && getTrustId(a, &mut tid) {
                out.push_str(&tid.to_string());
            } else if i == 0
                && matches!(r, ProofRule::DSL_REWRITE | ProofRule::THEORY_REWRITE)
                && getRewriteRule(a, &mut prr)
            {
                out.push_str(&prr.to_string());
            } else {
                out.push_str(&a.toString());
            }
        }
    }
    out.push('\n');
    for c in pf.getChildren() {
        printTree(&c, indent + 2, out);
    }
}

/// The proofs of the tests above, postprocessed by cvc5's own code (a driver
/// linked with the pinned build that makes them in this order, on one node
/// manager, and prints them as printTree does).
#[test]
fn the_postprocessor_expands_as_cvc5_does() {
    let f = fixture();
    let nm = &f.nm;
    let mut out = String::new();
    let mut postprocessed = |pf: Pf, pppg: Option<Rc<dyn ProofGenerator>>| {
        let pppg =
            pppg.unwrap_or_else(|| Rc::new(CDProof::new(&f.pnm, None, "no preprocessing", false)));
        postprocessor(&f).process(&pf, Some(&pppg));
        printTree(&pf, 0, &mut out);
        out.push_str("--\n");
    };
    let (p, q) = (boolVar(nm, "p"), boolVar(nm, "q"));
    // a transformation by rewriting
    let a = nm.mkNode(Kind::AND, &[p.clone(), q.notNode().notNode()]);
    let b = nm.mkNode(Kind::AND, &[p.clone(), q.clone()]);
    postprocessed(
        f.pnm
            .mkNode(
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                &[f.pnm.mkAssume(&a)],
                std::slice::from_ref(&b),
                &b,
            )
            .unwrap(),
        None,
    );
    // a trusted tautology
    let taut = nm.mkNode(Kind::OR, &[p.clone(), p.notNode()]);
    postprocessed(
        f.pnm
            .mkTrustedNode(TrustId::THEORY_LEMMA, &[], &[], &taut)
            .unwrap(),
        None,
    );
    // a substitution
    let fty = nm.mkFunctionType(&nm.booleanType(), &nm.booleanType());
    let fun = NodeManager::mkDummySkolem("f", &fty, None);
    let h = NodeManager::mkDummySkolem("h", &fty, None);
    let app = |g: &Node, x: &Node| nm.mkNode(Kind::APPLY_UF, &[g.clone(), x.clone()]);
    let (x, y, a) = (boolVar(nm, "x"), boolVar(nm, "y"), boolVar(nm, "a"));
    let xa = x.eqNode(&a);
    let yhx = y.eqNode(&app(&h, &x));
    let t = nm.mkNode(Kind::AND, &[app(&fun, &x), app(&fun, &y)]);
    let ts = nm.mkNode(Kind::AND, &[app(&fun, &a), app(&fun, &app(&h, &a))]);
    postprocessed(
        f.pnm
            .mkNode(
                ProofRule::SUBS,
                &[f.pnm.mkAssume(&xa), f.pnm.mkAssume(&yhx)],
                std::slice::from_ref(&t),
                &t.eqNode(&ts),
            )
            .unwrap(),
        None,
    );
    // preprocessing
    let pq = nm.mkNode(Kind::AND, &[p.clone(), q.clone()]);
    let pppg = Rc::new(CDProof::new(&f.pnm, None, "preprocessing", false));
    pppg.addStep(
        &p,
        ProofRule::AND_ELIM,
        std::slice::from_ref(&pq),
        &[nm.mkConstInt(&0.into())],
        false,
        CDPOverwrite::ASSUME_ONLY,
    );
    postprocessed(
        f.pnm
            .mkNode(
                ProofRule::CONTRA,
                &[f.pnm.mkAssume(&p), f.pnm.mkAssume(&p.notNode())],
                &[],
                &nm.mkConst(&false),
            )
            .unwrap(),
        Some(pppg),
    );
    // multiset resolution
    let (a, b, c) = (boolVar(nm, "a"), boolVar(nm, "b"), boolVar(nm, "c"));
    let tt = nm.mkConst(&true);
    let abc = nm.mkNode(Kind::OR, &[a.clone(), b.clone(), c.clone()]);
    let conc = nm.mkNode(Kind::OR, &[c.clone(), b.clone()]);
    postprocessed(
        f.pnm
            .mkNode(
                ProofRule::CHAIN_M_RESOLUTION,
                &[f.pnm.mkAssume(&abc), f.pnm.mkAssume(&a.notNode())],
                &[
                    conc.clone(),
                    nm.mkNode(Kind::SEXPR, std::slice::from_ref(&tt)),
                    nm.mkNode(Kind::SEXPR, std::slice::from_ref(&a)),
                ],
                &conc,
            )
            .unwrap(),
        None,
    );
    // The empty arguments of bool-or-taut are its empty lists.
    assert_eq!(out, CVC5_POSTPROCESSED);
}

/// What cvc5 prints for the test above.
const CVC5_POSTPROCESSED: &str = r#"EQ_RESOLVE (and p_1 q_2)
  ASSUME (and p_1 (not (not q_2))) :args (and p_1 (not (not q_2)))
  NARY_CONG (= (and p_1 (not (not q_2))) (and p_1 q_2)) :args (and p_1 (not (not q_2)))
    REFL (= p_1 p_1) :args p_1
    DSL_REWRITE (= (not (not q_2)) q_2) :args bool-double-not-elim q_2
--
TRUE_ELIM (or p_1 (not p_1))
  DSL_REWRITE (= (or p_1 (not p_1)) true) :args bool-or-taut  p_1  
--
NARY_CONG (= (and (f_3 x_5) (f_3 y_6)) (and (f_3 a_7) (f_3 (h_4 a_7)))) :args (and (f_3 x_5) (f_3 y_6))
  CONG (= (f_3 x_5) (f_3 a_7)) :args (f_3 x_5)
    ASSUME (= x_5 a_7) :args (= x_5 a_7)
  CONG (= (f_3 y_6) (f_3 (h_4 a_7))) :args (f_3 y_6)
    TRANS (= y_6 (h_4 a_7))
      ASSUME (= y_6 (h_4 x_5)) :args (= y_6 (h_4 x_5))
      CONG (= (h_4 x_5) (h_4 a_7)) :args (h_4 x_5)
        ASSUME (= x_5 a_7) :args (= x_5 a_7)
--
CONTRA false
  AND_ELIM p_1 :args 0
    ASSUME (and p_1 q_2) :args (and p_1 q_2)
  ASSUME (not p_1) :args (not p_1)
--
REORDERING (or c_10 b_9) :args (or c_10 b_9)
  CHAIN_RESOLUTION (or b_9 c_10) :args (true) (a_8)
    ASSUME (or a_8 b_9 c_10) :args (or a_8 b_9 c_10)
    ASSUME (not a_8) :args (not a_8)
--
"#;
