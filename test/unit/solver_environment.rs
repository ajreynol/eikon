use std::rc::Rc;

use eikon::base::exception::catch;
use eikon::expr::node::TypeCheckingExceptionPrivate;
use eikon::expr::skolem_manager::SkolemManager;
use eikon::options::proof_options::ProofCheckMode;
use eikon::options::smt_options::ProofMode;
use eikon::proof::annotation_id::mkAnnotationId;
use eikon::proof::lazy_proof::LazyCDProof;
use eikon::proof::method_id::{MethodId, addMethodIds, getMethodIds};
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_node_updater::{ProofNodeUpdater, ProofNodeUpdaterCallback};
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::trust_node::TrustNode;
use eikon::prop::proof_post_processor::ProofPostprocess;
use eikon::prop::registrar::Registrar;
use eikon::prop::sat_solver_types::SatValue;
use eikon::smt::assertions::Assertions;
use eikon::smt::env::Env;
use eikon::smt::env_obj::EnvObj;
use eikon::smt::illegal_checker::IllegalChecker;
use eikon::smt::logic_exception::{LogicException, SafeLogicException};
use eikon::smt::term_formula_removal::RemoveTermFormulas;
use eikon::smt::witness_form::{WitnessFormGenerator, WitnessReq};
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::incomplete_id::IncompleteId;
use eikon::theory::quantifiers::proof_checker::QuantifiersProofRuleChecker;
use eikon::theory::skolem_lemma::SkolemLemma;
use eikon::theory::theory::Effort;
use eikon::theory::theory_engine::TheoryEngine;
use eikon::theory::theory_preprocessor::TheoryPreprocessor;
use eikon::theory::trust_substitutions::TrustSubstitutionMap;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_ARRAYS, THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::{
    AnnotationId, ArrayStoreAll, Kind, LogicInfo, Node, NodeManager, Options, ProofRule, Rational,
    TNode,
};

#[test]
fn boolean_term_skolems_follow_user_scope() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    env.setLogicInfo(LogicInfo::fromLogicString("QF_UF"));
    let obj = EnvObj::new(&env);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    assert_eq!(obj.logicInfo().getLogicString(), "QF_UF");
    assert_eq!(env.theoryOf_node(&p), THEORY_BOOL);

    let user = obj.userContext();
    let sat = obj.context();
    assert!(!Rc::ptr_eq(&user, &sat));
    user.push();
    sat.push();
    env.registerBooleanTermSkolem(&p);
    assert_eq!(env.theoryOf_node(&p), THEORY_UF);
    sat.pop();
    assert!(env.isBooleanTermSkolem(&p));
    user.pop();
    assert_eq!(env.theoryOf_node(&p), THEORY_BOOL);

    let sort = nm.mkSort();
    assert_eq!(env.theoryOf(&sort), THEORY_UF);
    env.setUninterpretedSortOwner(THEORY_ARRAYS);
    assert_eq!(env.theoryOf(&sort), THEORY_ARRAYS);
    assert!(!env.isFiniteType(&sort));
    obj.options()
        .borrow_mut()
        .write_quantifiers()
        .finiteModelFind = true;
    assert!(env.isFiniteType(&sort));
    assert!(!env.isFirstClassType(&nm.regExpType()));
}

#[test]
fn proof_mode_uses_the_shared_solver_options_and_a_nonowning_manager() {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_smt().proofMode = ProofMode::FULL;
    let env = Env::new(&nm, Some(&opts));
    assert!(!env.isProofProducing());
    let options = env.getOptions();
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        options.borrow().proof().proofCheck,
    ));
    let pnm = Rc::new(ProofNodeManager::new(
        &nm,
        &options,
        &env.getRewriter(),
        &pc,
    ));
    env.finishInit(Some(&pnm));
    assert!(env.isProofProducing() && env.isSatProofProducing() && env.isTheoryProofProducing());

    options.borrow_mut().write_smt().proofMode = ProofMode::PP_ONLY;
    assert!(env.isProofProducing() && !env.isSatProofProducing() && !env.isTheoryProofProducing());
    assert_eq!(opts.smt().proofMode, ProofMode::FULL);
    drop(pnm);
    assert!(!env.isProofProducing());
}

fn eager_proof_environment(nm: &NodeManager) -> (Rc<Env>, Rc<ProofNodeManager>) {
    let mut opts = Options::default();
    opts.write_smt().produceProofs = true;
    opts.write_smt().proofMode = ProofMode::FULL;
    opts.write_proof().proofCheck = ProofCheckMode::EAGER;
    let env = Env::new(nm, Some(&opts));
    let rew = env.getRewriter();
    rew.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(nm))));
    rew.registerTheoryRewriter(
        THEORY_BUILTIN,
        Some(Rc::new(TheoryBuiltinRewriter::new(nm))),
    );
    rew.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(nm))));
    let pc = Rc::new(ProofChecker::new(
        &env.getStatisticsRegistry(),
        ProofCheckMode::EAGER,
    ));
    Rc::new(BuiltinProofRuleChecker::new(nm, &rew, &env)).registerTo(&pc);
    Rc::new(BoolProofRuleChecker::new(nm)).registerTo(&pc);
    Rc::new(UfProofRuleChecker::new(nm)).registerTo(&pc);
    Rc::new(QuantifiersProofRuleChecker::new(nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(nm, &env.getOptions(), &rew, &pc));
    env.finishInit(Some(&pnm));
    (env, pnm)
}

#[test]
fn sat_proof_postprocessor_imports_clause_proofs_and_blocks_them_until_pop() {
    let nm = NodeManager::new();
    let (env, pnm) = eager_proof_environment(&nm);
    let user = env.getUserContext();
    let cnf = Rc::new(LazyCDProof::new(
        &pnm,
        None,
        Some(&user),
        "cnf",
        false,
        true,
    ));
    let external = Rc::new(CDProof::new(&pnm, None, "external", false));
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let not_p = p.notNode();
    let nn = not_p.notNode();
    let nnnn = nn.notNode().notNode();
    assert!(cnf.addStep(
        &nn,
        ProofRule::NOT_NOT_ELIM,
        std::slice::from_ref(&nnnn),
        &[],
        false,
        CDPOverwrite::ASSUME_ONLY
    ));
    assert!(external.addStep(
        &p,
        ProofRule::NOT_NOT_ELIM,
        std::slice::from_ref(&nn),
        &[],
        false,
        CDPOverwrite::ASSUME_ONLY
    ));

    let left = pnm.mkAssume(&p);
    let right = pnm.mkAssume(&p);
    let missing = pnm.mkAssume(&not_p);
    let root = pnm
        .mkNode(
            ProofRule::AND_INTRO,
            &[left.clone(), right.clone(), missing.clone()],
            &[],
            &Node::null(),
        )
        .unwrap();
    let mut post = ProofPostprocess::new(&env, &cnf);
    user.push();
    let pg: Rc<dyn ProofGenerator> = external;
    cnf.addLazyStep(&p, &pg, false, "test", false);

    post.process(&root);
    let leaf = left.getChildren()[0].clone();
    assert_eq!(left.getRule(), ProofRule::NOT_NOT_ELIM);
    assert_eq!(right.getRule(), ProofRule::NOT_NOT_ELIM);
    assert!(Rc::ptr_eq(&leaf, &right.getChildren()[0]));
    assert_eq!(missing.getRule(), ProofRule::ASSUME);
    post.process(&root);
    assert_eq!(leaf.getRule(), ProofRule::ASSUME);
    assert_eq!(leaf.getResult(), nn);

    user.pop();
    assert!(!cnf.hasStep(&p));
    assert!(!cnf.hasGenerator(&p));
    post.process(&root);
    assert_eq!(leaf.getRule(), ProofRule::NOT_NOT_ELIM);
    assert_eq!(leaf.getChildren()[0].getResult(), nnnn);
}

#[test]
fn proof_updater_tracks_scope_and_skips_children_on_request() {
    struct Record {
        stop: Node,
        replace: Node,
        visits: Vec<(ProofRule, Node, Vec<Node>)>,
        finalized: Vec<Node>,
    }
    impl ProofNodeUpdaterCallback for Record {
        fn shouldUpdate(&mut self, pf: &Pf, fa: &[Node], continueUpdate: &mut bool) -> bool {
            let res = pf.getResult();
            let rule = pf.getRule();
            let update = rule == ProofRule::ASSUME && res == self.replace;
            *continueUpdate = res != self.stop;
            self.visits.push((rule, res, fa.to_vec()));
            update
        }

        fn update(
            &mut self,
            res: &Node,
            _id: ProofRule,
            _children: &[Node],
            _args: &[Node],
            cdp: &CDProof,
            _continueUpdate: &mut bool,
        ) -> bool {
            cdp.addStep(
                res,
                ProofRule::REFL,
                &[],
                &[Node::from(&res[0])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            )
        }

        fn finalize(&mut self, pf: &Pf) {
            self.finalized.push(pf.getResult());
        }
    }

    let nm = NodeManager::new();
    let (env, pnm) = eager_proof_environment(&nm);
    let [p, qVar, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let q = qVar.eqNode(&qVar);
    let scoped = |a: &Node| {
        pnm.mkNode(
            ProofRule::SCOPE,
            &[pnm.mkAssume(a)],
            std::slice::from_ref(a),
            &Node::null(),
        )
        .unwrap()
    };
    let scope = scoped(&p);
    let stopped = scoped(&r);
    let scopedResult = scope.getResult();
    let stoppedResult = stopped.getResult();
    let qProof = pnm.mkAssume(&q);
    let and = pnm
        .mkNode(
            ProofRule::AND_INTRO,
            &[qProof.clone(), stopped, scope, qProof],
            &[],
            &Node::null(),
        )
        .unwrap();
    let mut callback = Record {
        stop: stoppedResult.clone(),
        replace: q.clone(),
        visits: Vec::new(),
        finalized: Vec::new(),
    };
    let mut updater = ProofNodeUpdater::new(&env, &mut callback, None, None);
    updater.setFreeAssumptions(std::slice::from_ref(&q));
    updater.process(&and);

    assert_eq!(
        callback.visits,
        vec![
            (ProofRule::AND_INTRO, and.getResult(), vec![q.clone()]),
            (ProofRule::ASSUME, q.clone(), vec![q.clone()]),
            (ProofRule::REFL, q.clone(), vec![q.clone()]),
            (ProofRule::SCOPE, scopedResult.clone(), vec![q.clone()]),
            (ProofRule::ASSUME, p.clone(), vec![q.clone(), p.clone()]),
            (ProofRule::SCOPE, stoppedResult, vec![q.clone()]),
        ]
    );
    assert_eq!(
        callback.finalized,
        vec![q, p, scopedResult, and.getResult()]
    );
}

#[test]
fn proof_updater_merges_open_proofs_into_closed_proofs_and_preserves_annotations() {
    struct NoUpdates;
    impl ProofNodeUpdaterCallback for NoUpdates {}

    let nm = NodeManager::new();
    let (env, pnm) = eager_proof_environment(&nm);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let eq = p.eqNode(&p);
    let closed = pnm.mkNode(ProofRule::REFL, &[], &[p], &eq).unwrap();
    let open = pnm.mkAssume(&eq);
    let note = mkAnnotationId(&nm, AnnotationId::NONE);
    let annotated = pnm
        .mkNode(
            ProofRule::ANNOTATE,
            std::slice::from_ref(&open),
            &[note],
            &eq,
        )
        .unwrap();
    let and = pnm
        .mkNode(
            ProofRule::AND_INTRO,
            &[closed.clone(), open.clone(), annotated.clone()],
            &[],
            &Node::null(),
        )
        .unwrap();
    let mut callback = NoUpdates;
    let mut updater = ProofNodeUpdater::new(&env, &mut callback, Some(true), None);
    updater.process(&and);
    let children = and.getChildren();
    assert!(Rc::ptr_eq(&children[0], &children[1]));
    assert!(Rc::ptr_eq(&children[2], &annotated));
    assert_eq!(annotated.getRule(), ProofRule::ANNOTATE);
    assert_eq!(open.getRule(), ProofRule::REFL);
    assert!(and.isClosed());

    let selection = pnm
        .mkNode(
            ProofRule::AND_ELIM,
            &[and],
            &[nm.mkConstInt(&Rational::from(0))],
            &eq,
        )
        .unwrap();
    updater.process(&selection);
    assert_eq!(selection.getRule(), ProofRule::REFL);
    assert!(selection.isClosed());
}

#[test]
fn proof_updater_keeps_an_and_elim_whose_selected_child_proves_another_fact() {
    // docs/cvc5-changes.md, "Pre-simplification loops on AND_ELIM over a
    // one-child AND_INTRO": cvc5 does not return here.
    struct NoUpdates;
    impl ProofNodeUpdaterCallback for NoUpdates {}

    let nm = NodeManager::new();
    let (env, pnm) = eager_proof_environment(&nm);
    let [a, b] = ["a", "b"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let ab = nm.mkNode(Kind::AND, (&a, &b));
    let assume = pnm.mkAssume(&ab);
    let intro = pnm
        .mkNode(ProofRule::AND_INTRO, &[assume], &[], &Node::null())
        .unwrap();
    assert_eq!(intro.getResult(), ab);
    let elim = pnm
        .mkNode(
            ProofRule::AND_ELIM,
            &[intro],
            &[nm.mkConstInt(&Rational::from(0))],
            &Node::null(),
        )
        .unwrap();
    let mut callback = NoUpdates;
    let mut updater = ProofNodeUpdater::new(&env, &mut callback, Some(true), None);
    updater.process(&elim);
    assert_eq!(elim.getRule(), ProofRule::AND_ELIM);
    assert_eq!(elim.getResult(), a);
}

#[test]
fn proof_updater_post_replacement_keeps_its_same_conclusion_child() {
    struct ReplacePost(Option<Pf>);
    impl ProofNodeUpdaterCallback for ReplacePost {
        fn shouldUpdatePost(&mut self, _pn: &Pf, _fa: &[Node]) -> bool {
            self.0.is_some()
        }

        fn updatePost(
            &mut self,
            _res: &Node,
            _id: ProofRule,
            _children: &[Node],
            _args: &[Node],
            cdp: &CDProof,
        ) -> bool {
            cdp.addProof(&self.0.take().unwrap(), CDPOverwrite::ASSUME_ONLY, false)
        }
    }

    let nm = NodeManager::new();
    let (env, pnm) = eager_proof_environment(&nm);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let eq = p.eqNode(&p);
    let refl = || {
        pnm.mkNode(ProofRule::REFL, &[], std::slice::from_ref(&p), &eq)
            .unwrap()
    };
    let root = refl();
    let leaf = refl();
    let scope = pnm
        .mkNode(ProofRule::SCOPE, std::slice::from_ref(&leaf), &[], &eq)
        .unwrap();
    let mut cb = ReplacePost(Some(scope));
    ProofNodeUpdater::new(&env, &mut cb, Some(true), None).process(&root);
    assert_eq!(root.getRule(), ProofRule::SCOPE);
    assert_eq!(root.getResult(), eq);
    assert!(Rc::ptr_eq(&root.getChildren()[0], &leaf));
    assert!(root.isClosed());
}

#[test]
fn witness_form_proofs_expand_nested_skolems_and_operators() {
    let nm = NodeManager::new();
    let (env, _pnm) = eager_proof_environment(&nm);
    let wf = WitnessFormGenerator::new(&env);
    let boolean = nm.booleanType();
    let p = NodeManager::mkDummySkolem("p", &boolean, None);
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&boolean, &boolean), None);
    let inner = SkolemManager::mkPurifySkolem(&p);
    let innerNot = inner.notNode();
    let outer = SkolemManager::mkPurifySkolem(&innerNot);
    let op = SkolemManager::mkPurifySkolem(&f);
    let lhs = nm.mkNode(Kind::APPLY_UF, (&op, &outer));
    let rhs = nm.mkNode(Kind::APPLY_UF, (&f, &p.notNode()));
    let eq = lhs.eqNode(&rhs);

    assert!(wf.getProofFor(&p).is_none());
    assert!(wf.getProofFor(&rhs.eqNode(&lhs)).is_none());
    let refl = wf.getProofFor(&p.eqNode(&p)).unwrap();
    assert_eq!(refl.getRule(), ProofRule::REFL);

    let user = env.getUserContext();
    user.push();
    let pf = wf.getProofFor(&eq).unwrap();
    assert_eq!(pf.getResult(), eq);
    assert!(pf.isClosed());
    let expected = [inner.eqNode(&p), outer.eqNode(&innerNot), op.eqNode(&f)];
    assert!(wf.getProofFor(&expected[1]).is_none());
    let skolemIntro = |wf: &WitnessFormGenerator| {
        for step in [&expected[0], &expected[2]] {
            assert_eq!(
                wf.getProofFor(step).unwrap().getRule(),
                ProofRule::SKOLEM_INTRO
            );
        }
    };
    skolemIntro(&wf);

    user.pop();
    skolemIntro(&wf);
    assert!(wf.getProofFor(&eq).unwrap().isClosed());
}

#[test]
fn witness_form_classifies_rewrite_and_conversion_steps() {
    let nm = NodeManager::new();
    let (env, _pnm) = eager_proof_environment(&nm);
    let wf = WitnessFormGenerator::new(&env);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let nn = p.notNode().notNode();
    let kp = SkolemManager::mkPurifySkolem(&p);
    let knn = SkolemManager::mkPurifySkolem(&nn);
    let method = MethodId::RW_IDENTITY;

    assert_eq!(
        wf.requiresWitnessFormTransform(&p, &p, method),
        WitnessReq::NONE
    );
    assert_eq!(
        wf.requiresWitnessFormTransform(&nn, &p, method),
        WitnessReq::REWRITE
    );
    assert_eq!(
        wf.requiresWitnessFormTransform(&kp, &p, method),
        WitnessReq::WITNESS
    );
    assert_eq!(
        wf.requiresWitnessFormTransform(&knn, &p, method),
        WitnessReq::WITNESS_AND_REWRITE
    );
    let not_false = nm.mkConst(&false).notNode();
    assert_eq!(
        wf.requiresWitnessFormIntro(&not_false, method),
        WitnessReq::REWRITE
    );
    assert_eq!(
        wf.requiresWitnessFormIntro(&not_false, MethodId::RW_REWRITE),
        WitnessReq::NONE
    );
}

#[test]
fn assertion_store_restores_global_definitions_and_rejects_non_boolean_assertions() {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_base().incrementalSolving = true;
    let env = Env::new(&nm, Some(&opts));
    env.finishInit(None);
    let user = env.getUserContext();
    let subs = env.getTopLevelSubstitutions();
    let mut assertions = Assertions::new(&env);
    let [p, local, global] = ["p", "local", "global"]
        .map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let globalDef = global.eqNode(&p.notNode());
    let localDef = local.eqNode(&p);
    assertions.assertFormula(&p);
    let invalid = nm.mkConstInt(&Rational::from(1));
    let error = catch(|| assertions.assertFormula(&invalid)).unwrap_err();
    assert_eq!(
        error
            .get::<TypeCheckingExceptionPrivate>()
            .unwrap()
            .getNode(),
        invalid
    );
    assert_eq!(assertions.getAssertionList().size(), 1);

    user.push();
    assertions.addDefineFunDefinition(globalDef.clone(), true);
    assert!(!subs.get().hasSubstitution(&global));
    assertions.addDefineFunDefinition(localDef.clone(), false);
    assertions.setAssumptions(&[p.notNode()]);
    assert_eq!(assertions.getAssumptions().as_slice(), &[p.notNode()]);
    assertions.refresh();
    assertions.refresh();
    let defs = assertions.getAssertionListDefinitions();
    assert_eq!(defs.size(), 2);
    assert_eq!(*defs.index(0), localDef);
    assert_eq!(*defs.index(1), globalDef);
    assert_eq!(subs.get().apply(&global, None), p.notNode());

    user.pop();
    assert_eq!(assertions.getAssertionList().size(), 1);
    assert!(assertions.getCurrentAssertionListDefitions().is_empty());
    assert!(!subs.get().hasSubstitution(&local));
    assert!(!subs.get().hasSubstitution(&global));
    assertions.refresh();
    assert_eq!(assertions.getAssertionListDefinitions().size(), 1);
    assert!(
        assertions
            .getCurrentAssertionListDefitions()
            .contains(&globalDef)
    );
    assert_eq!(subs.get().apply(&global, None), p.notNode());
}

#[test]
fn assertion_store_registers_quantified_definitions_and_constant_definition_proofs() {
    let nm = NodeManager::new();
    let (env, _pnm) = eager_proof_environment(&nm);
    let mut assertions = Assertions::new(&env);
    let user = env.getUserContext();
    let subs = env.getTopLevelSubstitutions();
    let boolean = nm.booleanType();
    let x = NodeManager::mkBoundVar("x", &boolean);
    let p = NodeManager::mkDummySkolem("p", &boolean, None);
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&boolean, &boolean), None);
    let constant = NodeManager::mkDummySkolem("constant", &boolean, None);
    let vars = nm.mkNode(Kind::BOUND_VAR_LIST, std::slice::from_ref(&x));
    let body = x.notNode().notNode();
    let definition = f.eqNode(&nm.mkNode(Kind::LAMBDA, (&vars, &body)));
    let constantDef = constant.eqNode(&p.notNode());

    user.push();
    assertions.addDefineFunDefinition(definition.clone(), false);
    assertions.addDefineFunDefinition(constantDef.clone(), false);
    let fx = nm.mkNode(Kind::APPLY_UF, (&f, &x));
    let q = nm.mkNode(Kind::FORALL, (&vars, &fx.eqNode(&body)));
    assert_eq!(assertions.getDefinitionQuant(&definition), q);
    assert!(assertions.getDefinitionQuant(&constantDef).isNull());
    let fp = nm.mkNode(Kind::APPLY_UF, (&f, &p));
    let (expanded, expansion_proof) = subs.expandDefinitions(&fp, true);
    assert_eq!(expanded, p);
    let expansion_proof = expansion_proof.unwrap();
    assert_eq!(expansion_proof.getRule(), ProofRule::INSTANTIATE);
    assert_eq!(expansion_proof.getResult(), fp.eqNode(&p));
    let mut assumptions = Vec::new();
    getFreeAssumptions(&expansion_proof, &mut assumptions);
    assert_eq!(assumptions, std::slice::from_ref(&q));

    let alias = NodeManager::mkDummySkolem("alias", &boolean, None);
    let aliasDef = alias.eqNode(&fp);
    assertions.addDefineFunDefinition(aliasDef.clone(), false);
    let proof = subs.applyTrusted(&alias, None).toProofNode().unwrap();
    assert_eq!(proof.getRule(), ProofRule::TRANS);
    assert_eq!(proof.getResult(), alias.eqNode(&p));
    let mut assumptions = Vec::new();
    getFreeAssumptions(&proof, &mut assumptions);
    assert_eq!(assumptions.len(), 2);
    assert!(assumptions.contains(&aliasDef) && assumptions.contains(&q));
    let replacement = subs.applyTrusted(&constant, None);
    let proof = replacement.toProofNode().unwrap();
    assert_eq!(proof.getRule(), ProofRule::ASSUME);
    assert_eq!(proof.getResult(), constantDef);

    user.pop();
    assert!(assertions.getDefinitionQuant(&definition).isNull());
    assert!(assertions.getAssertionList().empty());
    assert_eq!(subs.expandDefinitions(&fp, false).0, fp);
    assert!(subs.applyTrusted(&constant, None).isNull());
    assert!(subs.applyTrusted(&alias, None).isNull());
}

#[test]
fn assertion_checks_remain_in_force_on_retry_and_follow_user_scope() {
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_base().incrementalSolving = true;
    let env = Env::new(&nm, Some(&opts));
    env.setLogicInfo(LogicInfo::fromLogicString("QF_AUFLIA"));
    env.finishInit(None);
    let checker = IllegalChecker::new(&env);
    let mut assertions = Assertions::new(&env);
    let user = env.getUserContext();

    let integer = nm.integerType();
    let array_type = NodeManager::mkArrayType(&integer, &integer);
    let array = NodeManager::mkDummySkolem("a", &array_type, None);
    let zero = nm.mkConstInt(&Rational::from(0));
    let constant = nm.mkConst(&ArrayStoreAll::new(&array_type, &zero));
    user.push();
    assertions.assertFormula(&array.eqNode(&constant));
    for _ in 0..2 {
        let error = catch(|| checker.checkAssertions(&assertions)).unwrap_err();
        assert!(error.is::<SafeLogicException>());
        assert!(error.what().contains("STORE_ALL"));
    }
    user.pop();

    let function_type = nm.mkFunctionType(&integer, &integer);
    let f = NodeManager::mkDummySkolem("f", &function_type, None);
    let g = NodeManager::mkDummySkolem("g", &function_type, None);
    let x = NodeManager::mkBoundVar("x", &integer);
    let vars = nm.mkNode(Kind::BOUND_VAR_LIST, std::slice::from_ref(&x));
    let lambda = nm.mkNode(Kind::LAMBDA, (&vars, &x));
    let equality = f.eqNode(&g);
    user.push();
    assertions.addDefineFunDefinition(f.eqNode(&lambda), false);
    let f_zero = nm.mkNode(Kind::APPLY_UF, (&f, &zero));
    assertions.assertFormula(&f_zero.eqNode(&zero));
    checker.checkAssertions(&assertions);
    assertions.assertFormula(&equality);
    for _ in 0..2 {
        let error = catch(|| checker.checkAssertions(&assertions)).unwrap_err();
        assert!(error.is::<LogicException>());
        assert_eq!(
            error.what(),
            "Function terms are only supported with higher-order logic."
        );
    }
    user.pop();

    assertions.assertFormula(&equality);
    checker.checkAssertions(&assertions);
    assertions.assertFormula(&array.eqNode(&constant));
    assert!(
        catch(|| checker.checkAssertions(&assertions))
            .unwrap_err()
            .is::<SafeLogicException>()
    );
}

#[test]
fn term_formula_removal_proves_rewrites_and_nested_skolem_lemmas() {
    let nm = NodeManager::new();
    let (env, _pnm) = eager_proof_environment(&nm);
    let rtf = RemoveTermFormulas::new(&env);

    let boolean = nm.booleanType();
    let p = NodeManager::mkDummySkolem("p", &boolean, None);
    let q = NodeManager::mkDummySkolem("q", &boolean, None);
    let f = NodeManager::mkDummySkolem("f", &nm.mkFunctionType(&boolean, &boolean), None);
    let sort = nm.mkSort();
    let a = NodeManager::mkDummySkolem("a", &sort, None);
    let b = NodeManager::mkDummySkolem("b", &sort, None);
    let boolean_term = nm.mkAnd(&[p, q]);
    let condition = nm.mkNode(Kind::APPLY_UF, (&f, &boolean_term));
    let ite = nm.mkNode(Kind::ITE, (&condition, &a, &b));
    let assertion = ite.eqNode(&a);

    let user = env.getUserContext();
    user.push();
    let mut lemmas = Vec::new();
    let rewrite = rtf.run(&assertion, &mut lemmas, Some(true));
    assert_eq!(lemmas.len(), 2);
    let ite_skolem = &lemmas[0].d_skolem;
    let bool_skolem = &lemmas[1].d_skolem;
    let expected = ite_skolem.eqNode(&a);
    assert_eq!(rewrite.getNode(), expected);
    assert_eq!(rewrite.getProven(), assertion.eqNode(&expected));
    assert!(rewrite.toProofNode().unwrap().isClosed());
    assert_eq!(SkolemManager::getOriginalForm(ite_skolem), ite);
    assert!(env.isBooleanTermSkolem(bool_skolem));
    assert_eq!(lemmas[1].getProven(), bool_skolem.eqNode(&boolean_term));
    let condition = nm.mkNode(Kind::APPLY_UF, (&f, bool_skolem));
    assert_eq!(
        lemmas[0].getProven(),
        nm.mkNode(Kind::ITE, (&condition, &expected, &ite_skolem.eqNode(&b)))
    );
    assert_eq!(
        lemmas[0].d_lemma.toProofNode().unwrap().getRule(),
        ProofRule::EQ_RESOLVE
    );
    for lemma in &lemmas {
        let proof = lemma.d_lemma.toProofNode().unwrap();
        assert_eq!(proof.getResult(), lemma.getProven());
        assert!(proof.isClosed());
    }

    let mut new_lemma = TrustNode::null();
    let current = rtf.runCurrent(&ite, false, &mut new_lemma);
    assert_eq!(current.getNode(), *ite_skolem);
    assert!(current.toProofNode().unwrap().isClosed());
    assert!(new_lemma.isNull());
    let mut repeated = Vec::new();
    assert_eq!(
        rtf.run(&assertion, &mut repeated, Some(true)).getNode(),
        expected
    );
    assert!(repeated.is_empty());
    user.pop();
    assert!(!env.isBooleanTermSkolem(bool_skolem));
    assert_eq!(
        rtf.run(&assertion, &mut repeated, Some(true)).getNode(),
        expected
    );
    assert_eq!(repeated.len(), 2);
}

/// A theory engine whose theories rewrite nothing when preprocessing, which
/// is all the theory preprocessor asks of it.
struct NoPpRewrite;

impl Registrar for NoPpRewrite {
    fn notifySatLiteral(&self, _n: &Node) {}
}

impl TheoryEngine for NoPpRewrite {
    fn ppRewrite(&self, _term: &TNode, _lems: &mut Vec<SkolemLemma>) -> TrustNode {
        TrustNode::null()
    }
    fn notifyPreprocessedAssertions(&self, _assertions: &[Node]) {
        unimplemented!()
    }
    fn solve(&self, _tliteral: &TrustNode, _substitutionOut: &TrustSubstitutionMap) -> bool {
        unimplemented!()
    }
    fn assertFact(&self, _literal: &TNode) {
        unimplemented!()
    }
    fn check(&self, _effort: Effort) {
        unimplemented!()
    }
    fn getPropagatedLiterals(&self, _output: &mut Vec<TNode>) {
        unimplemented!()
    }
    fn getExplanation(&self, _literal: &TNode) -> TrustNode {
        unimplemented!()
    }
    fn getNextDecisionRequest(&self) -> TNode {
        unimplemented!()
    }
    fn needCheck(&self) -> bool {
        unimplemented!()
    }
    fn notifyRestart(&self) {
        unimplemented!()
    }
    fn presolve(&self) -> bool {
        unimplemented!()
    }
    fn postsolve(&self, _result: SatValue) {
        unimplemented!()
    }
    fn isModelUnsound(&self) -> bool {
        unimplemented!()
    }
    fn isRefutationUnsound(&self) -> bool {
        unimplemented!()
    }
    fn getModelUnsoundId(&self) -> IncompleteId {
        unimplemented!()
    }
    fn getRefutationUnsoundId(&self) -> IncompleteId {
        unimplemented!()
    }
    fn spendResource(&self, _r: eikon::util::resource_manager::Resource) {
        unimplemented!()
    }
    fn getPropEngine(&self) -> Rc<eikon::prop::prop_engine::PropEngine> {
        unimplemented!()
    }
    fn getModel(&self) -> Option<Rc<dyn eikon::theory::theory_model::TheoryModel>> {
        unimplemented!()
    }
    fn theoryOf_id(
        &self,
        _theoryId: eikon::theory::theory_id::TheoryId,
    ) -> Option<Rc<dyn eikon::theory::theory::Theory>> {
        unimplemented!()
    }
    fn isTheoryEnabled(&self, _theoryId: eikon::theory::theory_id::TheoryId) -> bool {
        unimplemented!()
    }
    fn assertToTheory(
        &self,
        _assertion: &TNode,
        _originalAssertion: &TNode,
        _toTheoryId: eikon::theory::theory_id::TheoryId,
        _fromTheoryId: eikon::theory::theory_id::TheoryId,
    ) {
        unimplemented!()
    }
    fn isRelevant(&self, _lit: &Node) -> bool {
        unimplemented!()
    }
    fn isLegalElimination(&self, _x: &TNode, _val: &TNode) -> bool {
        unimplemented!()
    }
    fn hasSatValue(&self, _n: &TNode, _value: Option<&mut bool>) -> bool {
        unimplemented!()
    }
    fn getEqualityStatus(
        &self,
        _a: &TNode,
        _b: &TNode,
    ) -> eikon::theory::valuation::EqualityStatus {
        unimplemented!()
    }
    fn getCandidateModelValue(&self, _var: &TNode) -> Node {
        unimplemented!()
    }
    fn entailmentCheck(&self, _mode: eikon::options::TheoryOfMode, _lit: &TNode) -> (bool, Node) {
        unimplemented!()
    }
    fn conflict(
        &self,
        _conflict: &TrustNode,
        _id: eikon::theory::inference_id::InferenceId,
        _theoryId: eikon::theory::TheoryId,
    ) {
        unimplemented!()
    }
    fn setModelUnsound_theory(&self, _theory: eikon::theory::TheoryId, _id: IncompleteId) {
        unimplemented!()
    }
    fn setRefutationUnsound_theory(&self, _theory: eikon::theory::TheoryId, _id: IncompleteId) {
        unimplemented!()
    }
    fn propagate(&self, _literal: &TNode, _theory: eikon::theory::TheoryId) -> bool {
        unimplemented!()
    }
    fn lemma(
        &self,
        _node: &TrustNode,
        _id: eikon::theory::inference_id::InferenceId,
        _p: eikon::theory::lemma_property::LemmaProperty,
        _from: Option<eikon::theory::TheoryId>,
    ) {
        unimplemented!()
    }
    fn ensureLemmaAtoms(&self, _n: &TNode, _atomsTo: eikon::theory::TheoryId) {
        unimplemented!()
    }
    fn d_interrupted(&self) -> bool {
        unimplemented!()
    }
    fn set_d_outputChannelUsed(&self, _used: bool) {
        unimplemented!()
    }
}

#[test]
fn theory_preprocessing_removes_term_formulas_and_proves_its_rewrites() {
    let nm = NodeManager::new();
    for proofs in [false, true] {
        let (env, _pnm) = if proofs {
            let (env, pnm) = eager_proof_environment(&nm);
            (env, Some(pnm))
        } else {
            let env = Env::new(&nm, None);
            let rew = env.getRewriter();
            rew.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(&nm))));
            rew.registerTheoryRewriter(
                THEORY_BUILTIN,
                Some(Rc::new(TheoryBuiltinRewriter::new(&nm))),
            );
            rew.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(&nm))));
            (env, None)
        };
        let engine: Rc<dyn TheoryEngine> = Rc::new(NoPpRewrite);
        let tpp = TheoryPreprocessor::new(&env, &Rc::downgrade(&engine));
        let sort = nm.mkSort();
        let [a, b, c] = ["a", "b", "c"].map(|name| NodeManager::mkDummySkolem(name, &sort, None));
        let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
        let ite = nm.mkNode(Kind::ITE, (&p, &a, &b));
        let assertion = ite.eqNode(&c);
        let user = env.getUserContext();
        user.push();

        let mut lemmas = Vec::new();
        let trn = tpp.preprocess(&assertion, &mut lemmas);
        assert_eq!(lemmas.len(), 1);
        let k = lemmas[0].d_skolem.clone();
        assert_eq!(SkolemManager::getOriginalForm(&k), ite);
        let expected = env.getRewriter().rewrite(&k.eqNode(&c));
        assert_eq!(trn.getNode(), expected);
        // The lemma is preprocessed too, which rewrites it.
        let definition = nm.mkNode(Kind::ITE, (&p, &k.eqNode(&a), &k.eqNode(&b)));
        assert_ne!(lemmas[0].getProven(), definition);
        assert_eq!(
            lemmas[0].getProven(),
            env.getRewriter().rewrite(&definition)
        );
        assert_eq!(trn.getGenerator().is_some(), proofs);
        if proofs {
            assert!(trn.toProofNode().unwrap().isClosed());
            assert!(lemmas[0].d_lemma.toProofNode().unwrap().isClosed());
        }
        // The results are cached for the user context: no new lemma.
        let mut again = Vec::new();
        assert_eq!(tpp.preprocess(&assertion, &mut again).getNode(), expected);
        assert!(again.is_empty());
        // What is preprocessed already does not change.
        assert!(tpp.preprocess(&expected, &mut again).isNull());

        // A lemma is preprocessed with its proof.
        let lemma = nm.mkNode(Kind::OR, (&p, &assertion));
        let trusted = TrustNode::mkTrustLemma(&lemma, None);
        let tlemma = tpp.preprocessLemma(&trusted, &mut again);
        assert!(again.is_empty());
        assert_eq!(tlemma.getProven(), nm.mkNode(Kind::OR, (&p, &expected)));
        assert_eq!(tlemma.getGenerator().is_some(), proofs);
        if proofs {
            let proof = tlemma.toProofNode().unwrap();
            assert_eq!(proof.getRule(), ProofRule::EQ_RESOLVE);
            assert!(proof.isClosed());
        }
        // A lemma that preprocessing leaves alone is returned as it is.
        let unchanged = TrustNode::mkTrustLemma(&p, None);
        let same = tpp.preprocessLemma(&unchanged, &mut again);
        assert_eq!(same.getProven(), p);
        assert!(same.getGenerator().is_none());

        // The ITE removal is undone when the user context pops.
        user.pop();
        let mut fresh = Vec::new();
        tpp.preprocess(&assertion, &mut fresh);
        assert_eq!(fresh.len(), 1);
        // The purification skolem of the ITE is the same one.
        assert_eq!(fresh[0].d_skolem, k);
    }
}

#[test]
fn rewrite_method_ids_preserve_default_arguments_and_evaluate() {
    use MethodId::*;
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let truth = nm.mkConst(&true);
    let formula = nm.mkNode(Kind::NOT, &[truth]);
    assert_eq!(env.rewriteViaMethod(&formula, RW_IDENTITY), formula);
    assert_eq!(
        env.rewriteViaMethod(&formula, RW_EVALUATE),
        nm.mkConst(&false)
    );
    let mut args = vec![formula];
    addMethodIds(&nm, &mut args, SB_DEFAULT, SBA_SEQUENTIAL, RW_REWRITE);
    assert_eq!(args.len(), 1);
    assert_eq!(
        getMethodIds(&args, 1),
        Some((SB_DEFAULT, SBA_SEQUENTIAL, RW_REWRITE))
    );
    addMethodIds(&nm, &mut args, SB_DEFAULT, SBA_SEQUENTIAL, RW_EVALUATE);
    assert_eq!(
        getMethodIds(&args, 1),
        Some((SB_DEFAULT, SBA_SEQUENTIAL, RW_EVALUATE))
    );
    args[3] = nm.mkConstInt(&Rational::from(14));
    assert_eq!(getMethodIds(&args, 1), None);
}

#[test]
fn sygus_assertion_of_an_equality_is_checked_for_free_variables() {
    // docs/cvc5-changes.md, "A SyGuS assertion of an equality skips the
    // free-variable check": cvc5 accepts `(assert (= x 0))` over a declare-var.
    let nm = NodeManager::new();
    let mut opts = Options::default();
    opts.write_base().inputLanguage = eikon::options::language::Language::LANG_SYGUS_V2;
    // The binary reads a file non-incrementally, where the shortcut applies.
    opts.write_base().incrementalSolving = false;
    let env = Env::new(&nm, Some(&opts));
    env.finishInit(None);
    let mut assertions = Assertions::new(&env);
    let x = NodeManager::mkBoundVar("x", &nm.integerType());
    let zero = nm.mkConstInt(&Rational::from(0));
    for formula in [x.eqNode(&zero), zero.eqNode(&x)] {
        let error = catch(|| assertions.assertFormula(&formula)).unwrap_err();
        assert!(
            error
                .get::<eikon::base::modal_exception::ModalException>()
                .is_some()
        );
    }
    // A definition over a declare-var becomes a substitution, as in cvc5.
    let g = NodeManager::mkDummySkolem("g", &nm.integerType(), None);
    assertions.addDefineFunDefinition(g.eqNode(&x), false);
    assert_eq!(env.getTopLevelSubstitutions().get().apply(&g, None), x);
}
