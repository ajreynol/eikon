use eikon::context::context::Context;
use eikon::expr::skolem_manager::SkolemManager;
use eikon::prop::skolem_def_manager::SkolemDefManager;
use eikon::util::hash::HashSet;
use eikon::{Kind, Node, NodeManager, Rational, TNode};

#[test]
fn skolem_definitions_follow_user_scopes_and_sat_activation() {
    let nm = NodeManager::new();
    let sat = Context::new();
    let user = Context::new();
    let manager = SkolemDefManager::new(&sat, &user);
    let int = nm.integerType();
    let f = SkolemManager::mkPurifySkolem(&NodeManager::mkDummySkolem(
        "f",
        &nm.mkFunctionType(&int, &nm.booleanType()),
        None,
    ));
    let k = SkolemManager::mkPurifySkolem(&NodeManager::mkDummySkolem("k", &int, None));
    let zero = nm.mkConstInt(&Rational::from(0));
    let app = nm.mkNode(Kind::APPLY_UF, (&f, &k));
    let f_def = nm.mkNode(Kind::APPLY_UF, (&f, &zero));
    let k_def = k.eqNode(&zero);
    manager.notifySkolemDefinition(&f, &f_def);

    user.push();
    sat.push();
    manager.notifySkolemDefinition(&k, &k_def);
    assert!(manager.hasSkolems(&app));
    assert_eq!(manager.getDefinitionForSkolem(&k), k_def);
    let mut skolems = HashSet::default();
    manager.getSkolems(&app, &mut skolems, false);
    assert_eq!(skolems, [f.clone(), k.clone()].into_iter().collect());

    let expected: HashSet<_> = [&f_def, &k_def].into_iter().map(TNode::from).collect();
    for _ in 0..2 {
        sat.push();
        let mut activated = Vec::new();
        manager.notifyAsserted(&app, &mut activated);
        assert_eq!(activated.len(), 2);
        assert!(activated.iter().all(|def| expected.contains(def)));
        manager.notifyAsserted(&app, &mut activated);
        assert_eq!(activated.len(), 2);
        sat.pop();
    }

    sat.pop();
    user.pop();
    assert!(!manager.hasSkolems(&k));
    skolems.clear();
    manager.getSkolems(&app, &mut skolems, true);
    assert_eq!(skolems, [f_def].into_iter().collect::<HashSet<Node>>());
}

#[test]
fn cached_boolean_skolems_can_acquire_a_definition_later() {
    let nm = NodeManager::new();
    let sat = Context::new();
    let user = Context::new();
    let manager = SkolemDefManager::new(&sat, &user);
    let boolean = nm.booleanType();
    let b = SkolemManager::mkPurifySkolem(&NodeManager::mkDummySkolem("b", &boolean, None));
    let literal = b.notNode();

    assert!(manager.hasSkolems(&literal));
    let mut activated = Vec::new();
    manager.notifyAsserted(&literal, &mut activated);
    assert!(activated.is_empty());

    let first = b.eqNode(&nm.mkConst(&true));
    let second = b.eqNode(&nm.mkConst(&false));
    manager.notifySkolemDefinition(&b, &first);
    manager.notifySkolemDefinition(&b, &second);
    manager.notifyAsserted(&literal, &mut activated);
    assert_eq!(activated, [TNode::from(&first)]);
    assert_eq!(manager.getDefinitionForSkolem(&b), first);
}
