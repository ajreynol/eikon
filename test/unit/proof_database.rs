//! Proof assembly, generator and speculative-buffer regressions.
use eikon::context::context::Context;
use eikon::expr::match_trie::NotifyMatch;
use eikon::options::options::Options;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::assumption_proof_generator::AssumptionProofGenerator;
use eikon::proof::buffered_proof_generator::BufferedProofGenerator;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::{CDPOverwrite as O, ProofGenerator};
use eikon::proof::proof_node::ProofNode;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use eikon::proof::proof_step_buffer::{ProofStep, ProofStepBuffer};
use eikon::rewriter::rewrite_db::RewriteDb;
use eikon::theory::rewriter::Rewriter;
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{Kind, Node, NodeManager, ProofRewriteRule, ProofRule};
use std::cell::RefCell;
use std::rc::Rc;

struct Equalities {
    base: ProofRuleChecker_data,
}
impl ProofRuleChecker for Equalities {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }
    fn checkInternal(&self, r: ProofRule, c: &[Node], a: &[Node]) -> Node {
        match r {
            ProofRule::REFL if c.is_empty() && a.len() == 1 => a[0].eqNode(&a[0]),
            ProofRule::SYMM if c.len() == 1 && c[0].getKind() == Kind::EQUAL => {
                c[0][1].eqNode(&c[0][0])
            }
            ProofRule::TRANS
                if !c.is_empty()
                    && c.iter().all(|e| e.getKind() == Kind::EQUAL)
                    && c.windows(2).all(|w| w[0][1] == w[1][0]) =>
            {
                c[0][0].eqNode(&c.last().unwrap()[1])
            }
            _ => Node::null(),
        }
    }
}
struct Setup {
    nm: Rc<NodeManager>,
    _rr: Rc<Rewriter>,
    ctx: Rc<Context>,
    pc: Rc<ProofChecker>,
    pnm: Rc<ProofNodeManager>,
    opts: Rc<RefCell<Options>>,
}
impl Setup {
    fn new() -> Self {
        let nm = NodeManager::new();
        let rr = super::proof_foundations::rewriter(&nm);
        let ctx = Context::new();
        let opts = Rc::new(RefCell::new(Options::default()));
        let sr = StatisticsRegistry::new(None, None, None);
        let pc = Rc::new(ProofChecker::new(&sr, ProofCheckMode::NONE, None));
        let eq = Rc::new(Equalities {
            base: ProofRuleChecker_data::new(&nm),
        });
        for r in [
            ProofRule::REFL,
            ProofRule::SYMM,
            ProofRule::TRANS,
            ProofRule::CONG,
            ProofRule::SCOPE,
        ] {
            pc.registerChecker(r, Some(eq.clone()));
        }
        let pnm = Rc::new(ProofNodeManager::new(&nm, &opts, &rr, &pc));
        Self {
            nm,
            _rr: rr,
            ctx,
            pc,
            pnm,
            opts,
        }
    }
    fn db(&self, sym: bool) -> CDProof {
        CDProof::new(&self.pnm, Some(&self.ctx), "test", sym)
    }
    fn fact(&self, name: &str) -> Node {
        NodeManager::mkDummySkolem(name, &self.nm.booleanType(), None)
    }
}

#[test]
fn out_of_order_steps_fill_shared_holes_and_obey_overwrite_policy() {
    let s = Setup::new();
    let d = s.db(true);
    let p = s.fact("p");
    let q = s.fact("q");
    let r = s.fact("r");
    assert!(d.addStep(
        &p,
        ProofRule::CONG,
        &[q.clone(), r.clone()],
        &[],
        false,
        O::ASSUME_ONLY
    ));
    let root = d.getProofFor(&p);
    let hole = root.getChildren()[0].clone();
    assert_eq!(hole.getRule(), ProofRule::ASSUME);
    assert!(!d.hasStep(&q));
    assert!(d.addStep(
        &q,
        ProofRule::REFL,
        &[],
        std::slice::from_ref(&q),
        false,
        O::NEVER
    ));
    assert_eq!(hole.getRule(), ProofRule::ASSUME);
    assert!(d.addStep(
        &q,
        ProofRule::REFL,
        &[],
        std::slice::from_ref(&q),
        false,
        O::ASSUME_ONLY
    ));
    assert_eq!(hole.getRule(), ProofRule::REFL);
    assert!(d.hasStep(&q));
    assert!(d.addStep(
        &q,
        ProofRule::TRANS,
        std::slice::from_ref(&p),
        &[],
        true,
        O::ASSUME_ONLY
    ));
    assert_eq!(hole.getRule(), ProofRule::REFL);
    assert!(d.addStep(
        &q,
        ProofRule::ASSUME,
        &[],
        std::slice::from_ref(&q),
        false,
        O::ALWAYS
    ));
    assert_eq!(hole.getRule(), ProofRule::ASSUME);
    assert!(!d.hasStep(&q));
    assert!(!d.addStep(
        &r,
        ProofRule::CONG,
        std::slice::from_ref(&s.fact("missing")),
        &[],
        true,
        O::ASSUME_ONLY
    ));
    assert_eq!(root.getChildren()[1].getRule(), ProofRule::ASSUME);
}

#[test]
fn automatic_symmetry_connects_existing_assumptions_and_disequalities() {
    let s = Setup::new();
    let x = NodeManager::mkBoundVar("x", &s.nm.integerType());
    let y = NodeManager::mkBoundVar("y", &s.nm.integerType());
    for negate in [false, true] {
        let eq = x.eqNode(&y);
        let rev = y.eqNode(&x);
        let f = if negate { eq.notNode() } else { eq };
        let g = if negate { rev.notNode() } else { rev };
        let d = s.db(true);
        let a = d.getProofFor(&f);
        let b = d.getProofFor(&g);
        assert_eq!(b.getRule(), ProofRule::SYMM);
        assert!(Rc::ptr_eq(&b.getChildren()[0], &a));
        assert!(!d.hasStep(&g));
        assert!(d.hasFact(&g));
        d.addStep(&f, ProofRule::CONG, &[], &[], false, O::ASSUME_ONLY);
        assert!(d.hasStep(&g));
        assert_eq!(b.getChildren()[0].getRule(), ProofRule::CONG);
        let d = s.db(false);
        d.getProofFor(&f);
        assert!(!d.hasFact(&g));
        let b = d.getProofFor(&g);
        assert_eq!(b.getRule(), ProofRule::ASSUME);
    }
}

#[test]
fn context_pop_retracts_entries_but_retained_dag_updates_persist() {
    let s = Setup::new();
    let d = s.db(false);
    let p = s.fact("p");
    let q = s.fact("q");
    let a = d.getProofFor(&p);
    s.ctx.push();
    d.addStep(&p, ProofRule::REFL, &[], &[], false, O::ASSUME_ONLY);
    d.addStep(
        &q,
        ProofRule::CONG,
        std::slice::from_ref(&p),
        &[],
        false,
        O::ASSUME_ONLY,
    );
    let retained = d.getProofFor(&q);
    assert_eq!(d.getNumProofNodes(), 2);
    s.ctx.pop();
    assert!(!d.hasFact(&q));
    assert_eq!(d.getNumProofNodes(), 1);
    assert_eq!(a.getRule(), ProofRule::REFL);
    assert!(d.hasStep(&p));
    assert!(Rc::ptr_eq(&retained.getChildren()[0], &a));
    let independent = CDProof::new(&s.pnm, None, "independent", false);
    s.ctx.push();
    independent.getProofFor(&q);
    s.ctx.pop();
    assert!(independent.hasFact(&q));
}

#[test]
fn proof_import_copies_all_steps_or_links_only_the_root() {
    let s = Setup::new();
    let p = s.fact("p");
    let q = s.fact("q");
    let child = s.pnm.mkAssume(&q);
    let root = s
        .pnm
        .mkNode(ProofRule::CONG, std::slice::from_ref(&child), &[], &p)
        .unwrap();
    let linked = s.db(false);
    let copied = s.db(false);
    assert!(linked.addProof(&root, O::ASSUME_ONLY, false));
    assert!(copied.addProof(&root, O::ASSUME_ONLY, true));
    assert!(Rc::ptr_eq(&linked.getProofFor(&p), &root));
    assert!(!Rc::ptr_eq(&copied.getProofFor(&p), &root));
    assert_eq!(linked.getNumProofNodes(), 1);
    assert_eq!(copied.getNumProofNodes(), 2);
    let saved = ProofNode::clone(&copied.getProofFor(&p));
    copied.addStep(&q, ProofRule::REFL, &[], &[], false, O::ASSUME_ONLY);
    assert_eq!(root.getChildren()[0].getRule(), ProofRule::ASSUME);
    assert_eq!(
        copied.getProofFor(&p).getChildren()[0].getRule(),
        ProofRule::REFL
    );
    assert_eq!(saved.getChildren()[0].getRule(), ProofRule::ASSUME);
}

#[test]
fn step_buffer_pop_releases_both_orientations_and_clear_releases_all() {
    let s = Setup::new();
    let x = NodeManager::mkBoundVar("x", &s.nm.integerType());
    let y = NodeManager::mkBoundVar("y", &s.nm.integerType());
    for negate in [false, true] {
        let xy = x.eqNode(&y);
        let yx = y.eqNode(&x);
        let a = if negate { xy.notNode() } else { xy };
        let b = if negate { yx.notNode() } else { yx };
        let buf = ProofStepBuffer::new(Some(&s.pc), true, true);
        assert!(buf.addStep(ProofRule::CONG, &[], &[], &a));
        assert!(!buf.addStep(ProofRule::CONG, &[], &[], &b));
        buf.popStep();
        assert_eq!(buf.getNumSteps(), 0);
        assert!(buf.addStep(ProofRule::CONG, &[], &[], &b));
        buf.popStep();
        assert!(buf.addStep(ProofRule::CONG, &[], &[], &a));
        buf.clear();
        assert!(buf.addStep(ProofRule::CONG, &[], &[], &b));
    }
    let p = s.fact("p");
    let b = ProofStepBuffer::new(None, false, false);
    b.addStep(ProofRule::CONG, &[], &[], &p);
    b.addStep(ProofRule::CONG, &[], &[], &p);
    assert_eq!(b.getNumSteps(), 2);
}

#[test]
fn checked_buffers_keep_failure_outputs_and_add_steps_in_order() {
    let s = Setup::new();
    s.pc.setProofCheckMode(ProofCheckMode::EAGER_SIMPLE);
    let p = s.fact("p");
    let eq = p.eqNode(&p);
    let b = ProofStepBuffer::new(Some(&s.pc), true, true);
    let mut added = false;
    assert_eq!(
        b.tryStep_added(
            &mut added,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&p),
            &Node::null()
        ),
        eq
    );
    assert!(added);
    assert_eq!(
        b.tryStep_added(
            &mut added,
            ProofRule::REFL,
            &[],
            std::slice::from_ref(&p),
            &Node::null()
        ),
        eq
    );
    assert!(!added);
    added = true;
    assert!(
        b.tryStep_added(&mut added, ProofRule::REFL, &[], &[], &Node::null())
            .isNull()
    );
    assert!(!added);
    assert_eq!(b.getNumSteps(), 1);
    let d = s.db(true);
    assert!(d.addSteps(&b, true, O::ASSUME_ONLY));
    assert_eq!(d.getProofFor(&eq).getRule(), ProofRule::REFL);
    assert_eq!(ProofStep::new().d_rule, ProofRule::UNKNOWN);
}

#[test]
fn buffered_reverse_requests_preserve_checked_steps_and_add_symmetry() {
    let s = Setup::new();
    s.opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER_SIMPLE;
    s.pc.setProofCheckMode(ProofCheckMode::EAGER_SIMPLE);
    let x = NodeManager::mkBoundVar("x", &s.nm.integerType());
    let y = NodeManager::mkBoundVar("y", &s.nm.integerType());
    let z = NodeManager::mkBoundVar("z", &s.nm.integerType());
    let xy = x.eqNode(&y);
    let yz = y.eqNode(&z);
    let xz = x.eqNode(&z);
    let zx = z.eqNode(&x);
    let g = BufferedProofGenerator::new(&s.pnm, &s.ctx, false, true);
    assert!(g.addStep(
        &xz,
        ProofStep::new_rule(ProofRule::TRANS, &[xy, yz], &[]),
        O::NEVER
    ));
    assert!(g.hasProofFor(&zx));
    let pf = g.getProofFor(&zx).unwrap();
    assert_eq!(pf.getRule(), ProofRule::SYMM);
    assert_eq!(pf.getResult(), zx);
    assert_eq!(pf.getChildren()[0].getRule(), ProofRule::TRANS);
    assert_eq!(pf.getChildren()[0].getResult(), xz);
    let child = pf.getChildren()[0].clone();
    assert_eq!(s.pc.check(&child, &child.getResult()), child.getResult());
    assert_eq!(s.pc.check(&pf, &pf.getResult()), pf.getResult());
}

#[test]
fn buffered_generators_share_assumptions_only_when_requested_and_backtrack() {
    let s = Setup::new();
    let p = s.fact("p");
    let q = s.fact("q");
    for unique in [false, true] {
        let g = BufferedProofGenerator::new(&s.pnm, &s.ctx, unique, false);
        assert!(g.addStep(
            &p,
            ProofStep::new_rule(ProofRule::CONG, std::slice::from_ref(&q), &[]),
            O::NEVER
        ));
        assert!(!g.addStep(&p, ProofStep::new(), O::ASSUME_ONLY));
        let a = g.getProofFor(&p).unwrap();
        let b = g.getProofFor(&p).unwrap();
        assert!(!Rc::ptr_eq(&a, &b));
        assert_eq!(Rc::ptr_eq(&a.getChildren()[0], &b.getChildren()[0]), unique);
        s.ctx.push();
        let r = s.fact("r");
        assert!(g.addStep(&r, ProofStep::new_rule(ProofRule::CONG, &[], &[]), O::NEVER));
        assert!(g.hasProofFor(&r));
        s.ctx.pop();
        assert!(!g.hasProofFor(&r));
        assert!(g.getProofFor(&r).is_none());
    }
}

#[test]
fn assumption_generator_imports_through_trait_interface() {
    let s = Setup::new();
    let g: Rc<dyn ProofGenerator> = Rc::new(AssumptionProofGenerator::new(&s.pnm));
    let p = s.fact("p");
    let a = g.getProofFor(&p).unwrap();
    let b = g.getProofFor(&p).unwrap();
    assert!(!Rc::ptr_eq(&a, &b));
    assert!(g.hasProofFor(&p));
    assert_eq!(g.identify(), "AssumptionProofGenerator");
    let d = s.db(true);
    assert!(g.addProofTo(&p, &d, O::ASSUME_ONLY, false));
    assert!(d.hasFact(&p));
    assert!(!d.hasStep(&p));
}

struct RareMatches(Vec<Node>);
impl NotifyMatch for RareMatches {
    fn notify(&mut self, _s: Node, n: Node, _vars: &mut Vec<Node>, _subs: &mut Vec<Node>) -> bool {
        self.0.push(n);
        true
    }
}

/// The RARE rules of the safe build: cvc5's without those of its expert RARE
/// files, each canonized and indexed, so that matching a term finds the rules
/// whose left-hand side it is an instance of.
#[test]
fn rewrite_db_holds_the_rare_rules_and_matches_them() {
    let nm = NodeManager::new();
    let db = RewriteDb::new(&nm);
    assert_eq!(db.getAllRules().len(), 465);
    let int = nm.integerType();
    let a = NodeManager::mkDummySkolem("a", &NodeManager::mkArrayType(&int, &int), None);
    let i = NodeManager::mkDummySkolem("i", &int, None);
    let e = NodeManager::mkDummySkolem("e", &int, None);
    let store = nm.mkNode(Kind::STORE, &[a, i.clone(), e]);
    let t = nm.mkNode(Kind::SELECT, &[store, i]);
    let mut m = RareMatches(Vec::new());
    db.getMatches(&t, &mut m);
    let ids: Vec<ProofRewriteRule> =
        m.0.iter()
            .flat_map(|s| db.getRuleIdsForHead(s).clone())
            .collect();
    assert!(ids.contains(&ProofRewriteRule::ARRAY_READ_OVER_WRITE));
    assert!(ids.contains(&ProofRewriteRule::ARRAY_READ_OVER_WRITE2));
    assert!(!ids.contains(&ProofRewriteRule::ARRAY_STORE_SELF));
}
