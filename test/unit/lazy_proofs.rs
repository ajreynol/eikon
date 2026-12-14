//! Lazy proof assembly regressions; no upstream test-file counterpart.
//! The rule fixture checks construction behavior, not SMT validity.
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use eikon::context::context::Context;
use eikon::options::options::Options;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::lazy_proof::LazyCDProof;
use eikon::proof::lazy_proof_chain::LazyCDProofChain;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_ensure_closed::{pfgEnsureClosedWrt, pfnEnsureClosed};
use eikon::proof::proof_generator::{CDPOverwrite as O, ProofGenerator};
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use eikon::theory::rewriter::Rewriter;
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{Kind, Node, NodeManager, ProofRule};

struct Rules(ProofRuleChecker_data);
impl ProofRuleChecker for Rules {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.0
    }
    fn checkInternal(&self, r: ProofRule, c: &[Node], a: &[Node]) -> Node {
        match r {
            ProofRule::TRUST | ProofRule::THEORY_REWRITE if a.len() >= 2 => a[1].clone(),
            ProofRule::SPLIT if a.len() == 1 && c.is_empty() => a[0].orNode(&a[0].notNode()),
            ProofRule::CONTRA if c.len() == 2 && c[1].getKind() == Kind::NOT && c[0] == c[1][0] => {
                self.0.d_nm.mkConst(&false)
            }
            ProofRule::SCOPE if c.len() == 1 => {
                if a.is_empty() {
                    return c[0].clone();
                }
                let ante = if a.len() == 1 {
                    a[0].clone()
                } else {
                    self.0.d_nm.mkNode(Kind::AND, a)
                };
                if c[0].isConst() && !*c[0].getConst::<bool>() {
                    ante.notNode()
                } else {
                    self.0.d_nm.mkNode(Kind::IMPLIES, (&ante, &c[0]))
                }
            }
            ProofRule::CONG if a.len() == 1 => a[0].clone(),
            ProofRule::SYMM if c.len() == 1 && c[0].getKind() == Kind::EQUAL => {
                c[0][1].eqNode(&c[0][0])
            }
            _ => Node::null(),
        }
    }
}
#[derive(Default)]
struct Generator {
    proofs: RefCell<BTreeMap<Node, Pf>>,
    calls: RefCell<Vec<Node>>,
}
impl ProofGenerator for Generator {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        self.calls.borrow_mut().push(f.clone());
        self.proofs.borrow().get(f).cloned()
    }
    fn identify(&self) -> String {
        "test".to_string()
    }
}
impl Generator {
    fn shared(self: &Rc<Self>) -> Rc<dyn ProofGenerator> {
        self.clone()
    }
    fn set(&self, f: &Node, pf: &Pf) {
        self.proofs.borrow_mut().insert(f.clone(), pf.clone());
    }
}
pub(super) struct Setup {
    pub(super) nm: Rc<NodeManager>,
    _rr: Rc<Rewriter>,
    pub(super) opts: Rc<RefCell<Options>>,
    pub(super) pc: Rc<ProofChecker>,
    pub(super) pnm: Rc<ProofNodeManager>,
    pub(super) ctx: Rc<Context>,
}
impl Setup {
    pub(super) fn new() -> Self {
        let nm = NodeManager::new();
        let rr = super::proof_foundations::rewriter(&nm);
        let opts = Rc::new(RefCell::new(Options::default()));
        let pc = Rc::new(ProofChecker::new(
            &StatisticsRegistry::new(None, None, None),
            ProofCheckMode::NONE,
            None,
        ));
        let rules = Rc::new(Rules(ProofRuleChecker_data::new(&nm)));
        for r in [
            ProofRule::CONG,
            ProofRule::SYMM,
            ProofRule::TRUST,
            ProofRule::THEORY_REWRITE,
            ProofRule::SCOPE,
            ProofRule::SPLIT,
            ProofRule::CONTRA,
        ] {
            pc.registerChecker(r, Some(rules.clone()));
        }
        let pnm = Rc::new(ProofNodeManager::new(&nm, &opts, &rr, &pc));
        Self {
            nm,
            _rr: rr,
            opts,
            pc,
            pnm,
            ctx: Context::new(),
        }
    }
    pub(super) fn fact(&self, name: &str) -> Node {
        NodeManager::mkBoundVar(name, &self.nm.booleanType())
    }
    pub(super) fn proof(&self, f: &Node, children: &[Pf]) -> Pf {
        self.pnm
            .mkNode(ProofRule::CONG, children, std::slice::from_ref(f), f)
            .unwrap()
    }
    fn lazy(&self, cache: bool) -> LazyCDProof {
        LazyCDProof::new(&self.pnm, None, Some(&self.ctx), "lazy", true, cache)
    }
    fn chain(&self) -> LazyCDProofChain {
        LazyCDProofChain::new(&self.pnm, true, Some(&self.ctx), None, true, "chain")
    }
}

#[test]
fn lazy_expands_only_owned_leaves_and_preserves_sharing() {
    let s = Setup::new();
    let (p, q, r) = (s.fact("p"), s.fact("q"), s.fact("r"));
    let g = Rc::new(Generator::default());
    let d = s.lazy(false);
    let external = s.pnm.mkAssume(&r);
    g.set(&q, &s.proof(&q, std::slice::from_ref(&external)));
    g.set(&r, &s.proof(&r, &[]));
    d.addLazyStep(&q, &g.shared(), false, "test", false);
    d.addLazyStep(&r, &g.shared(), false, "test", false);
    d.addStep(
        &p,
        ProofRule::CONG,
        &[q.clone(), q.clone()],
        std::slice::from_ref(&p),
        false,
        O::ASSUME_ONLY,
    );
    let root = d.getProofFor(&p);
    let children = root.getChildren();
    assert!(Rc::ptr_eq(&children[0], &children[1]));
    assert_eq!(children[0].getRule(), ProofRule::CONG);
    assert!(Rc::ptr_eq(&children[0].getChildren()[0], &external));
    d.getProofFor(&p);
    assert_eq!(*g.calls.borrow(), vec![q]);
    assert_eq!(external.getRule(), ProofRule::ASSUME);
    assert!(!root.isClosed());
}

#[test]
fn lazy_cache_controls_retry_after_null_and_rolls_back_with_context() {
    for cache in [false, true] {
        let s = Setup::new();
        let p = s.fact("p");
        let g = Rc::new(Generator::default());
        let d = s.lazy(cache);
        let root = CDProof::getProofFor(&d, &p);
        s.ctx.push();
        d.addLazyStep(&p, &g.shared(), false, "test", false);
        d.getProofFor(&p);
        g.set(&p, &s.proof(&p, &[]));
        d.getProofFor(&p);
        assert_eq!(root.getRule() == ProofRule::ASSUME, cache);
        assert_eq!(g.calls.borrow().len(), if cache { 1 } else { 2 });
        s.ctx.pop();
        assert!(!d.hasGenerators());
        d.addLazyStep(&p, &g.shared(), false, "test", false);
        assert!(d.getProofFor(&p).isClosed());
    }
}

#[test]
fn lazy_overwrite_default_and_symmetric_lookup_follow_source_policies() {
    let s = Setup::new();
    let p = s.fact("p");
    let null = Rc::new(Generator::default());
    let good = Rc::new(Generator::default());
    good.set(&p, &s.proof(&p, &[]));
    let d = LazyCDProof::new(&s.pnm, Some(&good.shared()), None, "default", false, false);
    assert!(d.hasGenerator(&p));
    d.addLazyStep(&p, &null.shared(), false, "test", false);
    d.addLazyStep(&p, &good.shared(), false, "test", false);
    assert_eq!(d.getProofFor(&p).getRule(), ProofRule::ASSUME);
    d.addLazyStep(&p, &good.shared(), false, "test", true);
    assert!(d.getProofFor(&p).isClosed());
    let (x, y) = (s.fact("x"), s.fact("y"));
    let f = x.eqNode(&y);
    let rev = y.eqNode(&x);
    let child = s.proof(&f, &[]);
    good.set(&rev, &s.pnm.mkSymm(&child, &rev).unwrap());
    for sym in [false, true] {
        let d = LazyCDProof::new(&s.pnm, None, None, "sym", sym, false);
        d.addLazyStep(&rev, &good.shared(), false, "test", false);
        assert!(d.hasGenerator(&f));
        assert_eq!(
            d.getProofFor(&f).getRule(),
            if sym {
                ProofRule::CONG
            } else {
                ProofRule::ASSUME
            }
        );
    }
}

#[test]
fn lazy_cache_keeps_identity_without_retaining_unowned_proofs() {
    let s = Setup::new();
    let (p, q) = (s.fact("p"), s.fact("q"));
    let g = Rc::new(Generator::default());
    let d = s.lazy(true);
    d.addLazyStep(&q, &g.shared(), false, "test", false);
    let child = s.pnm.mkAssume(&q);
    let weak = Rc::downgrade(&child);
    let root = s.proof(&p, &[child]);
    d.addProof(&root, O::ASSUME_ONLY, false);
    d.getProofFor(&p);
    d.addStep(
        &p,
        ProofRule::CONG,
        &[],
        std::slice::from_ref(&p),
        false,
        O::ALWAYS,
    );
    assert!(weak.upgrade().is_none());
}

#[test]
fn chain_connects_transitive_links_in_place_and_leaves_unknown_assumptions() {
    let s = Setup::new();
    let (p, q, r, u) = (s.fact("p"), s.fact("q"), s.fact("r"), s.fact("u"));
    let g = Rc::new(Generator::default());
    let d = s.chain();
    let qhole = s.pnm.mkAssume(&q);
    let rhole = s.pnm.mkAssume(&r);
    let root = s.proof(&p, &[qhole.clone(), s.pnm.mkAssume(&u)]);
    g.set(&p, &root);
    g.set(&q, &s.proof(&q, std::slice::from_ref(&rhole)));
    g.set(&r, &s.proof(&r, &[]));
    for f in [&p, &q, &r] {
        d.addLazyStep(f, &g.shared());
    }
    assert!(Rc::ptr_eq(&d.getProofFor(&p).unwrap(), &root));
    assert_eq!(qhole.getRule(), ProofRule::CONG);
    assert!(rhole.isClosed());
    let mut free = Vec::new();
    eikon::proof::proof_node_algorithm::getFreeAssumptions(&root, &mut free);
    assert_eq!(free, vec![u.clone()]);
    assert!(d.getProofFor(&u).is_none());
    assert!(d.hasFact(&u));
    assert_eq!(d.getLinks().len(), 3);
}

#[test]
fn chain_cuts_trivial_and_mutual_cycles_without_producing_cyclic_dags() {
    let s = Setup::new();
    let (p, q) = (s.fact("p"), s.fact("q"));
    let g = Rc::new(Generator::default());
    let d = s.chain();
    let hole = s.pnm.mkAssume(&p);
    g.set(&p, &s.proof(&p, std::slice::from_ref(&hole)));
    d.addLazyStep(&p, &g.shared());
    assert!(Rc::ptr_eq(&d.getProofFor(&p).unwrap(), &hole));
    g.set(&p, &s.proof(&p, &[s.pnm.mkAssume(&q)]));
    g.set(&q, &s.proof(&q, &[s.pnm.mkAssume(&p)]));
    d.addLazyStep(&q, &g.shared());
    assert!(d.getProofFor(&p).is_none());
    for pf in g.proofs.borrow().values() {
        assert!(!pf.isClosed());
    }
}

#[test]
fn chain_preserves_scoped_assumptions_and_prefers_concrete_steps() {
    let s = Setup::new();
    let p = s.fact("p");
    let imp = s.nm.mkNode(Kind::IMPLIES, (&p, &p));
    let leaf = s.pnm.mkAssume(&p);
    let scoped = s
        .pnm
        .mkNode(
            ProofRule::SCOPE,
            std::slice::from_ref(&leaf),
            std::slice::from_ref(&p),
            &imp,
        )
        .unwrap();
    let g = Rc::new(Generator::default());
    g.set(&imp, &scoped);
    g.set(&p, &s.proof(&p, &[]));
    let d = s.chain();
    d.addLazyStep(&imp, &g.shared());
    d.addLazyStep(&p, &g.shared());
    assert!(d.getProofFor(&imp).unwrap().isClosed());
    assert_eq!(*g.calls.borrow(), vec![imp]);
    assert_eq!(leaf.getRule(), ProofRule::ASSUME);
    d.addStep(
        &p,
        ProofRule::CONG,
        &[],
        std::slice::from_ref(&p),
        false,
        O::ALWAYS,
    );
    assert!(d.getProofFor(&p).unwrap().isClosed());
    assert_eq!(g.calls.borrow().len(), 1);
}

#[test]
fn chain_default_recursion_explicit_precedence_and_context_rollback() {
    for rec in [false, true] {
        let s = Setup::new();
        let (p, q) = (s.fact("p"), s.fact("q"));
        let g = Rc::new(Generator::default());
        g.set(&p, &s.proof(&p, &[s.pnm.mkAssume(&q)]));
        g.set(&q, &s.proof(&q, &[]));
        let d = LazyCDProofChain::new(
            &s.pnm,
            true,
            Some(&s.ctx),
            Some(&g.shared()),
            rec,
            "default",
        );
        assert!(!d.hasGenerator(&p));
        assert!(d.getGeneratorFor(&p).is_some());
        assert_eq!(d.getProofFor(&p).unwrap().isClosed(), rec);
        let null = Rc::new(Generator::default());
        s.ctx.push();
        d.addLazyStep(&p, &null.shared());
        assert!(d.getProofFor(&p).is_none());
        s.ctx.pop();
        assert!(!d.hasGenerator(&p));
        assert!(d.getProofFor(&p).is_some());
    }
}

#[test]
fn eager_closure_checks_are_gated_and_allow_declared_assumptions() {
    let s = Setup::new();
    let p = s.fact("p");
    let g = Rc::new(Generator::default());
    let pf = s.proof(&p, &[s.pnm.mkAssume(&p)]);
    g.set(&p, &pf);
    for (enabled, mode) in [
        (false, ProofCheckMode::EAGER),
        (true, ProofCheckMode::NONE),
        (true, ProofCheckMode::EAGER_SIMPLE),
        (true, ProofCheckMode::EAGER),
    ] {
        s.opts.borrow_mut().write_smt().produceProofs = enabled;
        s.opts.borrow_mut().write_proof().proofCheck = mode;
        pfgEnsureClosedWrt(
            &s.opts.borrow(),
            &p,
            Some(g.as_ref()),
            std::slice::from_ref(&p),
            "test",
            "test",
            true,
        );
    }
    assert_eq!(g.calls.borrow().len(), 1);
    s.pc.setProofCheckMode(ProofCheckMode::EAGER);
    let d = s.chain();
    d.addLazyStep_assumptions(&p, &g.shared(), &[], "test");
    assert_eq!(g.calls.borrow().len(), 2);
}

#[test]
fn generator_links_do_not_form_ownership_cycles() {
    let s = Setup::new();
    let p = s.fact("p");
    let a = Rc::new(s.lazy(false));
    let b = Rc::new(s.lazy(false));
    let wa = Rc::downgrade(&a);
    let wb = Rc::downgrade(&b);
    let ga: Rc<dyn ProofGenerator> = a.clone();
    let gb: Rc<dyn ProofGenerator> = b.clone();
    a.addLazyStep(&p, &gb, false, "test", false);
    b.addLazyStep(&p, &ga, false, "test", false);
    drop(ga);
    drop(gb);
    drop(a);
    drop(b);
    assert!(wa.upgrade().is_none() && wb.upgrade().is_none());
}

#[test]
fn closure_failures_abort() {
    if let Ok(case) = std::env::var("EIKON_LAZY_PROOF_ABORT") {
        let s = Setup::new();
        let p = s.fact("p");
        let g = Rc::new(Generator::default());
        s.opts.borrow_mut().write_smt().produceProofs = true;
        s.opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
        match case.as_str() {
            "open" => pfnEnsureClosed(&s.opts.borrow(), Some(&s.pnm.mkAssume(&p)), "test", "test"),
            "null" => pfgEnsureClosedWrt(
                &s.opts.borrow(),
                &p,
                Some(g.as_ref()),
                &[],
                "test",
                "test",
                true,
            ),
            "missing" => pfgEnsureClosedWrt(&s.opts.borrow(), &p, None, &[], "test", "test", true),
            _ => unreachable!(),
        }
        panic!("expected abort");
    }
    for case in ["open", "null", "missing"] {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "lazy_proofs::closure_failures_abort",
                "--nocapture",
            ])
            .env("EIKON_LAZY_PROOF_ABORT", case)
            .output()
            .unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(
                output.status.signal(),
                Some(6),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
        #[cfg(not(unix))]
        assert!(!output.status.success());
    }
}
