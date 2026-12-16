//! Fixtures and protocol for comparing the proof infrastructure, not SMT proofs.
use eikon::context::context::Context;
use eikon::expr::term_context::{RtfTermContext, TermContext};
use eikon::options::options::Options;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::assumption_proof_generator::AssumptionProofGenerator;
use eikon::proof::buffered_proof_generator::BufferedProofGenerator;
use eikon::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use eikon::proof::conv_seq_proof_generator::TConvSeqProofGenerator;
use eikon::proof::eager_proof_generator::EagerProofGenerator;
use eikon::proof::lazy_proof::LazyCDProof;
use eikon::proof::lazy_proof_chain::LazyCDProofChain;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_ensure_closed::{pfgEnsureClosedWrt, pfnEnsureClosedWrt};
use eikon::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use eikon::proof::proof_node::{Pf, ProofNode, ProofNodeHashFunction, ProofNodeKey};
use eikon::proof::proof_node_algorithm as pa;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_node_updater::{ProofNodeUpdater, ProofNodeUpdaterCallback};
use eikon::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use eikon::proof::proof_step_buffer::{ProofStep, ProofStepBuffer};
use eikon::proof::trust_id::{TrustId, getTrustId, mkTrustId};
use eikon::proof::trust_node::TrustNode;
use eikon::proof::trust_proof_generator::TrustProofGenerator;
use eikon::prop::proof_post_processor::ProofPostprocess;
use eikon::rewriter::rewrites::{getRewriteRule, mkRewriteRuleNode};
use eikon::smt::env::Env;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::rewriter::Rewriter;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::util::hash::{HashMap, HashSet};
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{Kind, Node, NodeManager, ProofRewriteRule, ProofRule};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::Write;
use std::rc::Rc;

fn trustIdOf(s: &str) -> TrustId {
    *TrustId::ALL
        .iter()
        .find(|id| id.toString() == s)
        .expect("unknown trust identifier")
}
fn proofArgument(rule: ProofRule, index: usize, arg: &Node) -> String {
    if index == 0 && rule == ProofRule::TRUST {
        let mut id = TrustId::NONE;
        assert!(getTrustId(arg, &mut id));
        return format!("trust:{id}");
    }
    if index == 0 && rule == ProofRule::THEORY_REWRITE {
        let mut id = ProofRewriteRule::NONE;
        assert!(getRewriteRule(arg, &mut id));
        return format!("rewrite:{id}");
    }
    arg.getId().to_string()
}

// This fixture gives the framework small, deterministic rule callbacks. The
// production builtin/UF proof rule checkers are separate ports.
struct Fixture {
    base: ProofRuleChecker_data,
    rr: Rc<Rewriter>,
    fail: bool,
}
impl ProofRuleChecker for Fixture {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }
    fn checkInternal(&self, id: ProofRule, c: &[Node], a: &[Node]) -> Node {
        if self.fail {
            return Node::null();
        }
        let nm = self.nodeManager();
        match id {
            ProofRule::TRUST | ProofRule::THEORY_REWRITE if a.len() >= 2 => a[1].clone(),
            ProofRule::SPLIT if c.is_empty() && a.len() == 1 => a[0].orNode(&a[0].notNode()),
            ProofRule::CONTRA if c.len() == 2 && c[1].getKind() == Kind::NOT && c[0] == c[1][0] => {
                nm.mkConst(&false)
            }
            ProofRule::REFL if c.is_empty() && a.len() == 1 => a[0].eqNode(&a[0]),
            ProofRule::SYMM if c.len() == 1 && a.is_empty() => {
                let pol = c[0].getKind() != Kind::NOT;
                let e = if pol {
                    c[0].clone()
                } else {
                    Node::from(&c[0][0])
                };
                if e.getKind() != Kind::EQUAL {
                    return Node::null();
                }
                let r = e[1].eqNode(&e[0]);
                if pol { r } else { r.notNode() }
            }
            ProofRule::TRANS if c.len() >= 2 && a.is_empty() => {
                if c.iter().any(|e| e.getKind() != Kind::EQUAL)
                    || c.windows(2).any(|w| w[0][1] != w[1][0])
                {
                    return Node::null();
                }
                c[0][0].eqNode(&c.last().unwrap()[1])
            }
            ProofRule::SCOPE if c.len() == 1 => {
                if a.is_empty() {
                    return c[0].clone();
                }
                let ante = if a.len() == 1 {
                    a[0].clone()
                } else {
                    nm.mkNode(Kind::AND, a)
                };
                if c[0].isConst() && !*c[0].getConst::<bool>() {
                    ante.notNode()
                } else {
                    nm.mkNode(Kind::IMPLIES, (&ante, &c[0]))
                }
            }
            ProofRule::MACRO_SR_PRED_INTRO
                if c.is_empty() && a.len() == 1 && self.rr.rewrite(&a[0]) == nm.mkConst(&true) =>
            {
                a[0].clone()
            }
            ProofRule::MACRO_SR_PRED_TRANSFORM
                if c.len() == 1
                    && a.len() == 1
                    && self.rr.rewrite(&c[0]) == self.rr.rewrite(&a[0]) =>
            {
                a[0].clone()
            }
            _ => Node::null(),
        }
    }
}
enum Generator {
    Assumption(Rc<AssumptionProofGenerator>),
    Buffered(Rc<BufferedProofGenerator>),
    Table(Rc<TableGenerator>),
    Eager(Rc<EagerProofGenerator>),
    Trust(Rc<TrustProofGenerator>),
    Conv(Rc<TConvProofGenerator>),
    Seq(Rc<TConvSeqProofGenerator>),
}
impl Generator {
    fn generator(&self) -> &dyn ProofGenerator {
        match self {
            Self::Assumption(g) => g.as_ref(),
            Self::Buffered(g) => g.as_ref(),
            Self::Table(g) => g.as_ref(),
            Self::Eager(g) => g.as_ref(),
            Self::Trust(g) => g.as_ref(),
            Self::Conv(g) => g.as_ref(),
            Self::Seq(g) => g.as_ref(),
        }
    }
    fn shared(&self) -> Rc<dyn ProofGenerator> {
        match self {
            Self::Assumption(g) => g.clone(),
            Self::Buffered(g) => g.clone(),
            Self::Table(g) => g.clone(),
            Self::Eager(g) => g.clone(),
            Self::Trust(g) => g.clone(),
            Self::Conv(g) => g.clone(),
            Self::Seq(g) => g.clone(),
        }
    }
}
#[derive(Default)]
struct TableGenerator {
    proofs: RefCell<BTreeMap<Node, Pf>>,
    calls: RefCell<Vec<Node>>,
}
impl ProofGenerator for TableGenerator {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        self.calls.borrow_mut().push(f.clone());
        self.proofs.borrow().get(f).cloned()
    }
    fn hasProofFor(&self, f: &Node) -> bool {
        self.proofs.borrow().contains_key(f)
    }
    fn identify(&self) -> String {
        "TableGenerator".to_string()
    }
}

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
        cdp: &Rc<CDProof>,
    ) -> bool {
        cdp.addProof(&self.0.take().unwrap(), CDPOverwrite::ASSUME_ONLY, false)
    }
}
enum Database {
    Plain(CDProof),
    Lazy(Rc<LazyCDProof>),
    Chain(LazyCDProofChain),
}
impl std::ops::Deref for Database {
    type Target = CDProof;
    fn deref(&self) -> &CDProof {
        match self {
            Self::Plain(d) => d,
            Self::Lazy(d) => d,
            Self::Chain(d) => d,
        }
    }
}
impl Database {
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        match self {
            Self::Plain(d) => Some(d.getProofFor(f)),
            Self::Lazy(d) => Some(d.getProofFor(f)),
            Self::Chain(d) => d.getProofFor(f),
        }
    }
}
pub struct Cases {
    opts: Rc<RefCell<Options>>,
    pc: Rc<ProofChecker>,
    pnm: Rc<ProofNodeManager>,
    context: Rc<Context>,
    dbs: Vec<Database>,
    buffers: Vec<ProofStepBuffer>,
    generators: Vec<Generator>,
    normal: Rc<Fixture>,
    fail: Rc<Fixture>,
    boolean: Rc<BoolProofRuleChecker>,
    uf: Rc<UfProofRuleChecker>,
    proofs: Vec<Pf>,
    ids: HashMap<ProofNodeKey, usize>,
    idRoots: Vec<Pf>,
    assumptionCache: pa::AssumptionCache,
    trusts: Vec<TrustNode>,
    env: Rc<Env>,
    rtf: Rc<dyn TermContext>,
}
impl Cases {
    pub fn new(nm: &NodeManager, rr: &Rc<Rewriter>, sr: &StatisticsRegistry) -> Self {
        let opts = Rc::new(RefCell::new(Options::default()));
        let pc = Rc::new(ProofChecker::new(sr, ProofCheckMode::NONE, None));
        let pnm = Rc::new(ProofNodeManager::new(nm, &opts, rr, &pc));
        // the environment of the generators made from one, as cvc5's driver
        // has it: its proof node manager is the one above
        let env = Env::new(nm, None);
        env.finishInit_pnm(Some(&pnm));
        let normal = Rc::new(Fixture {
            base: ProofRuleChecker_data::new(nm),
            rr: rr.clone(),
            fail: false,
        });
        let fail = Rc::new(Fixture {
            base: ProofRuleChecker_data::new(nm),
            rr: rr.clone(),
            fail: true,
        });
        Self {
            opts,
            pc,
            pnm,
            context: Context::new(),
            dbs: Vec::new(),
            buffers: Vec::new(),
            generators: Vec::new(),
            normal,
            fail,
            boolean: Rc::new(BoolProofRuleChecker::new(nm)),
            uf: Rc::new(UfProofRuleChecker::new(nm)),
            proofs: Vec::new(),
            ids: HashMap::default(),
            idRoots: Vec::new(),
            assumptionCache: HashMap::default(),
            trusts: Vec::new(),
            env,
            rtf: Rc::new(RtfTermContext::new()),
        }
    }
    fn id(&mut self, p: &Pf) -> usize {
        if let Some(id) = self.ids.get(&Rc::as_ptr(p)) {
            return *id;
        }
        let id = self.ids.len();
        self.ids.insert(Rc::as_ptr(p), id);
        self.idRoots.push(p.clone());
        id
    }
    fn describe(&mut self, p: &Pf, out: &mut dyn Write) {
        let id = self.id(p);
        let children = p.getChildren();
        let mut args = p.getArguments();
        if p.getRule() == ProofRule::SCOPE {
            args.sort();
        }
        write!(
            out,
            "pf= n{id} {} {} closed:{} children:",
            p.getRule(),
            p.getResult().getId(),
            p.isClosed()
        )
        .unwrap();
        for c in children {
            write!(out, " n{}", self.id(&c)).unwrap();
        }
        write!(out, " args:").unwrap();
        for (i, a) in args.iter().enumerate() {
            write!(out, " {}", proofArgument(p.getRule(), i, a)).unwrap();
        }
        writeln!(out).unwrap();
    }
    pub fn op(&mut self, f: &[&str], live: &mut Vec<Node>, out: &mut dyn Write) {
        let ix = |i: usize| f[i].parse::<usize>().unwrap();
        let term = |s: &str| {
            if s == "-" {
                Node::null()
            } else {
                live[s.parse::<usize>().unwrap()].clone()
            }
        };
        if f[0] == "TN" {
            let pg = |s: &str| {
                if s == "-" {
                    None
                } else {
                    Some(self.generators[s.parse::<usize>().unwrap()].shared())
                }
            };
            match f[1] {
                "null" => self.trusts.push(TrustNode::null()),
                "build" => {
                    let g = pg(f[5]);
                    let a = term(f[3]);
                    let b = term(f[4]);
                    let t = match f[2] {
                        "CONFLICT" => TrustNode::mkTrustConflict(&a, g.as_ref()),
                        "LEMMA" => TrustNode::mkTrustLemma(&a, g.as_ref()),
                        "PROP_EXP" => TrustNode::mkTrustPropExp(&a, &b, g.as_ref()),
                        "REWRITE" => TrustNode::mkTrustRewrite(&a, &b, g.as_ref()),
                        _ => panic!("trust node kind"),
                    };
                    self.trusts.push(t);
                }
                "replace" => self.trusts.push(TrustNode::mkReplaceGenTrustNode(
                    &self.trusts[ix(2)],
                    pg(f[3]).as_ref(),
                )),
                "info" => {
                    let t = &self.trusts[ix(2)];
                    writeln!(
                        out,
                        "tn= {} {} node: {} gen:{}",
                        t.getKind(),
                        t.getProven().getId(),
                        if t.isNull() { 0 } else { t.getNode().getId() },
                        t.identifyGenerator()
                    )
                    .unwrap();
                    return;
                }
                "proof" => {
                    if let Some(p) = self.trusts[ix(2)].toProofNode() {
                        writeln!(out, "pf= n{}", self.id(&p)).unwrap();
                        self.proofs.push(p);
                    } else {
                        writeln!(out, "pf= null").unwrap();
                    }
                    return;
                }
                "closed" => self.trusts[ix(2)].debugCheckClosed(
                    &self.opts.borrow(),
                    "fixture",
                    "fixture",
                    f[3] == "1",
                ),
                "print" => {
                    let mut s = eikon::base::ostream::stringstream::new();
                    eikon::stream!(&mut s, self.trusts[ix(2)]);
                    writeln!(out, "p= {}", s.str()).unwrap();
                    return;
                }
                _ => panic!("trust node command"),
            }
            writeln!(out, "-").unwrap();
            return;
        }
        if f[0] == "DB" {
            let policy = |s: &str| match s {
                "ALWAYS" => CDPOverwrite::ALWAYS,
                "NEVER" => CDPOverwrite::NEVER,
                _ => CDPOverwrite::ASSUME_ONLY,
            };
            match f[1] {
                "new" => {
                    self.dbs.push(Database::Plain(CDProof::new(
                        &self.pnm,
                        if f[2] == "1" {
                            Some(&self.context)
                        } else {
                            None
                        },
                        f[4],
                        f[3] == "1",
                    )));
                }
                "lazy" | "chain" => {
                    let bound = if f[2] == "1" {
                        Some(self.context.as_ref())
                    } else {
                        None
                    };
                    let default = if f[5] == "-" {
                        None
                    } else {
                        Some(self.generators[ix(5)].shared())
                    };
                    let d = if f[1] == "lazy" {
                        Database::Lazy(Rc::new(LazyCDProof::new(
                            &self.pnm,
                            default.as_ref(),
                            bound,
                            f[6],
                            f[3] == "1",
                            f[4] == "1",
                        )))
                    } else {
                        Database::Chain(LazyCDProofChain::new(
                            &self.pnm,
                            f[3] == "1",
                            bound,
                            default.as_ref(),
                            f[4] == "1",
                            f[6],
                        ))
                    };
                    self.dbs.push(d);
                }
                "push" => self.context.push(),
                "pop" => self.context.pop(),
                "state" => {
                    let db = &self.dbs[ix(2)];
                    let n = term(f[3]);
                    writeln!(
                        out,
                        "db= size:{} fact:{} step:{} direct:{} name:{}",
                        db.getNumProofNodes(),
                        db.hasFact(&n),
                        db.hasStep(&n),
                        db.getProof(&n).is_some(),
                        db.identify()
                    )
                    .unwrap();
                    return;
                }
                "get" => {
                    if let Some(p) = self.dbs[ix(2)].getProofFor(&term(f[3])) {
                        let id = self.id(&p);
                        writeln!(out, "pf= n{id}").unwrap();
                        self.proofs.push(p);
                    } else {
                        writeln!(out, "pf= null").unwrap();
                    }
                    return;
                }
                "lazy-step" => {
                    let pg = self.generators[ix(4)].shared();
                    match &self.dbs[ix(2)] {
                        Database::Lazy(d) => {
                            d.addLazyStep(&term(f[3]), &pg, f[5] == "1", "fixture", f[6] == "1")
                        }
                        Database::Chain(d) => {
                            if f[5] == "1" {
                                let allowed: Vec<_> = f[7..].iter().map(|s| term(s)).collect();
                                d.addLazyStep_assumptions(&term(f[3]), &pg, &allowed, "fixture");
                            } else {
                                d.addLazyStep(&term(f[3]), &pg);
                            }
                        }
                        _ => panic!("lazy database required"),
                    }
                }
                "lazy-state" => {
                    let fact = term(f[3]);
                    match &self.dbs[ix(2)] {
                        Database::Lazy(d) => writeln!(
                            out,
                            "lazy= has:{} any:{}",
                            d.hasGenerator(&fact),
                            d.hasGenerators()
                        )
                        .unwrap(),
                        Database::Chain(d) => writeln!(
                            out,
                            "chain= has:{} found:{}",
                            d.hasGenerator(&fact),
                            d.getGeneratorFor(&fact).is_some()
                        )
                        .unwrap(),
                        _ => panic!("lazy database required"),
                    }
                    return;
                }
                "links" => {
                    let Database::Chain(d) = &self.dbs[ix(2)] else {
                        panic!("chain required")
                    };
                    let links = d.getLinks();
                    write!(out, "links=").unwrap();
                    for (fact, p) in links {
                        write!(out, " {} :n{}", fact.getId(), self.id(&p)).unwrap();
                    }
                    writeln!(out).unwrap();
                    return;
                }
                "expand" => {
                    if let Some(p) = self.dbs[ix(2)].getProofFor(&term(f[3])) {
                        let mut free = Vec::new();
                        pa::getFreeAssumptions(&p, &mut free);
                        write!(
                            out,
                            "expanded= n{} {} {} free:",
                            self.id(&p),
                            p.getRule(),
                            p.getResult().getId()
                        )
                        .unwrap();
                        for a in free {
                            write!(out, " {}", a.getId()).unwrap();
                        }
                        writeln!(out).unwrap();
                    } else {
                        writeln!(out, "expanded= null").unwrap();
                    }
                    return;
                }
                "step" => {
                    let db = &self.dbs[ix(2)];
                    let n = term(f[3]);
                    let r = super::proofRuleOf(f[4]);
                    let nc = ix(7);
                    let children: Vec<Node> = f[8..8 + nc].iter().map(|s| term(s)).collect();
                    let na = 8 + nc;
                    let args: Vec<Node> =
                        f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                    let b = db.addStep(&n, r, &children, &args, f[5] == "1", policy(f[6]));
                    writeln!(out, "db= added:{b}").unwrap();
                    return;
                }
                "trusted" => {
                    let nc = ix(7);
                    let c: Vec<_> = f[8..8 + nc].iter().map(|s| term(s)).collect();
                    let na = 8 + nc;
                    let a: Vec<_> = f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                    let b = self.dbs[ix(2)].addTrustedStep(
                        &term(f[3]),
                        trustIdOf(f[4]),
                        &c,
                        &a,
                        f[5] == "1",
                        policy(f[6]),
                    );
                    writeln!(out, "db= added:{b}").unwrap();
                    return;
                }
                "rewrite" => {
                    let b = self.dbs[ix(2)].addTheoryRewriteStep(
                        &term(f[3]),
                        super::rewriteRuleOf(f[4]),
                        f[5] == "1",
                        policy(f[6]),
                    );
                    writeln!(out, "db= added:{b}").unwrap();
                    return;
                }
                "lazy-trust" => {
                    let Database::Lazy(d) = &self.dbs[ix(2)] else {
                        panic!("lazy proof required")
                    };
                    d.addLazyStep_trusted(
                        &term(f[3]),
                        None,
                        trustIdOf(f[4]),
                        false,
                        "fixture",
                        false,
                    );
                }
                "proof" => {
                    let b =
                        self.dbs[ix(2)].addProof(&self.proofs[ix(3)], policy(f[4]), f[5] == "1");
                    writeln!(out, "db= added:{b}").unwrap();
                    return;
                }
                "buffer" => {
                    let b =
                        self.dbs[ix(2)].addSteps(&self.buffers[ix(3)], f[4] == "1", policy(f[5]));
                    writeln!(out, "db= added:{b}").unwrap();
                    return;
                }
                _ => panic!("database command"),
            }
            writeln!(out, "-").unwrap();
            return;
        }
        if f[0] == "PB" {
            if f[1] == "pinned-eager" || f[1] == "probe-eager" {
                let stats = StatisticsRegistry::new(None, None, None);
                let pc = Rc::new(ProofChecker::new(&stats, ProofCheckMode::NONE, None));
                for rule in [ProofRule::TRUST, ProofRule::SCOPE, ProofRule::CONTRA] {
                    pc.registerChecker(rule, Some(self.normal.clone()));
                }
                let pnm = Rc::new(ProofNodeManager::new(
                    &self.normal.base.d_nm,
                    &self.opts,
                    &self.normal.rr,
                    &pc,
                ));
                let g = Rc::new(EagerProofGenerator::new(&pnm, None, "probe"));
                let t = g.mkTrustNodeTrusted(
                    &term(f[2]),
                    TrustId::THEORY_LEMMA,
                    &[term(f[3])],
                    &[],
                    true,
                );
                writeln!(
                    out,
                    "eagerguard= consistent:{}",
                    t.toProofNode().unwrap().getResult() == t.getProven()
                )
                .unwrap();
                return;
            }
            if f[1] == "probe-pop" || f[1] == "pinned-pop" {
                let b = ProofStepBuffer::new(None, true, true);
                let a = term(f[2]);
                let c = term(f[3]);
                b.addStep(ProofRule::REFL, &[], &[], &a);
                b.popStep();
                let added = b.addStep(ProofRule::REFL, &[], &[], &c);
                writeln!(out, "pbguard= readded:{added} steps:{}", b.getNumSteps()).unwrap();
                return;
            }
            if f[1] == "probe-bg" || f[1] == "pinned-bg" {
                let ctx = Context::new();
                let bg = BufferedProofGenerator::new(&self.pnm, &ctx, false, true);
                let children = [term(f[2]), term(f[3])];
                bg.addStep(
                    &term(f[4]),
                    ProofStep::new_rule(ProofRule::TRANS, &children, &[]),
                    CDPOverwrite::NEVER,
                );
                let p = bg.getProofFor(&term(f[5])).unwrap();
                let c: Vec<Node> = p.getChildren().iter().map(|p| p.getResult()).collect();
                let checked = self.normal.check(p.getRule(), &c, &p.getArguments());
                writeln!(
                    out,
                    "bgguard= rule:{} consistent:{}",
                    p.getRule(),
                    checked == p.getResult()
                )
                .unwrap();
                return;
            }
            match f[1] {
                "new" => self.buffers.push(ProofStepBuffer::new(
                    if f[2] == "1" { Some(&self.pc) } else { None },
                    f[3] == "1",
                    f[4] == "1",
                )),
                "clear" => self.buffers[ix(2)].clear(),
                "pop" => self.buffers[ix(2)].popStep(),
                "copy" => self.buffers[ix(2)].addSteps(&self.buffers[ix(3)]),
                "state" => {
                    let steps = self.buffers[ix(2)].getSteps();
                    write!(out, "pb= size:{}", steps.len()).unwrap();
                    for (fact, step) in steps {
                        write!(out, " {} {} c:", fact.getId(), step.d_rule).unwrap();
                        for c in &step.d_children {
                            write!(out, " {}", c.getId()).unwrap();
                        }
                        write!(out, " a:").unwrap();
                        for (i, a) in step.d_args.iter().enumerate() {
                            write!(out, " {}", proofArgument(step.d_rule, i, a)).unwrap();
                        }
                    }
                    writeln!(out).unwrap();
                    return;
                }
                "add" | "try" => {
                    let r = super::proofRuleOf(f[3]);
                    let exp = term(f[4]);
                    let nc = ix(5);
                    let c: Vec<Node> = f[6..6 + nc].iter().map(|s| term(s)).collect();
                    let na = 6 + nc;
                    let a: Vec<Node> = f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                    let b = &self.buffers[ix(2)];
                    if f[1] == "add" {
                        writeln!(out, "pb= added:{}", b.addStep(r, &c, &a, &exp)).unwrap();
                    } else {
                        let mut added = false;
                        let n = b.tryStep_added(&mut added, r, &c, &a, &exp);
                        writeln!(out, "cv= {} added:{added} p= {}", n.getId(), n.toString())
                            .unwrap();
                        live.push(n);
                    }
                    return;
                }
                "trusted" => {
                    let nc = ix(5);
                    let c: Vec<_> = f[6..6 + nc].iter().map(|s| term(s)).collect();
                    let na = 6 + nc;
                    let a: Vec<_> = f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                    let b =
                        self.buffers[ix(2)].addTrustedStep(trustIdOf(f[3]), &c, &a, &term(f[4]));
                    writeln!(out, "pb= added:{b}").unwrap();
                    return;
                }
                _ => panic!("buffer command"),
            }
            writeln!(out, "-").unwrap();
            return;
        }
        if f[0] == "PG" {
            let policy = |s: &str| match s {
                "ALWAYS" => CDPOverwrite::ALWAYS,
                "NEVER" => CDPOverwrite::NEVER,
                _ => CDPOverwrite::ASSUME_ONLY,
            };
            match f[1] {
                "eager" => {
                    self.generators
                        .push(Generator::Eager(Rc::new(EagerProofGenerator::new(
                            &self.pnm,
                            if f[2] == "1" {
                                Some(&self.context)
                            } else {
                                None
                            },
                            f[3],
                        ))))
                }
                "trust-new" => {
                    let args: Vec<_> = f[4..].iter().map(|s| term(s)).collect();
                    assert_eq!(args.len(), ix(3));
                    self.generators
                        .push(Generator::Trust(Rc::new(TrustProofGenerator::new(
                            &self.pnm,
                            trustIdOf(f[2]),
                            &args,
                        ))));
                }
                "eager-set" => {
                    let Generator::Eager(g) = &self.generators[ix(2)] else {
                        panic!("eager generator required")
                    };
                    g.setProofFor(&term(f[3]), &self.proofs[ix(4)]);
                }
                "eager-node" | "eager-step" | "eager-trusted" | "eager-rewrite" | "eager-named"
                | "eager-propagate" | "eager-split" => {
                    let Generator::Eager(g) = &self.generators[ix(2)] else {
                        panic!("eager generator required")
                    };
                    let pf = |s: &str| {
                        if s == "-" {
                            None
                        } else {
                            Some(&self.proofs[s.parse::<usize>().unwrap()])
                        }
                    };
                    let t = match f[1] {
                        "eager-node" => g.mkTrustNode(&term(f[3]), pf(f[4]), f[5] == "1"),
                        "eager-rewrite" => g.mkTrustedRewrite(&term(f[3]), &term(f[4]), pf(f[5])),
                        "eager-named" => g.mkTrustNodeRewrite(
                            &term(f[3]),
                            &term(f[4]),
                            super::rewriteRuleOf(f[5]),
                        ),
                        "eager-propagate" => {
                            g.mkTrustedPropagation(&term(f[3]), &term(f[4]), pf(f[5]))
                        }
                        "eager-split" => g.mkTrustNodeSplit(&term(f[3])),
                        _ => {
                            let nc = ix(6);
                            let c: Vec<_> = f[7..7 + nc].iter().map(|s| term(s)).collect();
                            let na = 7 + nc;
                            let a: Vec<_> =
                                f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                            if f[1] == "eager-trusted" {
                                g.mkTrustNodeTrusted(
                                    &term(f[3]),
                                    trustIdOf(f[4]),
                                    &c,
                                    &a,
                                    f[5] == "1",
                                )
                            } else {
                                g.mkTrustNode_step(
                                    &term(f[3]),
                                    super::proofRuleOf(f[4]),
                                    &c,
                                    &a,
                                    f[5] == "1",
                                )
                            }
                        }
                    };
                    self.trusts.push(t);
                }
                "assumption" => self.generators.push(Generator::Assumption(Rc::new(
                    AssumptionProofGenerator::new(&self.pnm),
                ))),
                "buffered" => {
                    self.generators
                        .push(Generator::Buffered(Rc::new(BufferedProofGenerator::new(
                            &self.pnm,
                            &self.context,
                            f[2] == "1",
                            f[3] == "1",
                        ))))
                }
                "table" => self
                    .generators
                    .push(Generator::Table(Rc::new(TableGenerator::default()))),
                "conv" => {
                    let pol = if f[3] == "ONCE" {
                        TConvPolicy::ONCE
                    } else {
                        TConvPolicy::FIXPOINT
                    };
                    let cpol = match f[4] {
                        "STATIC" => TConvCachePolicy::STATIC,
                        "DYNAMIC" => TConvCachePolicy::DYNAMIC,
                        _ => TConvCachePolicy::NEVER,
                    };
                    let g = TConvProofGenerator::new(
                        &self.env,
                        if f[2] == "1" {
                            Some(&self.context)
                        } else {
                            None
                        },
                        Some(pol),
                        Some(cpol),
                        Some(f[7]),
                        if f[5] == "1" { Some(&self.rtf) } else { None },
                        Some(f[6] == "1"),
                    );
                    self.generators.push(Generator::Conv(Rc::new(g)));
                }
                "seq" => {
                    let ts: Vec<Rc<dyn ProofGenerator>> = f[4..4 + ix(3)]
                        .iter()
                        .map(|s| self.generators[s.parse::<usize>().unwrap()].shared())
                        .collect();
                    let g = TConvSeqProofGenerator::new(&self.pnm, &ts, &self.context, Some(f[2]));
                    self.generators.push(Generator::Seq(Rc::new(g)));
                }
                "seqreg" | "seqsub" | "seqtrust" => {
                    let Generator::Seq(sq) = &self.generators[ix(2)] else {
                        panic!("sequence generator required")
                    };
                    let sq = sq.clone();
                    match f[1] {
                        "seqreg" => sq.registerConvertedTerm(&term(f[3]), &term(f[4]), ix(5)),
                        "seqsub" => {
                            match sq.getSubsequenceProofFor(&term(f[3]), ix(4), ix(5)) {
                                Some(p) => {
                                    let id = self.id(&p);
                                    writeln!(out, "pf= n{id}").unwrap();
                                    self.proofs.push(p);
                                }
                                None => writeln!(out, "pf= null").unwrap(),
                            }
                            return;
                        }
                        _ => {
                            let cterms: Vec<Node> =
                                f[4..4 + ix(3)].iter().map(|s| term(s)).collect();
                            self.trusts.push(sq.mkTrustRewriteSequence(&cterms));
                        }
                    }
                }
                "rw" | "has" | "rewriting" => {
                    let Generator::Conv(c) = &self.generators[ix(2)] else {
                        panic!("conversion generator required")
                    };
                    let c = c.clone();
                    if f[1] == "rewriting" {
                        let p = c.getProofForRewriting(&term(f[3]));
                        let id = self.id(&p);
                        writeln!(out, "pf= n{id} conc {}", p.getResult().getId()).unwrap();
                        self.proofs.push(p.clone());
                        live.push(p.getResult());
                        return;
                    }
                    if f[1] == "has" {
                        let (t, tctx, pre) = (term(f[3]), f[4].parse().unwrap(), f[5] == "1");
                        let r = c.getRewriteStep(&t, Some(tctx), Some(pre));
                        let step = if r.isNull() {
                            "null".to_owned()
                        } else {
                            r.getId().to_string()
                        };
                        let has = c.hasRewriteStep(&t, Some(tctx), Some(pre));
                        writeln!(out, "tc= has:{has} step {step}").unwrap();
                        return;
                    }
                    let (a, b) = (term(f[3]), term(f[4]));
                    let (pre, tctx) = (Some(f[5] == "1"), Some(f[6].parse().unwrap()));
                    match f[7] {
                        "gen" => {
                            let g = self.generators[ix(8)].shared();
                            c.addRewriteStep(&a, &b, Some(&g), pre, None, None, tctx);
                        }
                        "trust" => {
                            c.addRewriteStep(&a, &b, None, pre, Some(trustIdOf(f[8])), None, tctx)
                        }
                        "theory" => {
                            c.addTheoryRewriteStep(&a, &b, super::rewriteRuleOf(f[8]), pre, tctx)
                        }
                        kind => {
                            let nm = &self.normal.base.d_nm;
                            let args = [mkTrustId(nm, trustIdOf(f[8])), a.eqNode(&b)];
                            if kind == "rule" {
                                c.addRewriteStep_rule(
                                    &a,
                                    &b,
                                    ProofRule::TRUST,
                                    &[],
                                    &args,
                                    pre,
                                    tctx,
                                );
                            } else {
                                let ps = ProofStep::new_rule(ProofRule::TRUST, &[], &args);
                                c.addRewriteStep_step(&a, &b, &ps, pre, tctx);
                            }
                        }
                    }
                }
                "set" | "unset" | "calls" => {
                    let Generator::Table(g) = &self.generators[ix(2)] else {
                        panic!("table generator required")
                    };
                    if f[1] == "set" {
                        g.proofs
                            .borrow_mut()
                            .insert(term(f[3]), self.proofs[ix(4)].clone());
                    } else if f[1] == "unset" {
                        g.proofs.borrow_mut().remove(&term(f[3]));
                    } else {
                        write!(out, "calls=").unwrap();
                        for n in g.calls.borrow().iter() {
                            write!(out, " {}", n.getId()).unwrap();
                        }
                        writeln!(out).unwrap();
                        return;
                    }
                }
                "closed" | "proof-closed" => {
                    let allowed: Vec<_> = f[4..].iter().map(|s| term(s)).collect();
                    if f[1] == "closed" {
                        let pg = if f[2] == "-" {
                            None
                        } else {
                            Some(self.generators[ix(2)].shared())
                        };
                        pfgEnsureClosedWrt(
                            &self.opts.borrow(),
                            &term(f[3]),
                            pg.as_deref(),
                            &allowed,
                            "fixture",
                            "fixture",
                            false,
                        );
                    } else {
                        pfnEnsureClosedWrt(
                            &self.opts.borrow(),
                            Some(&self.proofs[ix(2)]),
                            &allowed,
                            "fixture",
                            "fixture",
                        );
                    }
                }
                "enabled" => self.opts.borrow_mut().write_smt().produceProofs = f[2] == "1",
                "state" => {
                    let g = self.generators[ix(2)].generator();
                    writeln!(
                        out,
                        "pg= has:{} name:{}",
                        g.hasProofFor(&term(f[3])),
                        g.identify()
                    )
                    .unwrap();
                    return;
                }
                "get" => {
                    let p = self.generators[ix(2)].generator().getProofFor(&term(f[3]));
                    if let Some(p) = p {
                        let id = self.id(&p);
                        writeln!(out, "pf= n{id}").unwrap();
                        self.proofs.push(p);
                    } else {
                        writeln!(out, "pf= null").unwrap();
                    }
                    return;
                }
                "to" => {
                    let b = self.generators[ix(2)].generator().addProofTo(
                        &term(f[3]),
                        &self.dbs[ix(4)],
                        policy(f[5]),
                        f[6] == "1",
                    );
                    writeln!(out, "pg= added:{b}").unwrap();
                    return;
                }
                "add" => {
                    let Generator::Buffered(g) = &self.generators[ix(2)] else {
                        panic!("buffered generator required")
                    };
                    let nc = ix(6);
                    let children: Vec<Node> = f[7..7 + nc].iter().map(|s| term(s)).collect();
                    let na = 7 + nc;
                    let args: Vec<Node> =
                        f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                    let b = g.addStep(
                        &term(f[3]),
                        ProofStep::new_rule(super::proofRuleOf(f[4]), &children, &args),
                        policy(f[5]),
                    );
                    writeln!(out, "pg= added:{b}").unwrap();
                    return;
                }
                _ => panic!("generator command"),
            }
            writeln!(out, "-").unwrap();
            return;
        }
        if f[0] == "PD" {
            match f[1] {
                "trust" => {
                    let mut id = TrustId::NONE;
                    let n = mkTrustId(&self.normal.base.d_nm, trustIdOf(f[2]));
                    let b = getTrustId(&n, &mut id);
                    writeln!(out, "decode= {b} {id}").unwrap();
                }
                "rewrite" => {
                    let mut id = ProofRewriteRule::NONE;
                    let n = mkRewriteRuleNode(&self.normal.base.d_nm, super::rewriteRuleOf(f[2]));
                    let b = getRewriteRule(&n, &mut id);
                    writeln!(out, "decode= {b} {id}").unwrap();
                }
                "uint" => {
                    let mut v = f[3].parse().unwrap();
                    let b = <dyn ProofRuleChecker>::getUInt32(&live[ix(2)], &mut v);
                    writeln!(out, "pd= {b} value:{v}").unwrap();
                }
                "bool" => {
                    let mut v = f[3] == "1";
                    let b = <dyn ProofRuleChecker>::getBool(&live[ix(2)], &mut v);
                    writeln!(out, "pd= {b} value:{v}").unwrap();
                }
                "kind" => {
                    let k = match f[2] {
                        "LAST_KIND" => Kind::LAST_KIND,
                        "NULL_EXPR" => Kind::NULL_EXPR,
                        "UNDEFINED_KIND" => Kind::UNDEFINED_KIND,
                        _ => super::kindOf(f[2]),
                    };
                    let n = <dyn ProofRuleChecker>::mkKindNode(&self.normal.base.d_nm, k);
                    let mut v = Kind::NULL_EXPR;
                    let b = <dyn ProofRuleChecker>::getKind(&n, &mut v);
                    writeln!(out, "pd= {b} kind:{}", v.toString()).unwrap();
                }
                "same" => {
                    writeln!(out, "pd= {}", CDProof::isSame(&live[ix(2)], &live[ix(3)])).unwrap()
                }
                "symm" => {
                    let n = CDProof::getSymmFact(&live[ix(2)]);
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                }
                _ => panic!("proof decode command"),
            }
            return;
        }
        if f[0] == "PC" {
            match f[1] {
                "mode" => {
                    let m = match f[2] {
                        "NONE" => ProofCheckMode::NONE,
                        "LAZY" => ProofCheckMode::LAZY,
                        "EAGER" => ProofCheckMode::EAGER,
                        _ => ProofCheckMode::EAGER_SIMPLE,
                    };
                    self.pc.setProofCheckMode(m);
                    self.opts.borrow_mut().write_proof().proofCheck = m;
                }
                "reset" => self.pc.reset(),
                "boolean" => self.boolean.clone().registerTo(&self.pc),
                "uf" => self.uf.clone().registerTo(&self.pc),
                "register" => {
                    let r = super::proofRuleOf(f[2]);
                    let c: Option<Rc<dyn ProofRuleChecker>> = match f[3] {
                        "normal" => Some(self.normal.clone()),
                        "fail" => Some(self.fail.clone()),
                        _ => None,
                    };
                    if f.len() > 4 {
                        self.pc.registerTrustedChecker(r, c, f[4].parse().unwrap());
                    } else {
                        self.pc.registerChecker(r, c);
                    }
                }
                "inspect" => {
                    let r = super::proofRuleOf(f[2]);
                    let c = self.pc.getCheckerFor(r);
                    let who = c.map_or("none", |c| {
                        if Rc::ptr_eq(&c, &(self.normal.clone() as Rc<dyn ProofRuleChecker>)) {
                            "normal"
                        } else if Rc::ptr_eq(
                            &c,
                            &(self.boolean.clone() as Rc<dyn ProofRuleChecker>),
                        ) {
                            "boolean"
                        } else if Rc::ptr_eq(&c, &(self.uf.clone() as Rc<dyn ProofRuleChecker>)) {
                            "uf"
                        } else {
                            "fail"
                        }
                    });
                    writeln!(
                        out,
                        "pc= {who} level:{} pedantic:{}",
                        self.pc.getPedanticLevel(r),
                        self.pc.isPedanticFailure(r)
                    )
                    .unwrap();
                    return;
                }
                "debug" => {
                    let r = super::proofRuleOf(f[2]);
                    let exp = term(f[3]);
                    let nc = ix(4);
                    let c: Vec<Node> = f[5..5 + nc].iter().map(|s| term(s)).collect();
                    let na = 5 + nc;
                    let a: Vec<Node> = f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                    let n = self.pc.checkDebug(r, &c, &a, &exp);
                    writeln!(out, "cv= {} p= {}", n.getId(), n.toString()).unwrap();
                    live.push(n);
                    return;
                }
                _ => panic!("proof checker command"),
            }
            writeln!(out, "-").unwrap();
            return;
        }
        if f[0] == "PA" {
            if f[1] == "cong" {
                let mut a = Vec::new();
                let r = pa::getCongRule(&live[ix(2)], &mut a);
                write!(out, "pa= {r}").unwrap();
                for n in a {
                    write!(out, " {}", n.getId()).unwrap();
                }
                writeln!(out).unwrap();
                return;
            }
            let p = self.proofs[ix(2)].clone();
            match f[1] {
                "free" => {
                    let mut m = BTreeMap::new();
                    pa::getFreeAssumptionsMap(&p, &mut m);
                    write!(out, "pa= free").unwrap();
                    for (a, ps) in m {
                        write!(out, " {} :", a.getId()).unwrap();
                        for pf in ps {
                            write!(out, "n{},", self.id(&pf)).unwrap();
                        }
                    }
                    writeln!(out).unwrap();
                }
                "rules" => {
                    let rs = f[3..].iter().map(|s| super::proofRuleOf(s)).collect();
                    let mut ps = Vec::new();
                    pa::getSubproofRules(&p, &rs, &mut ps);
                    write!(out, "pa= rules").unwrap();
                    for p in ps {
                        write!(out, " n{}", self.id(&p)).unwrap();
                    }
                    writeln!(out).unwrap();
                }
                "contains" => {
                    let q = self.proofs[ix(3)].clone();
                    writeln!(out, "pa= {}", pa::containsSubproof(&p, &q)).unwrap();
                }
                "assumptions" => {
                    self.assumptionCache.clear();
                    let allowed: HashSet<Node> = f[3..].iter().map(|s| term(s)).collect();
                    let b = pa::containsAssumption_cached(&p, &mut self.assumptionCache, &allowed);
                    let again =
                        pa::containsAssumption_cached(&p, &mut self.assumptionCache, &allowed);
                    writeln!(
                        out,
                        "pa= {b} again:{again} cached:{}",
                        self.assumptionCache.len()
                    )
                    .unwrap();
                }
                "hash" => {
                    let q = self.proofs[ix(3)].clone();
                    writeln!(
                        out,
                        "pa= structural:{} shared:{}",
                        ProofNodeHashFunction::hash_node(&p)
                            == ProofNodeHashFunction::hash_node(&q),
                        ProofNodeHashFunction::hash(&p) == ProofNodeHashFunction::hash(&q)
                    )
                    .unwrap();
                }
                _ => panic!("proof algorithm command"),
            }
            return;
        }
        let p = match f[1] {
            "assume" => self.pnm.mkAssume(&term(f[2])),
            "trusted" => {
                let nc = ix(4);
                let c: Vec<_> = f[5..5 + nc]
                    .iter()
                    .map(|s| self.proofs[s.parse::<usize>().unwrap()].clone())
                    .collect();
                let na = 5 + nc;
                let a: Vec<_> = f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                self.pnm
                    .mkTrustedNode(trustIdOf(f[2]), &c, &a, &term(f[3]))
                    .unwrap()
            }
            "clone" => ProofNode::clone(&self.proofs[ix(2)]),
            "symm" => self.pnm.mkSymm(&self.proofs[ix(2)], &term(f[3])).unwrap(),
            "cancel" => ProofNodeManager::cancelDoubleSymm(&self.proofs[ix(2)]),
            "node" => {
                let r = super::proofRuleOf(f[2]);
                let exp = term(f[3]);
                let nc = ix(4);
                let c: Vec<Pf> = f[5..5 + nc]
                    .iter()
                    .map(|s| self.proofs[s.parse::<usize>().unwrap()].clone())
                    .collect();
                let na = 5 + nc;
                let a: Vec<Node> = f[na + 1..na + 1 + ix(na)].iter().map(|s| term(s)).collect();
                self.pnm.mkNode(r, &c, &a, &exp).unwrap()
            }
            "trans" => {
                let exp = term(f[2]);
                let cs: Vec<Pf> = f[3..]
                    .iter()
                    .map(|s| self.proofs[s.parse::<usize>().unwrap()].clone())
                    .collect();
                self.pnm.mkTrans(&cs, &exp).unwrap()
            }
            "scope" => {
                let p = self.proofs[ix(2)].clone();
                let mut args: Vec<Node> = f[6..].iter().map(|s| term(s)).collect();
                let r = self
                    .pnm
                    .mkScope(&p, &mut args, f[3] == "1", f[4] == "1", &term(f[5]))
                    .unwrap();
                args.sort();
                write!(out, "pf= scope-args").unwrap();
                for a in args {
                    write!(out, " {}", a.getId()).unwrap();
                }
                writeln!(out).unwrap();
                self.proofs.push(r);
                return;
            }
            "copy" => {
                let p = self.proofs[ix(2)].clone();
                let b = self.pnm.updateNode_proof(&p, &self.proofs[ix(3)]);
                writeln!(out, "pf= updated:{b}").unwrap();
                return;
            }
            "update-post" => {
                let p = self.proofs[ix(2)].clone();
                let mut cb = ReplacePost(Some(self.proofs[ix(3)].clone()));
                ProofNodeUpdater::new(&self.env, &mut cb, Some(true), None).process(&p);
                self.describe(&p, out);
                return;
            }
            "prop-post" => {
                let p = &self.proofs[ix(2)];
                let Database::Lazy(cnf) = &self.dbs[ix(3)] else {
                    panic!("expected a CNF proof database");
                };
                let mut post = ProofPostprocess::new(&self.env, cnf);
                post.process(p);
                let first = p.getChildren()[0].getRule();
                post.process(p);
                let second = p.getChildren()[0].getRule();
                writeln!(out, "propguard= {first} {second}").unwrap();
                return;
            }
            "ensure" => {
                self.pnm.ensureChecked(&self.proofs[ix(2)]);
                writeln!(out, "-").unwrap();
                return;
            }
            "info" => {
                let p = self.proofs[ix(2)].clone();
                self.describe(&p, out);
                return;
            }
            _ => panic!("proof command"),
        };
        let id = self.id(&p);
        writeln!(out, "pf= n{id}").unwrap();
        self.proofs.push(p);
    }
}
