//! The eikon side of scripts/compare-nodes --equality-engine: equality
//! engines, their EqProof explanations, and ProofEqEngine. It answers as
//! scripts/compare-equality.inc does, which describes the protocol.
use eikon::base::exception::catch;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::method_id::MethodId;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::proof::proof_step_buffer::ProofStepBuffer;
use eikon::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use eikon::proof::trust_id::{TrustId, mkTrustId};
use eikon::proof::trust_node::{TrustNode, TrustNodeKind};
use eikon::smt::assertions::Assertions;
use eikon::smt::env::Env;
use eikon::smt::illegal_checker::IllegalChecker;
use eikon::smt::logic_exception::LogicException;
use eikon::theory::arith::arith_rewriter::ArithRewriter;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::quantifiers::proof_checker::QuantifiersProofRuleChecker;
use eikon::theory::trust_substitutions::TrustSubstitutionMap;
use eikon::theory::uf::eq_proof::EqProof;
use eikon::theory::uf::equality_engine::EqualityEngine;
use eikon::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use eikon::theory::uf::equality_engine_notify::EqualityEngineNotify;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::proof_equality_engine::ProofEqEngine;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_ARITH, THEORY_ARRAYS, THEORY_BOOL, THEORY_LAST, THEORY_UF, TheoryId};
use eikon::{Kind, LogicInfo, Node, NodeManager, Options, ProofRule, TNode, TypeNode};
use std::cell::{Cell, RefCell};
use std::io::Write;
use std::rc::{Rc, Weak};

fn theoryName(t: TheoryId) -> &'static str {
    match t {
        THEORY_UF => "THEORY_UF",
        THEORY_ARITH => "THEORY_ARITH",
        THEORY_ARRAYS => "THEORY_ARRAYS",
        _ => "THEORY_OTHER",
    }
}

fn theoryOf(s: &str) -> TheoryId {
    match s {
        "THEORY_UF" => THEORY_UF,
        "THEORY_ARITH" => THEORY_ARITH,
        _ => THEORY_ARRAYS,
    }
}

fn tf(b: bool) -> String {
    if b { "t" } else { "f" }.to_owned()
}

/// A method identifier by its number, as cvc5 casts it.
fn methodOf(k: &str) -> MethodId {
    use MethodId::*;
    [
        RW_REWRITE,
        RW_EXT_REWRITE,
        RW_EXT_REWRITE_AGG,
        RW_REWRITE_EQ_EXT,
        RW_EVALUATE,
        RW_IDENTITY,
        RW_REWRITE_THEORY_PRE,
        RW_REWRITE_THEORY_POST,
        SB_DEFAULT,
        SB_LITERAL,
        SB_FORMULA,
        SBA_SEQUENTIAL,
        SBA_SIMUL,
        SBA_FIXPOINT,
    ][k.parse::<usize>().unwrap()]
}

fn text(n: &TNode) -> String {
    if n.isNull() {
        "null".to_owned()
    } else {
        n.toString()
    }
}

/// A conjunction with its conjuncts sorted by text.
fn sortedAnd(n: &TNode) -> Node {
    if n.getKind() != Kind::AND {
        return Node::from(n);
    }
    let mut cs: Vec<Node> = n.begin().map(Node::from).collect();
    cs.sort_by_key(|c| c.toString());
    n.getNodeManager().mkNode(Kind::AND, cs)
}

/// n, with a conjunction at its top or under its top IMPLIES or NOT sorted.
fn norm(n: &TNode) -> String {
    if n.isNull() {
        return "null".to_owned();
    }
    let nm = n.getNodeManager();
    match n.getKind() {
        Kind::AND => sortedAnd(n).toString(),
        Kind::IMPLIES if n[0].getKind() == Kind::AND => nm
            .mkNode(Kind::IMPLIES, (&sortedAnd(&n[0]), &Node::from(&n[1])))
            .toString(),
        Kind::NOT if n[0].getKind() == Kind::AND => sortedAnd(&n[0]).notNode().toString(),
        _ => n.toString(),
    }
}

fn list(v: &[TNode]) -> String {
    let items: Vec<String> = v.iter().map(text).collect();
    format!("[{}]", items.join(", "))
}

/// What a proof proves: its conclusion and its free assumptions, sorted. The
/// steps are not compared, as eikon's proofs need only check (docs/porting.md,
/// "What must match").
fn proofText(p: Option<&Pf>) -> String {
    let Some(p) = p else {
        return "none".to_owned();
    };
    let mut assumps = Vec::new();
    getFreeAssumptions(p, &mut assumps);
    let mut texts: Vec<String> = assumps.iter().map(|a| norm(a)).collect();
    texts.sort();
    texts.dedup();
    format!("{} from [{}]", norm(&p.getResult()), texts.join(", "))
}

fn showEqProof(p: &EqProof, budget: &mut usize, out: &mut String) {
    if *budget == 0 {
        out.push_str("...");
        return;
    }
    *budget -= 1;
    out.push_str(&format!("({} {}", p.d_id as usize, text(&p.d_node)));
    for c in &p.d_children {
        out.push(' ');
        showEqProof(c, budget, out);
    }
    out.push(')');
}

fn kindName(k: TrustNodeKind) -> &'static str {
    match k {
        TrustNodeKind::CONFLICT => "CONFLICT",
        TrustNodeKind::LEMMA => "LEMMA",
        TrustNodeKind::PROP_EXP => "PROP_EXP",
        TrustNodeKind::REWRITE => "REWRITE",
        _ => "INVALID",
    }
}

/// Logs every callback, rejects one trigger callback on request, and
/// explains a constant conflict from inside the callback, as the central
/// equality engine manager does.
struct Notify {
    d_log: Rc<RefCell<Vec<String>>>,
    d_reject: Rc<Cell<i64>>,
    d_name: String,
    d_ee: RefCell<Weak<EqualityEngine>>,
    d_conflict: RefCell<Vec<Node>>,
    /// Whether this engine is another's master.
    d_master: Cell<bool>,
}

impl Notify {
    fn log(&self, entry: String) {
        self.d_log
            .borrow_mut()
            .push(format!("{} {entry}", self.d_name));
    }
    fn accept(&self) -> bool {
        let r = self.d_reject.get();
        if r < 0 {
            return true;
        }
        self.d_reject.set(r - 1);
        r - 1 != 0
    }
}

impl EqualityEngineNotify for Notify {
    fn eqNotifyTriggerPredicate(&self, predicate: &TNode, value: bool) -> bool {
        self.log(format!("pred {} {}", text(predicate), u8::from(value)));
        self.accept()
    }
    fn eqNotifyTriggerTermEquality(
        &self,
        tag: TheoryId,
        t1: &TNode,
        t2: &TNode,
        value: bool,
    ) -> bool {
        self.log(format!(
            "term {} {} {} {}",
            theoryName(tag),
            text(t1),
            text(t2),
            u8::from(value)
        ));
        self.accept()
    }
    fn eqNotifyConstantTermMerge(&self, t1: &TNode, t2: &TNode) {
        *self.d_conflict.borrow_mut() = vec![Node::from(t1), Node::from(t2)];
        if self.d_master.get() {
            // A master engine's edges from its slaves have no reasons, and
            // nothing asks it for explanations (EqEngineManagerDistributed's
            // master notify).
            self.log(format!("constants {} {}", text(t1), text(t2)));
            return;
        }
        let mut assumptions = Vec::new();
        let ee = self.d_ee.borrow().upgrade().expect("engine");
        ee.explainEquality(t1, t2, true, &mut assumptions);
        self.log(format!(
            "constants {} {} {}",
            text(t1),
            text(t2),
            list(&assumptions)
        ));
    }
    fn eqNotifyNewClass(&self, t: &TNode) {
        self.log(format!("class {}", text(t)));
    }
    fn eqNotifyMerge(&self, t1: &TNode, t2: &TNode) {
        self.log(format!("merge {} {}", text(t1), text(t2)));
    }
    fn eqNotifyDisequal(&self, t1: &TNode, t2: &TNode, reason: &TNode) {
        self.log(format!("diseq {} {} {}", text(t1), text(t2), text(reason)));
    }
}

struct Engine {
    notify: Rc<Notify>,
    ee: Rc<EqualityEngine>,
    pfee: Option<ProofEqEngine>,
    /// The SAT level at which ProofEqEngine produced a conflict. A
    /// conflict's explanation stays in the engine's lazy proof until the SAT
    /// context is popped below that level.
    conflictLevel: Option<u32>,
}

impl Engine {
    /// A theory in conflict, by its engine or by a conflict it sent, asserts
    /// and explains nothing until the SAT solver backtracks (Theory::check,
    /// InferenceManagerBuffered::doPendingFacts, TheoryState::isInConflict).
    fn inConflict(&self) -> bool {
        !self.ee.consistent() || self.conflictLevel.is_some()
    }
}

struct Setup {
    env: Rc<Env>,
    checker: Rc<ProofChecker>,
    pnm: Rc<ProofNodeManager>,
    /// Made for the ids of later nodes, see init.
    _boundVarListType: TypeNode,
}

pub struct Cases {
    d_nm: Rc<NodeManager>,
    d_setup: Option<Setup>,
    d_satLevels: Vec<u32>,
    d_engines: Vec<Engine>,
    d_generators: Vec<Rc<CDProof>>,
    d_trusts: Vec<TrustNode>,
    d_keep: Vec<Node>,
    d_log: Rc<RefCell<Vec<String>>>,
    d_reject: Rc<Cell<i64>>,
    d_tpsb: Option<TheoryProofStepBuffer>,
    d_tsms: Vec<Rc<TrustSubstitutionMap>>,
}

impl Cases {
    pub fn new(nm: &Rc<NodeManager>) -> Self {
        Self {
            d_nm: nm.clone(),
            d_setup: None,
            d_satLevels: Vec::new(),
            d_engines: Vec::new(),
            d_generators: Vec::new(),
            d_trusts: Vec::new(),
            d_keep: Vec::new(),
            d_log: Rc::default(),
            d_reject: Rc::new(Cell::new(-1)),
            d_tpsb: None,
            d_tsms: Vec::new(),
        }
    }

    pub fn op(&mut self, f: &[&str], live: &[Node], out: &mut dyn Write) {
        self.d_log.borrow_mut().clear();
        let answer = self.run(f, live);
        let mut line = format!("p= {answer}");
        for l in self.d_log.borrow().iter() {
            line.push_str(&format!(" | {l}"));
        }
        writeln!(out, "{line}").unwrap();
    }

    fn init(&mut self) {
        let nm = &self.d_nm;
        let env = Env::new(nm, None);
        let opts = env.getOptions();
        opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
        let rr = env.getRewriter();
        let builtin = Rc::new(TheoryBuiltinRewriter::new(nm));
        for i in 0..THEORY_LAST.0 {
            rr.registerTheoryRewriter(TheoryId(i), Some(builtin.clone()));
        }
        rr.registerTheoryRewriter(THEORY_BOOL, Some(Rc::new(TheoryBoolRewriter::new(nm))));
        rr.registerTheoryRewriter(THEORY_UF, Some(Rc::new(TheoryUfRewriter::new(nm))));
        rr.registerTheoryRewriter(
            THEORY_ARITH,
            Some(Rc::new(ArithRewriter::new(nm, &std::rc::Weak::new()))),
        );
        let checker = Rc::new(ProofChecker::new(
            &env.getStatisticsRegistry(),
            ProofCheckMode::EAGER,
            None,
        ));
        let pnm = Rc::new(ProofNodeManager::new(nm, &opts, &rr, &checker));
        env.finishInit_pnm(Some(&pnm));
        Rc::new(BuiltinProofRuleChecker::new(nm, &env.getRewriter(), &env)).registerTo(&checker);
        Rc::new(BoolProofRuleChecker::new(nm)).registerTo(&checker);
        Rc::new(UfProofRuleChecker::new(nm)).registerTo(&checker);
        Rc::new(QuantifiersProofRuleChecker::new(nm)).registerTo(&checker);
        // The INSTANTIATE checker asks for the checked type of its quantifier
        // ("Quantifier proof steps can capture variables" in cvc5-changes.md),
        // which makes the type of bound variable lists, and cvc5's never does.
        // Made here on both sides, so that the ids of later nodes, which
        // unnamed bound variables print, agree.
        let _boundVarListType = nm.boundVarListType();
        self.d_setup = Some(Setup {
            env,
            checker,
            pnm,
            _boundVarListType,
        });
    }

    /// A TheoryProofStepBuffer on the checker: made anew, then a builtin
    /// rule utility or a clause normalization, answered with its result and
    /// the buffer's steps.
    fn tpsb(&mut self, f: &[&str], live: &[Node]) -> String {
        let setup = self.d_setup.as_ref().expect("EQ init comes first");
        if f[1] == "new" {
            self.d_tpsb = Some(TheoryProofStepBuffer::new(
                Some(&setup.checker),
                Some(f[2] == "1"),
                Some(f[3] == "1"),
            ));
            return "-".to_owned();
        }
        // the arguments, read in order
        let pos = Cell::new(2);
        let token = || {
            pos.set(pos.get() + 1);
            f[pos.get() - 1]
        };
        let node = || live[token().parse::<usize>().unwrap()].clone();
        let b = self.d_tpsb.as_ref().unwrap();
        let res = match f[1] {
            "eqintro" | "transform" | "intro" | "elim" => {
                let src = node();
                let tgt = if f[1] == "eqintro" || f[1] == "transform" {
                    node()
                } else {
                    Node::null()
                };
                let n = token().parse::<usize>().unwrap();
                let exp: Vec<Node> = (0..n).map(|_| node()).collect();
                let ids = Some(methodOf(token()));
                let ida = Some(methodOf(token()));
                let idr = Some(methodOf(token()));
                match f[1] {
                    "eqintro" => {
                        let useExpected = Some(token() == "1");
                        tf(b.applyEqIntro(&src, &tgt, &exp, ids, ida, idr, useExpected))
                    }
                    "transform" => {
                        let useExpected = Some(token() == "1");
                        tf(b.applyPredTransform(&src, &tgt, &exp, ids, ida, idr, useExpected))
                    }
                    "intro" => {
                        let useExpected = Some(token() == "1");
                        tf(b.applyPredIntro(&src, &exp, ids, ida, idr, useExpected))
                    }
                    _ => text(&TNode::from(&b.applyPredElim(&src, &exp, ids, ida, idr))),
                }
            }
            "factor" => text(&TNode::from(&b.factorReorderElimDoubleNeg(&node()))),
            "negelim" => text(&TNode::from(&b.elimDoubleNegLit(&node()))),
            "clear" => {
                b.clear();
                "-".to_owned()
            }
            _ => panic!("unknown proof step buffer command"),
        };
        let mut line = format!("{res} steps:{}", b.getNumSteps());
        for (fact, step) in b.getSteps() {
            line += &format!(" / {} <- {}", text(&TNode::from(&fact)), step.d_rule);
            for c in &step.d_children {
                line += &format!(" {}", text(&TNode::from(c)));
            }
            line += " ;";
            for a in &step.d_args {
                line += &format!(" {}", text(&TNode::from(a)));
            }
        }
        line
    }

    /// A TrustSubstitutionMap on the user context: made, given substitutions
    /// (with no generator, a proof step or a generator, or solved from a
    /// literal), definitions and the substitutions of another, then applied
    /// with and without proofs.
    fn tsm(&mut self, f: &[&str], live: &[Node]) -> String {
        let setup = self.d_setup.as_ref().expect("EQ init comes first");
        if f[1] == "new" {
            let ids = if f[2] == "literal" {
                MethodId::SB_LITERAL
            } else {
                MethodId::SB_DEFAULT
            };
            let user = setup.env.getUserContext();
            self.d_tsms.push(TrustSubstitutionMap::new(
                &setup.env,
                &user,
                Some("TrustSubstitutionMap"),
                Some(TrustId::UNKNOWN_PREPROCESS_LEMMA),
                Some(ids),
            ));
            return "-".to_owned();
        }
        let tsm = self.d_tsms[f[2].parse::<usize>().unwrap()].clone();
        let node = |i: usize| live[f[i].parse::<usize>().unwrap()].clone();
        // a generator proving fact by assumption
        let mut generators = Vec::new();
        let mut assumed = |fact: &Node| -> Rc<dyn ProofGenerator> {
            let pg = Rc::new(CDProof::new(&setup.pnm, None, "tsm", true));
            pg.addStep(
                fact,
                ProofRule::ASSUME,
                &[],
                std::slice::from_ref(fact),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            generators.push(pg.clone());
            pg
        };
        let res = match f[1] {
            "add" => {
                let (x, t) = (node(3), node(4));
                match f[5] {
                    "null" => tsm.addSubstitution(&x, &t, None),
                    "rule" => {
                        tsm.addSubstitution_rule(&x, &t, ProofRule::ASSUME, &[], &[x.eqNode(&t)])
                    }
                    _ => tsm.addSubstitution(&x, &t, Some(&assumed(&x.eqNode(&t)))),
                }
                tsm.get().size().to_string()
            }
            "solved" => {
                let (x, t, lit) = (node(3), node(4), node(5));
                let g = (f[6] == "1").then(|| assumed(&lit));
                let tn = TrustNode::mkTrustLemma(&lit, g.as_ref());
                let pg = tsm.addSubstitutionSolved(&x, &t, &tn);
                let size = tsm.get().size().to_string();
                match pg {
                    None => format!("{size} none"),
                    Some(pg) => format!(
                        "{size} {}",
                        proofText(pg.getProofFor(&x.eqNode(&t)).as_ref())
                    ),
                }
            }
            "merge" => {
                let src = self.d_tsms[f[3].parse::<usize>().unwrap()].clone();
                tsm.addSubstitutions(&src);
                tsm.get().size().to_string()
            }
            "def" => {
                let (fun, q) = (node(3), node(4));
                tsm.addDefinition(&fun, &q, Some(&assumed(&q)));
                "-".to_owned()
            }
            "apply" => {
                let n = node(3);
                let rr = setup.env.getRewriter();
                let r = (f[4] == "1").then_some(&*rr);
                let tn = tsm.applyTrusted(&n, r);
                let plain = text(&TNode::from(&tsm.apply(&n, r)));
                format!("{plain} / {}", self.trustText(&tn))
            }
            "expand" => {
                let (nexp, pf) = tsm.expandDefinitions(&node(3), true);
                format!("{} / {}", text(&TNode::from(&nexp)), proofText(pf.as_ref()))
            }
            "subs" => {
                let mut pairs: Vec<String> = tsm
                    .get()
                    .getSubstitutions()
                    .iter()
                    .map(|(x, t)| format!("{}->{}", text(&TNode::from(x)), text(&TNode::from(t))))
                    .collect();
                pairs.sort();
                let mut out = pairs.len().to_string();
                for pr in &pairs {
                    out += &format!(" {pr}");
                }
                out
            }
            _ => panic!("unknown trust substitution map command"),
        };
        self.d_generators.extend(generators);
        res
    }

    fn run(&mut self, f: &[&str], live: &[Node]) -> String {
        let idx = |j: usize| f[j].parse::<usize>().unwrap();
        if f[0] == "init" {
            self.init();
            return "-".to_owned();
        }
        if f[0] == "illegal" {
            let mut opts = Options::default();
            opts.write_base().incrementalSolving = true;
            let env = Env::new(&self.d_nm, Some(&opts));
            env.setLogicInfo(LogicInfo::fromLogicString("QF_AUFLIA"));
            env.finishInit(None);
            let mut assertions = Assertions::new(&env);
            if f.len() > 2 {
                assertions.addDefineFunDefinition(live[idx(2)].clone(), false);
            }
            assertions.assertFormula(&live[idx(1)]);
            let checker = IllegalChecker::new(&env);
            return [(); 2]
                .map(|()| match catch(|| checker.checkAssertions(&assertions)) {
                    Ok(()) => "accepted",
                    Err(error) if error.is::<LogicException>() => "rejected",
                    Err(error) => panic!("Unexpected assertion check error: {error:?}"),
                })
                .join(" / ");
        }
        let setup = self.d_setup.as_ref().expect("EQ init comes first");
        let env = setup.env.clone();
        let sat = env.getContext();
        let user = env.getUserContext();
        match f[0] {
            "tpsb" => return self.tpsb(f, live),
            "tsm" => return self.tsm(f, live),
            "check" => {
                // A step checked by the registered proof rule checkers.
                let nc = idx(2);
                let c: Vec<Node> = (0..nc).map(|j| live[idx(3 + j)].clone()).collect();
                let na = idx(3 + nc);
                let a: Vec<Node> = (0..na).map(|j| live[idx(4 + nc + j)].clone()).collect();
                let r = setup
                    .checker
                    .checkDebug(super::proofRuleOf(f[1]), &c, &a, &Node::null());
                return text(&TNode::from(&r));
            }
            "push" | "pop" | "upush" | "upop" | "backtrack" => {
                // a user frame's own SAT pops do not go below its first SAT
                // level
                let base = self.d_satLevels.last().map_or(0, |l| l + 1);
                match f[0] {
                    "push" => sat.push(),
                    "pop" => {
                        if sat.getLevel() > base {
                            sat.pop();
                        }
                    }
                    "backtrack" => {
                        // the SAT solver backtracks from engine e's conflict
                        let e = idx(1);
                        while self.d_engines[e].inConflict() && sat.getLevel() > base {
                            sat.pop();
                            self.popped(sat.getLevel());
                        }
                    }
                    "upush" => {
                        self.d_satLevels.push(sat.getLevel());
                        user.push();
                        sat.push();
                    }
                    _ => {
                        let level = self.d_satLevels.pop().unwrap();
                        while sat.getLevel() > level {
                            sat.pop();
                        }
                        user.pop();
                    }
                }
                self.popped(sat.getLevel());
                return format!("{} {}", sat.getLevel(), user.getLevel());
            }
            "reject" => {
                self.d_reject.set(f[1].parse().unwrap());
                return "-".to_owned();
            }
            "trust" => {
                let k = idx(1);
                return if k < self.d_trusts.len() {
                    self.trustText(&self.d_trusts[k])
                } else {
                    "-".to_owned()
                };
            }
            _ => {}
        }
        let e = idx(1);
        if f[0] == "new" {
            let name = format!("ee{e}");
            let notify = Rc::new(Notify {
                d_log: self.d_log.clone(),
                d_reject: self.d_reject.clone(),
                d_name: name.clone(),
                d_ee: RefCell::default(),
                d_conflict: RefCell::default(),
                d_master: Cell::new(false),
            });
            let dynNotify: Rc<dyn EqualityEngineNotify> = notify.clone();
            let ee = EqualityEngine::new(
                &env,
                &sat,
                &name,
                Some(&dynNotify),
                f[3] != "0",
                f[4] != "0",
            );
            *notify.d_ee.borrow_mut() = Rc::downgrade(&ee);
            ee.addFunctionKind(Kind::APPLY_UF, false, false);
            if f[5] != "0" {
                ee.addFunctionKind(Kind::ADD, true, false);
            }
            if f[2] != "-" {
                let m = &self.d_engines[idx(2)];
                m.notify.d_master.set(true);
                ee.setMasterEqualityEngine(Some(&m.ee));
            }
            self.d_engines.push(Engine {
                notify,
                ee,
                pfee: None,
                conflictLevel: None,
            });
            return name;
        }
        let ee = self.d_engines[e].ee.clone();
        let consistent = |ee: &EqualityEngine| if ee.consistent() { "c" } else { "i" };
        match f[0] {
            "pfee" => {
                self.d_engines[e].pfee = Some(ProofEqEngine::new(&env, &ee));
                "-".to_owned()
            }
            "add" | "trigpred" => {
                let t = &live[idx(2)];
                if f[0] == "add" {
                    ee.addTerm(t);
                } else {
                    ee.addTriggerPredicate(t);
                }
                format!("{} {}", u8::from(ee.hasTerm(t)), consistent(&ee))
            }
            "trigterm" => {
                ee.addTriggerTerm(&live[idx(2)], theoryOf(f[3]));
                consistent(&ee).to_owned()
            }
            "trigrep" => {
                let (t, tag) = (&live[idx(2)], theoryOf(f[3]));
                if !ee.hasTerm(t) || !ee.isTriggerTerm(t, tag) {
                    return "-".to_owned();
                }
                text(&ee.getTriggerTermRepresentative(t, tag))
            }
            "eq" | "pred" => {
                if self.d_engines[e].inConflict() {
                    return "-".to_owned();
                }
                let atom = &live[idx(2)];
                let pol = f[3] != "0";
                let lit = if pol { atom.clone() } else { atom.notNode() };
                self.d_keep.push(lit.clone());
                let r = if f[0] == "eq" {
                    ee.assertEquality(atom, pol, &lit)
                } else {
                    ee.assertPredicate(atom, pol, &lit)
                };
                format!("{} {}", u8::from(r), consistent(&ee))
            }
            "query" => {
                let (a, b) = (&live[idx(2)], &live[idx(3)]);
                let (ha, hb) = (ee.hasTerm(a), ee.hasTerm(b));
                let mut s = format!("has:{}{}", u8::from(ha), u8::from(hb));
                if ha {
                    s.push_str(&format!(" rep:{}", text(&ee.getRepresentative(a))));
                }
                if hb {
                    s.push_str(&format!(" rep:{}", text(&ee.getRepresentative(b))));
                }
                if ha && hb {
                    s.push_str(&format!(" eq:{}", u8::from(ee.areEqual(a, b))));
                    s.push_str(&format!(" diseq:{}", u8::from(ee.areDisequal(a, b, false))));
                    s.push_str(&format!(" proven:{}", u8::from(ee.areDisequal(a, b, true))));
                }
                format!("{s} {}", consistent(&ee))
            }
            "explain" | "explainpred" | "conflict" => self.explain(f, live, e),
            "classes" => {
                if !ee.consistent() {
                    return "-".to_owned();
                }
                let mut s = String::new();
                for rep in EqClassesIterator::new(&ee) {
                    s.push_str(&format!("{{{}:", text(&rep)));
                    for m in EqClassIterator::new(&rep, &ee) {
                        s.push_str(&format!(" {}", text(&m)));
                    }
                    s.push('}');
                }
                s
            }
            "fact" => self.fact(f, live, e),
            "pexplain" => {
                if self.d_engines[e].inConflict() {
                    return "-".to_owned();
                }
                let lit = literal(f[2], live);
                if !self.holds(&ee, &lit, true) {
                    return "-".to_owned();
                }
                let t = self.d_engines[e].pfee.as_ref().unwrap().explain(&lit);
                self.keep(e, t)
            }
            "pconflict" => {
                let pair = self.d_engines[e].notify.d_conflict.borrow().clone();
                if pair.is_empty() || ee.consistent() {
                    return "-".to_owned();
                }
                let lit = pair[0].eqNode(&pair[1]);
                let t = self.d_engines[e]
                    .pfee
                    .as_ref()
                    .unwrap()
                    .assertConflict(&lit);
                self.keep(e, t)
            }
            "pconflictstep" | "plemma" => self.lemma(f, live, e),
            _ => format!("unknown {}", f[0]),
        }
    }

    fn explain(&mut self, f: &[&str], live: &[Node], e: usize) -> String {
        let idx = |j: usize| f[j].parse::<usize>().unwrap();
        let g = &self.d_engines[e];
        let ee = g.ee.clone();
        let (a, b, lit, pol);
        match f[0] {
            "conflict" => {
                let pair = g.notify.d_conflict.borrow().clone();
                if pair.is_empty() || ee.consistent() {
                    return "-".to_owned();
                }
                (a, b, lit, pol) = (pair[0].clone(), pair[1].clone(), Node::null(), true);
            }
            "explain" => {
                (a, b, pol) = (live[idx(2)].clone(), live[idx(3)].clone(), f[4] != "0");
                if !ee.hasTerm(&a) || !ee.hasTerm(&b) {
                    return "-".to_owned();
                }
                if if pol {
                    !ee.areEqual(&a, &b)
                } else {
                    !ee.areDisequal(&a, &b, true)
                } {
                    return "-".to_owned();
                }
                lit = if pol {
                    a.eqNode(&b)
                } else {
                    a.eqNode(&b).notNode()
                };
            }
            _ => {
                (a, b, pol) = (live[idx(2)].clone(), Node::null(), f[3] != "0");
                if !ee.hasTerm(&a) || !ee.areEqual(&a, &self.d_nm.mkConst(&pol)) {
                    return "-".to_owned();
                }
                lit = if pol { a.clone() } else { a.notNode() };
            }
        }
        let (mut plain, mut proved) = (Vec::new(), Vec::new());
        let eqp = if f[0] == "explainpred" {
            ee.explainPredicate(&a, pol, &mut plain);
            ee.explainPredicate_proof(&a, pol, &mut proved)
        } else {
            ee.explainEquality(&a, &b, pol, &mut plain);
            ee.explainEquality_proof(&a, &b, pol, &mut proved)
        };
        let mut s = format!("{} {}", list(&plain), list(&proved));
        if !lit.isNull() {
            s.push_str(&format!(" lit:{}", text(&ee.mkExplainLit(&lit))));
        }
        let mut budget = 300;
        let mut tree = String::new();
        showEqProof(&eqp, &mut budget, &mut tree);
        let setup = self.d_setup.as_ref().unwrap();
        let cdp = CDProof::new(&setup.pnm, None, "CDProof", true);
        let conc = eqp.addToProof(&cdp, None, None);
        s.push_str(&format!(" eqp:{tree} conc:{}", text(&conc)));
        if !conc.isNull() {
            s.push_str(&format!(" pf:{}", proofText(Some(&cdp.getProofFor(&conc)))));
        }
        s
    }

    fn fact(&mut self, f: &[&str], live: &[Node], e: usize) -> String {
        if self.d_engines[e].inConflict() {
            return "-".to_owned();
        }
        let (kind, n) = (f[2], f[4].parse::<usize>().unwrap());
        let exp: Vec<Node> = f[5..5 + n].iter().map(|t| literal(t, live)).collect();
        let lit = literal(f[3], live);
        let nm = &self.d_nm;
        let trustArgs = [mkTrustId(nm, TrustId::THEORY_LEMMA), lit.clone()];
        let conj = nm.mkAnd(&exp);
        self.d_keep.push(conj.clone());
        let setup = self.d_setup.as_ref().unwrap();
        let g = &self.d_engines[e];
        let pfee = g.pfee.as_ref().unwrap();
        let r = match kind {
            "trans" => pfee.assertFact(&lit, ProofRule::TRANS, &exp, &[]),
            "trust" => pfee.assertFact(&lit, ProofRule::TRUST, &exp, &trustArgs),
            "conj" => pfee.assertFact_exp(&lit, ProofRule::TRUST, &conj, &trustArgs),
            "buffer" => {
                // (= a c) by TRANS, then its symmetric, which is the fact
                let symm = lit[1].eqNode(&lit[0]);
                self.d_keep.push(symm.clone());
                let psb = ProofStepBuffer::new(Some(&setup.checker), false, true);
                psb.addStep(ProofRule::TRANS, &exp, &[], &lit);
                psb.addStep(ProofRule::SYMM, std::slice::from_ref(&lit), &[], &symm);
                pfee.assertFact_buffer(&symm, &conj, &psb)
            }
            _ => {
                let pg = Rc::new(CDProof::new(&setup.pnm, None, "fact", true));
                pg.addStep(
                    &lit,
                    ProofRule::TRANS,
                    &exp,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                self.d_generators.push(pg.clone());
                let pg: Rc<dyn ProofGenerator> = pg;
                pfee.assertFact_generator(&lit, &conj, &pg)
            }
        };
        let ee = &g.ee;
        format!(
            "{} {}",
            u8::from(r),
            if ee.consistent() { "c" } else { "i" }
        )
    }

    fn lemma(&mut self, f: &[&str], live: &[Node], e: usize) -> String {
        if self.d_engines[e].inConflict() {
            return "-".to_owned();
        }
        let isLemma = f[0] == "plemma";
        let kind = f[2];
        let mut j = 3;
        let conc = if isLemma {
            j += 1;
            Some(f[3])
        } else {
            None
        };
        let n = f[j].parse::<usize>().unwrap();
        let exp: Vec<Node> = f[j + 1..j + 1 + n]
            .iter()
            .map(|t| literal(t, live))
            .collect();
        let mut noExplain = Vec::new();
        if isLemma {
            let m = f[j + 1 + n].parse::<usize>().unwrap();
            noExplain = f[j + 2 + n..j + 2 + n + m]
                .iter()
                .map(|t| literal(t, live))
                .collect();
        }
        let ee = self.d_engines[e].ee.clone();
        for x in &exp {
            if !noExplain.contains(x) && !self.holds(&ee, x, false) {
                return "-".to_owned();
            }
        }
        let nm = &self.d_nm;
        let c = match conc {
            None | Some("F") => nm.mkConst(&false),
            Some(t) => literal(t, live),
        };
        let trustArgs = [mkTrustId(nm, TrustId::THEORY_LEMMA), c.clone()];
        let setup = self.d_setup.as_ref().unwrap();
        let pg: Option<Rc<dyn ProofGenerator>> = (kind == "gen").then(|| {
            let p = Rc::new(CDProof::new(&setup.pnm, None, "lemma", true));
            p.addStep(
                &c,
                ProofRule::TRUST,
                &exp,
                &trustArgs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            self.d_generators.push(p.clone());
            p as Rc<dyn ProofGenerator>
        });
        let pfee = self.d_engines[e].pfee.as_ref().unwrap();
        let t = if !isLemma {
            match &pg {
                Some(pg) => pfee.assertConflict_generator(&exp, pg),
                None => pfee.assertConflict_step(ProofRule::TRUST, &exp, &trustArgs),
            }
        } else if let Some(pg) = &pg {
            pfee.assertLemma_generator(&c, &exp, &noExplain, pg)
        } else if kind == "trans" {
            pfee.assertLemma(&c, ProofRule::TRANS, &exp, &noExplain, &[])
        } else {
            pfee.assertLemma(&c, ProofRule::TRUST, &exp, &noExplain, &trustArgs)
        };
        self.keep(e, t)
    }

    /// Whether the engine can explain lit, or (when reflexive is set)
    /// whether ProofEqEngine::explain can, which takes a reflexive equality
    /// as given.
    fn holds(&self, ee: &EqualityEngine, lit: &Node, reflexive: bool) -> bool {
        let pol = lit.getKind() != Kind::NOT;
        let atom: &TNode = if pol { lit } else { &lit[0] };
        if atom.getKind() == Kind::EQUAL {
            if reflexive && pol && atom[0] == atom[1] {
                return true;
            }
            if !ee.hasTerm(&atom[0]) || !ee.hasTerm(&atom[1]) {
                return false;
            }
            return if pol {
                ee.areEqual(&atom[0], &atom[1])
            } else {
                ee.areDisequal(&atom[0], &atom[1], true)
            };
        }
        ee.hasTerm(atom) && ee.areEqual(atom, &self.d_nm.mkConst(&pol))
    }

    fn trustText(&self, t: &TrustNode) -> String {
        if t.isNull() {
            return "null".to_owned();
        }
        let p = t.toProofNode();
        let closed = match &p {
            None => "",
            Some(p) if p.isClosed() => " closed",
            Some(_) => " open",
        };
        format!(
            "{} node:{} proven:{} proof:{}{closed}",
            kindName(t.getKind()),
            norm(&t.getNode()),
            norm(&t.getProven()),
            proofText(p.as_ref())
        )
    }

    /// Forgets the conflicts that a pop undid, which are not explained again.
    fn popped(&mut self, level: u32) {
        for g in &mut self.d_engines {
            if g.ee.consistent() {
                g.notify.d_conflict.borrow_mut().clear();
            }
            if g.conflictLevel.is_some_and(|l| l > level) {
                g.conflictLevel = None;
            }
        }
    }

    fn keep(&mut self, e: usize, t: TrustNode) -> String {
        if t.isNull() {
            return "null".to_owned();
        }
        if t.getKind() == TrustNodeKind::CONFLICT {
            let level = self.d_setup.as_ref().unwrap().env.getContext().getLevel();
            self.d_engines[e].conflictLevel = Some(level);
        }
        let s = format!("#{} {}", self.d_trusts.len(), self.trustText(&t));
        self.d_trusts.push(t);
        s
    }
}

/// The literal written i (an atom) or ~i (its negation).
fn literal(tok: &str, live: &[Node]) -> Node {
    match tok.strip_prefix('~') {
        Some(i) => live[i.parse::<usize>().unwrap()].notNode(),
        None => live[tok.parse::<usize>().unwrap()].clone(),
    }
}
