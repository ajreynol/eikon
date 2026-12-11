//! Fixtures and protocol for comparing the proof infrastructure, not SMT proofs.
use eikon::options::options::Options;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::proof::CDProof;
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node::{Pf, ProofNode, ProofNodeHashFunction, ProofNodeKey};
use eikon::proof::proof_node_algorithm as pa;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use eikon::theory::rewriter::Rewriter;
use eikon::util::hash::{HashMap, HashSet};
use eikon::util::statistics_registry::StatisticsRegistry;
use eikon::{Kind, Node, NodeManager, ProofRule};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::Write;
use std::rc::Rc;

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
pub struct Cases {
    opts: Rc<RefCell<Options>>,
    pc: Rc<ProofChecker>,
    pnm: ProofNodeManager,
    normal: Rc<Fixture>,
    fail: Rc<Fixture>,
    proofs: Vec<Pf>,
    ids: HashMap<ProofNodeKey, usize>,
    assumptionCache: HashMap<ProofNodeKey, bool>,
}
impl Cases {
    pub fn new(nm: &NodeManager, rr: &Rc<Rewriter>, sr: &StatisticsRegistry) -> Self {
        let opts = Rc::new(RefCell::new(Options::default()));
        let pc = Rc::new(ProofChecker::new(sr, ProofCheckMode::NONE));
        let pnm = ProofNodeManager::new(nm, &opts, rr, &pc);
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
            normal,
            fail,
            proofs: Vec::new(),
            ids: HashMap::default(),
            assumptionCache: HashMap::default(),
        }
    }
    fn id(&mut self, p: &Pf) -> usize {
        let next = self.ids.len();
        *self.ids.entry(Rc::as_ptr(p)).or_insert(next)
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
        for a in args {
            write!(out, " {}", a.getId()).unwrap();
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
        if f[0] == "PD" {
            match f[1] {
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
