//! Port of test/unit/prop/cnf_stream_white.cpp with checks of the emitted clauses.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::{Rc, Weak};

use eikon::context::context::Context;
use eikon::options::proof_options::ProofCheckMode;
use eikon::proof::clause_id::{ClauseId, ClauseIdUndef};
use eikon::proof::proof_checker::ProofChecker;
use eikon::proof::proof_node::Pf;
use eikon::proof::proof_node_algorithm::getFreeAssumptions;
use eikon::proof::proof_node_manager::ProofNodeManager;
use eikon::proof::proof_rule_checker::ProofRuleChecker;
use eikon::prop::cnf_stream::{CnfStream, FormulaLitPolicy};
use eikon::prop::prop_proof_manager::PropPfManager;
use eikon::prop::registrar::{NullRegistrar, Registrar};
use eikon::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use eikon::prop::sat_solver_types::{
    SAT_VALUE_UNKNOWN, SatClause, SatLiteral, SatValue, SatVariable,
};
use eikon::prop::theory_proxy::TheoryProxy;
use eikon::smt::env::Env;
use eikon::theory::booleans::proof_checker::BoolProofRuleChecker;
use eikon::theory::booleans::theory_bool_rewriter::TheoryBoolRewriter;
use eikon::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use eikon::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use eikon::theory::inference_id::InferenceId;
use eikon::theory::uf::proof_checker::UfProofRuleChecker;
use eikon::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use eikon::theory::{THEORY_BOOL, THEORY_BUILTIN, THEORY_UF};
use eikon::util::resource_manager::Resource;
use eikon::{Kind, Node, NodeManager, Rational};

#[derive(Default)]
struct FakeSatSolver {
    next: Cell<SatVariable>,
    clauses: RefCell<Vec<(bool, Vec<u64>)>>,
    vars: RefCell<Vec<(bool, bool)>>,
}

impl FakeSatSolver {
    fn alloc(&self) -> SatVariable {
        let id = self.next.get();
        self.next.set(id + 1);
        id
    }
}

impl SatSolver for FakeSatSolver {
    fn addClause(&self, clause: &SatClause, removable: bool) -> ClauseId {
        self.clauses
            .borrow_mut()
            .push((removable, clause.iter().map(|l| l.toInt()).collect()));
        ClauseIdUndef
    }

    fn newVar(&self, theory: bool, erase: bool) -> SatVariable {
        self.vars.borrow_mut().push((theory, erase));
        self.alloc()
    }

    fn trueVar(&self) -> SatVariable {
        self.alloc()
    }
    fn falseVar(&self) -> SatVariable {
        self.alloc()
    }

    fn solve(&self) -> SatValue {
        unimplemented!("the CNF stream does not solve")
    }

    fn solve_resource(&self, _resource: &mut u64) -> SatValue {
        unimplemented!("the CNF stream does not solve")
    }

    fn solve_assumptions(&self, _assumptions: &[SatLiteral]) -> SatValue {
        unimplemented!("the CNF stream does not solve")
    }

    fn interrupt(&self) {}

    fn value(&self, _lit: SatLiteral) -> SatValue {
        SAT_VALUE_UNKNOWN
    }

    fn modelValue(&self, _lit: SatLiteral) -> SatValue {
        SAT_VALUE_UNKNOWN
    }

    fn ok(&self) -> bool {
        true
    }

    fn getUnsatAssumptions(&self, _unsat_assumptions: &mut Vec<SatLiteral>) {}

    fn initialize(&self) {}
}

impl CDCLTSatSolver for FakeSatSolver {
    fn attachProofManager(&self, _ppm: &Rc<PropPfManager>) {}

    fn getAssertionLevel(&self) -> u32 {
        0
    }

    fn push(&self) {}

    fn pop(&self) {}

    fn resetTrail(&self) {}

    fn preferPhase(&self, _lit: SatLiteral) {}

    fn isDecision(&self, _decn: SatVariable) -> bool {
        false
    }

    fn isFixed(&self, _var: SatVariable) -> bool {
        false
    }

    fn getProof(&self) -> Option<Pf> {
        None
    }

    fn initialize_proxy(&self, _theoryProxy: &Rc<TheoryProxy>) {}
}

#[test]
fn boolean_definitions_and_assertions_emit_reference_clauses_in_order() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let sat = Rc::new(FakeSatSolver::default());
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let ctx = Context::new();
    let cnf = CnfStream::new(&env, &backend, &registrar, &ctx, None, None);
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let forms = [
        nm.mkNode(Kind::AND, (&p, &q, &r)),
        nm.mkNode(Kind::OR, (&p, &q, &r)),
        nm.mkNode(Kind::XOR, (&p, &q)),
        p.eqNode(&q),
        nm.mkNode(Kind::IMPLIES, (&p, &q)),
        nm.mkNode(Kind::ITE, (&p, &q, &r)),
    ];
    // Each row records ensureLiteral followed by both assertion polarities.
    let expected: [[&[&[u64]]; 3]; 6] = [
        [
            &[&[9, 2], &[9, 4], &[9, 6], &[3, 5, 7, 8]],
            &[&[2], &[4], &[6]],
            &[&[3, 5, 7]],
        ],
        [
            &[&[8, 3], &[8, 5], &[8, 7], &[2, 4, 6, 9]],
            &[&[2, 4, 6]],
            &[&[3], &[5], &[7]],
        ],
        [
            &[&[2, 4, 7], &[3, 5, 7], &[2, 5, 6], &[3, 4, 6]],
            &[&[3, 5], &[2, 4]],
            &[&[3, 4], &[2, 5]],
        ],
        [
            &[&[3, 4, 7], &[2, 5, 7], &[3, 5, 6], &[2, 4, 6]],
            &[&[3, 4], &[2, 5]],
            &[&[3, 5], &[2, 4]],
        ],
        [&[&[7, 3, 4], &[2, 6], &[5, 6]], &[&[3, 4]], &[&[2], &[5]]],
        [
            &[
                &[9, 4, 6],
                &[9, 3, 4],
                &[9, 2, 6],
                &[8, 5, 7],
                &[8, 3, 5],
                &[8, 2, 7],
            ],
            &[&[3, 4], &[2, 6]],
            &[&[3, 5], &[2, 7]],
        ],
    ];
    for (formula, row) in forms.iter().zip(expected) {
        for (mode, clauses) in row.into_iter().enumerate() {
            ctx.push();
            sat.next.set(1);
            if mode == 0 {
                cnf.ensureLiteral(&formula.notNode());
                let lit = cnf.getLiteral(formula);
                assert_eq!(cnf.getNode(&!lit), formula.notNode());
                cnf.ensureLiteral(formula);
            } else {
                cnf.convertAndAssert(formula, false, mode == 2);
                assert!(!cnf.hasLiteral(formula));
            }
            let emitted = sat.clauses.take();
            assert_eq!(
                emitted,
                clauses
                    .iter()
                    .map(|c| (false, c.to_vec()))
                    .collect::<Vec<_>>()
            );
            ctx.pop();
            assert!(cnf.getTranslationCache().empty() && cnf.getNodeCache().empty());
            let mut variables = Vec::new();
            cnf.getBooleanVariables(&mut variables);
            assert!(variables.is_empty());
        }
    }
    assert_eq!(env.getResourceManager().getResource(Resource::CnfStep), 20);

    let repeated = nm.mkNode(Kind::OR, (&p, &p, &q, &p));
    cnf.convertAndAssert(&repeated, true, false);
    cnf.convertAndAssert(&nm.mkConst(&true), false, false);
    cnf.convertAndAssert(&nm.mkConst(&false), false, true);
    assert_eq!(
        sat.clauses.take(),
        [(true, vec![8, 10]), (false, vec![12]), (false, vec![15])]
    );
}

struct ProofStream {
    env: Rc<Env>,
    sat: Rc<FakeSatSolver>,
    ppm: Rc<PropPfManager>,
    cnf: Rc<CnfStream>,
    _pnm: Rc<ProofNodeManager>,
}

fn proof_stream(nm: &NodeManager) -> ProofStream {
    let env = Env::new(nm, None);
    let opts = env.getOptions();
    opts.borrow_mut().write_proof().proofCheck = ProofCheckMode::EAGER;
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
        None,
    ));
    Rc::new(BuiltinProofRuleChecker::new(nm, &rew, &env)).registerTo(&pc);
    Rc::new(BoolProofRuleChecker::new(nm)).registerTo(&pc);
    Rc::new(UfProofRuleChecker::new(nm)).registerTo(&pc);
    let pnm = Rc::new(ProofNodeManager::new(nm, &opts, &rew, &pc));
    env.finishInit_pnm(Some(&pnm));

    let user = env.getUserContext();
    let sat = Rc::new(FakeSatSolver::default());
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let cnf = Rc::new(CnfStream::new(
        &env, &backend, &registrar, &user, None, None,
    ));
    let satSolver: Rc<dyn CDCLTSatSolver> = sat.clone();
    let ppm = PropPfManager::new(&env, &satSolver, &cnf);
    ProofStream {
        env,
        sat,
        ppm,
        cnf,
        _pnm: pnm,
    }
}

#[test]
fn proof_clausification_justifies_the_emitted_sat_clauses() {
    let nm = NodeManager::new();
    let ProofStream {
        env,
        sat,
        ppm,
        cnf,
        _pnm,
    } = proof_stream(&nm);
    let user = env.getUserContext();
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let forms = [
        nm.mkNode(Kind::AND, (&p, &q, &r)),
        nm.mkNode(Kind::OR, (&r, &p.notNode().notNode(), &q, &p)),
        nm.mkNode(Kind::XOR, (&p, &q)),
        p.eqNode(&q),
        nm.mkNode(Kind::IMPLIES, (&p, &q)),
        nm.mkNode(Kind::ITE, (&p, &q, &r)),
    ];
    for formula in forms {
        for polarity in [None, Some(false), Some(true)] {
            user.push();
            let assumptions: Vec<_> = match polarity {
                None => {
                    ppm.ensureLiteral(&formula.notNode(), false);
                    Vec::new()
                }
                Some(negated) => {
                    ppm.convertAndAssert(InferenceId::INPUT, &formula, negated, false, true, None);
                    vec![if negated {
                        formula.notNode()
                    } else {
                        formula.clone()
                    }]
                }
            };
            let registered = if polarity.is_none() {
                assert!(ppm.getInputClauses().is_empty());
                ppm.getLemmaClauses()
            } else {
                assert!(ppm.getLemmaClauses().is_empty());
                ppm.getInputClauses()
            };
            let expected: BTreeSet<_> = sat
                .clauses
                .take()
                .into_iter()
                .map(|(_, lits)| lits.into_iter().collect::<BTreeSet<_>>())
                .collect();
            assert!(!expected.is_empty());
            let mut proved = BTreeSet::new();
            for clause in registered {
                let proof = ppm.getCnfProof().getProofFor(&clause);
                let mut free = Vec::new();
                getFreeAssumptions(&proof, &mut free);
                assert_eq!(free, assumptions, "{formula:?}, polarity {polarity:?}");
                let lits = if clause.getKind() == Kind::OR {
                    clause.begin().map(|n| cnf.getLiteral(n).toInt()).collect()
                } else {
                    BTreeSet::from([cnf.getLiteral(&clause).toInt()])
                };
                proved.insert(lits);
            }
            assert_eq!(proved, expected, "{formula:?}, polarity {polarity:?}");
            user.pop();
            assert!(ppm.getInputClauses().is_empty() && ppm.getLemmaClauses().is_empty());
        }
    }
}

#[test]
fn proof_clausification_builds_each_clause_before_its_index_and_premise() {
    let nm = NodeManager::new();
    let proof = proof_stream(&nm);
    let ppm = &proof.ppm;
    let children: Vec<Node> = (0..12)
        .map(|i| NodeManager::mkDummySkolem(&format!("c{i}"), &nm.booleanType(), None))
        .collect();
    let and = nm.mkNode(Kind::AND, children.as_slice());
    let or = nm.mkNode(Kind::OR, children.as_slice());
    let xor = nm.mkNode(Kind::XOR, (&children[0], &children[1]));
    ppm.ensureLiteral(&and, false);
    ppm.ensureLiteral(&or, false);
    ppm.convertAndAssert(InferenceId::INPUT, &xor, true, false, true, None);
    let last = nm.mkConstInt(&Rational::from(11));
    let andClause = nm.mkNode(Kind::OR, (&and.notNode(), &children[11]));
    let orClause = nm.mkNode(Kind::OR, (&or, &children[11].notNode()));
    assert!(andClause.getId() < last.getId());
    assert!(last.getId() < orClause.getId());
    let xorClause = nm.mkNode(Kind::OR, (&children[0].notNode(), &children[1]));
    assert!(xorClause.getId() < xor.notNode().getId());
}

#[test]
fn theory_preregistration_preserves_the_outer_clause_flags() {
    struct ReentrantRegistrar {
        cnf: RefCell<Weak<CnfStream>>,
        lemma: Node,
        notified: RefCell<Vec<Node>>,
    }
    impl Registrar for ReentrantRegistrar {
        fn notifySatLiteral(&self, atom: &Node) {
            self.notified.borrow_mut().push(atom.clone());
            let cnf = self.cnf.borrow().upgrade().unwrap();
            assert!(cnf.hasLiteral(atom));
            if self.notified.borrow().len() == 1 {
                cnf.convertAndAssert(&self.lemma, false, false);
            }
        }
    }

    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let sat = Rc::new(FakeSatSolver::default());
    let backend: Rc<dyn SatSolver> = sat.clone();
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let termSkolem = NodeManager::mkDummySkolem("k", &nm.booleanType(), None);
    env.registerBooleanTermSkolem(&termSkolem);
    let recorder = Rc::new(ReentrantRegistrar {
        cnf: RefCell::default(),
        lemma: p.clone(),
        notified: RefCell::default(),
    });
    let registrar: Rc<dyn Registrar> = recorder.clone();
    let user = env.getUserContext();
    let cnf = Rc::new(CnfStream::new(
        &env,
        &backend,
        &registrar,
        &user,
        Some(FormulaLitPolicy::TRACK),
        None,
    ));
    *recorder.cnf.borrow_mut() = Rc::downgrade(&cnf);
    let disj = nm.mkNode(Kind::OR, (&termSkolem, &p, &termSkolem));
    cnf.convertAndAssert(&disj, true, false);
    assert_eq!(*sat.vars.borrow(), [(true, false), (false, true)]);
    assert_eq!(
        *sat.clauses.borrow(),
        [(false, vec![2]), (true, vec![0, 2])]
    );
    assert_eq!(
        recorder.notified.borrow().as_slice(),
        std::slice::from_ref(&termSkolem)
    );
    assert_eq!(cnf.getNode(&cnf.getLiteral(&p)), p);
    let mut variables = Vec::new();
    cnf.getBooleanVariables(&mut variables);
    assert_eq!(variables, std::slice::from_ref(&p));
}

#[test]
fn nested_negations_get_literals_and_reverse_mappings_reuse_live_nodes() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let sat = Rc::new(FakeSatSolver::default());
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let ctx = Context::new();
    let cnf = CnfStream::new(&env, &backend, &registrar, &ctx, None, None);
    let p = NodeManager::mkDummySkolem("p", &nm.booleanType(), None);
    let q = NodeManager::mkDummySkolem("q", &nm.booleanType(), None);
    let np = p.notNode();
    let nnp = np.notNode();
    let nnnp = nnp.notNode();
    let disj = nm.mkNode(Kind::OR, (&nnp, &q));
    cnf.convertAndAssert(&disj, false, false);
    let lit = cnf.getLiteral(&p);
    assert_eq!(cnf.getLiteral(&nnp), lit);
    assert_eq!(*sat.clauses.borrow(), [(false, vec![0, 2])]);

    cnf.ensureLiteral(&np);
    assert_eq!(cnf.getNode(&lit), p);
    assert_eq!(cnf.getNode(&!lit), np);
    cnf.ensureLiteral(&nnnp);
    assert_eq!(cnf.getLiteral(&nnnp), !lit);
    assert_eq!(sat.clauses.borrow().len(), 1);
}
