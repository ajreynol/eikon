//! Fixtures evaluated against the pinned MiniSat headers and relocation code.

use std::rc::Rc;

use eikon::context::cdo::CDO;
use eikon::context::context::{Context, ScopedPush};
use eikon::options::prop_options::MinisatSimpMode::{ALL, CLAUSE_ELIM};
use eikon::proof::clause_id::{ClauseIdError, ClauseIdUndef};
use eikon::prop::cnf_stream::{CnfStream, FormulaLitPolicy};
use eikon::prop::minisat::core::solver::Solver;
use eikon::prop::minisat::core::solver_types::{
    CRef_Lazy, CRef_Undef, ClauseAllocator, Lit, OccLists, l_False, l_True, l_Undef, lit_Error,
    lit_Undef, mkLit, var_Undef,
};
use eikon::prop::minisat::minisat::MinisatSatSolver;
use eikon::prop::minisat::mtl::heap::Heap;
use eikon::prop::minisat::simp::simp_solver::SimpSolver;
use eikon::prop::registrar::{NullRegistrar, Registrar};
use eikon::prop::sat_solver::{CDCLTSatSolver, SatSolver};
use eikon::prop::sat_solver_types::{
    SAT_VALUE_FALSE, SAT_VALUE_TRUE, SAT_VALUE_UNKNOWN, SatClause, SatLiteral,
};
use eikon::smt::env::Env;
use eikon::util::resource_manager::Resource;
use eikon::{Kind, NodeManager};

#[test]
fn mini_sat_literals_and_lifted_booleans_keep_the_reference_encoding() {
    let lit = mkLit(17, true);
    assert_eq!(lit.toInt(), 35);
    assert_eq!((!lit).toInt(), 34);
    assert_eq!(lit.var(), 17);
    assert!(lit.sign());
    assert_eq!(lit_Undef.var(), var_Undef);
    assert_eq!(!lit_Undef, lit_Error);

    let values = [l_True, l_False, l_Undef, l_Undef ^ true];
    let expected = [
        [(0, 0), (1, 0), (3, 0), (3, 0)],
        [(1, 0), (1, 1), (1, 3), (1, 3)],
        [(3, 0), (1, 3), (3, 3), (3, 3)],
        [(3, 0), (1, 3), (3, 3), (3, 3)],
    ];
    for (a, row) in values.into_iter().zip(expected) {
        for (b, result) in values.into_iter().zip(row) {
            assert_eq!(((a & b).toInt(), (a | b).toInt()), result);
        }
    }
    assert_eq!(l_Undef ^ true, l_Undef);
}

#[test]
fn mini_sat_heap_preserves_tie_order_when_scores_change() {
    let mut heap = Heap::default();
    let mut scores = [5; 6];
    for v in 0..scores.len() {
        heap.insert(v, |a, b| scores[a] < scores[b]);
    }
    scores[4] = 3;
    heap.decrease(4, |a, b| scores[a] < scores[b]);
    assert_eq!(heap[0], 4);
    scores[4] = 7;
    heap.increase(4, |a, b| scores[a] < scores[b]);
    assert_eq!(heap.removeMin(|a, b| scores[a] < scores[b]), 0);
    assert!(!heap.inHeap(0));
    scores[3] = 2;
    heap.update(3, |a, b| scores[a] < scores[b]);
    for expected in [3, 1, 5, 2, 4] {
        assert_eq!(heap.removeMin(|a, b| scores[a] < scores[b]), expected);
    }
    heap.build(&[3, 2, 1, 0], |a, b| scores[a] < scores[b]);
    for expected in [3, 0, 1, 2] {
        assert_eq!(heap.removeMin(|a, b| scores[a] < scores[b]), expected);
    }
    assert!(heap.empty());
}

#[test]
fn mini_sat_clauses_keep_offsets_and_watch_order_through_relocation() {
    let mut ca = ClauseAllocator::default();
    ca.extra_clause_field = true;
    let [p, q, r] = [0, 1, 31].map(|v| mkLit(v, false));
    let cr1 = ca.alloc(1, &[p, q], false);
    let mut cr2 = ca.alloc(2, &[p, !q, r], false);
    let cr3 = ca.alloc(0, &[p, !q, r], false);
    let mut learnt = ca.alloc(3, &[p, !q, r], true);
    assert_eq!([cr1, cr2, cr3, learnt, ca.size()], [0, 5, 11, 17, 23]);
    assert_eq!(ca[cr1].subsumes(&ca[cr2]), q);
    assert_eq!(ca[cr1].subsumes(&ca[cr3]), lit_Error);
    assert_eq!(ca[cr2].abstraction(), 0x8000_0003);
    ca[cr2].strengthen(!q);
    assert_eq!(&*ca[cr2], &[p, r]);
    assert_eq!(ca[cr2].abstraction(), 0x8000_0001);

    ca[cr1].setMark(1);
    ca.free(cr1);
    let mut occs = OccLists::default();
    occs.init(1);
    occs[0].extend([cr2, cr1, learnt]);
    occs.smudge(0);
    occs.smudge(1);
    assert_eq!(occs.lookup(0, |&cr| ca[cr].mark() == 1), &[cr2, learnt]);
    occs.smudge(0);
    occs.resizeTo(1);
    occs.cleanAll(|&cr| ca[cr].mark() == 1);
    assert_eq!(occs[0], [cr2, learnt]);
    assert_eq!(ca.wasted(), 5);

    let mut compact = ClauseAllocator::default();
    let mut alias = learnt;
    let mut lazy = CRef_Lazy;
    *ca[learnt].activity_mut() = 2.5;
    ca.reloc(&mut learnt, &mut compact);
    ca.reloc(&mut cr2, &mut compact);
    ca.reloc(&mut alias, &mut compact);
    ca.reloc(&mut lazy, &mut compact);
    assert_eq!([learnt, cr2, alias, lazy], [0, 6, 0, CRef_Lazy]);
    compact.moveTo(&mut ca);
    assert_eq!(ca.size(), 10);
    assert_eq!(ca.wasted(), 0);
    assert_eq!(ca[learnt].activity(), 2.5);
    assert_eq!(&*ca[learnt], &[p, !q, r]);
    assert!(!ca[cr2].has_extra());
    assert_eq!(ca[cr2].level(), 2);
}

#[test]
fn mini_sat_root_clauses_filter_literals_and_propagate_units() {
    let mut solver = Solver::new();
    let t = mkLit(solver.trueVar(), false);
    let f = mkLit(solver.falseVar(), false);
    let [p, q, r] = [(); 3].map(|()| mkLit(solver.newVar(None, None, None), false));
    let mut id = ClauseIdError;

    assert!(solver.addClause(&[p, !p], &mut id));
    assert_eq!(id, ClauseIdUndef);
    assert!(solver.addClause(&[t, r], &mut id));
    assert_eq!(solver.nClauses(), 0);
    assert!(solver.addClause(&[q, p, f, q], &mut id));
    assert_eq!(solver.nClauses(), 1);
    assert_eq!(&solver.clause(0)[..], &[p, q]);
    assert!(solver.addClause(&[!p], &mut id));
    assert_eq!(solver.trail(), &[t, !f, !p, q]);
    assert_eq!(solver.value(q), l_True);
    assert_eq!(solver.reason(q.var()), 0);
    assert_eq!(&solver.clause(0)[..], &[q, p]);
    assert_eq!(solver.level(q.var()), Some(0));
    assert!(solver.addClause(&[q, r], &mut id));
    assert_eq!(solver.nClauses(), 1);
    assert!(!solver.addClause(&[!q, f], &mut id));
    assert!(!solver.ok());
    assert!(!solver.addClause(&[r], &mut id));
    assert_eq!(solver.value(r), l_Undef);

    let mut solver = Solver::new();
    let [p, q] = [(); 2].map(|()| mkLit(solver.newVar(None, None, None), false));
    assert!(solver.addClause(&[!p, q], &mut id));
    assert!(solver.addClause(&[!p, !q], &mut id));
    assert!(!solver.addClause(&[p], &mut id));
    assert!(!solver.ok());

    let mut solver = Solver::new();
    assert!(!solver.addClause(&[], &mut id));
    assert!(!solver.ok());
}

#[test]
fn mini_sat_backtracks_a_conflict_and_keeps_remaining_watches() {
    let mut solver = Solver::new();
    let [a, b, c, d, e, f] = [(); 6].map(|()| mkLit(solver.newVar(None, None, None), false));
    let mut id = ClauseIdError;
    for clause in [&[a, b, c][..], &[!a, d], &[!a, !d, f], &[!a, e], &[!b]] {
        assert!(solver.addClause(clause, &mut id));
    }
    assert_eq!(&solver.clause(0)[..], &[a, c, b]);

    solver.newDecisionLevel();
    assert!(solver.enqueue(!f));
    assert_eq!(solver.propagateBool(), CRef_Undef);
    solver.newDecisionLevel();
    assert!(solver.enqueue(!c));
    assert_eq!(solver.propagateBool(), 9);
    assert_eq!(&solver.clause(9)[..], &[!d, !a, f]);
    assert_eq!(solver.reason(a.var()), 0);
    assert_eq!(solver.reason(d.var()), 5);
    assert_eq!(solver.value(e), l_Undef);
    assert!(solver.isDecision(f.var()));
    assert!(solver.isDecision(c.var()));
    for implied in [a, b, d, e] {
        assert!(!solver.isDecision(implied.var()));
    }
    assert!(solver.ok());

    solver.cancelUntil(1);
    assert_eq!(solver.value(f), l_False);
    assert_eq!(solver.value(a), l_Undef);
    // As in cvc5, backtracking keeps the reason and the level, which the SAT
    // proof manager reads after backtracking; a decision needs a live
    // assignment (docs/cvc5-changes.md, "MiniSat reports a decision after
    // backtracking over it").
    assert_eq!(solver.level(d.var()), Some(2));
    assert_eq!(solver.reason(d.var()), 5);
    assert!(solver.isDecision(f.var()));
    assert!(!solver.isDecision(c.var()));
    solver.cancelUntil(0);
    assert_eq!(solver.value(b), l_False);
    assert_eq!(solver.value(f), l_Undef);

    solver.newDecisionLevel();
    assert!(solver.enqueue(!c));
    assert_eq!(solver.propagateBool(), CRef_Undef);
    assert_eq!(solver.value(f), l_True);
    assert_eq!(solver.reason(f.var()), 9);
    assert_eq!(solver.value(e), l_True);
    assert_eq!(solver.reason(e.var()), 14);
}

#[test]
fn mini_sat_minimizes_the_learned_clause_and_backjumps() {
    let mut solver = Solver::new();
    let [a, b, c, skipped, z, x] = [(); 6].map(|()| mkLit(solver.newVar(None, None, None), false));
    let mut id = ClauseIdError;
    for clause in [&[!a, b][..], &[!b, c], &[!z, x], &[!z, !x, !a, !c]] {
        assert!(solver.addClause(clause, &mut id));
    }

    assert_eq!(solver.propagateBool(), CRef_Undef);
    assert_eq!(solver.pickBranchLit(), !a);
    // Use the opposite phase on this decision, as an assumption would.
    solver.newDecisionLevel();
    assert!(solver.enqueue(a));
    assert_eq!(solver.propagateBool(), CRef_Undef);
    assert_eq!(solver.value(c), l_True);

    solver.newDecisionLevel();
    assert!(solver.enqueue(skipped));
    assert_eq!(solver.propagateBool(), CRef_Undef);
    solver.newDecisionLevel();
    assert!(solver.enqueue(z));
    let conflict = solver.propagateBool();
    assert_ne!(conflict, CRef_Undef);

    // Resolving c's reason through b reaches a, which is already in the
    // learned clause. Minimization removes !c, and level two is skipped.
    assert_eq!(solver.learnFromConflict(conflict), Some(vec![!z, !a]));
    assert_eq!(solver.decisionLevel(), 1);
    assert_eq!(solver.value(skipped), l_Undef);
    assert_eq!(solver.value(z), l_False);
    assert_eq!(solver.level(z.var()), Some(1));
    assert_eq!(solver.nLearnts(), 1);
    let reason = solver.clause(solver.reason(z.var()));
    assert_eq!(&reason[..], &[!z, !a]);
    assert!(reason.removable());
    assert_eq!(solver.propagateBool(), CRef_Undef);
    // Conflict activity favors x over the unrelated variable. Its saved
    // phase is positive because the conflicting branch propagated x.
    assert_eq!(solver.pickBranchLit(), x);
}

#[test]
fn mini_sat_asserts_learned_units_and_records_root_conflicts() {
    let mut solver = Solver::new();
    let [p, q] = [(); 2].map(|()| mkLit(solver.newVar(None, None, None), false));
    let mut id = ClauseIdError;
    for clause in [[!p, q], [!p, !q], [p, q], [p, !q]] {
        assert!(solver.addClause(&clause, &mut id));
    }
    assert_eq!(solver.propagateBool(), CRef_Undef);
    solver.newDecisionLevel();
    assert!(solver.enqueue(p));
    let conflict = solver.propagateBool();
    assert_ne!(conflict, CRef_Undef);
    assert_eq!(solver.learnFromConflict(conflict), Some(vec![!p]));
    assert_eq!(solver.decisionLevel(), 0);
    assert_eq!(solver.value(p), l_False);
    assert_eq!(solver.reason(p.var()), CRef_Undef);
    assert_eq!(solver.nLearnts(), 0);

    let conflict = solver.propagateBool();
    assert_ne!(conflict, CRef_Undef);
    assert_eq!(solver.learnFromConflict(conflict), None);
    assert!(!solver.ok());
}

#[test]
fn mini_sat_propagates_clauses_from_the_cnf_stream() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let sat = Rc::new(MinisatSatSolver::withoutEnv(false));
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let user = env.getUserContext();
    let cnf = CnfStream::new(&env, &backend, &registrar, &user, None, None);
    let [p, q, r] =
        ["p", "q", "r"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    let p_implies_q = nm.mkNode(Kind::IMPLIES, (&p, &q));
    let q_implies_r = nm.mkNode(Kind::IMPLIES, (&q, &r));
    cnf.convertAndAssert(&p_implies_q, false, false);
    cnf.convertAndAssert(&q_implies_r, false, false);
    assert_eq!(sat.value(cnf.getLiteral(&r)), SAT_VALUE_UNKNOWN);

    cnf.convertAndAssert(&p, false, false);
    assert!(sat.ok());
    for node in [&p, &q, &r] {
        assert_eq!(sat.value(cnf.getLiteral(node)), SAT_VALUE_TRUE);
    }
    let p_lit = cnf.getLiteral(&p);
    assert_eq!(
        sat.addClause(&SatClause(vec![p_lit, !p_lit]), false),
        ClauseIdUndef
    );

    cnf.convertAndAssert(&r, false, true);
    assert!(!sat.ok());
    assert_eq!(sat.addClause(&SatClause(vec![p_lit]), false), ClauseIdUndef);
}

#[test]
fn mini_sat_searches_clausified_formulas_and_reuses_the_root_after_assumptions() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    // Incremental, so that SimpSolver eliminates no variable: without it,
    // cvc5 checks once.
    let sat = Rc::new(MinisatSatSolver::withoutEnv(true));
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let user = env.getUserContext();
    let cnf = CnfStream::new(&env, &backend, &registrar, &user, None, None);
    let [p, q] = ["p", "q"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    cnf.convertAndAssert(&nm.mkNode(Kind::OR, (&p, &q)), false, false);
    let p = cnf.getLiteral(&p);
    let q = cnf.getLiteral(&q);

    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_FALSE);
    assert_eq!(sat.modelValue(q), SAT_VALUE_TRUE);
    assert_eq!(sat.value(p), SAT_VALUE_UNKNOWN);

    let truth = SatLiteral::new(sat.trueVar(), false);
    assert_eq!(sat.solve_assumptions(&[truth, !p, !q]), SAT_VALUE_FALSE);
    assert_eq!(unsatAssumptions(&*sat), vec![!q, !p]);
    assert!(sat.ok());
    assert_eq!(sat.modelValue(q), SAT_VALUE_UNKNOWN);

    assert_eq!(sat.solve_assumptions(&[!q]), SAT_VALUE_TRUE);
    assert!(unsatAssumptions(&*sat).is_empty());
    assert_eq!(sat.modelValue(p), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(q), SAT_VALUE_FALSE);

    sat.addClause(&SatClause(vec![q]), false);
    assert_eq!(sat.modelValue(q), SAT_VALUE_UNKNOWN);
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(q), SAT_VALUE_TRUE);
}

#[test]
fn mini_sat_search_closes_a_pigeonhole_conflict() {
    let mut solver = Solver::new();
    let pigeons =
        [[(); 5]; 6].map(|row| row.map(|()| mkLit(solver.newVar(None, None, None), false)));
    let mut id = ClauseIdError;
    for pigeon in &pigeons {
        assert!(solver.addClause(pigeon, &mut id));
    }
    for (i, left) in pigeons.iter().enumerate() {
        for right in &pigeons[i + 1..] {
            for (&p, &q) in left.iter().zip(right) {
                assert!(solver.addClause(&[!p, !q], &mut id));
            }
        }
    }
    assert_eq!(solver.solve(&[]), l_False);
    assert_eq!(solver.decisionLevel(), 0);
    assert!(solver.nLearnts() > 0);
    assert!(solver.assumptionConflict().is_empty());
    assert_eq!(solver.modelValue(pigeons[0][0]), l_Undef);
    assert!(!solver.ok());
}

/// Six pigeons in five holes; the variables can be eliminated unless frozen.
fn add_pigeonhole(solver: &mut SimpSolver, canErase: bool) -> [[Lit; 5]; 6] {
    let pigeons = [[(); 5]; 6]
        .map(|row| row.map(|()| mkLit(solver.newVar(None, None, None, Some(canErase)), false)));
    let mut id = ClauseIdError;
    for pigeon in &pigeons {
        assert!(solver.addClause(pigeon, false, &mut id));
    }
    for (i, left) in pigeons.iter().enumerate() {
        for right in &pigeons[i + 1..] {
            for (&p, &q) in left.iter().zip(right) {
                assert!(solver.addClause(&[!p, !q], false, &mut id));
            }
        }
    }
    pigeons
}

#[test]
fn simp_solver_eliminates_a_variable_and_extends_the_model() {
    // (or a b) alone: elimination keeps a true and b false, where search
    // decides a false first.
    // cvc5 --sat-solver=minisat --produce-models gives the search's model in
    // QF_UF, as models set clause-elim.
    for (incremental, canErase, mode, expected) in [
        (false, true, ALL, [l_True, l_False]),
        (false, true, CLAUSE_ELIM, [l_False, l_True]),
        (true, true, ALL, [l_False, l_True]),
        (false, false, ALL, [l_False, l_True]),
    ] {
        let mut solver = SimpSolver::new(Solver::withIncremental(incremental), mode, false, false);
        let [a, b] =
            [(); 2].map(|()| mkLit(solver.newVar(None, None, None, Some(canErase)), false));
        let mut id = ClauseIdError;
        assert!(solver.addClause(&[a, b], false, &mut id));
        assert_eq!(solver.solve(&[]), l_True);
        assert_eq!([a, b].map(|p| solver.modelValue(p)), expected);
        if !incremental {
            let eliminated = canErase && mode == ALL;
            assert_eq!(solver.isEliminated(a.var()), eliminated);
            assert_eq!(solver.isEliminated(b.var()), eliminated);
        }
    }

    // Unsat cores and proofs turn elimination off.
    for (cores, proofs) in [(true, false), (false, true)] {
        let mut solver = SimpSolver::new(Solver::new(), ALL, cores, proofs);
        let [a, b] = [(); 2].map(|()| mkLit(solver.newVar(None, None, None, None), false));
        let mut id = ClauseIdError;
        assert!(solver.addClause(&[a, b], false, &mut id));
        assert_eq!(solver.solve(&[]), l_True);
        assert_eq!([a, b].map(|p| solver.modelValue(p)), [l_False, l_True]);
    }
}

#[test]
fn simp_solver_strengthens_by_subsumption_resolution() {
    // (or a b) and (or a (not b)) in QF_UF: cvc5 --sat-solver=minisat
    // --produce-models, which sets clause-elim, gives b false, and with
    // --incremental b true. Subsumption resolution fixes a, and the search
    // decides b false; with `all`, b is eliminated and its model is false.
    for (mode, eliminated) in [(CLAUSE_ELIM, false), (ALL, true)] {
        let mut solver = SimpSolver::new(Solver::new(), mode, false, false);
        let [a, b] = [(); 2].map(|()| mkLit(solver.newVar(None, None, None, None), false));
        let mut id = ClauseIdError;
        assert!(solver.addClause(&[a, b], false, &mut id));
        assert!(solver.addClause(&[a, !b], false, &mut id));
        assert_eq!(solver.solve(&[]), l_True);
        assert_eq!(solver.value(a), l_True);
        assert_eq!(solver.level(a.var()), Some(0));
        assert!(!solver.isEliminated(a.var()));
        assert_eq!(solver.isEliminated(b.var()), eliminated);
        assert_eq!(solver.modelValue(b), l_False);
        assert_eq!(solver.nClauses(), 0);
    }
}

#[test]
fn simp_solver_resolves_away_a_variable_and_restores_it_from_its_clauses() {
    // x occurs once positively and twice negatively, so cvc5 stores the
    // positive clause, then the unit (not x). The model of y decides x:
    // extendModel sets x false from the unit, then true from (or x y). With
    // equal activities, removeMin puts the last variable at the root, so the
    // search decides y false first.
    let mut solver = SimpSolver::new(Solver::new(), ALL, false, false);
    let x = mkLit(solver.newVar(None, None, None, None), false);
    let [z, w, y] = [(); 3].map(|()| mkLit(solver.newVar(None, None, None, Some(false)), false));
    let mut id = ClauseIdError;
    for clause in [[x, y], [!x, z], [!x, w]] {
        assert!(solver.addClause(&clause, false, &mut id));
    }
    assert_eq!(solver.solve(&[]), l_True);
    assert!(solver.isEliminated(x.var()));
    // The resolvents (or y z) and (or y w) replace the three clauses.
    assert_eq!(solver.nClauses(), 2);
    assert_eq!(
        [x, y, z, w].map(|p| solver.modelValue(p)),
        [l_True, l_False, l_True, l_True]
    );
}

#[test]
fn simp_solver_refutes_a_pigeonhole_with_and_without_elimination() {
    for canErase in [true, false] {
        let mut solver = SimpSolver::new(Solver::new(), ALL, false, false);
        let pigeons = add_pigeonhole(&mut solver, canErase);
        assert_eq!(solver.solve(&[]), l_False);
        assert!(!solver.ok());
        assert_eq!(solver.isEliminated(pigeons[0][0].var()), canErase);
    }
}

#[test]
fn simp_solver_freezes_assumptions_while_it_eliminates() {
    let mut solver = SimpSolver::new(Solver::new(), ALL, false, false);
    let [a, b] = [(); 2].map(|()| mkLit(solver.newVar(None, None, None, None), false));
    let mut id = ClauseIdError;
    assert!(solver.addClause(&[a, b], false, &mut id));
    assert_eq!(solver.solve(&[!a]), l_True);
    assert!(!solver.isEliminated(a.var()));
    assert!(solver.isEliminated(b.var()));
    assert_eq!([a, b].map(|p| solver.modelValue(p)), [l_False, l_True]);
}

#[test]
fn mini_sat_phase_preference_survives_backtracking_and_expires_for_popped_variables() {
    let sat = MinisatSatSolver::withoutEnv(true);
    let p = SatLiteral::new(sat.newVar(false, false), false);
    sat.preferPhase(p);
    assert_eq!(sat.solve_assumptions(&[!p]), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_FALSE);
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_TRUE);

    sat.push();
    let local = SatLiteral::new(sat.newVar(false, false), false);
    sat.preferPhase(local);
    sat.addClause(&SatClause(vec![!p]), false);
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_FALSE);
    assert_eq!(sat.modelValue(local), SAT_VALUE_TRUE);
    sat.pop();

    assert_eq!(sat.newVar(false, false), local.getSatVariable());
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(local), SAT_VALUE_FALSE);

    sat.preferPhase(!p);
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_FALSE);
}

#[test]
fn mini_sat_fixed_variables_are_assigned_at_the_base_scope() {
    let sat = MinisatSatSolver::withoutEnv(true);
    let [p, q] = [(); 2].map(|()| SatLiteral::new(sat.newVar(false, false), false));
    sat.addClause(&SatClause(vec![!p, q]), false);
    assert!(sat.isFixed(sat.trueVar()));
    assert!(sat.isFixed(sat.falseVar()));
    assert!(!sat.isFixed(p.getSatVariable()));

    sat.push();
    sat.addClause(&SatClause(vec![p]), false);
    assert_eq!(sat.value(q), SAT_VALUE_TRUE);
    assert!(!sat.isFixed(p.getSatVariable()));
    assert!(!sat.isFixed(q.getSatVariable()));
    sat.pop();

    assert_eq!(sat.value(q), SAT_VALUE_UNKNOWN);
    assert!(!sat.isFixed(q.getSatVariable()));
    sat.addClause(&SatClause(vec![p]), false);
    assert!(sat.isFixed(p.getSatVariable()));
    assert!(sat.isFixed(q.getSatVariable()));
}

#[test]
fn mini_sat_restores_the_shared_context_on_backjumps_and_user_pop() {
    let context = Context::new();
    let state = CDO::new(&context, Some(&0));
    let _global = ScopedPush::new(&context);
    state.set(&1);
    let mut solver = Solver::withContext(true, &context);
    assert_eq!(solver.propagateBool(), CRef_Undef);

    solver.push();
    assert_eq!(context.getLevel(), 2);
    state.set(&2);
    solver.newDecisionLevel();
    state.set(&3);
    solver.newDecisionLevel();
    state.set(&4);
    solver.newDecisionLevel();
    state.set(&5);

    solver.cancelUntil(1);
    assert_eq!(context.getLevel(), 3);
    assert_eq!(*state.get(), 3);
    solver.cancelUntil(0);
    assert_eq!(context.getLevel(), 2);
    assert_eq!(*state.get(), 2);
    solver.pop();
    assert_eq!(context.getLevel(), 1);
    assert_eq!(*state.get(), 1);
}

#[test]
fn mini_sat_user_pop_restores_cnf_mappings_and_consistency() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let sat = Rc::new(MinisatSatSolver::withoutEnv(true));
    let backend: Rc<dyn SatSolver> = sat.clone();
    let registrar: Rc<dyn Registrar> = Rc::new(NullRegistrar);
    let user = env.getUserContext();
    let cnf = CnfStream::new(
        &env,
        &backend,
        &registrar,
        &user,
        Some(FormulaLitPolicy::TRACK),
        None,
    );
    let [p, q, r, s] =
        ["p", "q", "r", "s"].map(|name| NodeManager::mkDummySkolem(name, &nm.booleanType(), None));
    cnf.convertAndAssert(&nm.mkNode(Kind::IMPLIES, (&p, &q)), false, false);
    let p_lit = cnf.getLiteral(&p);
    let q_lit = cnf.getLiteral(&q);

    user.push();
    sat.push();
    cnf.convertAndAssert(&p, false, false);
    assert_eq!(sat.value(q_lit), SAT_VALUE_TRUE);

    user.push();
    sat.push();
    cnf.ensureLiteral(&r);
    let retired = cnf.getLiteral(&r);
    cnf.convertAndAssert(&q, false, true);
    assert_eq!(sat.getAssertionLevel(), 2);
    assert_eq!(sat.solve(), SAT_VALUE_FALSE);
    assert!(!sat.ok());

    sat.pop();
    user.pop();
    assert!(sat.ok());
    assert!(!cnf.hasLiteral(&r));
    cnf.ensureLiteral(&s);
    assert_eq!(cnf.getLiteral(&s), retired);
    assert_eq!(cnf.getNode(&retired), s);
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(q_lit), SAT_VALUE_TRUE);

    sat.pop();
    user.pop();
    assert_eq!(sat.getAssertionLevel(), 0);
    assert_eq!(sat.value(p_lit), SAT_VALUE_UNKNOWN);
    assert_eq!(sat.value(q_lit), SAT_VALUE_UNKNOWN);
    assert_eq!(sat.modelValue(q_lit), SAT_VALUE_UNKNOWN);
    assert_eq!(sat.solve_assumptions(&[p_lit, !q_lit]), SAT_VALUE_FALSE);
    assert_eq!(sat.solve_assumptions(&[!q_lit]), SAT_VALUE_TRUE);
}

#[test]
fn mini_sat_discards_learning_that_depends_on_a_scoped_unit() {
    let mut solver = Solver::withIncremental(true);
    let [a, z, x, f] = [(); 4].map(|()| mkLit(solver.newVar(None, None, None), false));
    let mut id = ClauseIdError;
    assert!(solver.addClause(&[!z, x], &mut id));
    assert!(solver.addClause(&[!z, !x, !a, f], &mut id));

    solver.push();
    assert!(solver.addClause(&[!f], &mut id));
    solver.newDecisionLevel();
    assert!(solver.enqueue(a));
    assert_eq!(solver.propagateBool(), CRef_Undef);
    solver.newDecisionLevel();
    assert!(solver.enqueue(z));
    let conflict = solver.propagateBool();
    assert_eq!(solver.learnFromConflict(conflict), Some(vec![!z, !a]));
    assert_eq!(solver.clause(solver.reason(z.var())).level(), 1);
    solver.cancelUntil(0);
    solver.pop();

    assert_eq!(solver.nLearnts(), 0);
    assert_eq!(solver.solve(&[a, z]), l_True);
    assert_eq!(solver.modelValue(f), l_True);
}

#[test]
fn mini_sat_keeps_removable_clauses_at_their_variables_birth_level() {
    let sat = MinisatSatSolver::withoutEnv(true);
    let a = SatLiteral::new(sat.newVar(false, true), false);
    let b = SatLiteral::new(sat.newVar(false, true), false);
    sat.push();
    let inner = SatLiteral::new(sat.newVar(false, true), false);
    sat.addClause(&SatClause(vec![a, b]), true);
    sat.addClause(&SatClause(vec![!inner, a]), true);
    sat.pop();

    assert_eq!(sat.solve_assumptions(&[!a, !b]), SAT_VALUE_FALSE);
    let reused = SatLiteral::new(sat.newVar(false, true), false);
    assert_eq!(inner, reused);
    assert_eq!(sat.solve_assumptions(&[!a, reused]), SAT_VALUE_TRUE);
}

#[test]
fn mini_sat_reports_budget_exhaustion_and_keeps_a_root_conflict() {
    // Incremental, so that SimpSolver eliminates no variable: without it,
    // cvc5 checks once.
    let sat = MinisatSatSolver::withoutEnv(true);
    let [p, q] = [(); 2].map(|()| SatLiteral::new(sat.newVar(false, true), false));
    for lits in [[p, q], [p, !q], [!p, q], [!p, !q]] {
        sat.addClause(&SatClause(lits.to_vec()), false);
    }
    let mut budget = 2;
    assert_eq!(sat.solve_resource(&mut budget), SAT_VALUE_UNKNOWN);
    assert_eq!(budget, 2);
    assert!(!sat.ok());
    assert_eq!(sat.modelValue(p), SAT_VALUE_UNKNOWN);
    assert_eq!(sat.solve(), SAT_VALUE_FALSE);
}

#[test]
fn mini_sat_reuses_propagations_after_a_limited_search() {
    // Incremental, so that SimpSolver eliminates no variable: without it,
    // cvc5 checks once.
    let sat = MinisatSatSolver::withoutEnv(true);
    let [p, q] = [(); 2].map(|()| SatLiteral::new(sat.newVar(false, true), false));
    sat.addClause(&SatClause(vec![p, q]), false);
    sat.addClause(&SatClause(vec![p, !q]), false);
    let mut budget = 1;
    assert_eq!(sat.solve_resource(&mut budget), SAT_VALUE_UNKNOWN);
    assert_eq!(budget, 1);
    assert!(sat.ok());
    assert_eq!(sat.value(p), SAT_VALUE_TRUE);
    assert_eq!(sat.solve(), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_TRUE);

    let mut core = Solver::new();
    core.setPropBudget(1);
    assert_eq!(core.solveLimited(&[]), l_Undef);
    assert_eq!(core.decisionLevel(), 0);
    core.budgetOff();
    assert_eq!(core.solveLimited(&[]), l_True);
}

#[test]
fn mini_sat_resource_limits_and_interrupts_leave_the_backend_reusable() {
    let nm = NodeManager::new();
    let env = Env::new(&nm, None);
    let manager = env.getResourceManager();
    // Incremental, so that SimpSolver eliminates no variable: without it,
    // cvc5 checks once.
    let sat = Rc::new(MinisatSatSolver::withoutEnv(true).withResourceManager(&manager));
    let p = SatLiteral::new(sat.newVar(false, true), false);
    env.getOptions()
        .borrow_mut()
        .write_base()
        .perCallResourceLimit = 1;
    manager.beginCall();
    assert_eq!(sat.solve_assumptions(&[p]), SAT_VALUE_UNKNOWN);
    assert_eq!(sat.modelValue(p), SAT_VALUE_UNKNOWN);
    assert!(manager.getResource(Resource::SatConflictStep) > 0);
    assert_eq!(manager.getResource(Resource::RestartStep), 1);
    manager.refresh();

    env.getOptions()
        .borrow_mut()
        .write_base()
        .perCallResourceLimit = 0;
    let handle = Rc::downgrade(&sat);
    manager.setTerminator(Some(Rc::new(move || {
        handle.upgrade().unwrap().interrupt();
        false
    })));
    manager.beginCall();
    assert_eq!(sat.solve(), SAT_VALUE_UNKNOWN);
    manager.refresh();
    manager.setTerminator(None);

    manager.beginCall();
    assert_eq!(sat.solve_assumptions(&[p]), SAT_VALUE_TRUE);
    assert_eq!(sat.modelValue(p), SAT_VALUE_TRUE);
    assert_eq!(sat.value(p), SAT_VALUE_UNKNOWN);
    manager.refresh();
}

/// The unsat assumptions of the last check, as cvc5's out parameter gives
/// them.
fn unsatAssumptions(sat: &dyn SatSolver) -> Vec<SatLiteral> {
    let mut assumptions = Vec::new();
    sat.getUnsatAssumptions(&mut assumptions);
    assumptions
}
