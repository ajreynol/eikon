//! Fixtures evaluated against the pinned MiniSat headers and relocation code.

use eikon::prop::minisat::core::solver_types::{
    CRef_Lazy, ClauseAllocator, OccLists, l_False, l_True, l_Undef, lit_Error, lit_Undef, mkLit,
    var_Undef,
};
use eikon::prop::minisat::mtl::heap::Heap;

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
