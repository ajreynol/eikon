//! Port of src/prop/minisat/mtl/Sort.h.

// Copyright (c) 2003-2007, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

fn selectionSort<T: Copy>(array: &mut [T], lt: &impl Fn(T, T) -> bool) {
    for i in 0..array.len().saturating_sub(1) {
        let mut best = i;
        for j in i + 1..array.len() {
            if lt(array[j], array[best]) {
                best = j;
            }
        }
        array.swap(i, best);
    }
}

/// Keep MiniSat's permutation of equivalent entries. That order can decide
/// which learned clauses survive database reduction.
pub fn sort<T: Copy>(mut array: &mut [T], lt: &impl Fn(T, T) -> bool) {
    while array.len() > 15 {
        let pivot = array[array.len() / 2];
        let mut i = 0;
        let mut j = array.len() - 1;
        loop {
            while lt(array[i], pivot) {
                i += 1;
            }
            while lt(pivot, array[j]) {
                j -= 1;
            }
            if i >= j {
                break;
            }
            array.swap(i, j);
            i += 1;
            j -= 1;
        }
        let (left, right) = array.split_at_mut(i);
        // Sort the smaller part recursively to bound stack depth.
        if left.len() < right.len() {
            sort(left, lt);
            array = right;
        } else {
            sort(right, lt);
            array = left;
        }
    }
    selectionSort(array, lt);
}
