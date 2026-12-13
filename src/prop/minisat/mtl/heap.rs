//! Port of src/prop/minisat/mtl/Heap.h.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use std::ops::Index;

use crate::Assert;

/// Indexed minimum heap for variable order and elimination cost. The caller
/// supplies the current comparator, which reads the solver's scores.
#[derive(Default)]
pub struct Heap {
    heap: Vec<usize>,
    indices: Vec<Option<usize>>,
}

impl Heap {
    fn percolateUp(&mut self, mut i: usize, lt: &impl Fn(usize, usize) -> bool) {
        let x = self.heap[i];
        while i > 0 {
            let parent = (i - 1) / 2;
            let p = self.heap[parent];
            if !lt(x, p) {
                break;
            }
            self.heap[i] = p;
            self.indices[p] = Some(i);
            i = parent;
        }
        self.heap[i] = x;
        self.indices[x] = Some(i);
    }

    fn percolateDown(&mut self, mut i: usize, lt: &impl Fn(usize, usize) -> bool) {
        let x = self.heap[i];
        let mut left = 2 * i + 1;
        while left < self.heap.len() {
            let right = left + 1;
            let child = if right < self.heap.len() && lt(self.heap[right], self.heap[left]) {
                right
            } else {
                left
            };
            let y = self.heap[child];
            if !lt(y, x) {
                break;
            }
            self.heap[i] = y;
            self.indices[y] = Some(i);
            i = child;
            left = 2 * i + 1;
        }
        self.heap[i] = x;
        self.indices[x] = Some(i);
    }

    pub fn size(&self) -> usize {
        self.heap.len()
    }

    pub fn empty(&self) -> bool {
        self.heap.is_empty()
    }

    pub fn inHeap(&self, n: usize) -> bool {
        self.indices.get(n).is_some_and(Option::is_some)
    }

    pub fn decrease(&mut self, n: usize, lt: impl Fn(usize, usize) -> bool) {
        self.percolateUp(self.indices[n].expect("variable in heap"), &lt);
    }

    pub fn increase(&mut self, n: usize, lt: impl Fn(usize, usize) -> bool) {
        self.percolateDown(self.indices[n].expect("variable in heap"), &lt);
    }

    pub fn update(&mut self, n: usize, lt: impl Fn(usize, usize) -> bool) {
        if self.inHeap(n) {
            self.decrease(n, &lt);
            self.increase(n, &lt);
        } else {
            self.insert(n, lt);
        }
    }

    pub fn insert(&mut self, n: usize, lt: impl Fn(usize, usize) -> bool) {
        if n >= self.indices.len() {
            self.indices.resize(n + 1, None);
        }
        Assert!(!self.inHeap(n));
        self.heap.push(n);
        self.percolateUp(self.heap.len() - 1, &lt);
    }

    pub fn removeMin(&mut self, lt: impl Fn(usize, usize) -> bool) -> usize {
        let x = self.heap.swap_remove(0);
        self.indices[x] = None;
        if let Some(&root) = self.heap.first() {
            self.indices[root] = Some(0);
            if self.heap.len() > 1 {
                self.percolateDown(0, &lt);
            }
        }
        x
    }

    pub fn build(&mut self, ns: &[usize], lt: impl Fn(usize, usize) -> bool) {
        self.clear();
        if let Some(&max) = ns.iter().max()
            && max >= self.indices.len()
        {
            self.indices.resize(max + 1, None);
        }
        self.heap.extend_from_slice(ns);
        for (i, &n) in ns.iter().enumerate() {
            Assert!(self.indices[n].is_none());
            self.indices[n] = Some(i);
        }
        for i in (0..self.heap.len() / 2).rev() {
            self.percolateDown(i, &lt);
        }
    }

    pub fn clear(&mut self) {
        for &n in &self.heap {
            self.indices[n] = None;
        }
        self.heap.clear();
    }
}

impl Index<usize> for Heap {
    type Output = usize;

    fn index(&self, index: usize) -> &Self::Output {
        &self.heap[index]
    }
}
