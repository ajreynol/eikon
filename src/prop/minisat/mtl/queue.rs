//! Port of src/prop/minisat/mtl/Queue.h.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use std::ops::{Index, IndexMut};

use crate::Assert;

/// A first-in first-out queue in a ring buffer, which grows by half when it
/// is full.
pub struct Queue<T> {
    buf: Vec<T>,
    first: usize,
    end: usize,
}

impl<T: Copy + Default> Default for Queue<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Copy + Default> Queue<T> {
    pub fn new() -> Self {
        Self {
            buf: vec![T::default()],
            first: 0,
            end: 0,
        }
    }

    pub fn clear(&mut self) {
        self.buf.clear();
        self.buf.push(T::default());
        self.first = 0;
        self.end = 0;
    }

    pub fn size(&self) -> usize {
        if self.end >= self.first {
            self.end - self.first
        } else {
            self.end + self.buf.len() - self.first
        }
    }

    pub fn peek(&self) -> T {
        Assert!(self.first != self.end);
        self.buf[self.first]
    }

    pub fn pop(&mut self) {
        Assert!(self.first != self.end);
        self.first += 1;
        if self.first == self.buf.len() {
            self.first = 0;
        }
    }

    pub fn insert(&mut self, elem: T) {
        // INVARIANT: buf[end] is always unused
        self.buf[self.end] = elem;
        self.end += 1;
        if self.end == self.buf.len() {
            self.end = 0;
        }
        if self.first == self.end {
            // Resize:
            let mut tmp = Vec::with_capacity((self.buf.len() * 3 + 1) >> 1);
            tmp.extend_from_slice(&self.buf[self.first..]);
            tmp.extend_from_slice(&self.buf[..self.end]);
            self.first = 0;
            self.end = self.buf.len();
            tmp.resize((self.buf.len() * 3 + 1) >> 1, T::default());
            self.buf = tmp;
        }
    }
}

impl<T: Copy + Default> Index<usize> for Queue<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T {
        Assert!(index < self.size());
        &self.buf[(self.first + index) % self.buf.len()]
    }
}

impl<T: Copy + Default> IndexMut<usize> for Queue<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        Assert!(index < self.size());
        let len = self.buf.len();
        &mut self.buf[(self.first + index) % len]
    }
}
