//! eikon only: the C++ standard library's `std::map` as libc++, the library
//! of the reference build (the Command Line Tools' LLVM 21), lays it out. Its
//! names are the C++ names.
//!
//! A map is ordered by its keys whatever the library, but libc++ destroys a
//! map's red-black tree in post-order (left subtree, right subtree, node), so
//! the order in which a map of nodes frees them depends on the tree's shape,
//! and so on the order of insertion. Where destruction frees nodes, that
//! order decides which of them are still zombies when more than 5000 are
//! collected, and so which ids they keep if built again (docs/porting.md,
//! "Order of destruction"). `map` keeps libc++'s tree and destroys it in
//! libc++'s order; a `BTreeMap` drops its entries in key order. Erasing is
//! not written yet, as nothing that uses `map` erases.
//!
//! libc++ is part of the LLVM Project, under the Apache License v2.0 with
//! LLVM Exceptions (licenses/apache-2.0-with-llvm-exceptions.txt); this file
//! follows its algorithms in Rust (licenses/THIRD-PARTY.md).

use std::cmp::Ordering;

struct TreeNode<K, V> {
    value: Option<(K, V)>,
    left: Option<usize>,
    right: Option<usize>,
    parent: Option<usize>,
    is_black: bool,
}

/// `std::map<K, V>` with libc++'s tree (`std::__tree`). Nodes are kept in an
/// arena; a node's index stands for libc++'s pointer to it. The root's parent
/// is libc++'s end node, here `None`.
#[allow(non_camel_case_types)]
pub struct map<K: Ord, V> {
    nodes: Vec<TreeNode<K, V>>,
    root: Option<usize>,
}

impl<K: Ord, V> Default for map<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Ord, V> map<K, V> {
    pub fn new() -> Self {
        map {
            nodes: Vec::new(),
            root: None,
        }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    fn key(&self, n: usize) -> &K {
        &self.nodes[n].value.as_ref().expect("a live map node").0
    }

    /// `__find_equal`: the node holding `k`, or else the leaf position where
    /// it goes, as its parent and whether it is the parent's left child.
    fn find_equal(&self, k: &K) -> Result<usize, Option<(usize, bool)>> {
        let mut parent = None;
        let mut nd = self.root;
        while let Some(n) = nd {
            parent = Some(n);
            match k.cmp(self.key(n)) {
                Ordering::Less => {
                    if self.nodes[n].left.is_none() {
                        return Err(Some((n, true)));
                    }
                    nd = self.nodes[n].left;
                }
                Ordering::Greater => {
                    if self.nodes[n].right.is_none() {
                        return Err(Some((n, false)));
                    }
                    nd = self.nodes[n].right;
                }
                Ordering::Equal => return Ok(n),
            }
        }
        debug_assert!(parent.is_none());
        Err(None)
    }

    pub fn get(&self, k: &K) -> Option<&V> {
        let n = self.find_equal(k).ok()?;
        Some(&self.nodes[n].value.as_ref().expect("a live map node").1)
    }

    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        let n = self.find_equal(k).ok()?;
        Some(&mut self.nodes[n].value.as_mut().expect("a live map node").1)
    }

    /// `insert`: adds `(k, v)` if `k` is absent, and returns whether it did.
    /// Where `k` is present, `k` and `v` are dropped, as libc++ drops the
    /// pair it did not insert.
    pub fn insert(&mut self, k: K, v: V) -> bool {
        let place = match self.find_equal(&k) {
            Ok(_) => return false,
            Err(place) => place,
        };
        let x = self.nodes.len();
        self.nodes.push(TreeNode {
            value: Some((k, v)),
            left: None,
            right: None,
            parent: place.map(|(p, _)| p),
            is_black: false,
        });
        match place {
            Some((p, true)) => self.nodes[p].left = Some(x),
            Some((p, false)) => self.nodes[p].right = Some(x),
            None => self.root = Some(x),
        }
        self.balance_after_insert(x);
        true
    }

    fn is_left_child(&self, x: usize) -> bool {
        // The root is the left child of libc++'s end node.
        match self.nodes[x].parent {
            Some(p) => self.nodes[p].left == Some(x),
            None => true,
        }
    }

    /// Replaces `x` by `y` in `x`'s parent, or as the root.
    fn replace_in_parent(&mut self, x: usize, y: usize) {
        let parent = self.nodes[x].parent;
        match parent {
            Some(p) if self.nodes[p].left == Some(x) => self.nodes[p].left = Some(y),
            Some(p) => self.nodes[p].right = Some(y),
            None => self.root = Some(y),
        }
        self.nodes[y].parent = parent;
    }

    /// `__tree_left_rotate`
    fn left_rotate(&mut self, x: usize) {
        let y = self.nodes[x].right.expect("a right child to rotate");
        self.nodes[x].right = self.nodes[y].left;
        if let Some(r) = self.nodes[x].right {
            self.nodes[r].parent = Some(x);
        }
        self.replace_in_parent(x, y);
        self.nodes[y].left = Some(x);
        self.nodes[x].parent = Some(y);
    }

    /// `__tree_right_rotate`
    fn right_rotate(&mut self, x: usize) {
        let y = self.nodes[x].left.expect("a left child to rotate");
        self.nodes[x].left = self.nodes[y].right;
        if let Some(l) = self.nodes[x].left {
            self.nodes[l].parent = Some(x);
        }
        self.replace_in_parent(x, y);
        self.nodes[y].right = Some(x);
        self.nodes[x].parent = Some(y);
    }

    fn parent(&self, x: usize) -> usize {
        self.nodes[x].parent.expect("a node below the root")
    }

    /// `__tree_balance_after_insert`, with the root as it is on entry.
    fn balance_after_insert(&mut self, mut x: usize) {
        let root = self.root.expect("a root after an insertion");
        self.nodes[x].is_black = x == root;
        while x != root && !self.nodes[self.parent(x)].is_black {
            let p = self.parent(x);
            let g = self.parent(p);
            if self.is_left_child(p) {
                let y = self.nodes[g].right;
                if let Some(y) = y.filter(|&y| !self.nodes[y].is_black) {
                    self.nodes[p].is_black = true;
                    x = g;
                    self.nodes[x].is_black = x == root;
                    self.nodes[y].is_black = true;
                } else {
                    if !self.is_left_child(x) {
                        x = p;
                        self.left_rotate(x);
                    }
                    x = self.parent(x);
                    self.nodes[x].is_black = true;
                    x = self.parent(x);
                    self.nodes[x].is_black = false;
                    self.right_rotate(x);
                    break;
                }
            } else {
                let y = self.nodes[g].left;
                if let Some(y) = y.filter(|&y| !self.nodes[y].is_black) {
                    self.nodes[p].is_black = true;
                    x = g;
                    self.nodes[x].is_black = x == root;
                    self.nodes[y].is_black = true;
                } else {
                    if self.is_left_child(x) {
                        x = p;
                        self.right_rotate(x);
                    }
                    x = self.parent(x);
                    self.nodes[x].is_black = true;
                    x = self.parent(x);
                    self.nodes[x].is_black = false;
                    self.left_rotate(x);
                    break;
                }
            }
        }
    }

    /// The entries in key order.
    pub fn iter(&self) -> Iter<'_, K, V> {
        let mut stack = Vec::new();
        let mut nd = self.root;
        while let Some(n) = nd {
            stack.push(n);
            nd = self.nodes[n].left;
        }
        Iter { map: self, stack }
    }

    /// The order in which libc++'s `__tree::destroy` reaches the nodes:
    /// left subtree, right subtree, then the node.
    fn destroy_order(&self) -> Vec<usize> {
        let mut order = Vec::with_capacity(self.nodes.len());
        let mut stack = Vec::new();
        if let Some(r) = self.root {
            stack.push((r, false));
        }
        while let Some((n, expanded)) = stack.pop() {
            if expanded {
                order.push(n);
                continue;
            }
            stack.push((n, true));
            if let Some(r) = self.nodes[n].right {
                stack.push((r, false));
            }
            if let Some(l) = self.nodes[n].left {
                stack.push((l, false));
            }
        }
        order
    }
}

impl<K: Ord, V> Drop for map<K, V> {
    fn drop(&mut self) {
        for n in self.destroy_order() {
            // A pair destroys its second member before its first.
            if let Some((k, v)) = self.nodes[n].value.take() {
                drop(v);
                drop(k);
            }
        }
    }
}

/// An iterator over a map's entries in key order.
pub struct Iter<'a, K: Ord, V> {
    map: &'a map<K, V>,
    stack: Vec<usize>,
}

impl<'a, K: Ord, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let n = self.stack.pop()?;
        let mut nd = self.map.nodes[n].right;
        while let Some(m) = nd {
            self.stack.push(m);
            nd = self.map.nodes[m].left;
        }
        let (k, v) = self.map.nodes[n].value.as_ref().expect("a live map node");
        Some((k, v))
    }
}

impl<'a, K: Ord, V> IntoIterator for &'a map<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
