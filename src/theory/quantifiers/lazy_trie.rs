//! Port of src/theory/quantifiers/lazy_trie.{h,cpp}.
//!
//! Lazy trie.
//!
//! eikon: `LazyTrieEvaluator` declares a virtual method, so it is a trait
//! (docs/porting.md, "Inheritance and virtual methods").
//!
//! `IndTriePair` pairs a depth with the address of a trie node, which is
//! only compared, as a key, never dereferenced. `LazyTrieMulti::addClassifier`
//! walks the trie recursively, visiting the nodes in the order of cvc5's
//! stack. The `Trace` statements are not ported.

use std::collections::BTreeMap;

use crate::Assert;
use crate::expr::node::Node;

/// abstract evaluator class
///
/// This class is used for the LazyTrie data structure below.
pub trait LazyTrieEvaluator {
    fn evaluate(&self, n: &Node, index: u32) -> Node;
}

/// LazyTrie
///
/// This is a trie where terms are added in a lazy fashion. This data structure
/// is useful, for instance, when we are only interested in when two terms
/// map to the same node in the trie but we need not care about computing
/// exactly where they are.
///
/// In other words, when a term n is added to this trie, we do not insist
/// that n is placed at the maximal depth of the trie. Instead, we place n at a
/// minimal depth node that has no children. In this case we say n is partially
/// evaluated in this trie.
///
/// This class relies on an abstract evaluator interface above, which evaluates
/// nodes for indices.
///
/// For example, say we have terms a, b, c and an evaluator ev where:
///   ev->evaluate( a, 0,1,2 ) = 0, 5, 6
///   ev->evaluate( b, 0,1,2 ) = 1, 3, 0
///   ev->evaluate( c, 0,1,2 ) = 1, 3, 2
/// After adding a to the trie, we get:
///   root: a
/// After adding b to the resulting trie, we get:
///   root: null
///     d_children[0]: a
///     d_children[1]: b
/// After adding c to the resulting trie, we get:
///   root: null
///     d_children[0]: a
///     d_children[1]: null
///       d_children[3]: null
///         d_children[0] : b
///         d_children[2] : c
/// Notice that we need not call ev->evalute( a, 1 ) and ev->evalute( a, 2 ).
#[derive(Default)]
pub struct LazyTrie {
    /// the data at this node, which may be partially evaluated
    pub d_lazy_child: Node,
    /// the children of this node
    pub d_children: BTreeMap<Node, LazyTrie>,
}

impl LazyTrie {
    /// clear the trie
    pub fn clear(&mut self) {
        self.d_children.clear();
    }

    /// add n to the trie
    ///
    /// This function returns a node that is mapped to the same node in the trie
    /// if one exists, or n otherwise.
    ///
    /// ev is an evaluator which determines where n is placed in the trie
    /// index is the depth of this node
    /// ntotal is the maximal depth of the trie
    /// forceKeep is whether we wish to force that n is chosen as a representative
    pub fn add(
        &mut self,
        n: &Node,
        ev: &dyn LazyTrieEvaluator,
        mut index: u32,
        ntotal: u32,
        forceKeep: bool,
    ) -> Node {
        let mut lt: &mut LazyTrie = self;
        loop {
            if index == ntotal {
                // lazy child holds the leaf data
                if lt.d_lazy_child.isNull() || forceKeep {
                    lt.d_lazy_child = n.clone();
                }
                return lt.d_lazy_child.clone();
            }
            if lt.d_children.is_empty() {
                if lt.d_lazy_child.isNull() {
                    // no one has been here, we are done
                    lt.d_lazy_child = n.clone();
                    return lt.d_lazy_child.clone();
                }
                // evaluate the lazy child
                let e_lc = ev.evaluate(&lt.d_lazy_child, index);
                // store at next level
                let lc = lt.d_lazy_child.clone();
                lt.d_children.entry(e_lc).or_default().d_lazy_child = lc;
                // replace
                lt.d_lazy_child = Node::null();
            }
            // recurse
            let e = ev.evaluate(n, index);
            lt = lt.d_children.entry(e).or_default();
            index += 1;
        }
    }
}

/// eikon: `std::pair<unsigned, LazyTrie*>`, whose pointer is only compared,
/// as a key, and never dereferenced.
pub type IndTriePair = (u32, *const LazyTrie);

/// Lazy trie with multiple elements per leaf
///
/// As the above trie, but allows multiple elements per leaf. This is done by
/// keeping classes of elements associated with each element kept in a leaf,
/// which is denoted the representative of the class associated with that leaf.
///
/// Another feature of this data structure is to allow the insertion of new
/// classifiers besides that of data.
#[derive(Default)]
pub struct LazyTrieMulti {
    /// maps representatives to their classes
    ///
    /// the equivalence relation is defined in terms of the tuple of evaluations
    /// under the current classifiers. For example if we currently have three
    /// classifiers and four elements -- a,b,c,d -- have been inserted into the
    /// trie such that their evaluation on the classifiers are:
    ///
    /// a -> (0, 0, 0)
    /// b -> (1, 3, 0)
    /// c -> (1, 3, 0)
    /// d -> (1, 3, 0)
    ///
    /// then a is the representative of the class {a}, while b of the class {b,c,d}
    pub d_rep_to_class: BTreeMap<Node, Vec<Node>>,
    /// A regular lazy trie
    pub d_trie: LazyTrie,
}

impl LazyTrieMulti {
    /// adds a new classifier to the trie
    ///
    /// When a new classifier is added a new level is added to each leaf that has
    /// data and the class associated with the element is the leaf is separated
    /// according to the new classifier.
    ///
    /// For example in the following trie with three classifiers:
    ///
    ///   root: null
    ///     d_children[0]: a -> {a}
    ///     d_children[1]: null
    ///       d_children[3]: null
    ///         d_children[0] : b -> {b, c, d}
    ///
    /// to which we add a fourth classifier C such that C(b) = 0, C(c) = 1, C(d) =
    /// 1 we have the resulting trie:
    ///
    ///   root: null
    ///     d_children[0]: a -> {a}
    ///     d_children[1]: null
    ///       d_children[3]: null
    ///         d_children[0] : null
    ///           d_children[0] : b -> {b}
    ///           d_children[1] : c -> {c, d}
    ///
    /// ntotal is the number of classifiers before the addition of the new one. In
    /// the above example it would be 3.
    pub fn addClassifier(&mut self, ev: &dyn LazyTrieEvaluator, ntotal: u32) {
        Self::addClassifierAt(&mut self.d_rep_to_class, &mut self.d_trie, 0, ev, ntotal);
    }

    /// eikon: the body of cvc5's loop over its stack of (depth, trie) pairs,
    /// for the trie at depth index; it recurses where cvc5 pushes the
    /// children, last child first, as cvc5 pops them.
    fn addClassifierAt(
        rep_to_class: &mut BTreeMap<Node, Vec<Node>>,
        trie: &mut LazyTrie,
        index: u32,
        ev: &dyn LazyTrieEvaluator,
        ntotal: u32,
    ) {
        // not at (previous) last level, traverse children
        if index < ntotal {
            for child in trie.d_children.values_mut().rev() {
                Self::addClassifierAt(rep_to_class, child, index + 1, ev, ntotal);
            }
            return;
        }
        Assert!(trie.d_children.is_empty());
        // if last level and no element at leaf, ignore
        if trie.d_lazy_child.isNull() {
            return;
        }
        // apply new classifier
        Assert!(rep_to_class.contains_key(&trie.d_lazy_child));
        // make new sepclass of lc a singleton with itself
        let prev_sep_class = rep_to_class.remove(&trie.d_lazy_child).unwrap_or_default();
        // replace
        trie.d_lazy_child = Node::null();
        for n in &prev_sep_class {
            let eval = ev.evaluate(n, index);
            if let Some(child) = trie.d_children.get(&eval) {
                // add n to to map of item in next level
                rep_to_class
                    .entry(child.d_lazy_child.clone())
                    .or_default()
                    .push(n.clone());
                continue;
            }
            // store at next level
            trie.d_children.entry(eval).or_default().d_lazy_child = n.clone();
            // create new map
            Assert!(!rep_to_class.contains_key(n));
            rep_to_class.insert(n.clone(), vec![n.clone()]);
        }
    }

    /// adds an element to the trie
    ///
    /// If f ends it in a leaf that already contains an element, it is added to the
    /// class of that element. Otherwise it becomes the representative of the class
    /// containing only itself.
    pub fn add(&mut self, f: &Node, ev: &dyn LazyTrieEvaluator, ntotal: u32) -> Node {
        let res = self.d_trie.add(f, ev, 0, ntotal, false);
        // f was added to the separation class with representative res
        if res != *f {
            Assert!(self.d_rep_to_class.get(&res).is_some_and(|c| !c.is_empty()));
            self.d_rep_to_class
                .entry(res.clone())
                .or_default()
                .push(f.clone());
            return res;
        }
        // f is the representatitve of a singleton seperation class
        Assert!(!self.d_rep_to_class.contains_key(&res));
        self.d_rep_to_class.insert(res.clone(), vec![f.clone()]);
        res
    }

    /// clear the trie
    pub fn clear(&mut self) {
        self.d_trie.clear();
        self.d_rep_to_class.clear();
    }
}
