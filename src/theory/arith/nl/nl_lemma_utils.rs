//! Port of src/theory/arith/nl/nl_lemma_utils.{h,cpp}: utilities for
//! processing lemmas from the non-linear solver.
//!
//! `NlLemma` is cvc5's `SimpleTheoryLemma` with two members for the
//! transcendental solver and a `processLemma` that hands the lemma's secant
//! points to it. Here it is `SimpleTheoryLemma` itself: the arithmetic
//! inference manager takes every lemma by copy as a `SimpleTheoryLemma`
//! (`addPendingLemma(const SimpleTheoryLemma&)`), so the override never
//! runs, `d_nlext` is never set, and only the transcendental solver, which
//! safe mode excludes, fills `d_secantPoint` (docs/cvc5-changes.md, "Code
//! that nothing reaches"). The printing of an `NlLemma` is left out, as only
//! tracing uses it.
//!
//! `SortNlModel` and `SortNonlinearDegree` are cvc5's comparison objects;
//! their `operator()` is `call`, and `sortByNlModel` sorts a slice. Both
//! orders break ties by the nodes' order, so the sort's own handling of ties
//! does not show (docs/porting.md, "Sorting leaves ties in their order").

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::theory::arith::nl::nl_model::NlModel;
use crate::theory::theory_inference::SimpleTheoryLemma;
use crate::{Assert, Node};

/// The data structure for a single lemma to process by the non-linear
/// solver, including the lemma itself and whether it should be preprocessed
/// (see OutputChannel::lemma).
pub type NlLemma = SimpleTheoryLemma;

/// The ordering of a slice sort for a comparison `less` that is a strict
/// total order, as `std::sort` takes it.
pub fn orderingOf(less: impl Fn(&Node, &Node) -> bool, i: &Node, j: &Node) -> Ordering {
    if less(i, j) {
        Ordering::Less
    } else if less(j, i) {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// A records a comparison of nodes based on the model values of a
/// non-linear model.
pub struct SortNlModel<'a> {
    /// pointer to the model
    pub d_nlm: &'a NlModel,
    /// are we comparing concrete model values?
    pub d_isConcrete: bool,
    /// are we comparing absolute values?
    pub d_isAbsolute: bool,
    /// are we in reverse order?
    pub d_reverse_order: bool,
}

impl<'a> SortNlModel<'a> {
    pub fn new(nlm: &'a NlModel) -> Self {
        Self {
            d_nlm: nlm,
            d_isConcrete: true,
            d_isAbsolute: false,
            d_reverse_order: false,
        }
    }

    /// the comparison
    pub fn call(&self, i: &Node, j: &Node) -> bool {
        let cv = self
            .d_nlm
            .compare(i, j, self.d_isConcrete, self.d_isAbsolute);
        if cv == 0 {
            return i < j;
        }
        if self.d_reverse_order { cv > 0 } else { cv < 0 }
    }
}

/// Sort the nodes in v by the model values of model.
pub fn sortByNlModel(
    v: &mut [Node],
    model: &NlModel,
    concrete: Option<bool>,
    absolute: Option<bool>,
    reverse: Option<bool>,
) {
    let mut smv = SortNlModel::new(model);
    smv.d_isConcrete = concrete.unwrap_or(true);
    smv.d_isAbsolute = absolute.unwrap_or(false);
    smv.d_reverse_order = reverse.unwrap_or(false);
    v.sort_by(|i, j| orderingOf(|a, b| smv.call(a, b), i, j));
}

pub struct SortNonlinearDegree<'a> {
    /// pointer to the non-linear extension
    pub d_mdegree: &'a BTreeMap<Node, u32>,
}

impl<'a> SortNonlinearDegree<'a> {
    pub fn new(m: &'a BTreeMap<Node, u32>) -> Self {
        Self { d_mdegree: m }
    }

    /// Get the degree of n in d_mdegree
    pub fn getDegree(&self, n: &Node) -> u32 {
        let it = self.d_mdegree.get(n);
        Assert!(it.is_some());
        it.copied().unwrap_or(0)
    }

    /// Sorts by degree of the monomials, where lower degree monomials come
    /// first.
    pub fn call(&self, i: &Node, j: &Node) -> bool {
        let i_count = self.getDegree(i);
        let j_count = self.getDegree(j);
        if i_count == j_count {
            i < j
        } else {
            i_count < j_count
        }
    }
}

/// An argument trie, for computing congruent terms
#[derive(Default)]
pub struct ArgTrie {
    /// children of this node
    pub d_children: BTreeMap<Node, ArgTrie>,
    /// the data of this node
    pub d_data: Node,
}

impl ArgTrie {
    /// Set d as the data on the node whose path is [args], return either d
    /// if that node has no data, or the data that already occurs there.
    pub fn add(&mut self, d: &Node, args: &[Node]) -> Node {
        let mut at = self;
        for a in args {
            at = at.d_children.entry(a.clone()).or_default();
        }
        if at.d_data.isNull() {
            at.d_data = d.clone();
        }
        at.d_data.clone()
    }
}
