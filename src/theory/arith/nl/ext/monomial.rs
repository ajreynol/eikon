//! Port of src/theory/arith/nl/ext/monomial.{h,cpp}: utilities for
//! monomials.
//!
//! MonomialDb is owned by ExtState and read by every check, so its methods
//! take `&self`, with its maps in `RefCell`s, and its getters return copies
//! rather than references into them (docs/porting.md, "Ownership"). The
//! index (`d_m_index`) is taken out of its cell while a term is added to
//! it, as adding calls back into the database. The local `toString` of
//! `MonomialRelation` is left out, as only tracing uses it, and so is the
//! member `d_one`, which nothing sets or reads (docs/cvc5-changes.md, "Code
//! that nothing reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;

use crate::theory::arith::arith_utilities::safeConstructNaryType;
use crate::theory::arith::nl::nl_lemma_utils::{SortNlModel, SortNonlinearDegree, orderingOf};
use crate::theory::arith::nl::nl_model::NlModel;
use crate::{Assert, Kind, Node, Rational};

pub type NodeMultiset = BTreeMap<Node, u32>;
pub type MonomialExponentMap = BTreeMap<Node, NodeMultiset>;

/// Relationship between a queried monomial and the trie node currently being
/// traversed in MonomialIndex.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum MonomialRelation {
    /// The queried monomial matches the current trie path exactly.
    EQUAL,
    /// The queried monomial is a strict superset of the current trie path.
    SUPERSET,
    /// The queried monomial is a strict subset of the current trie path.
    SUBSET,
    /// The queried monomial can no longer match the current trie path.
    INVALID,
}

// Returns a[key] if key is in a or value otherwise.
pub fn getCountWithDefault(a: &NodeMultiset, key: &Node, value: u32) -> u32 {
    a.get(key).copied().unwrap_or(value)
}

// Given two multisets return the multiset difference a \ b.
pub fn diffMultiset(a: &NodeMultiset, b: &NodeMultiset) -> NodeMultiset {
    let mut difference = NodeMultiset::new();
    for (key, &a_value) in a {
        let b_value = getCountWithDefault(b, key, 0);
        if a_value > b_value {
            difference.insert(key.clone(), a_value - b_value);
        }
    }
    difference
}

// Return a vector containing a[key] repetitions of key in a multiset a.
pub fn ExpandMultiset(a: &NodeMultiset) -> Vec<Node> {
    let mut expansion = Vec::new();
    for (k, &v) in a {
        expansion.extend(std::iter::repeat_n(k.clone(), v as usize));
    }
    expansion
}

/// An index data structure for node multisets (monomials)
#[derive(Default)]
pub struct MonomialIndex {
    /// The children of this node
    d_data: BTreeMap<Node, MonomialIndex>,
    /// The monomials at this node
    d_monos: Vec<Node>,
}

impl MonomialIndex {
    /// Add term to this trie. The argument status indicates what the status
    /// of n is with respect to the current node in the trie.
    pub fn addTerm(
        &mut self,
        n: &Node,
        reps: &[Node],
        nla: &MonomialDb,
        status: Option<MonomialRelation>,
        argIndex: Option<usize>,
    ) {
        let status = status.unwrap_or(MonomialRelation::EQUAL);
        let argIndex = argIndex.unwrap_or(0);
        if status == MonomialRelation::EQUAL {
            if argIndex == reps.len() {
                self.d_monos.push(n.clone());
            } else {
                self.d_data
                    .entry(reps[argIndex].clone())
                    .or_default()
                    .addTerm(n, reps, nla, Some(status), Some(argIndex + 1));
            }
        }
        for (key, child) in self.d_data.iter_mut() {
            if status != MonomialRelation::EQUAL || argIndex == reps.len() || *key != reps[argIndex]
            {
                let childInQuery = reps.contains(key);
                let mut newStatus = status;
                if !childInQuery {
                    newStatus = if status == MonomialRelation::SUPERSET {
                        MonomialRelation::INVALID
                    } else {
                        MonomialRelation::SUBSET
                    };
                } else if status == MonomialRelation::EQUAL {
                    newStatus = MonomialRelation::SUPERSET;
                }
                if newStatus != MonomialRelation::INVALID {
                    child.addTerm(n, reps, nla, Some(newStatus), Some(argIndex));
                }
            }
        }
        // compare for subsets
        for m in &self.d_monos {
            if m != n {
                let mut relation = status;
                if relation == MonomialRelation::EQUAL && argIndex != reps.len() {
                    relation = MonomialRelation::SUPERSET;
                }
                if (relation == MonomialRelation::EQUAL || relation == MonomialRelation::SUPERSET)
                    && nla.isMonomialSubset(m, n)
                {
                    nla.registerMonomialSubset(m, n);
                } else if (relation == MonomialRelation::EQUAL
                    || relation == MonomialRelation::SUBSET)
                    && nla.isMonomialSubset(n, m)
                {
                    nla.registerMonomialSubset(n, m);
                }
            }
        }
    }
}

/// Context-independent database for monomial information
#[derive(Default)]
pub struct MonomialDb {
    /// list of all monomials
    d_monomials: RefCell<Vec<Node>>,
    /// Map from monomials to var^index.
    d_m_exp: RefCell<MonomialExponentMap>,
    /// Mapping from monomials to the list of variables that occur in it. For
    /// example, x*x*y*z -> { x, y, z }.
    d_m_vlist: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// Degree information
    d_m_degree: RefCell<BTreeMap<Node, u32>>,
    /// monomial index, by sorted variables
    d_m_index: RefCell<MonomialIndex>,
    /// containment ordering
    d_m_contain_children: RefCell<BTreeMap<Node, Vec<Node>>>,
    d_m_contain_parent: RefCell<BTreeMap<Node, Vec<Node>>>,
    d_m_contain_mult: RefCell<BTreeMap<Node, BTreeMap<Node, Node>>>,
    d_m_contain_umult: RefCell<BTreeMap<Node, BTreeMap<Node, Node>>>,
}

impl MonomialDb {
    pub fn new() -> Self {
        Self::default()
    }

    /// register monomial
    pub fn registerMonomial(&self, n: &Node) {
        if self.d_monomials.borrow().contains(n) {
            return;
        }
        self.d_monomials.borrow_mut().push(n.clone());
        let k = n.getKind();
        if k == Kind::NONLINEAR_MULT {
            // get exponent count
            let nchild = n.getNumChildren();
            for i in 0..nchild {
                *self
                    .d_m_exp
                    .borrow_mut()
                    .entry(n.clone())
                    .or_default()
                    .entry(Node::from(&n[i]))
                    .or_default() += 1;
                if i == 0 || n[i] != n[i - 1] {
                    self.d_m_vlist
                        .borrow_mut()
                        .entry(n.clone())
                        .or_default()
                        .push(Node::from(&n[i]));
                }
            }
            self.d_m_degree
                .borrow_mut()
                .insert(n.clone(), nchild as u32);
        } else if n.isConst() {
            Assert!(n.getConst::<Rational>().isOne());
            self.d_m_exp
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .clear();
            self.d_m_vlist
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .clear();
            self.d_m_degree.borrow_mut().insert(n.clone(), 0);
        } else {
            Assert!(k != Kind::ADD && k != Kind::MULT);
            self.d_m_exp
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .insert(n.clone(), 1);
            self.d_m_vlist
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .push(n.clone());
            self.d_m_degree.borrow_mut().insert(n.clone(), 1);
        }
        let vlist = {
            let mut vlists = self.d_m_vlist.borrow_mut();
            let vlist = vlists.entry(n.clone()).or_default();
            vlist.sort();
            vlist.clone()
        };
        let mut index = std::mem::take(&mut *self.d_m_index.borrow_mut());
        index.addTerm(n, &vlist, self, None, None);
        *self.d_m_index.borrow_mut() = index;
    }

    /// Register monomial subset. This method is called when we infer that b
    /// is a subset of monomial a, e.g. x*y^2 is a subset of x^3*y^2*z.
    pub fn registerMonomialSubset(&self, a: &Node, b: &Node) {
        Assert!(self.isMonomialSubset(a, b));

        let a_exponent_map = self.getMonomialExponentMap(a);
        let b_exponent_map = self.getMonomialExponentMap(b);

        let diff_children = ExpandMultiset(&diffMultiset(&b_exponent_map, &a_exponent_map));
        Assert!(!diff_children.is_empty());

        self.d_m_contain_parent
            .borrow_mut()
            .entry(a.clone())
            .or_default()
            .push(b.clone());
        self.d_m_contain_children
            .borrow_mut()
            .entry(b.clone())
            .or_default()
            .push(a.clone());

        // currently use real type here
        let tn = a.getNodeManager().realType();
        let mult_term = safeConstructNaryType(&tn, Kind::MULT, &diff_children);
        let nlmult_term = safeConstructNaryType(&tn, Kind::NONLINEAR_MULT, &diff_children);
        self.d_m_contain_mult
            .borrow_mut()
            .entry(a.clone())
            .or_default()
            .insert(b.clone(), mult_term);
        self.d_m_contain_umult
            .borrow_mut()
            .entry(a.clone())
            .or_default()
            .insert(b.clone(), nlmult_term);
    }

    /// returns true if the multiset containing the
    /// factors of monomial a is a subset of the multiset
    /// containing the factors of monomial b.
    pub fn isMonomialSubset(&self, am: &Node, bm: &Node) -> bool {
        let a = self.getMonomialExponentMap(am);
        let b = self.getMonomialExponentMap(bm);
        for (key, &a_value) in &a {
            let b_value = getCountWithDefault(&b, key, 0);
            if a_value > b_value {
                return false;
            }
        }
        true
    }

    /// Returns the NodeMultiset for a registered monomial.
    pub fn getMonomialExponentMap(&self, monomial: &Node) -> NodeMultiset {
        let exp = self.d_m_exp.borrow();
        let it = exp.get(monomial);
        Assert!(it.is_some());
        it.cloned().unwrap_or_default()
    }

    /// Returns the exponent of variable v in the given monomial
    pub fn getExponent(&self, monomial: &Node, v: &Node) -> u32 {
        match self.d_m_exp.borrow().get(monomial) {
            None => 0,
            Some(it) => it.get(v).copied().unwrap_or(0),
        }
    }

    /// Get the list of unique variables is the monomial
    pub fn getVariableList(&self, monomial: &Node) -> Vec<Node> {
        let vlist = self.d_m_vlist.borrow();
        let itvl = vlist.get(monomial);
        Assert!(itvl.is_some());
        itvl.cloned().unwrap_or_default()
    }

    /// Get degree of monomial, e.g. the degree of x^2*y^2 = 4
    pub fn getDegree(&self, monomial: &Node) -> u32 {
        let degree = self.d_m_degree.borrow();
        let it = degree.get(monomial);
        Assert!(it.is_some());
        it.copied().unwrap_or(0)
    }

    /// Sort monomials in ms by their degree
    /// Updates ms so that degree(ms[i]) <= degree(ms[j]) for i <= j.
    pub fn sortByDegree(&self, ms: &mut [Node]) {
        let degree = self.d_m_degree.borrow().clone();
        let snlad = SortNonlinearDegree::new(&degree);
        ms.sort_by(|i, j| orderingOf(|a, b| snlad.call(a, b), i, j));
    }

    /// Sort the variable lists based on model values
    /// This updates the variable lists of monomials in ms based on the
    /// absolute value of their current model values in m.
    /// In other words, for each i, getVariableList(ms[i]) returns
    /// v1, ..., vn where |m(v1)| <= ... <= |m(vn)| after this method is
    /// invoked.
    pub fn sortVariablesByModel(&self, ms: &[Node], m: &NlModel) {
        let mut smv = SortNlModel::new(m);
        smv.d_isConcrete = false;
        smv.d_isAbsolute = true;
        smv.d_reverse_order = true;
        for msc in ms {
            let mut vlist = self
                .d_m_vlist
                .borrow()
                .get(msc)
                .cloned()
                .unwrap_or_default();
            vlist.sort_by(|i, j| orderingOf(|a, b| smv.call(a, b), i, j));
            self.d_m_vlist.borrow_mut().insert(msc.clone(), vlist);
        }
    }

    /// Get monomial contains children map
    /// This maps monomials to other monomials that are contained in them,
    /// e.g. x^2 * y may map to { x, x^2, y } if these three terms exist have
    /// been registered to this class.
    pub fn getContainsChildrenMap(&self) -> BTreeMap<Node, Vec<Node>> {
        self.d_m_contain_children.borrow().clone()
    }

    /// Get monomial contains parent map, reverse of above
    pub fn getContainsParentMap(&self) -> BTreeMap<Node, Vec<Node>> {
        self.d_m_contain_parent.borrow().clone()
    }

    /// Get contains difference. Return the difference of a and b or null if
    /// it does not exist. In other words, this returns a term equivalent to
    /// a/b that does not contain division.
    pub fn getContainsDiff(&self, a: &Node, b: &Node) -> Node {
        match self.d_m_contain_mult.borrow().get(a) {
            None => Node::null(),
            Some(it) => it.get(b).cloned().unwrap_or_else(Node::null),
        }
    }

    /// Get contains difference non-linear. Same as above, but stores terms
    /// of kind NONLINEAR_MULT instead of MULT.
    pub fn getContainsDiffNl(&self, a: &Node, b: &Node) -> Node {
        match self.d_m_contain_umult.borrow().get(a) {
            None => Node::null(),
            Some(it) => it.get(b).cloned().unwrap_or_else(Node::null),
        }
    }

    /// Make monomial remainder factor
    pub fn mkMonomialRemFactor(&self, n: &Node, n_exp_rem: &NodeMultiset) -> Node {
        let mut children: Vec<Node> = Vec::new();
        let exponent_map = self.getMonomialExponentMap(n);
        for (v, &inc) in &exponent_map {
            let count_in_n_exp_rem = getCountWithDefault(n_exp_rem, v, 0);
            Assert!(count_in_n_exp_rem <= inc);
            let inc = inc - count_in_n_exp_rem;
            children.extend(std::iter::repeat_n(v.clone(), inc as usize));
        }
        safeConstructNaryType(&n.getType(None), Kind::MULT, &children)
    }
}
