//! Port of src/theory/rep_set.{h,cpp}. No tracing.
//!
//! eikon leaves out `toStream`, which nothing calls (docs/cvc5-changes.md,
//! "Code that nothing reaches"). Its maps are `BTreeMap`s, which drop their
//! entries in key order where libc++ frees its tree in post-order; their
//! order of destruction has not been audited (docs/porting.md, "Order of
//! destruction").

use std::collections::BTreeMap;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::TypeEnumerator;
use crate::util::hash::HashSet;

/// representative set
///
/// This class contains finite lists of values for types, typically values and
/// types that exist
/// in the equality engine of a model object.  In the following, "representative"
/// means a value that exists in this set.
///
/// This class is used for finite model finding and other exhaustive
/// instantiation-based
/// methods. The class goes beyond just maintaining a list of values that occur
/// in the equality engine in the following ways:
/// (1) It maintains a partial mapping from representatives to a term that has
/// that value in the current
/// model.  This is important because algorithms like the instantiation method in
/// Reynolds et al CADE 2013
/// act on "term models" where domains in models are interpreted as a set of
/// representative terms. Hence,
/// instead of instantiating with e.g. uninterpreted constants u, we instantiate
/// with the corresponding term that is interpreted as u.
/// (2) It is mutable, calls to add(...) and complete(...) may modify this class
/// as necessary, for instance
/// in the case that there are no ground terms of a type that occurs in a
/// quantified formula, or for
/// exhaustive instantiation strategies that enumerate over small interpreted
/// finite types.
#[derive(Default)]
pub struct RepSet {
    /// map from types to the list of representatives
    /// TODO : as part of #1199, encapsulate this
    pub d_type_reps: BTreeMap<TypeNode, Vec<Node>>,
    /// whether the list of representatives for types are complete
    d_type_complete: BTreeMap<TypeNode, bool>,
    /// map from representatives to their index in d_type_reps
    d_tmap: BTreeMap<Node, i32>,
    /// map from values to terms they were assigned for
    d_values_to_terms: BTreeMap<Node, Node>,
}

fn containsStoreAll(n: &Node, cache: &mut HashSet<Node>) -> bool {
    if !cache.contains(n) {
        cache.insert(n.clone());
        if n.getKind() == Kind::STORE_ALL {
            return true;
        } else {
            for i in 0..n.getNumChildren() {
                if containsStoreAll(&Node::from(&n[i]), cache) {
                    return true;
                }
            }
        }
    }
    false
}

impl RepSet {
    pub fn new() -> Self {
        Self::default()
    }

    /// clear the set
    pub fn clear(&mut self) {
        self.d_type_reps.clear();
        self.d_type_complete.clear();
        self.d_tmap.clear();
        self.d_values_to_terms.clear();
    }

    /// does this set have representatives of type tn?
    pub fn hasType(&self, tn: &TypeNode) -> bool {
        self.d_type_reps.contains_key(tn)
    }

    /// does this set have representative n of type tn?
    pub fn hasRep(&self, tn: &TypeNode, n: &Node) -> bool {
        match self.d_type_reps.get(tn) {
            None => false,
            Some(reps) => reps.contains(n),
        }
    }

    /// get the number of representatives for type
    pub fn getNumRepresentatives(&self, tn: &TypeNode) -> usize {
        match self.getTypeRepsOrNull(tn) {
            Some(reps) => reps.len(),
            None => 0,
        }
    }

    /// get representative at index
    pub fn getRepresentative(&self, tn: &TypeNode, i: u32) -> Node {
        let it = self.d_type_reps.get(tn);
        Assert!(it.is_some());
        let reps = it.expect("a representative of a type without any");
        Assert!((i as usize) < reps.len());
        reps[i as usize].clone()
    }

    /// Returns the representatives of a type for a `type_node` if one exists.
    /// Otherwise, returns nullptr.
    pub fn getTypeRepsOrNull(&self, tn: &TypeNode) -> Option<&Vec<Node>> {
        self.d_type_reps.get(tn)
    }

    /// add representative n for type tn, where n has type tn
    pub fn add(&mut self, tn: &TypeNode, n: &Node) {
        // for now, do not add array constants FIXME
        if tn.isArray() {
            let mut cache: HashSet<Node> = HashSet::default();
            if containsStoreAll(n, &mut cache) {
                return;
            }
        }
        Assert!(n.getType(None) == *tn);
        let reps = self.d_type_reps.entry(tn.clone()).or_default();
        self.d_tmap.insert(n.clone(), reps.len() as i32);
        reps.push(n.clone());
    }

    /// returns index in d_type_reps for node n
    pub fn getIndexFor(&self, n: &Node) -> i32 {
        match self.d_tmap.get(n) {
            Some(i) => *i,
            None => -1,
        }
    }

    /// complete the list for type t
    /// Resets d_type_reps[tn] and repopulates by running the type enumerator for
    /// that type exhaustively.
    /// This should only be called for small finite interpreted types.
    pub fn complete(&mut self, t: &TypeNode) -> bool {
        match self.d_type_complete.get(t) {
            None => {
                // remove all previous
                let reps = self.d_type_reps.entry(t.clone()).or_default();
                for r in reps.iter() {
                    self.d_tmap.remove(r);
                }
                reps.clear();
                // now complete the type
                self.d_type_complete.insert(t.clone(), true);
                let mut te = TypeEnumerator::new(t, None);
                while !te.isFinished() {
                    let n = te.star();
                    if !self.d_type_reps.entry(t.clone()).or_default().contains(&n) {
                        self.add(t, &n);
                    }
                    te.inc();
                }
                true
            }
            Some(c) => *c,
        }
    }

    /// get term for representative
    /// Returns a term that is interpreted as representative n in the current
    /// model, null otherwise.
    pub fn getTermForRepresentative(&self, n: &Node) -> Node {
        match self.d_values_to_terms.get(n) {
            Some(t) => t.clone(),
            None => Node::null(),
        }
    }

    /// set term for representative
    /// Called when t is interpreted as value n. Subsequent class to
    /// getTermForRepresentative( n ) will return t.
    pub fn setTermForRepresentative(&mut self, n: &Node, t: &Node) {
        self.d_values_to_terms.insert(n.clone(), t.clone());
    }

    /// get existing domain value, with possible exclusions
    ///   This function returns a term in d_type_reps[tn] but not in exclude
    pub fn getDomainValue(&self, tn: &TypeNode, exclude: &[Node]) -> Node {
        if let Some(reps) = self.d_type_reps.get(tn) {
            // try to find a pre-existing arbitrary element
            for r in reps {
                if !exclude.contains(r) {
                    return r.clone();
                }
            }
        }
        Node::null()
    }
}
