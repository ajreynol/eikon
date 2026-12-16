//! Port of src/theory/strings/model_cons.h.
//!
//! Base class for strings model construction.
//!
//! ModelCons declares pure virtual methods only, so it is a trait; its base
//! EnvObj is held by the class that implements it (docs/porting.md,
//! "Inheritance and virtual methods").

use std::collections::{BTreeMap, BTreeSet};

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::theory_model::TheoryModel;
use crate::util::hash::HashSet;

/// The base class for strings model construction. This is used by
/// TheoryStrings during collectModeValues for specifying how to construct
/// model values for string-like terms.
pub trait ModelCons {
    /// Get string representatives from relevant term set.
    ///
    /// Based on the current set of relevant terms in termSet, this gets all
    /// representatives of string-like type to be used for model construction,
    /// and groups them by type.
    ///
    /// @param termSet The relevant term set
    /// @param repTypes The set of types of terms in the domain of repSet
    /// @param repSet Map from types to the representatives of that type
    /// @param auxEq A list of equalities to assert directly to the model, e.g.
    /// if some term was equated to another.
    fn getStringRepresentativesFrom(
        &self,
        termSet: &BTreeSet<Node>,
        repTypes: &mut HashSet<TypeNode>,
        repSet: &mut BTreeMap<TypeNode, HashSet<Node>>,
        auxEq: &mut Vec<Node>,
    );

    /// Separate by length.
    ///
    /// Separate the string representatives in argument n into a partition
    /// cols whose collections have equal length. The i^th vector in cols has
    /// length lts[i] for all elements in col.
    ///
    /// Must assign lts to *concrete* lengths.
    ///
    /// @param m Pointer to the theory model.
    /// @param n The list of string terms.
    /// @param cols Populated as a partition of n based on their lengths.
    /// @param lts The list of lengths for each set in the parition cols.
    fn separateByLength(
        &self,
        m: &dyn TheoryModel,
        n: &[Node],
        cols: &mut Vec<Vec<Node>>,
        lts: &mut Vec<Node>,
    );

    /// Get the normal form for n. If the returned vector has length > 1, then
    /// the model value for (all variables in) the equivalence class of n will
    /// be assigned to the model value based on this list. If the returned
    /// vector has length 0, the equivalence class will be assigned the empty
    /// string. If the returned vector has size 1 and contains a constant, the
    /// equivalence class will be assigned that constant. Otherwise, the
    /// equivalence class will be assigned an arbitrary value whose length was
    /// determined by a call to separateByLength.
    fn getNormalForm(&self, n: &Node) -> Vec<Node>;
}
