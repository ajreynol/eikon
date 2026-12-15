//! Port of src/theory/quantifiers/fmf/bounded_integers.{h,cpp}.
//!
//! This class manages integer bounds for quantifiers.
//!
//! Not yet ported: all but the two static methods that mark a quantified
//! formula as internal, which strings use, and the attribute that marks the
//! literals of a bound, which the full model checker reads. When it is, a variable bounded by
//! a set membership keeps the set as its range, without `set.card`, which
//! eikon does not have (docs/cvc5-changes.md, "Bounded integers build
//! `set.card` in safe mode").

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::{Kind, attribute};

/// Attribute set to 1 for literals that comprise the bounds of a quantified
/// formula. For example, for:
///   forall x. ( 0 <= x ^ x <= n ) => P( x )
/// the literals 0 <= x and x <= n are marked 1.
pub struct BoundIntLitAttributeId;
attribute!(pub BoundIntLitAttribute = Attribute<BoundIntLitAttributeId, u64>);

pub struct BoundedIntegers;

/// Attribute true for quantifiers that have been internally generated and
/// should be processed with the bounded integers module, e.g. quantified
/// formulas from reductions of string operators.
///
/// Currently, this attribute is used for indicating that E-matching should
/// not be applied, as E-matching should not be applied to quantifiers
/// generated internally.
///
/// This attribute can potentially be generalized to an identifier indicating
/// the internal source of the quantified formula (of which strings reduction
/// is one possibility).
struct BoundedQuantAttributeId;
attribute!(BoundedQuantAttribute = Attribute<BoundedQuantAttributeId, bool>);

/// Mapping to a dummy node for marking an attribute on internal quantified
/// formulas. This ensures that reductions are deterministic.
struct QInternalVarAttributeId;
attribute!(QInternalVarAttribute = Attribute<QInternalVarAttributeId, Node>);

impl BoundedIntegers {
    /// Make internal quantified formula with bound variable list bvl and body.
    /// Internally, we get a node corresponding to marking a quantified formula as
    /// a "bounded quantified formula". This node is provided as the third argument
    /// of the FORALL returned by this method. This ensures that E-matching is not
    /// applied to the quantified formula, and that this module is the one that
    /// handles it.
    pub fn mkBoundedForall(nm: &NodeManager, bvl: &Node, body: &Node) -> Node {
        let qvar = if bvl.hasAttribute(QInternalVarAttribute) {
            bvl.getAttribute(QInternalVarAttribute)
        } else {
            let qvar = nm
                .getSkolemManager()
                .mkDummySkolem("qinternal", &nm.booleanType(), None);
            // this dummy variable marks that the quantified formula is internal
            qvar.setAttribute(BoundedQuantAttribute, true);
            // remember the dummy variable
            bvl.setAttribute(QInternalVarAttribute, qvar.clone());
            qvar
        };
        // make the internal attribute, and put it in a singleton list
        let ip = nm.mkNode(Kind::INST_ATTRIBUTE, &qvar);
        let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, &ip);
        // make the overall formula
        nm.mkNode(Kind::FORALL, (bvl, body, &ipl))
    }

    /// Has this node been marked as an annotation for a bounded quantified
    /// formula? This is true for the annotation in the formula returned by the
    /// above method.
    pub fn isBoundedForallAttribute(var: &Node) -> bool {
        var.getAttribute(BoundedQuantAttribute)
    }
}
