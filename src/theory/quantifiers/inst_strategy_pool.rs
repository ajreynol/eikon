//! Port of src/theory/quantifiers/inst_strategy_pool.{h,cpp}.
//!
//! Pool-based instantiation strategy
//!
//! Not yet ported: the class itself, a `QuantifiersModule`, with its
//! constructor, `presolve`, `needsCheck`, `reset_round`,
//! `registerQuantifier`, `checkOwnership`, `check`, `identify`, `process`,
//! `processTuple` and `d_userPools`. Only its static methods
//! `hasProductSemantics` and `hasTupleSemantics` are, which the type rule of
//! quantified formulas (theory_quantifiers_type_rules) calls; until the
//! class is, `InstStrategyPool` is a unit struct that holds them.

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;

/// Pool-based instantiation. This implements a strategy for instantiating
/// quantifiers based on user-provided pool annotations.
///
/// When check is invoked, this strategy considers each
/// INST_POOL annotation on quantified formulas. For each annotation, it
/// instantiates the associated quantified formula with the Cartesian
/// product of terms currently in the pool, using efficient techniques for
/// enumerating over tuples of terms, as implemented in the term tuple
/// enumerator utilities (see quantifiers/term_tuple_enumerator.h).
pub struct InstStrategyPool;

impl InstStrategyPool {
    /// Has standard product semantics. A pool has product semantics for a
    /// quantified formula forall x : S. F if it specifies a list of sets whose
    /// element types are S.
    pub fn hasProductSemantics(q: &Node, p: &Node) -> bool {
        Assert!(q.getKind() == Kind::EXISTS || q.getKind() == Kind::FORALL);
        Assert!(p.getKind() == Kind::INST_POOL);
        let nchild = p.getNumChildren();
        if nchild != q[0].getNumChildren() {
            return false;
        }
        for i in 0..nchild {
            Assert!(p[i].getType(None).isSet());
            let tn = p[i].getType(None).getSetElementType();
            if tn != q[0][i].getType(None) {
                // the i^th pool in the annotation does not match the i^th variable
                return false;
            }
        }
        true
    }

    /// Has tuple semantics. A pool has tuple semantics for a quantified formula
    /// forall x : S. F if it specifies a set whose elements are (Tuple S).
    pub fn hasTupleSemantics(q: &Node, p: &Node) -> bool {
        Assert!(q.getKind() == Kind::EXISTS || q.getKind() == Kind::FORALL);
        Assert!(p.getKind() == Kind::INST_POOL);
        if p.getNumChildren() != 1 {
            return false;
        }
        Assert!(p[0].getType(None).isSet());
        let ptn = p[0].getType(None).getSetElementType();
        if !ptn.isTuple() {
            return false;
        }
        let targs: Vec<TypeNode> = ptn.getTupleTypes();
        let nchild = targs.len();
        if nchild != q[0].getNumChildren() {
            return false;
        }
        for i in 0..nchild {
            if targs[i] != q[0][i].getType(None) {
                // the i^th component type of the pool in the annotation does not
                // match the i^th variable
                return false;
            }
        }
        true
    }
}
