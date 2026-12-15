//! Port of src/theory/quantifiers/quant_rep_bound_ext.{h,cpp}.
//!
//! Quantifiers representative bound utility.
//!
//! eikon: the bound inference and the model are `Weak`s, and the map of
//! fields that the bounded integers module enumerates is in a `RefCell`, as
//! `RepBoundExt`'s methods take `&self`. Left out, as nothing reaches it:
//! `d_instMatch`, which the constructor makes and nothing uses, with the
//! constructor's parameters that only it takes (the environment, the
//! quantifiers state and the quantified formula; docs/cvc5-changes.md,
//! "Code that nothing reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::first_order_model::FirstOrderModel;
use crate::theory::quantifiers::quant_bound_inference::{BOUND_FINITE, QuantifiersBoundInference};
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::rep_set_iterator::{
    ENUM_CUSTOM, ENUM_INVALID, RepBoundExt, RepSetIterator, RsiEnumType,
};

/// Quantifiers representative bound
///
/// This class is used for computing (finite) bounds for the domain of a
/// quantifier in the context of a RepSetIterator (see theory/rep_set.h)
/// based on modules from the quantifiers engine.
pub struct QRepBoundExt {
    /// Reference to the quantifiers bound inference
    d_qbi: Weak<QuantifiersBoundInference>,
    /// Pointer to the quantifiers model
    d_model: Weak<dyn FirstOrderModel>,
    /// indices that are bound integer enumeration
    d_bound_int: RefCell<BTreeMap<usize, bool>>,
}

impl QRepBoundExt {
    pub fn new(qbi: &Rc<QuantifiersBoundInference>, tr: &TermRegistry) -> Self {
        Self {
            d_qbi: Rc::downgrade(qbi),
            d_model: Rc::downgrade(&tr.getModel()),
            d_bound_int: RefCell::new(BTreeMap::new()),
        }
    }
}

impl RepBoundExt for QRepBoundExt {
    /// set bound
    fn setBound(&self, owner: &Node, i: usize, _elements: &mut Vec<Node>) -> RsiEnumType {
        // builtin: check if it is bound by bounded integer module
        if owner.getKind() == Kind::FORALL {
            let bvt = self
                .d_qbi
                .get()
                .getBoundVarType(owner, &Node::from(&owner[0][i]));
            if bvt != BOUND_FINITE {
                self.d_bound_int.borrow_mut().insert(i, true);
                return ENUM_CUSTOM;
            }
            // indicates the variable is finitely bound due to
            // the (small) cardinality of its type,
            // will treat in default way
        }
        ENUM_INVALID
    }

    /// reset index
    fn resetIndex(
        &self,
        rsi: &RepSetIterator<'_>,
        owner: &Node,
        i: usize,
        initial: bool,
        elements: &mut Vec<Node>,
    ) -> bool {
        if !self.d_bound_int.borrow().contains_key(&i) {
            // not bound
            return true;
        }
        Assert!(owner.getKind() == Kind::FORALL);
        if !self.d_qbi.get().getBoundElements(
            rsi,
            initial,
            owner,
            &Node::from(&owner[0][i]),
            elements,
        ) {
            return false;
        }
        true
    }

    /// initialize representative set for type
    fn initializeRepresentativesForType(&self, tn: &TypeNode) -> bool {
        self.d_model.get().initializeRepresentativesForType(tn)
    }

    /// get variable order
    fn getVariableOrder(&self, owner: &Node, varOrder: &mut Vec<usize>) -> bool {
        // must set a variable index order based on bounded integers
        if owner.getKind() != Kind::FORALL {
            return false;
        }
        self.d_qbi.get().getBoundVarIndices(owner, varOrder);
        true
    }
}
