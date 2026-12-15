//! Port of src/theory/quantifiers/term_enumeration.{h,cpp}.
//!
//! Utilities for term enumeration.
//!
//! The bound inference (`d_qbi`), owned by the quantifiers registry, is a
//! `Weak`. The caches, which cvc5 keeps in `unordered_map`s and changes in
//! non-`const` methods, are `HashMap`s behind `RefCell`s; nothing iterates
//! over them.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Weak;

use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::quant_bound_inference::QuantifiersBoundInference;
use crate::theory::type_enumerator::TypeEnumerator;

/// Term enumeration
/// This class has utilities for enumerating terms. It stores
/// a cache of terms enumerated per each type.
/// It also has various utility functions regarding type
/// enumeration.
pub struct TermEnumeration {
    /// Reference to quantifiers bound inference, which determines when it is
    /// possible to enumerate the entire domain of a type. If this is not
    /// provided, getDomain above always returns false.
    d_qbi: Option<Weak<QuantifiersBoundInference>>,
    /// ground terms enumerated for types
    d_enum_terms: RefCell<HashMap<TypeNode, Vec<Node>>>,
    /// map from type to the index of its type enumerator in d_typ_enum.
    d_typ_enum_map: RefCell<HashMap<TypeNode, usize>>,
    /// type enumerators
    d_typ_enum: RefCell<Vec<TypeEnumerator>>,
}

impl TermEnumeration {
    pub fn new(qbi: Option<&Weak<QuantifiersBoundInference>>) -> Self {
        Self {
            d_qbi: qbi.cloned(),
            d_enum_terms: RefCell::new(HashMap::new()),
            d_typ_enum_map: RefCell::new(HashMap::new()),
            d_typ_enum: RefCell::new(Vec::new()),
        }
    }

    /// get i^th term for type tn
    pub fn getEnumerateTerm(&self, tn: &TypeNode, index: u32) -> Node {
        let index = index as usize;
        let found = self.d_typ_enum_map.borrow().get(tn).copied();
        let teIndex = match found {
            None => {
                let teIndex = self.d_typ_enum.borrow().len();
                self.d_typ_enum_map.borrow_mut().insert(tn.clone(), teIndex);
                self.d_typ_enum
                    .borrow_mut()
                    .push(TypeEnumerator::new(tn, None));
                teIndex
            }
            Some(i) => i,
        };
        let mut enumTerms = self.d_enum_terms.borrow_mut();
        let terms = enumTerms.entry(tn.clone()).or_default();
        let mut typEnum = self.d_typ_enum.borrow_mut();
        while index >= terms.len() {
            if typEnum[teIndex].isFinished() {
                return Node::null();
            }
            terms.push(typEnum[teIndex].star());
            typEnum[teIndex].inc();
        }
        terms[index].clone()
    }

    /// get domain
    /// If tn is a type such that d_qbi.mayComplete(tn) returns true, this
    /// method adds all domain elements of tn to dom and returns true.
    /// Otherwise, this method returns false.
    pub fn getDomain(&self, tn: &TypeNode, dom: &mut Vec<Node>) -> bool {
        match &self.d_qbi {
            Some(qbi) if qbi.get().mayComplete(tn) => {}
            _ => return false,
        }
        let mut counter = 0;
        loop {
            let curre = self.getEnumerateTerm(tn, counter);
            counter += 1;
            if curre.isNull() {
                break;
            }
            dom.push(curre);
        }
        true
    }
}
