//! Port of src/theory/quantifiers/term_enumeration.{h,cpp}.
//!
//! Utilities for term enumeration.
//!
//! The caches, which cvc5 keeps in `unordered_map`s and changes in
//! non-`const` methods, are `HashMap`s behind `RefCell`s; nothing iterates
//! over them. `new` is cvc5's implicit default constructor.

use std::cell::RefCell;
use std::collections::HashMap;

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::TypeEnumerator;

/// Term enumeration
/// This class has utilities for enumerating terms. It stores
/// a cache of terms enumerated per each type.
/// It also has various utility functions regarding type
/// enumeration.
pub struct TermEnumeration {
    /// ground terms enumerated for types
    d_enum_terms: RefCell<HashMap<TypeNode, Vec<Node>>>,
    /// map from type to the index of its type enumerator in d_typ_enum.
    d_typ_enum_map: RefCell<HashMap<TypeNode, usize>>,
    /// type enumerators
    d_typ_enum: RefCell<Vec<TypeEnumerator>>,
}

impl Default for TermEnumeration {
    fn default() -> Self {
        Self::new()
    }
}

impl TermEnumeration {
    pub fn new() -> Self {
        Self {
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
}
