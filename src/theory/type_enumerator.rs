//! Port of src/theory/type_enumerator.h, and of
//! src/theory/type_enumerator_template.cpp, which mktheorytraits.py fills
//! from the kinds files: the generated `TypeEnumerator::mkTypeEnumerator` is
//! included at the end of this file.
//!
//! Enumerators for types.
//!
//! eikon: the classes follow docs/porting.md, "Inheritance and virtual
//! methods". `TypeEnumeratorInterface` is a trait, whose data member is in
//! `TypeEnumeratorInterface_data`, which each enumerator holds as its field
//! `base`. `TypeEnumeratorBase<T>` only implements `clone()` for each `T`, by
//! `T`'s copy constructor, so it is a trait with a blanket implementation for
//! every enumerator that is `Clone`; an enumerator whose copy constructor
//! cvc5 writes out implements `Clone` as that constructor does. `operator*`
//! is `star` and `operator++` is `inc`, which returns the enumerator as a
//! `&mut dyn TypeEnumeratorInterface` where cvc5's overrides return their own
//! class. `TypeEnumeratorProperties*`, which the enumerators keep but do not
//! own, is an `Option<Rc<TypeEnumeratorProperties>>`, and its fields that
//! cvc5's model builder sets after lending it are in a `Cell` and a
//! `RefCell`.
//!
//! Not ported: `TypeEnumeratorProperties::getFixedCardinality`, which cvc5
//! never calls; the constructor `TypeEnumerator(TypeEnumeratorInterface*)`,
//! which cvc5 calls only for the child enumerators of codatatypes, which
//! safe mode excludes (src/theory/datatypes/type_enumerator.rs); and
//! `TypeEnumerator::operator=`, which cvc5 never calls.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

#[cfg(feature = "assertions")]
use crate::Assert;
use crate::base::exception::Exception;
#[cfg(feature = "assertions")]
use crate::base::exception::{catch, rethrow};
use crate::exception_class;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::util::integer::Integer;

#[derive(Clone, Debug)]
pub struct NoMoreValuesException {
    pub(crate) base: Exception,
}

exception_class!(NoMoreValuesException: Exception, base);

impl NoMoreValuesException {
    pub fn new(n: &TypeNode) -> NoMoreValuesException {
        NoMoreValuesException {
            base: Exception::new(format!("No more values for type `{}'", n.toString())),
        }
    }
}

/// eikon: the data members of `TypeEnumeratorInterface`, which each
/// enumerator holds as its field `base`; `TypeEnumeratorInterface(type)` is
/// `TypeEnumeratorInterface_data::new(type)`.
#[derive(Clone)]
pub struct TypeEnumeratorInterface_data {
    d_type: TypeNode,
}

impl TypeEnumeratorInterface_data {
    pub fn new(r#type: &TypeNode) -> TypeEnumeratorInterface_data {
        TypeEnumeratorInterface_data {
            d_type: r#type.clone(),
        }
    }
}

pub trait TypeEnumeratorInterface: TypeEnumeratorBase {
    /// eikon: the enumerator's `base`, for the methods below.
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data;

    /// Is this enumerator out of constants to enumerate?
    fn isFinished(&mut self) -> bool;

    /// Get the current constant of this type.
    ///
    /// @throws NoMoreValuesException if no such constant exists.
    fn star(&mut self) -> Node;

    /// Increment the pointer to the next available constant.
    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface;

    // eikon: `clone()`, pure virtual here in cvc5, is in TypeEnumeratorBase,
    // which implements it.

    /// Get the type from which we're enumerating constants.
    fn getType(&self) -> TypeNode {
        self.TypeEnumeratorInterface_data().d_type.clone()
    }
}

/// This class stores particular information that is relevant to type
/// enumeration. For finite model finding, we set d_fixed_usort=true, and store
/// the finite cardinality bounds for each uninterpreted sort encountered in the
/// model. For strings, we store the cardinality for the alphabet that we are
/// assuming.
pub struct TypeEnumeratorProperties {
    pub d_fixed_usort_card: Cell<bool>,
    pub d_fixed_card: RefCell<BTreeMap<TypeNode, Integer>>,
    /// The cardinality of the alphabet
    d_stringAlphaCard: u32,
}

impl TypeEnumeratorProperties {
    pub fn new(fixUSortCard: bool, strAlphaCard: u32) -> TypeEnumeratorProperties {
        TypeEnumeratorProperties {
            d_fixed_usort_card: Cell::new(fixUSortCard),
            d_fixed_card: RefCell::new(BTreeMap::new()),
            d_stringAlphaCard: strAlphaCard,
        }
    }
    /// Get the alphabet for strings
    pub fn getStringsAlphabetCard(&self) -> u32 {
        self.d_stringAlphaCard
    }
}

/// `template <class T> class TypeEnumeratorBase`: what it adds to
/// `TypeEnumeratorInterface`, the `clone()` of each enumerator `T`.
pub trait TypeEnumeratorBase {
    /// Clone this enumerator.
    fn clone(&self) -> Box<dyn TypeEnumeratorInterface>;
}

impl<T: TypeEnumeratorInterface + Clone + 'static> TypeEnumeratorBase for T {
    fn clone(&self) -> Box<dyn TypeEnumeratorInterface> {
        Box::new(Clone::clone(self))
    }
}

/// Type enumerator class.
/// Enumerates values for a type.
/// Its constructor takes the type to enumerate and a pointer to a
/// TypeEnumeratorProperties class, which this type enumerator does not own.
pub struct TypeEnumerator {
    d_te: Box<dyn TypeEnumeratorInterface>,
}

impl TypeEnumerator {
    // `mkTypeEnumerator` is generated (below).

    pub fn new(r#type: &TypeNode, tep: Option<&Rc<TypeEnumeratorProperties>>) -> TypeEnumerator {
        TypeEnumerator {
            d_te: TypeEnumerator::mkTypeEnumerator(r#type, tep),
        }
    }

    // eikon: with assertions, cvc5 checks here that `operator*` throws
    // `NoMoreValuesException` exactly when the enumerator is finished, by
    // calling it, but not when the compiler is clang
    // (`!defined(__clang__)`); and in `star` the converse, but not when it is
    // Apple's clang (`!(defined(__APPLE__) && defined(__clang__))`), to avoid
    // a bug of clang 3.0. The check here is not free of effects: `operator*`
    // makes the next value of an enumerator that its owner only increments
    // and asks whether it is finished (as the array enumerator does its
    // constituents'), so a build with it numbers nodes differently
    // (docs/cvc5-changes.md, "TypeEnumerator's checks create nodes, on some
    // compilers"). eikon does not copy the bug: it leaves this check out, and
    // makes the one in `star`, which has no such effect, with the
    // `assertions` feature on any compiler.
    pub fn isFinished(&mut self) -> bool {
        self.d_te.isFinished()
    }

    pub fn star(&mut self) -> Node {
        #[cfg(feature = "assertions")]
        {
            match catch(|| self.d_te.star()) {
                Ok(n) => {
                    Assert!(
                        n.isConst(),
                        "Term {} from type enumerator is not constant",
                        n.toString()
                    );
                    Assert!(!self.isFinished());
                    n
                }
                Err(e) => {
                    if e.is::<NoMoreValuesException>() {
                        Assert!(self.isFinished());
                    }
                    rethrow(e)
                }
            }
        }
        #[cfg(not(feature = "assertions"))]
        {
            self.d_te.star()
        }
    }

    pub fn inc(&mut self) -> &mut TypeEnumerator {
        self.d_te.inc();
        self
    }

    pub fn inc_post(&mut self) -> TypeEnumerator {
        let te = Clone::clone(self);
        self.d_te.inc();
        te
    }

    pub fn getType(&self) -> TypeNode {
        self.d_te.getType()
    }
}

impl Clone for TypeEnumerator {
    fn clone(&self) -> TypeEnumerator {
        TypeEnumerator {
            d_te: TypeEnumeratorBase::clone(&*self.d_te),
        }
    }
}

include!(concat!(env!("OUT_DIR"), "/src/theory/type_enumerator.rs"));
