//! Port of src/expr/sygus_term_enumerator.{h,cpp}.
//!
//! sygus_term_enumerator
//!
//! eikon: `SygusTermEnumeratorCallback` declares a pure virtual method, so it
//! is a trait (docs/porting.md, "Inheritance and virtual methods"), and its
//! `addTerm` takes `&self`. The enumerator does not own the callback it is
//! given, so it is passed as an `Rc` and kept by a `Weak` (docs/porting.md,
//! "Mutual references"). The internal `SygusEnumerator`, which its own term
//! enumerators point back to, is in an `Rc`. Default arguments are `Option`s.

use std::rc::Rc;

use crate::Warning;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::quantifiers::sygus::enum_val_generator::EnumValGenerator;
use crate::theory::quantifiers::sygus::sygus_enumerator::SygusEnumerator;
use crate::util::hash::HashSet;

/// A virtual callback for whether to consider terms in an enumeration.
pub trait SygusTermEnumeratorCallback {
    /// Add term, return true if the term should be considered in the
    /// enumeration. Notice that returning false indicates that n should not be
    /// considered as a subterm of any other term in the enumeration.
    ///
    /// @param n The SyGuS term, which is a deep embedding of the next term to
    /// enumerate.
    /// @param bterms The (rewritten, builtin) terms we have already enumerated
    /// @return true if n should be considered in the enumeration.
    fn addTerm(&self, n: &Node, bterms: &mut HashSet<Node>) -> bool;
}

/// SygusTermEnumerator
///
/// This class is used for enumerating all terms of a sygus datatype type. At
/// a high level, it is used as an alternative approach to sygus datatypes
/// solver as a candidate generator in a synthesis loop. It filters terms
/// based on redundancy criteria, for instance, it does not generate two terms
/// that can be shown to be equivalent via rewriting. It enumerates terms
/// whose deep embedding is considered in order of sygus term size
/// (TermDb::getSygusTermSize).
///
/// It also can be configured to enumerate sygus terms with free variables,
/// (as opposed to variables bound in the formal arguments list of the
/// function-to-synthesize), where each free variable appears in exactly one
/// subterm. For grammar:
///   S -> 0 | 1 | x | S+S
/// this enumerator will generate the stream:
///   z1, 0, 1, x, z1+z2, z1+1, 1+1 ...
/// and so on, where z1 and z2 are variables of type Int. We call
/// these "shapes". This feature can be enabled by setting enumShapes to true
/// in the constructor below.
///
/// In detail to generate all terms in a grammar:
///
///   SygusTermEnumerator enum(...);
///   std::vector<Node> terms;
///   do
///   {
///     terms.push_back(enum.getCurrent());
///   } while (enum.increment());
pub struct SygusTermEnumerator {
    /// The internal implementation
    d_internal: Rc<SygusEnumerator>,
    /// The enumerator, a dummy skolem passed to the above class
    // eikon: kept, as in cvc5, for as long as the enumerator; nothing reads it.
    #[allow(dead_code)]
    d_enum: Node,
}

impl SygusTermEnumerator {
    /// @param env Reference to the environment
    /// @param tn The sygus datatype that encodes the grammar
    /// @param sec Pointer to an (optional) callback, required e.g. if we wish
    /// to do conjecture-specific symmetry breaking
    /// @param enumShapes If true, this enumerator will generate terms having
    /// any number of free variables
    /// @param enumAnyConstHoles If true, this enumerator will generate terms
    /// where free variables are the arguments to any-constant constructors.
    /// @param numConstants The number of interpreted constants to consider for
    /// each size in any-constant constructors.
    pub fn new(
        env: &Rc<Env>,
        tn: &TypeNode,
        sec: Option<&Rc<dyn SygusTermEnumeratorCallback>>,
        enumShapes: Option<bool>,
        enumAnyConstHoles: Option<bool>,
        numConstants: Option<usize>,
    ) -> Self {
        let d_internal = SygusEnumerator::new(
            env,
            None,
            sec,
            None,
            Some(enumShapes.unwrap_or(false)),
            Some(enumAnyConstHoles.unwrap_or(false)),
            Some(numConstants.unwrap_or(5)),
        );
        // Ensure we have computed the expanded definition form of all
        // operators in grammar, which is important if the grammar involves
        // terms that have user definitions in env.
        dt_sygus_utils::computeExpandedDefinitionForms(env, tn);
        let d_enum = NodeManager::mkDummySkolem("enum", tn, None);
        d_internal.initialize(&d_enum);
        let ret = SygusTermEnumerator { d_internal, d_enum };
        // ensure current is non-null
        if ret.d_internal.getCurrent().isNull() && !ret.increment() {
            Warning!(
                "Could not initialize enumeration for ",
                tn,
                ", no values found"
            );
        }
        ret
    }

    /// Increment. If true, we ensure that getCurrent() is non-null. If false,
    /// there are no more terms in the enumeration.
    pub fn increment(&self) -> bool {
        while self.d_internal.increment() {
            if !self.d_internal.getCurrent().isNull() {
                return true;
            }
        }
        false
    }

    /// Increment partial. Same as above but does not guarantee that
    /// getCurrent is non-null. This method can be used if the user wants the
    /// enumerator to not put too much effort into trying to enumerate the next
    /// value.
    pub fn incrementPartial(&self) -> bool {
        self.d_internal.increment()
    }

    /// Get the current term generated by this class. This can be non-null
    /// prior to the first call to increment.
    ///
    /// In particular, this returns the builtin equivalent of the current sygus
    /// datatype term that was enumerated.
    pub fn getCurrent(&self) -> Node {
        let c = self.d_internal.getCurrent();
        if c.isNull() {
            return c;
        }
        dt_sygus_utils::sygusToBuiltin(&c, None)
    }
}
