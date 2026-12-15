//! Port of src/proof/eo/eo_dependent_type_converter.{h,cpp}.
//!
//! Utility for converting approximate types to dependent types in Eunoia.
//!
//! eikon: without the names of the floating-point, finite field and bag
//! types, which safe mode excludes (docs/porting.md, "Safe mode decides the
//! scope"); an abstract type of those kinds cannot be made.

use std::collections::BTreeMap;

use crate::expr::kind::kindToString;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::proof::eo::eo_node_converter::BaseEoNodeConverter;
use crate::{Kind, Unhandled};

/// Converts an (approximate) type into a dependent one.
///
/// This is used for printing RARE rules in Eunoia. For example, the RARE
/// rule:
///
/// (define-cond-rule bv-extract-concat-1
///   ((x ?BitVec) (xs ?BitVec :list) (y ?BitVec) (i Int) (j Int))
///   (<= j (@bvsize x))
///   (extract j i (concat xs y x))
///   (extract j i x))
///
/// becomes the Eunoia rule:
///
/// (declare-rule bv-extract-concat-1
///   ((@n0 Int) (@n1 Int) (@n2 Int) (x (BitVec @n0)) (xs (BitVec @n1) :list)
///    (y (BitVec @n2)) (i Int) (j Int))
///  :premises ((= (<= j (@bvsize x)) true))
///  :args (x xs y i j)
///  :conclusion (= (extract j i (concat xs y x)) (extract j i x))
/// )
///
/// This converter is responsible for converting an approximate type into a
/// Node that is printed as the equivalent dependent type. For example, given
/// ?BitVec as input, it returns a node that prints as (BitVec @n0) where @n0
/// is a free parameter introduced in the conversion. Each free parameter
/// introduced in this way is unique.
///
/// Examples:
///    ?BitVec --> (BitVec @n0) where @n0 is an integer variable.
///    (Array ? ?) ---> (Array @T0 @T1) where @T0, @T1 are type variables
///    (Set (Set ?)) ---> (Set (Set @T0))
///    ?Tuple --> @T0, where note tuples do not have fixed arity so they are
///               approximated as a type variable.
///
/// Note that approximate functions and approximate tuples are the only two
/// types that are not converted precisely in this translation.
pub struct EoDependentTypeConverter<'a> {
    /// Pointer to node manager
    d_nm: &'a NodeManager,
    /// The parent converter, used for getting internal symbols and utilities
    d_tproc: &'a dyn BaseEoNodeConverter,
    /// The free parameters introduced by this pass
    d_params: Vec<Node>,
    /// Counters for allocating unique types and integers
    d_typeCounter: usize,
    d_intCounter: usize,
    /// The type of Eunoia sorts, which can appear in terms
    d_sortType: TypeNode,
    /// Kind to name
    d_kindToName: BTreeMap<Kind, &'static str>,
}

impl<'a> EoDependentTypeConverter<'a> {
    pub fn new(nm: &'a NodeManager, tproc: &'a dyn BaseEoNodeConverter) -> Self {
        let mut d_kindToName = BTreeMap::new();
        d_kindToName.insert(Kind::ARRAY_TYPE, "Array");
        d_kindToName.insert(Kind::BITVECTOR_TYPE, "BitVec");
        d_kindToName.insert(Kind::SET_TYPE, "Set");
        d_kindToName.insert(Kind::SEQUENCE_TYPE, "Seq");
        Self {
            d_nm: nm,
            d_tproc: tproc,
            d_params: Vec::new(),
            d_typeCounter: 0,
            d_intCounter: 0,
            d_sortType: nm.mkSort_name("Type", None),
            d_kindToName,
        }
    }

    /// The name of kind k, or the empty name where cvc5's map has none (its
    /// `operator[]` inserts an empty string).
    fn kindToName(&self, k: Kind) -> &'static str {
        self.d_kindToName.get(&k).copied().unwrap_or("")
    }

    /// Convert the approximate type tn to a node that prints the dependent
    /// type that is equivalent to tn, possibly with free parameters.
    /// @param tn The type to convert.
    /// @return The node that prints the dependent type equivalent to tn.
    pub fn process(&mut self, tn: &TypeNode) -> Node {
        // if abstract
        if tn.isAbstract() {
            let ak = tn.getAbstractedKind();
            match ak {
                Kind::ABSTRACT_TYPE | Kind::FUNCTION_TYPE | Kind::TUPLE_TYPE => {
                    // Note that we don't have a way to convert function or
                    // tuples here, since they don't have a fixed arity.
                    // Hence, they are approximated by a type variable.
                    let name = format!("@T{}", self.d_typeCounter);
                    self.d_typeCounter += 1;
                    let n = self.d_tproc.mkInternalSymbol(&name, &self.d_sortType, None);
                    self.d_params.push(n.clone());
                    return n;
                }
                Kind::BITVECTOR_TYPE => {
                    let name = format!("@n{}", self.d_intCounter);
                    self.d_intCounter += 1;
                    let n = self
                        .d_tproc
                        .mkInternalSymbol(&name, &self.d_nm.integerType(), None);
                    self.d_params.push(n.clone());
                    return self.d_tproc.mkInternalApp(
                        self.kindToName(ak),
                        &[n],
                        &self.d_sortType,
                        None,
                    );
                }
                _ => Unhandled!("Cannot process abstract type kind {}", kindToString(ak)),
            }
        }
        if tn.getNumChildren() == 0 {
            return self
                .d_tproc
                .mkInternalSymbol(&tn.toString(), &self.d_sortType, None);
        }
        // get the arguments
        let asNode: Vec<Node> = (0..tn.getNumChildren())
            .map(|i| self.process(&tn.index(i)))
            .collect();
        self.d_tproc.mkInternalApp(
            self.kindToName(tn.getKind()),
            &asNode,
            &self.d_sortType,
            None,
        )
    }

    /// @return The free parameters introduced by calls to the above.
    pub fn getFreeParameters(&self) -> &[Node] {
        &self.d_params
    }
}
