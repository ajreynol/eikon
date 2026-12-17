//! Port of src/expr/normalize_sort_converter.{h,cpp}.

use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::util::hash::HashMap;
use crate::{NodeManager, TypeNode};

/// Replace uninterpreted sorts throughout a type, including function types.
pub struct NormalizeSortNodeConverter {
    base: NodeConverter_data,
    d_normalizedSorts: HashMap<TypeNode, TypeNode>,
}

impl NormalizeSortNodeConverter {
    pub fn new(normalizedSorts: HashMap<TypeNode, TypeNode>, nm: &NodeManager) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
            d_normalizedSorts: normalizedSorts,
        }
    }
}

impl NodeConverter for NormalizeSortNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }

    fn postConvertType(&self, tn: &TypeNode) -> TypeNode {
        self.d_normalizedSorts.get(tn).unwrap_or(tn).clone()
    }
}
