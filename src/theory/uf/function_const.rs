//! Port of src/theory/uf/function_const.{h,cpp}.
//!
//! Conversion between lambda and array constants.
//!
//! Not yet ported: all but `getArrayTypeForFunctionType`, which the function
//! enumerator uses. The rest converts terms, and waits for the rewriter and
//! the bound variable manager.

use crate::Assert;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

/// Conversion between lambda and array constants
pub struct FunctionConst;

impl FunctionConst {
    /// Get array type for function type
    ///
    /// This returns the array type of terms returned by
    /// getArrayRepresentationForLambda( t ), where t.getType()=ftn.
    pub fn getArrayTypeForFunctionType(ftn: &TypeNode) -> TypeNode {
        Assert!(ftn.isFunction());
        // construct the curried array type
        let nchildren = ftn.getNumChildren();
        let mut ret = ftn.index(nchildren - 1);
        for i in 0..nchildren - 1 {
            let ii = nchildren - i - 2;
            ret = NodeManager::mkArrayType(&ftn.index(ii), &ret);
        }
        ret
    }
}
