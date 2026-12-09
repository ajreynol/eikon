//! Port of src/theory/uf/theory_uf_type_rules.{h,cpp}.
//!
//! Typing and cardinality rules for the theory of UF.
//!
//! eikon: `CVC5_EQUAL(lhs, rhs)` forces C++ to evaluate `lhs` before `rhs`;
//! Rust's `==` evaluates its operands left to right, so it is `lhs == rhs`.

use crate::Assert;
use crate::base::ostream::ostream;
use crate::expr::cardinality_constraint::{CardinalityConstraint, CombinedCardinalityConstraint};
use crate::expr::function_array_const::FunctionArrayConst;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::util::bitvector::IntToBitVector;
use crate::util::cardinality::Cardinality;

/// Type rule for applications of uninterpreted functions, which are associated
/// to types (-> T1 ... Tn T). This ensures the arguments of n have type
/// T1 ... Tn and returns T.
pub struct UfTypeRule;

impl UfTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::APPLY_UF);
        let f = n.getOperator();
        let fType = f.getTypeOrNull(None);
        if !fType.isFunction() {
            // if it is not even maybe a function type
            if !fType.isMaybeKind(Kind::FUNCTION_TYPE) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "operator does not have function type");
                }
                return TypeNode::null();
            }
            // otherwise, application of abstract function is always abstract
            return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
        }
        if fType.getNumChildren() <= n.getNumChildren() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "too many arguments to operator");
            }
            return TypeNode::null();
        }
        if check {
            let argument_it = n.begin();
            let argument_type_it = fType.begin();
            for (argument, argument_type) in argument_it.zip(argument_type_it) {
                let currentArgument = argument.getTypeOrNull(None);
                let currentArgumentType = argument_type.clone();
                if !currentArgument.isComparableTo(&currentArgumentType) {
                    if let Some(errOut) = errOut {
                        crate::stream!(
                            errOut,
                            "argument type is not the type of the function's argument type:\nargument:  ",
                            argument,
                            "\nhas type:  ",
                            argument.getTypeOrNull(None),
                            "\nnot type: ",
                            argument_type,
                            "\nin term : ",
                            n
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        let mut ret = fType.getRangeType();
        // If partially applied, we return the function type. Note we generally
        // never construct APPLY_UF like this; moreover all such APPLY_UF terms are
        // rewritten to HO_APPLY chains.
        if n.getNumChildren() != fType.getNumChildren() - 1 {
            let argTypes: Vec<TypeNode> = fType
                .begin()
                .skip(n.getNumChildren())
                .take(fType.getNumChildren() - 1 - n.getNumChildren())
                .collect();
            ret = nodeManager.mkFunctionType_args(&argTypes, &ret);
        }
        ret
    }
}

/// The type rule for cardinality constraint operators, which is indexed by a
/// type and an integer. Ensures that type is an uninterpreted sort and the
/// integer is positive, and returns the builtin type.
pub struct CardinalityConstraintOpTypeRule;

impl CardinalityConstraintOpTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if check {
            let cc = n.getConst::<CardinalityConstraint>();
            if !cc.getType().isUninterpretedSort() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "cardinality constraint must apply to uninterpreted sort"
                    );
                }
                return TypeNode::null();
            }
            if cc.getUpperBound().sgn() != 1 {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "cardinality constraint must be positive");
                }
                return TypeNode::null();
            }
        }
        nodeManager.builtinOperatorType()
    }
}

/// The type rule for combined cardinality constraint operators, which is indexed
/// by an integer. Ensures that the integer is positive, and returns the builtin
/// type.
pub struct CombinedCardinalityConstraintOpTypeRule;

impl CombinedCardinalityConstraintOpTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if check {
            let cc = n.getConst::<CombinedCardinalityConstraint>();
            if cc.getUpperBound().sgn() != 1 {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "combined cardinality constraint must be positive");
                }
                return TypeNode::null();
            }
        }
        nodeManager.builtinOperatorType()
    }
}

/// Type rule for HO_APPLY terms. Ensures the first argument is a function type
/// (-> T1 ... Tn T), the second argument is T1, and returns (-> T2 ... Tn T) if
/// n > 1 or T otherwise.
pub struct HoApplyTypeRule;

impl HoApplyTypeRule {
    // the typing rule for HO_APPLY terms

    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::HO_APPLY);
        let fType = n[0].getTypeOrNull(None);
        if !fType.isFunction() {
            // if it is not even maybe a function type
            if !fType.isMaybeKind(Kind::FUNCTION_TYPE) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "first argument does not have function type");
                }
                return TypeNode::null();
            }
            // otherwise, application of abstract function is always abstract
            return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
        }
        Assert!(fType.getNumChildren() >= 2);
        if check {
            let aType = n[1].getTypeOrNull(None);
            if !aType.isComparableTo(&fType.index(0)) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "argument does not match function type");
                }
                return TypeNode::null();
            }
        }
        if fType.getNumChildren() == 2 {
            fType.getRangeType()
        } else {
            let mut children: Vec<TypeNode> = Vec::new();
            let mut argument_type_it = fType.begin();
            argument_type_it.next();
            for argument_type in argument_type_it {
                children.push(argument_type);
            }
            nodeManager.mkFunctionType_sorts(&children)
        }
    }
}

/// Type rule for lambdas. Ensures the first argument is a bound varible list
/// (x1 ... xn). Returns the function type (-> T1 ... Tn T) where T1...Tn are
/// the types of x1..xn and T is the type of the second argument.
pub struct LambdaTypeRule;

impl LambdaTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if n[0].getTypeOrNull(None) != nodeManager.boundVarListType() {
            if let Some(errOut) = errOut {
                crate::stream!(
                    errOut,
                    "expected a bound var list for LAMBDA expression, got `",
                    n[0].getTypeOrNull(None),
                    "'"
                );
            }
            return TypeNode::null();
        }
        let mut argTypes: Vec<TypeNode> = Vec::new();
        for i in n[0].begin() {
            argTypes.push(i.getTypeOrNull(None));
        }
        let rangeType = n[1].getTypeOrNull(None);
        nodeManager.mkFunctionType_args(&argTypes, &rangeType)
    }
}

/// Type rule for function array constants. Returns the function type stored
/// in the FUNCTION_ARRAY_CONST payload of the node.
pub struct FunctionArrayConstTypeRule;

impl FunctionArrayConstTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::FUNCTION_ARRAY_CONST);
        let fc = n.getConst::<FunctionArrayConst>();
        fc.getType().clone()
    }
}

pub struct FunctionProperties;

impl FunctionProperties {
    pub fn computeCardinality(r#type: &TypeNode) -> Cardinality {
        // Don't assert this; allow other theories to use this cardinality
        // computation.
        //
        // Assert(type.getKind() == Kind::FUNCTION_TYPE);

        let mut argsCard = Cardinality::new(1);
        // get the largest cardinality of function arguments/return type
        let i_end = r#type.getNumChildren() - 1;
        for i in 0..i_end {
            argsCard *= &r#type.index(i).getCardinality();
        }

        let valueCard: Cardinality = r#type.index(r#type.getNumChildren() - 1).getCardinality();

        valueCard ^ argsCard
    }

    /// Function type is well-founded if its component sorts are
    pub fn isWellFounded(r#type: &TypeNode) -> bool {
        for i in r#type {
            if !i.isWellFounded() {
                return false;
            }
        }
        true
    }
    /// Ground term for function sorts is (lambda x. t) where x is the
    /// canonical variable list for its type and t is the canonical ground term of
    /// its range.
    pub fn mkGroundTerm(r#type: &TypeNode) -> Node {
        let bvl: Node = NodeManager::getBoundVarListForFunctionType(r#type);
        let ret: Node = NodeManager::mkGroundTerm(&r#type.getRangeType());
        bvl.getNodeManager().mkNode(Kind::LAMBDA, (&bvl, &ret))
    }
} /* class FuctionProperties */

/// Returns builtin type
pub struct IntToBitVectorOpTypeRule;

impl IntToBitVectorOpTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::INT_TO_BITVECTOR_OP);
        let bvSize = u32::from(*n.getConst::<IntToBitVector>()) as usize;
        if bvSize == 0 {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expecting bit-width > 0");
            }
            return TypeNode::null();
        }
        nodeManager.builtinOperatorType()
    }
}

/// If n's kind is BITVECTOR_UBV_TO_INT, expects bit-vector argument, returns
/// integer type.
/// If n's kind is INT_TO_BITVECTOR, expects integer argument, returns
/// bit-vector of specified width.
pub struct BitVectorConversionTypeRule;

impl BitVectorConversionTypeRule {
    pub fn preComputeType(nm: &NodeManager, n: &TNode) -> TypeNode {
        if n.getKind() == Kind::INT_TO_BITVECTOR {
            let bvSize = u32::from(*n.getOperator().getConst::<IntToBitVector>()) as usize;
            return nm.mkBitVectorType(bvSize as u32);
        }
        nm.integerType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if n.getKind() == Kind::INT_TO_BITVECTOR {
            let bvSize = u32::from(*n.getOperator().getConst::<IntToBitVector>()) as usize;
            let tn = n[0].getTypeOrNull(None);
            if check && !tn.isInteger() && !tn.isFullyAbstract() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting integer term");
                }
                return TypeNode::null();
            }
            return nodeManager.mkBitVectorType(bvSize as u32);
        }
        Assert!(
            n.getKind() == Kind::BITVECTOR_UBV_TO_INT || n.getKind() == Kind::BITVECTOR_SBV_TO_INT
        );
        if check && !n[0].getTypeOrNull(None).isMaybeKind(Kind::BITVECTOR_TYPE) {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expecting bit-vector term");
            }
            return TypeNode::null();
        }
        nodeManager.integerType()
    }
}

/// Checks that all children of n have the same type and returns the Boolean
/// type.
pub struct DistinctTypeRule;

impl DistinctTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if check {
            let mut child_it = n.begin();
            let mut joinType = child_it.next().unwrap().getTypeOrNull(None);
            for child in child_it {
                let currentType = child.getType(None);
                joinType = joinType.leastUpperBound(&currentType);
                if joinType.isNull() {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "Not all arguments are of the same type");
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.booleanType()
    }
}
