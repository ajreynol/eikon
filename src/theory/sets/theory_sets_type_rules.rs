//! Port of src/theory/sets/theory_sets_type_rules.{h,cpp}.
//!
//! Sets theory type rules.
//!
//! Not ported, because safe mode excludes their kinds (docs/porting.md,
//! "Safe mode decides the scope"): the type rules of the extended set
//! operators, `ComplementTypeRule`, `UniverseSetTypeRule` and
//! `ComprehensionTypeRule`; of the set operators that take a function,
//! `SetMapTypeRule`, `SetFilterTypeRule`, `SetAllSomeTypeRule` and
//! `SetFoldTypeRule`, with `checkFunctionTypeFor`, which only they call; and
//! of the relations, `RelBinaryOperatorTypeRule`,
//! `RelationTableJoinTypeRule`, `RelTransposeTypeRule`,
//! `RelTransClosureTypeRule`, `JoinImageTypeRule`, `RelIdenTypeRule`,
//! `RelationGroupTypeRule`, `RelationAggregateTypeRule` and
//! `RelationProjectTypeRule`, with `isMaybeRelation`, which only they call.

use crate::base::ostream::ostream;
use crate::expr::emptyset::EmptySet;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::sets::normal_form::NormalForm;
use crate::util::cardinality::Cardinality;
use crate::{Assert, stream};

/// Type rule for binary operators (set.union, set.inter_min, set.minus) to
/// check if the two arguments are sets of the same sort.
pub struct SetsBinaryOperatorTypeRule;

impl SetsBinaryOperatorTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(
            n.getKind() == Kind::SET_UNION
                || n.getKind() == Kind::SET_INTER
                || n.getKind() == Kind::SET_MINUS
        );
        let setType = n[0].getTypeOrNull(None);
        let secondSetType = n[1].getTypeOrNull(None);
        let retType = setType.leastUpperBound(&secondSetType);
        if check
            && (!setType.isMaybeKind(Kind::SET_TYPE) || !secondSetType.isMaybeKind(Kind::SET_TYPE))
        {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "operator expects a set, argument is not");
            }
            return TypeNode::null();
        }
        if retType.isNull() {
            if let Some(errOut) = errOut {
                crate::stream!(
                    errOut,
                    "Operator ",
                    n.getKind(),
                    " expects two sets of comparable type. Found types '",
                    setType,
                    "' and '",
                    secondSetType,
                    "'."
                );
            }
            return TypeNode::null();
        }
        // we are ?Set if both children are fully abstract
        if retType.isFullyAbstract() {
            return nodeManager.mkAbstractType(Kind::SET_TYPE);
        }
        retType
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, n: &TNode) -> bool {
        // only SET_UNION has a const rule in kinds.
        // SET_INTER and SET_MINUS are not used in the canonical representation
        // of sets and therefore they do not have const rules in kinds
        Assert!(n.getKind() == Kind::SET_UNION);
        NormalForm::checkNormalConstant(n)
    }
}

/// Type rule for binary operator set.subset to check if the two arguments are
/// sets of the same sort.
pub struct SubsetTypeRule;

impl SubsetTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_SUBSET);
        let setType = n[0].getTypeOrNull(None);
        if check {
            let secondSetType = n[1].getTypeOrNull(None);
            if !setType.isMaybeKind(Kind::SET_TYPE) || !secondSetType.isMaybeKind(Kind::SET_TYPE) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "set subset operating on non-set");
                }
                return TypeNode::null();
            }
            if !secondSetType.isComparableTo(&setType) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "set subset operating on sets of incomparable types");
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

/// Type rule for binary operator set.member to check the sort of the first
/// argument matches the element sort of the given set.
pub struct MemberTypeRule;

impl MemberTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_MEMBER);
        let setType = n[1].getTypeOrNull(None);
        if check {
            if !setType.isMaybeKind(Kind::SET_TYPE) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "checking for membership in a non-set");
                }
                return TypeNode::null();
            }
            let elementType = n[0].getTypeOrNull(None);
            if !elementType.isComparableTo(&setType.getSetElementType()) {
                if let Some(errOut) = errOut {
                    crate::stream!(
                        errOut,
                        "member operating on sets of different types:\nchild type:  ",
                        elementType,
                        "\nnot type: ",
                        setType.getSetElementType(),
                        "\nin term : ",
                        n
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

/// Type rule for (set.singleton x) to check the sort of x
/// matches the sort t.
pub struct SingletonTypeRule;

impl SingletonTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_SINGLETON);
        let type1 = n[0].getTypeOrNull(None);
        nodeManager.mkSetType(&type1)
    }

    pub fn computeIsConst(_nodeManager: &NodeManager, n: &TNode) -> bool {
        Assert!(n.getKind() == Kind::SET_SINGLETON);
        n[0].isConst()
    }
}

/// Type rule for (as set.empty (Set T)) where T is a type
pub struct EmptySetTypeRule;

impl EmptySetTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_EMPTY);
        let emptySet: EmptySet = n.getConst::<EmptySet>().clone();
        emptySet.getType().clone()
    }
}

/// Type rule for (bag.card A) to check the argument A is a set.
pub struct CardTypeRule;

impl CardTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.integerType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_CARD);
        let setType = n[0].getTypeOrNull(None);
        if check && !setType.isMaybeKind(Kind::SET_TYPE) {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "cardinality operates on a set, non-set object found"
                );
            }
            return TypeNode::null();
        }
        nodeManager.integerType()
    }
}

/// Type rule for (set.choose A) to check the argument A is a set.
pub struct ChooseTypeRule;

impl ChooseTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_CHOOSE);
        let setType = n[0].getTypeOrNull(None);
        if check && !setType.isMaybeKind(Kind::SET_TYPE) {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "SET_CHOOSE operator expects a set, a non-set is found"
                );
            }
            return TypeNode::null();
        }
        if setType.isAbstract() {
            // don't know the element type, return the fully abstract type
            return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
        }
        setType.getSetElementType()
    }
}

/// Type rule for (set.is_empty A) and (set.is_singleton A) to check the
/// argument A is a set.
pub struct IsSetTypeRule;

impl IsSetTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_IS_EMPTY || n.getKind() == Kind::SET_IS_SINGLETON);
        let setType = n[0].getTypeOrNull(None);
        if check && !setType.isMaybeKind(Kind::SET_TYPE) {
            if let Some(errOut) = errOut {
                stream!(
                    errOut,
                    n.getKind(),
                    " operator expects a set, a non-set is found"
                );
            }
            return TypeNode::null();
        }
        nodeManager.booleanType()
    }
}

/// Type rule for (set.insert e A) that checks the sort of e matches the
/// element sort of the set A
pub struct InsertTypeRule;

impl InsertTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SET_INSERT);
        Assert!(n.getNumChildren() == 2);
        let setType = n[1].getTypeOrNull(None);
        if check && !setType.isMaybeKind(Kind::SET_TYPE) {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "inserting into a non-set");
            }
            return TypeNode::null();
        }
        // returned element type, which is the join of the element and the element
        // type of the set (if it exists).
        let mut retElementType = n[0].getTypeOrNull(None);
        if setType.isSet() {
            retElementType = retElementType.leastUpperBound(&setType.getSetElementType());
            if retElementType.isNull() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "type of element should be same as element type of set being inserted into"
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.mkSetType(&retElementType)
    }
}

/// Type rule for set.empty_of_type
pub struct SetEmptyOfTypeTypeRule;

impl SetEmptyOfTypeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nm: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        nm.mkAbstractType(Kind::SET_TYPE)
    }
}

pub struct SetsProperties;

impl SetsProperties {
    pub fn computeCardinality(r#type: &TypeNode) -> Cardinality {
        Assert!(r#type.getKind() == Kind::SET_TYPE);
        let mut elementCard = Cardinality::from(2);
        elementCard ^= &r#type.index(0).getCardinality();
        elementCard
    }

    pub fn isWellFounded(r#type: &TypeNode) -> bool {
        r#type.index(0).isWellFounded()
    }

    pub fn mkGroundTerm(r#type: &TypeNode) -> Node {
        Assert!(r#type.isSet());
        r#type.getNodeManager().mkConst(&EmptySet::new(r#type))
    }
}
