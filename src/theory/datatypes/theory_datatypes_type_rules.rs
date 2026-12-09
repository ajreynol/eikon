//! Port of src/theory/datatypes/theory_datatypes_type_rules.{h,cpp}.
//!
//! Typing and cardinality rules for the theory of datatypes.
//!
//! eikon: `TupleProjectTypeRule` takes the `Rc` of the tuple's constructor
//! where cvc5 copies the constructor (`DTypeConstructor constructor =
//! dType[0];`); the copy only counts references to nodes that the original
//! keeps, so no node is made or freed differently. Trace output
//! (`Trace("typecheck-idt")`) is not ported.
//!
//! Not ported, because safe mode excludes the kinds they type
//! (docs/porting.md, "Safe mode decides the scope"): `MatchTypeRule`,
//! `MatchCaseTypeRule` and `MatchBindCaseTypeRule` (MATCH, MATCH_CASE,
//! MATCH_BIND_CASE), `CodatatypeBoundVariableTypeRule`
//! (CODATATYPE_BOUND_VARIABLE) and `NullableLiftTypeRule` (NULLABLE_LIFT).

use crate::base::ostream::ostream;
use crate::expr::ascription_type::AscriptionType;
use crate::expr::kind::Kind;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_matcher::TypeMatcher;
use crate::expr::type_node::TypeNode;
use crate::theory::datatypes::project_op::ProjectOp;
use crate::theory::datatypes::tuple_utils::TupleUtils;
use crate::util::cardinality::Cardinality;
use crate::util::rational::Rational;
use crate::{Assert, AssertArgument};

pub struct DatatypeConstructorTypeRule;

impl DatatypeConstructorTypeRule {
    pub fn preComputeType(_nm: &NodeManager, n: &TNode) -> TypeNode {
        let consType = n.getOperator().getTypeOrNull(None);
        if consType.isDatatypeConstructor() {
            let t = consType.getDatatypeConstructorRangeType();
            // if not parametric, the return type can be obtained from constructor op
            if !t.isParametricDatatype() {
                return t;
            }
        }
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::APPLY_CONSTRUCTOR);
        let consType = n.getOperator().getTypeOrNull(None);
        // note that datatype constructors cannot be abstracted
        if !consType.isDatatypeConstructor() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expected constructor to apply");
            }
            return TypeNode::null();
        }
        let t = consType.getDatatypeConstructorRangeType();
        Assert!(t.isDatatype());
        if (t.isParametricDatatype() || check)
            && n.getNumChildren() != consType.getNumChildren() - 1
        {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "number of arguments does not match the constructor type"
                );
            }
            return TypeNode::null();
        }
        if t.isParametricDatatype() {
            let mut m = TypeMatcher::new(&t);
            for (child, tchild) in n.begin().zip(consType.begin()) {
                let childType = child.getTypeOrNull(None);
                if !m.doMatching(&tchild, &childType) {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "matching failed for parameterized constructor");
                    }
                    return TypeNode::null();
                }
            }
            let mut instTypes: Vec<TypeNode> = Vec::new();
            m.getMatches(&mut instTypes);
            t.instantiate(&instTypes)
        } else {
            if check {
                for (child, tchild) in n.begin().zip(consType.begin()) {
                    let childType = child.getTypeOrNull(None);
                    let argumentType = tchild;
                    if !childType.isComparableTo(&argumentType) {
                        if let Some(errOut) = errOut {
                            crate::stream!(
                                errOut,
                                "bad type for constructor argument:\nchild type:  ",
                                childType,
                                "\nnot type: ",
                                argumentType,
                                "\nin term : ",
                                n
                            );
                        }
                        return TypeNode::null();
                    }
                }
            }
            t
        }
    }

    /// A constructor term is constant if it is an AST built from constructor
    /// terms only. This check is computed recursively on n.
    pub fn computeIsConst(_nodeManager: &NodeManager, n: &TNode) -> bool {
        Assert!(n.getKind() == Kind::APPLY_CONSTRUCTOR);
        for i in n.begin() {
            if !i.isConst() {
                return false;
            }
        }
        true
    }
}

pub struct DatatypeSelectorTypeRule;

impl DatatypeSelectorTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::APPLY_SELECTOR);
        let selType = n.getOperator().getTypeOrNull(None);
        if !selType.isDatatypeSelector() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expected selector to apply");
            }
            return TypeNode::null();
        }
        let t = selType.getDatatypeSelectorDomainType();
        Assert!(t.isDatatype());
        if (t.isParametricDatatype() || check) && n.getNumChildren() != 1 {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "number of arguments does not match the selector type"
                );
            }
            return TypeNode::null();
        }
        if t.isParametricDatatype() {
            let mut m = TypeMatcher::new(&t);
            let childType = n[0].getTypeOrNull(None);
            if !childType.isInstantiatedDatatype() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "Datatype type not fully instantiated");
                }
                return TypeNode::null();
            }
            // note that parametric datatype matching does not account for gradual
            // types.
            if !m.doMatching(&t, &childType) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "matching failed for selector argument of parameterized datatype"
                    );
                }
                return TypeNode::null();
            }
            let mut types: Vec<TypeNode> = Vec::new();
            let mut matches: Vec<TypeNode> = Vec::new();
            m.getTypes(&mut types);
            m.getMatches(&mut matches);
            let mut range = selType.getDatatypeSelectorRangeType();
            range = range.substitute_iter(&types, &matches, None);
            range
        } else {
            if check {
                let childType = n[0].getTypeOrNull(None);
                if !t.isComparableTo(&childType) {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "bad type for selector argument");
                    }
                    return TypeNode::null();
                }
            }
            selType.getDatatypeSelectorRangeType()
        }
    }
}

pub struct DatatypeTesterTypeRule;

impl DatatypeTesterTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::APPLY_TESTER);
        // eikon: cvc5 does not check that the operator is a tester. It takes
        // the first child of the operator's type to be the datatype tested,
        // so it accepts a function of a datatype as a tester and reads past
        // the end of the children of a type that has none
        // (docs/cvc5-changes.md, "The tester's type rule does not check its
        // operator"). eikon does not copy the bug: it checks the operator
        // first, as the rules of constructors and selectors do. (Without
        // checking, the type is preComputeType's Boolean, as in cvc5, and this
        // is not reached.) A tester's type is known when it is made, so this
        // computes nothing that cvc5 does not.
        let testType = n.getOperator().getTypeOrNull(None);
        if !testType.isDatatypeTester() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expected tester to apply");
            }
            return TypeNode::null();
        }
        if check {
            if n.getNumChildren() != 1 {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "number of arguments does not match the tester type");
                }
                return TypeNode::null();
            }
            let childType = n[0].getTypeOrNull(None);
            let t = testType.index(0);
            Assert!(t.isDatatype());
            if t.isParametricDatatype() {
                let mut m = TypeMatcher::new(&t);
                if !m.doMatching(&testType.index(0), &childType) {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "matching failed for tester argument of parameterized datatype"
                        );
                    }
                    return TypeNode::null();
                }
            } else if testType.index(0) != childType {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "bad type for tester argument");
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

pub struct DatatypeUpdateTypeRule;

impl DatatypeUpdateTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::APPLY_UPDATER);
        let updType = n.getOperator().getTypeOrNull(None);
        Assert!(updType.getNumChildren() == 2);
        if check {
            let t = updType.index(0);
            let isPar = t.isParametricDatatype();
            // use a single matcher so that both arguments are matched under the same
            // instantiation of the type parameters
            let mut m = TypeMatcher::default();
            if isPar {
                m.addTypesFromDatatype(&t);
            }
            for i in 0..2 {
                let childType = n[i].getTypeOrNull(None);
                let targ = updType.index(i);
                if isPar {
                    if !m.doMatching(&targ, &childType) {
                        if let Some(errOut) = errOut {
                            let _ = write!(
                                errOut,
                                "matching failed for update argument of parameterized datatype"
                            );
                        }
                        return TypeNode::null();
                    }
                } else if targ != childType {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "bad type for update argument");
                    }
                    return TypeNode::null();
                }
            }
        }
        // type is the first argument
        n[0].getTypeOrNull(None)
    }
}

pub struct DatatypeAscriptionTypeRule;

impl DatatypeAscriptionTypeRule {
    pub fn preComputeType(_nm: &NodeManager, n: &TNode) -> TypeNode {
        n.getOperator().getConst::<AscriptionType>().getType()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::APPLY_TYPE_ASCRIPTION);
        let t = n.getOperator().getConst::<AscriptionType>().getType();
        if check {
            let childType = n[0].getTypeOrNull(None);

            let mut m = TypeMatcher::default();
            if childType.getKind() == Kind::CONSTRUCTOR_TYPE {
                m.addTypesFromDatatype(&childType.getDatatypeConstructorRangeType());
            } else if childType.isDatatype() {
                m.addTypesFromDatatype(&childType);
            }
            if !m.doMatching(&childType, &t) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "matching failed for type ascription argument of parameterized datatype"
                    );
                }
                return TypeNode::null();
            }
        }
        t
    }
}

pub struct ConstructorProperties;

impl ConstructorProperties {
    pub fn computeCardinality(r#type: &TypeNode) -> Cardinality {
        // Constructors aren't exactly functions, they're like
        // parameterized ground terms.  So the cardinality is more like
        // that of a tuple than that of a function.
        AssertArgument!(r#type.isDatatypeConstructor(), r#type);
        let mut c = Cardinality::new(1);
        let i_end = r#type.getNumChildren();
        for i in 0..i_end - 1 {
            c *= &r#type.index(i).getCardinality();
        }
        c
    }
}

/// The datatype size function expects any datatype and returns the integer type.
pub struct DtSizeTypeRule;

impl DtSizeTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.integerType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if check {
            let t = n[0].getTypeOrNull(None);
            if !t.isDatatype() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting datatype size term to have datatype argument."
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.integerType()
    }
}

pub struct DtBoundTypeRule;

impl DtBoundTypeRule {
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
            let t = n[0].getTypeOrNull(None);
            if !t.isDatatype() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting datatype bound term to have datatype argument."
                    );
                }
                return TypeNode::null();
            }
            if !n[1].isConst() || !n[1].getTypeOrNull(None).isInteger() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "datatype bound must be a constant integer");
                }
                return TypeNode::null();
            }
            if n[1].getConst::<Rational>().getNumerator().sgn() == -1 {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "datatype bound must be non-negative");
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

pub struct DtSygusEvalTypeRule;

impl DtSygusEvalTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        let headType = n[0].getTypeOrNull(None);
        if !headType.isDatatype() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "datatype sygus eval takes a datatype head");
            }
            return TypeNode::null();
        }
        let dt = headType.getDType();
        if !dt.isSygus() {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "datatype sygus eval must have a datatype head that is sygus"
                );
            }
            return TypeNode::null();
        }
        if check {
            let svl = dt.getSygusVarList();
            if svl.getNumChildren() + 1 != n.getNumChildren() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "wrong number of arguments to a datatype sygus evaluation function"
                    );
                }
                return TypeNode::null();
            }
            for i in 0..svl.getNumChildren() {
                let vtype = svl[i].getTypeOrNull(None);
                let atype = n[i + 1].getTypeOrNull(None);
                if vtype != atype {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "argument type mismatch in a datatype sygus evaluation function"
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        dt.getSygusType()
    }
}

pub struct TupleProjectTypeRule;

impl TupleProjectTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nm: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(
            n.getKind() == Kind::TUPLE_PROJECT
                && n.hasOperator()
                && n.getOperator().getKind() == Kind::TUPLE_PROJECT_OP
        );
        let op: ProjectOp = n.getOperator().getConst::<ProjectOp>().clone();
        let indices = op.getIndices();
        if check {
            if n.getNumChildren() != 1 {
                if let Some(errOut) = errOut {
                    crate::stream!(
                        errOut,
                        "operands in term ",
                        n,
                        " are ",
                        n.getNumChildren(),
                        ", but TUPLE_PROJECT expects 1 operand."
                    );
                }
                return TypeNode::null();
            }
            let tupleType = n[0].getTypeOrNull(None);
            if !tupleType.isMaybeKind(Kind::TUPLE_TYPE) {
                if let Some(errOut) = errOut {
                    crate::stream!(
                        errOut,
                        "TUPLE_PROJECT expects a tuple for ",
                        n[0],
                        ". Found",
                        tupleType
                    );
                }
                return TypeNode::null();
            }

            // check indicies if we are a concrete tuple
            if tupleType.isTuple() {
                // make sure all indices are less than the length of the tuple type
                let dType = tupleType.getDType();
                let constructor = dType.index(0);
                let numArgs = constructor.getNumArgs();
                for &index in indices {
                    if index as usize >= numArgs {
                        if let Some(errOut) = errOut {
                            crate::stream!(
                                errOut,
                                "Project index ",
                                index,
                                " in term ",
                                n,
                                " is >= ",
                                numArgs,
                                " which is the length of tuple ",
                                n[0],
                                "\n"
                            );
                        }
                        return TypeNode::null();
                    }
                }
            }
        }
        let tupleType = n[0].getTypeOrNull(None);
        TupleUtils::getTupleProjectionType(indices, &tupleType)
    }
}
