//! Port of src/theory/arith/theory_arith_type_rules.{h,cpp}.
//!
//! Typing and cardinality rules for theory arithmetic.
//!
//! eikon: cvc5's `return TypeNode::null();` after a `throw` cannot be reached,
//! and Rust would warn of it, so it is left out.
//!
//! Not ported, because safe mode excludes their kinds (docs/porting.md,
//! "Safe mode decides the scope"): `ArithRealAlgebraicNumberOpTypeRule` and
//! `ArithRealAlgebraicNumberTypeRule` (`REAL_ALGEBRAIC_NUMBER_OP` and
//! `REAL_ALGEBRAIC_NUMBER`, irrational algebraic numbers, which need
//! libpoly), `RealNullaryOperatorTypeRule` (`PI`, a transcendental
//! function), `IAndTypeRule` and the helper `isMaybeInteger` that only it
//! uses (`IAND`), `PowTypeRule` (`POW`), `IndexedRootPredicateTypeRule`
//! (`INDEXED_ROOT_PREDICATE_OP`, which needs libpoly) and
//! `StarContainsTypeRule` (`STAR_CONTAINS`, which needs normaliz).

use crate::Assert;
use crate::base::ostream::ostream;
use crate::expr::kind::Kind;
use crate::expr::node::{TNode, TypeCheckingExceptionPrivate};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::throw;
use crate::util::rational::Rational;

fn isMaybeRealOrInt(tn: &TypeNode) -> bool {
    tn.isRealOrInt() || tn.isFullyAbstract()
}

/// Type rule for arithmetic values.
/// Returns `integerType` or `realType` depending on the value.
pub struct ArithConstantTypeRule;

impl ArithConstantTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        _errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        // we use different kinds for constant integers and reals
        if n.getKind() == Kind::CONST_RATIONAL {
            // constant rationals are always real type, even if their value is integral
            return nodeManager.realType();
        }
        Assert!(n.getKind() == Kind::CONST_INTEGER);
        // constant integers should always have integral value
        if check && !n.getConst::<Rational>().isIntegral() {
            throw!(TypeCheckingExceptionPrivate::new(
                n,
                "making an integer constant from a non-integral rational"
            ));
        }
        nodeManager.integerType()
    }
}

/// Type rule for arithmetic relations. Returns Boolean. Throws a type error
/// if the types of the children are not arithmetic or not comparable.
pub struct ArithRelationTypeRule;

impl ArithRelationTypeRule {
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
            Assert!(n.getNumChildren() == 2);
            if !isMaybeRealOrInt(&n[0].getTypeOrNull(None))
                || !isMaybeRealOrInt(&n[1].getTypeOrNull(None))
            {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting an arithmetic subterm for arithmetic relation"
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

/// Type rule for arithmetic operators.
/// Takes care of mixed-integer operators, cases and (total) division.
pub struct ArithOperatorTypeRule;

impl ArithOperatorTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        let integerType = nodeManager.integerType();
        let realType = nodeManager.realType();
        let mut isAbstract = false;
        let mut isInteger = true;
        let k = n.getKind();
        for child in n {
            let childType = child.getTypeOrNull(None);
            if childType.isAbstract() {
                isAbstract = true;
            } else if !childType.isInteger() {
                isInteger = false;
                if !check {
                    // if we're not checking, nothing left to do
                    break;
                }
            }
            if check {
                if !isMaybeRealOrInt(&childType) {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "expecting an arithmetic subterm");
                    }
                    return TypeNode::null();
                }
                if k == Kind::TO_REAL && !childType.isInteger() {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "expecting an integer subterm");
                    }
                    return TypeNode::null();
                }
            }
        }
        match k {
            Kind::TO_REAL | Kind::DIVISION | Kind::DIVISION_TOTAL => realType,
            Kind::TO_INTEGER => integerType,
            _ => {
                if isAbstract {
                    // fully abstract since Int and Real are incomparable
                    // NOTE: could use an abstract real???
                    return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
                }
                if isInteger { integerType } else { realType }
            }
        }
    }
}
