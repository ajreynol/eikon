//! Port of src/theory/bv/theory_bv_type_rules.{h,cpp}.
//!
//! Bitvector theory typing rules.
//!
//! eikon: `BitVectorConstantSymbolicTypeRule` writes to `errOut` without
//! checking that it is not null, as cvc5 does; see its comment.
//!
//! Not ported: `BitVectorAckermanizationUdivTypeRule` and
//! `BitVectorAckermanizationUremTypeRule`, the type rules of
//! `BITVECTOR_ACKERMANNIZE_UDIV` and `BITVECTOR_ACKERMANNIZE_UREM`, kinds that
//! nothing in cvc5 builds (docs/porting.md, "Safe mode decides the scope").

use std::fmt;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::util::bitvector::{
    BitVector, BitVectorBit, BitVectorExtract, BitVectorRepeat, BitVectorSignExtend, BitVectorSize,
    BitVectorZeroExtend,
};
use crate::util::cardinality::Cardinality;
use crate::util::integer::Integer;
use crate::util::rational::Rational;

fn checkBvResultSize(size: u64, errOut: Option<&mut dyn fmt::Write>) -> bool {
    if size > u32::MAX as u64 {
        if let Some(errOut) = errOut {
            let _ = write!(
                errOut,
                "resulting bit-vector size is too large; must fit a 32-bit unsigned integer"
            );
        }
        return false;
    }
    true
}

fn isMaybeBoolean(tn: &TypeNode) -> bool {
    tn.isBoolean() || tn.isFullyAbstract()
}

/// Return true if tn is maybe a bit-vector type. Write to errOut if it exists
/// and tn is not a maybe bit-vector type.
fn checkMaybeBitVector(tn: &TypeNode, errOut: Option<&mut dyn fmt::Write>) -> bool {
    if tn.isMaybeKind(Kind::BITVECTOR_TYPE) {
        return true;
    }
    if let Some(errOut) = errOut {
        let _ = write!(errOut, "expecting a bit-vector term");
    }
    false
}

/// Ensure that tn is a bit-vector type.
/// Note this is equivalent to tn.leastUpperBound(?BitVec).
fn ensureBv(nm: &NodeManager, tn: &TypeNode) -> TypeNode {
    if tn.getKind() == Kind::ABSTRACT_TYPE && tn.getAbstractedKind() == Kind::ABSTRACT_TYPE {
        return nm.mkAbstractType(Kind::BITVECTOR_TYPE);
    }
    tn.clone()
}

/* -------------------------------------------------------------------------- */

pub struct CardinalityComputer;

impl CardinalityComputer {
    pub fn computeCardinality(r#type: &TypeNode) -> Cardinality {
        Assert!(r#type.getKind() == Kind::BITVECTOR_TYPE);

        let size: u32 = u32::from(*r#type.getConst::<BitVectorSize>());
        if size == 0 {
            return Cardinality::from(0);
        }
        Cardinality::from(Integer::new(2).pow(size))
    }
}

/* -------------------------------------------------------------------------- */

pub struct BitVectorConstantTypeRule;

impl BitVectorConstantTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check && n.getConst::<BitVector>().getSize() == 0 {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "constant of size 0");
            }
            return TypeNode::null();
        }
        nodeManager.mkBitVectorType(n.getConst::<BitVector>().getSize())
    }
}

/* -------------------------------------------------------------------------- */

pub struct BitVectorConstantSymbolicTypeRule;

impl BitVectorConstantSymbolicTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            for nc in n {
                let tn = nc.getTypeOrNull(None);
                if !tn.isInteger() && !tn.isFullyAbstract() {
                    // eikon: cvc5 writes to `*errOut` without checking that
                    // errOut is not null, and dereferences a null pointer when
                    // it is (docs/cvc5-changes.md, "A type rule writes to a
                    // null error stream"). eikon does not copy the bug: it
                    // checks, as every other rule does.
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "expecting integer argument to symbolic bitvector constant"
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        if n[1].isConst() {
            let r = n[1].getConst::<Rational>();
            if r.sgn() == 1 && r.getNumerator().fitsUnsignedInt() {
                return nodeManager.mkBitVectorType(r.getNumerator().toUnsignedInt());
            }
        }
        nodeManager.mkAbstractType(Kind::BITVECTOR_TYPE)
    }
}

/* -------------------------------------------------------------------------- */

pub struct BitVectorFixedWidthTypeRule;

impl BitVectorFixedWidthTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let mut t = TypeNode::null();
        for nc in n {
            let tc = nc.getTypeOrNull(None);
            if check
                && !checkMaybeBitVector(
                    &tc,
                    errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write),
                )
            {
                return TypeNode::null();
            }
            // if first child
            if t.isNull() {
                t = tc;
                continue;
            }
            t = t.leastUpperBound(&tc);
            if t.isNull() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting comparable bit-vector terms");
                }
                return TypeNode::null();
            }
        }
        // ensure return is bitvector, e.g. if 2 fully abstract children, return
        // ?BitVec.
        ensureBv(nodeManager, &t)
    }
}

/* -------------------------------------------------------------------------- */

pub struct BitVectorPredicateTypeRule;

impl BitVectorPredicateTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let lhsType = n[0].getTypeOrNull(None);
            if !checkMaybeBitVector(
                &lhsType,
                errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write),
            ) {
                return TypeNode::null();
            }
            if n.getNumChildren() > 1 {
                let rhsType = n[1].getTypeOrNull(None);
                if !lhsType.isComparableTo(&rhsType) {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "expecting comparable bit-vector terms");
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.booleanType()
    }
}

pub struct BitVectorRedTypeRule;

impl BitVectorRedTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.mkBitVectorType(1)
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let r#type = n[0].getTypeOrNull(None);
            if !checkMaybeBitVector(&r#type, errOut) {
                return TypeNode::null();
            }
        }
        nodeManager.mkBitVectorType(1)
    }
}

pub struct BitVectorBVPredTypeRule;

impl BitVectorBVPredTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.mkBitVectorType(1)
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let lhs = n[0].getTypeOrNull(None);
            let rhs = n[1].getTypeOrNull(None);
            if !checkMaybeBitVector(
                &lhs,
                errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write),
            ) || !checkMaybeBitVector(
                &rhs,
                errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write),
            ) || !lhs.isComparableTo(&rhs)
            {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting comparable bit-vector terms");
                }
                return TypeNode::null();
            }
        }
        nodeManager.mkBitVectorType(1)
    }
}

/* -------------------------------------------------------------------------- */
/* non-parameterized operator kinds                                           */
/* -------------------------------------------------------------------------- */

pub struct BitVectorSizeTypeRule;

impl BitVectorSizeTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.integerType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(Some(check));
        if !checkMaybeBitVector(&t, errOut) {
            return TypeNode::null();
        }
        nodeManager.integerType()
    }
}

pub struct BitVectorConcatTypeRule;

impl BitVectorConcatTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let mut size: u32 = 0;
        let mut isAbstract = false;
        for child in n {
            let t = child.getTypeOrNull(None);
            // NOTE: We're throwing a type-checking exception here even
            // when check is false, bc if we don't check that the arguments
            // are bit-vectors the result type will be inaccurate
            if !checkMaybeBitVector(&t, errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write)) {
                return TypeNode::null();
            }
            if isAbstract {
                continue;
            } else if t.isAbstract() {
                isAbstract = true;
                continue;
            }
            let nextSize: u64 = size as u64 + t.getBitVectorSize() as u64;
            if !checkBvResultSize(
                nextSize,
                errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write),
            ) {
                return TypeNode::null();
            }
            size = nextSize as u32;
        }
        // if any child is abstract, we are abstract
        if isAbstract {
            return nodeManager.mkAbstractType(Kind::BITVECTOR_TYPE);
        }
        nodeManager.mkBitVectorType(size)
    }
}

pub struct BitVectorToBVTypeRule;

impl BitVectorToBVTypeRule {
    pub fn preComputeType(nm: &NodeManager, n: &TNode) -> TypeNode {
        nm.mkBitVectorType(n.getNumChildren() as u32)
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        for child in n {
            let t = child.getTypeOrNull(None);
            if !isMaybeBoolean(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting Boolean terms");
                }
                return TypeNode::null();
            }
        }
        nodeManager.mkBitVectorType(n.getNumChildren() as u32)
    }
}

pub struct BitVectorITETypeRule;

impl BitVectorITETypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Assert!(n.getNumChildren() == 3);
        let thenpart = n[1].getTypeOrNull(None);
        let elsepart = n[2].getTypeOrNull(None);
        // like ite, return is the join of the branches
        let retType = thenpart.leastUpperBound(&elsepart);
        if check {
            let cond = n[0].getTypeOrNull(None);
            if !nodeManager.mkBitVectorType(1).isComparableTo(&cond) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting condition to be comparable with bit-vector term size 1"
                    );
                }
                return TypeNode::null();
            }
        }
        if retType.isNull()
            && let Some(errOut) = errOut
        {
            let _ = write!(
                errOut,
                "expecting then and else parts to have comparable types"
            );
        }
        retType
    }
}

/* -------------------------------------------------------------------------- */
/* parameterized operator kinds                                               */
/* -------------------------------------------------------------------------- */

pub struct BitVectorBitTypeRule;

impl BitVectorBitTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let info = *n.getOperator().getConst::<BitVectorBit>();
            let t = n[0].getTypeOrNull(None);
            if !checkMaybeBitVector(&t, errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write)) {
                return TypeNode::null();
            }
            // note this is not checked if the argument has abstract type
            if t.isBitVector() && info.d_bitIndex >= t.getBitVectorSize() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "extract index is larger than the bitvector size");
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

pub struct BitVectorExtractTypeRule;

impl BitVectorExtractTypeRule {
    pub fn preComputeType(nm: &NodeManager, n: &TNode) -> TypeNode {
        let extractInfo = *n.getOperator().getConst::<BitVectorExtract>();
        if extractInfo.d_high < extractInfo.d_low {
            return TypeNode::null();
        }
        let size: u64 = extractInfo.d_high as u64 - extractInfo.d_low as u64 + 1;
        if !checkBvResultSize(size, None) {
            return TypeNode::null();
        }
        nm.mkBitVectorType(size as u32)
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let extractInfo = *n.getOperator().getConst::<BitVectorExtract>();

        // NOTE: We're throwing a type-checking exception here even
        // if check is false, bc if we allow high < low the resulting
        // type will be illegal
        if extractInfo.d_high < extractInfo.d_low {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "high extract index is smaller than the low extract index"
                );
            }
            return TypeNode::null();
        }

        if check {
            let t = n[0].getTypeOrNull(None);
            if !checkMaybeBitVector(&t, errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write)) {
                return TypeNode::null();
            }
            // note this is not checked if the argument has abstract type
            if t.isBitVector() && extractInfo.d_high >= t.getBitVectorSize() {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "high extract index is bigger than the size of the bit-vector"
                    );
                }
                return TypeNode::null();
            }
        }
        // note that its type is always concrete, even if the argument has abstract
        // type
        let size: u64 = extractInfo.d_high as u64 - extractInfo.d_low as u64 + 1;
        if !checkBvResultSize(size, errOut) {
            return TypeNode::null();
        }
        nodeManager.mkBitVectorType(size as u32)
    }
}

pub struct BitVectorRepeatTypeRule;

impl BitVectorRepeatTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(None);
        // NOTE: We're throwing a type-checking exception here even
        // when check is false, bc if the argument isn't a bit-vector
        // the result type will be inaccurate
        if !checkMaybeBitVector(&t, errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write)) {
            return TypeNode::null();
        }
        let repeatAmount = u32::from(*n.getOperator().getConst::<BitVectorRepeat>());
        if repeatAmount == 0 {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expecting number of repeats > 0");
            }
            return TypeNode::null();
        }
        // if abstract, we don't take into account the repeat amount, instead we
        // return ?BitVec.
        if t.isAbstract() {
            return ensureBv(nodeManager, &t);
        }
        Assert!(t.isBitVector());
        let size: u64 = repeatAmount as u64 * t.getBitVectorSize() as u64;
        if !checkBvResultSize(size, errOut) {
            return TypeNode::null();
        }
        nodeManager.mkBitVectorType(size as u32)
    }
}

pub struct BitVectorExtendTypeRule;

impl BitVectorExtendTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        mut errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(None);
        // NOTE: We're throwing a type-checking exception here even
        // when check is false, bc if the argument isn't a bit-vector
        // the result type will be inaccurate
        if !checkMaybeBitVector(&t, errOut.as_mut().map(|e| &mut **e as &mut dyn fmt::Write)) {
            return TypeNode::null();
        }
        if t.isAbstract() {
            return ensureBv(nodeManager, &t);
        }
        Assert!(t.isBitVector());
        let extendAmount: u32 = if n.getKind() == Kind::BITVECTOR_SIGN_EXTEND {
            u32::from(*n.getOperator().getConst::<BitVectorSignExtend>())
        } else {
            u32::from(*n.getOperator().getConst::<BitVectorZeroExtend>())
        };
        let size: u64 = extendAmount as u64 + t.getBitVectorSize() as u64;
        if !checkBvResultSize(size, errOut) {
            return TypeNode::null();
        }
        nodeManager.mkBitVectorType(size as u32)
    }
}

/* -------------------------------------------------------------------------- */
/* internal                                                                   */
/* -------------------------------------------------------------------------- */

pub struct BitVectorEagerAtomTypeRule;

impl BitVectorEagerAtomTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let lhsType = n[0].getTypeOrNull(None);
            // simple check to Boolean
            if !lhsType.isBoolean() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting boolean term");
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}
