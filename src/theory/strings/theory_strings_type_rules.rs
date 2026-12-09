//! Port of src/theory/strings/theory_strings_type_rules.{h,cpp}.
//!
//! Typing rules for the theory of strings and regexps.

use std::fmt;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sequence::Sequence;
use crate::expr::type_node::TypeNode;
use crate::util::cardinality::Cardinality;

fn isMaybeStringLike(tn: &TypeNode) -> bool {
    if tn.isString() {
        return true;
    }
    tn.isMaybeKind(Kind::SEQUENCE_TYPE)
}

fn isMaybeInteger(tn: &TypeNode) -> bool {
    tn.isInteger() || tn.isFullyAbstract()
}

pub struct StringConcatTypeRule;

impl StringConcatTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let mut tret = TypeNode::null();
        for nc in n {
            let t = nc.getTypeOrNull(None);
            if check && !isMaybeStringLike(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting string-like terms in concat");
                }
                return TypeNode::null();
            }
            if tret.isNull() {
                tret = t;
                continue;
            }
            tret = tret.leastUpperBound(&t);
            if tret.isNull() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting comparable terms in concat");
                }
                return TypeNode::null();
            }
        }
        // note we could be fully abstract if all arguments are fully abstract,
        // this is due to the fact that string/sequence are not comparable.
        tret
    }
}

pub struct StringSubstrTypeRule;

impl StringSubstrTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(None);
        if check {
            if !isMaybeStringLike(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting a string-like term in substr");
                }
                return TypeNode::null();
            }
            let mut t2 = n[1].getTypeOrNull(None);
            if !isMaybeInteger(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting an integer start term in substr");
                }
                return TypeNode::null();
            }
            t2 = n[2].getTypeOrNull(None);
            if !isMaybeInteger(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting an integer length term in substr");
                }
                return TypeNode::null();
            }
        }
        // note that we could be fully abstract if the argument is fully abstract
        t
    }
}

pub struct StringUpdateTypeRule;

impl StringUpdateTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(None);
        let t3 = n[2].getTypeOrNull(None);
        let tret = t.leastUpperBound(&t3);
        if tret.isNull() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expecting compatible string-like terms");
            }
            return TypeNode::null();
        }
        if check {
            // check that the return is maybe string-like
            if !isMaybeStringLike(&tret) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting string-like terms in update");
                }
                return TypeNode::null();
            }
            let t2 = n[1].getTypeOrNull(None);
            if !isMaybeInteger(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting an integer start term in update");
                }
                return TypeNode::null();
            }
        }
        tret
    }
}

pub struct StringAtTypeRule;

impl StringAtTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(None);
        if check {
            if !isMaybeStringLike(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting a string-like term in str.at");
                }
                return TypeNode::null();
            }
            let t2 = n[1].getTypeOrNull(None);
            if !isMaybeInteger(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting an integer start term in str.at");
                }
                return TypeNode::null();
            }
        }
        t
    }
}

pub struct StringIndexOfTypeRule;

impl StringIndexOfTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.integerType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let mut t = n[0].getTypeOrNull(None);
            if !isMaybeStringLike(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting a string-like term in indexof");
                }
                return TypeNode::null();
            }
            let t2 = n[1].getTypeOrNull(None);
            if !t.isComparableTo(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting a term in second argument of indexof that is the same type as the first argument"
                    );
                }
                return TypeNode::null();
            }
            t = n[2].getTypeOrNull(None);
            if !isMaybeInteger(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting an integer term in third argument of indexof"
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.integerType()
    }
}

pub struct StringReplaceTypeRule;

impl StringReplaceTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let mut t = TypeNode::null();
        for nc in n {
            let tc = nc.getTypeOrNull(None);
            if check && !isMaybeStringLike(&tc) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting a string-like term in replace");
                }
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
                    let _ = write!(errOut, "expecting comparable string-like terms");
                }
                return TypeNode::null();
            }
        }
        t
    }
}

pub struct StringStrToBoolTypeRule;

impl StringStrToBoolTypeRule {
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
            let mut firstType = TypeNode::null();
            for nc in n {
                let t = nc.getType(Some(check));
                if !isMaybeStringLike(&t) {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "expecting a string-like term in argument of {}",
                            n.getKind()
                        );
                    }
                    return TypeNode::null();
                }
                if firstType.isNull() {
                    firstType = t;
                } else if !t.isComparableTo(&firstType) {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "expecting string terms of the same type in {}",
                            n.getKind()
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.booleanType()
    }
}

pub struct StringStrToIntTypeRule;

impl StringStrToIntTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.integerType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let t = n[0].getTypeOrNull(None);
            if !isMaybeStringLike(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting a string-like term in argument of {}",
                        n.getKind()
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.integerType()
    }
}

pub struct StringStrToStrTypeRule;

impl StringStrToStrTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        _nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        let t = n[0].getTypeOrNull(None);
        if check && !isMaybeStringLike(&t) {
            if let Some(errOut) = errOut {
                let _ = write!(
                    errOut,
                    "expecting a string term in argument of {}",
                    n.getKind()
                );
            }
            return TypeNode::null();
        }
        t
    }
}

pub struct StringRelationTypeRule;

impl StringRelationTypeRule {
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
            let t = n[0].getTypeOrNull(None);
            if !isMaybeStringLike(&t) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting a string-like term in relation");
                }
                return TypeNode::null();
            }
            let t2 = n[1].getTypeOrNull(None);
            if !t.isComparableTo(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(
                        errOut,
                        "expecting two terms of comparable string-like type in relation"
                    );
                }
                return TypeNode::null();
            }
        }
        nodeManager.booleanType()
    }
}

pub struct RegExpRangeTypeRule;

impl RegExpRangeTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.regExpType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let mut it = n.begin();
            for _i in 0..2 {
                // eikon: `next` is cvc5's `*it` and its `++it`.
                let t = it
                    .next()
                    .expect("a regexp range has two children")
                    .getTypeOrNull(None);
                if !t.isString() && !t.isFullyAbstract() {
                    // string-only
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "expecting a string term in regexp range");
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.regExpType()
    }
}

pub struct StringToRegExpTypeRule;

impl StringToRegExpTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.regExpType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        if check {
            let tn = n[0].getTypeOrNull(None);
            if !tn.isString() && !tn.isFullyAbstract() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting string term in string to regexp");
                }
                return TypeNode::null();
            }
        }
        nodeManager.regExpType()
    }

    /// Returns true if the argument to STRING_TO_REGEXP is a constant.
    ///
    /// In general, our implementation of isConst is incomplete for regular
    /// expressions, i.e. it is possible to return isConst for more regular
    /// expression terms.
    ///
    /// However, we at least require returning isConst true for
    /// STRING_TO_REGEXP applied to constant strings, as the regular
    /// expression enumerator uses these.
    pub fn computeIsConst(_nodeManager: &NodeManager, n: &TNode) -> bool {
        Assert!(n.getKind() == Kind::STRING_TO_REGEXP);
        n[0].isConst()
    }
}

pub struct ConstSequenceTypeRule;

impl ConstSequenceTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::CONST_SEQUENCE);
        nodeManager.mkSequenceType(n.getConst::<Sequence>().getType())
    }
}

pub struct SeqUnitTypeRule;

impl SeqUnitTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SEQ_UNIT);
        let argType = n[0].getTypeOrNull(None);
        nodeManager.mkSequenceType(&argType)
    }
}

pub struct SeqNthTypeRule;

impl SeqNthTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::SEQ_NTH);
        let t = n[0].getTypeOrNull(None);
        if check && !t.isMaybeKind(Kind::SEQUENCE_TYPE) {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expecting a string-like term in nth");
            }
            return TypeNode::null();
        }
        if check {
            let t2 = n[1].getTypeOrNull(None);
            if !isMaybeInteger(&t2) {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "expecting an integer start term in nth");
                }
                return TypeNode::null();
            }
        }
        if t.isAbstract() {
            // if selecting from abstract, we don't know the type
            return nodeManager.mkAbstractType(Kind::ABSTRACT_TYPE);
        }
        // must check sequence here to ensure not a string
        if !t.isSequence() {
            if let Some(errOut) = errOut {
                let _ = write!(errOut, "expecting a sequence term in nth");
            }
            return TypeNode::null();
        }
        t.getSequenceElementType()
    }
}

/// Type rule for seq.empty_of_type
pub struct SeqEmptyOfTypeTypeRule;

impl SeqEmptyOfTypeTypeRule {
    pub fn preComputeType(_nm: &NodeManager, _n: &TNode) -> TypeNode {
        TypeNode::null()
    }

    pub fn computeType(
        nm: &NodeManager,
        _n: &TNode,
        _check: bool,
        _errOut: Option<&mut dyn fmt::Write>,
    ) -> TypeNode {
        nm.mkAbstractType(Kind::SEQUENCE_TYPE)
    }
}

/// Properties of the sequence type
pub struct SequenceProperties;

impl SequenceProperties {
    pub fn computeCardinality(r#type: &TypeNode) -> Cardinality {
        Assert!(r#type.getKind() == Kind::SEQUENCE_TYPE);
        Cardinality::INTEGERS
    }
    /// A sequence is well-founded if its element type is
    pub fn isWellFounded(r#type: &TypeNode) -> bool {
        r#type.index(0).isWellFounded()
    }
    /// Make ground term for sequence type (return the empty sequence)
    pub fn mkGroundTerm(r#type: &TypeNode) -> Node {
        Assert!(r#type.isSequence());
        // empty sequence
        let seq: Vec<Node> = Vec::new();
        r#type
            .getNodeManager()
            .mkConst(&Sequence::new(&r#type.getSequenceElementType(), &seq))
    }
} /* struct SequenceProperties */
