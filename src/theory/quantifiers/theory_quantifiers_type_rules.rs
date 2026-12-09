//! Port of src/theory/quantifiers/theory_quantifiers_type_rules.{h,cpp}.
//!
//! Theory of quantifiers.
//!
//! eikon: `CVC5_EQUAL(lhs, rhs)` forces C++ to evaluate `lhs` before `rhs`;
//! Rust's `!=` evaluates its operands left to right, so `!CVC5_EQUAL(lhs,
//! rhs)` is `lhs != rhs`. Trace output (`Trace("typecheck-q")`) is not
//! ported: eikon has no tracing.
//!
//! Not ported, because safe mode excludes oracles (docs/porting.md, "Safe
//! mode decides the scope"): `QuantifierOracleFormulaGenTypeRule`, the type
//! rule of `ORACLE_FORMULA_GEN`.

use crate::Assert;
use crate::base::ostream::ostream;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::inst_strategy_pool::InstStrategyPool;

/// Type rule used for FORALL and EXISTS. Ensures the first argument is a
/// bound variable list, the second argument has Boolean Type, and the third
/// argument (if it exists) is an instantiation pattern list. Returns the
/// Boolean type.
///
/// Furthermore ensures that certain annotations (e.g., for INST_POOL) are well
/// formed. In particular, instantiation pool annotations specify how to
/// instantiate this quantified formula. These must specify n sets, where n
/// is the number of variables of this quantified formula.
pub struct QuantifierTypeRule;

impl QuantifierTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.booleanType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(
            (n.getKind() == Kind::FORALL || n.getKind() == Kind::EXISTS) && n.getNumChildren() > 0
        );
        if check {
            // bound variable lists, etc. cannot be abstracted
            if n[0].getTypeOrNull(None) != nodeManager.boundVarListType() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "first argument of quantifier is not bound var list");
                }
                return TypeNode::null();
            }
            let bodyType = n[1].getTypeOrNull(None);
            if !bodyType.isBoolean() && !bodyType.isFullyAbstract() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "body of quantifier is not boolean");
                }
                return TypeNode::null();
            }
            if n.getNumChildren() == 3 {
                if n[2].getTypeOrNull(None) != nodeManager.instPatternListType() {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "third argument of quantifier is not instantiation pattern list"
                        );
                    }
                    return TypeNode::null();
                }
                for p in &n[2] {
                    if p.getKind() != Kind::INST_POOL {
                        continue;
                    }
                    let q = Node::from(n);
                    let p = Node::from(p);
                    if !InstStrategyPool::hasProductSemantics(&q, &p)
                        && !InstStrategyPool::hasTupleSemantics(&q, &p)
                    {
                        if let Some(errOut) = errOut {
                            let _ = write!(
                                errOut,
                                "expected number of arguments to pool to be the same as the number of bound variables of the quantified formula"
                            );
                        }
                        return TypeNode::null();
                    }
                }
            }
        }
        nodeManager.booleanType()
    }
}

/// Type rule for bound variable lists. Ensures its children are bound
/// variables, and returns the bound variable list type.
pub struct QuantifierBoundVarListTypeRule;

impl QuantifierBoundVarListTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.boundVarListType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::BOUND_VAR_LIST);
        if check {
            for nc in n {
                if nc.getKind() != Kind::BOUND_VARIABLE {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "argument of bound var list is not bound variable");
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.boundVarListType()
    }
}

/// Type rule for instantiation patterns. This checks for a common mistake
/// of using terms instead of term lists in pattern annotations, and returns
/// the instantiation pattern type.
pub struct QuantifierInstPatternTypeRule;

impl QuantifierInstPatternTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.instPatternType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::INST_PATTERN);
        if check {
            let tn = n[0].getTypeOrNull(None);
            // this check catches the common mistake writing :pattern (f x) instead of
            // :pattern ((f x))
            if n[0].isVar() && n[0].getKind() != Kind::BOUND_VARIABLE && tn.isFunction() {
                if let Some(errOut) = errOut {
                    let _ = write!(errOut, "Pattern must be a list of fully-applied terms.");
                }
                return TypeNode::null();
            }
        }
        nodeManager.instPatternType()
    }
}

/// A quantifier annotation, which returns the instantiation pattern type.
///
/// Furthermore ensures well-formedness of instantiation attributes with more
/// that one child, which must have a keyword specified as a constant string as
/// the first child (the remaining children can be arbitrary).
pub struct QuantifierAnnotationTypeRule;

impl QuantifierAnnotationTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.instPatternType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        // eikon: cvc5 throws a TypeCheckingExceptionPrivate for the first
        // three errors below, so `getTypeOrNull`, which promises the null
        // type for an ill-typed term, throws on them; and for the fourth it
        // writes the message of INST_ATTRIBUTE's (docs/cvc5-changes.md, "A
        // pool annotation's type error names another attribute"). eikon does
        // not copy the bugs: it writes each error to `errOut` and returns the
        // null type, as the other rules do, and the fourth names the
        // annotation.
        if check {
            let k = n.getKind();
            if k == Kind::INST_ATTRIBUTE {
                if n.getNumChildren() > 1 {
                    // first must be a keyword
                    if n[0].getKind() != Kind::CONST_STRING {
                        if let Some(errOut) = errOut {
                            let _ = write!(
                                errOut,
                                "Expecting a keyword at the head of INST_ATTRIBUTE."
                            );
                        }
                        return TypeNode::null();
                    }
                }
            } else if k == Kind::INST_POOL {
                // arguments must have set types
                for nn in n {
                    if !nn.getTypeOrNull(None).isSet() {
                        if let Some(errOut) = errOut {
                            let _ = write!(errOut, "Expecting a set as argument.");
                        }
                        return TypeNode::null();
                    }
                }
            } else if k == Kind::INST_ADD_TO_POOL || k == Kind::SKOLEM_ADD_TO_POOL {
                let tn = n[0].getTypeOrNull(None);
                let tn1 = n[1].getTypeOrNull(None);
                if !tn1.isSet() {
                    if let Some(errOut) = errOut {
                        let _ = write!(errOut, "Expecting a set as argument.");
                    }
                    return TypeNode::null();
                }
                if tn1.getSetElementType() != tn {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "Expecting the term of an add-to-pool annotation to have the \
                             element type of the pool."
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.instPatternType()
    }
}

/// Type rule for instantiation pattern lists. Ensures its children are either
/// instantiation patterns, instantiation attributes, or other allowed
/// annotations. Returns the instantiation pattern list type.
pub struct QuantifierInstPatternListTypeRule;

impl QuantifierInstPatternListTypeRule {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        nm.instPatternListType()
    }

    pub fn computeType(
        nodeManager: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        Assert!(n.getKind() == Kind::INST_PATTERN_LIST);
        if check {
            for nc in n {
                let k = nc.getKind();
                if k != Kind::INST_PATTERN
                    && k != Kind::INST_NO_PATTERN
                    && k != Kind::INST_ATTRIBUTE
                    && k != Kind::INST_POOL
                    && k != Kind::INST_ADD_TO_POOL
                    && k != Kind::SKOLEM_ADD_TO_POOL
                {
                    if let Some(errOut) = errOut {
                        let _ = write!(
                            errOut,
                            "argument of inst pattern list is not a legal quantifiers annotation"
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        nodeManager.instPatternListType()
    }
}
