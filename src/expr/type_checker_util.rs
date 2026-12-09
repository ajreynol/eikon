//! Port of src/expr/type_checker_util.h.
//!
//! Templates for simple type rules
//!
//! This file defines templates for simple type rules. If a kind has the a
//! type rule that can be expressed by one of these templates, the type rule
//! can be specified in the kinds file instead of defining a new class.
//!
//! eikon: a C++ template with type parameters whose code calls static
//! members of its arguments (`R::mkType(nm)`, `A::checkArg(n, i)`) is a
//! generic struct, and what it calls is a trait its parameters implement:
//! `ReturnType` for the `R` structs, `ArgType` for the `A` structs (cvc5
//! leaves these interfaces implicit). The structs are unit structs, the
//! templates hold a `PhantomData` of their parameters, and the defaults are
//! cvc5's: `SimpleTypeRule<RBool, AInteger>` is
//! `SimpleTypeRule<RBool, AInteger, ANone, ANone>`. A `typeName` is an
//! associated constant.

use std::marker::PhantomData;

use crate::base::ostream::ostream;
use crate::expr::node::TNode;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::{Assert, stream};

/// eikon: the static interface of the `R` parameter of `SimpleTypeRule` and
/// `SimpleTypeRuleVar`.
pub trait ReturnType {
    fn mkType(nm: &NodeManager) -> TypeNode;
}

/// eikon: the static interface of the `A` parameters of `SimpleTypeRule`,
/// `SimpleTypeRuleVar` and `AOptional`.
pub trait ArgType {
    fn checkArg(n: &TNode, arg: usize) -> bool;
    const typeName: &'static str;
}

/// Type check returns the builtin operator sort
pub struct RBuiltinOperator;
impl ReturnType for RBuiltinOperator {
    fn mkType(nm: &NodeManager) -> TypeNode {
        nm.builtinOperatorType()
    }
}

/// Type check returns the Boolean sort
pub struct RBool;
impl ReturnType for RBool {
    fn mkType(nm: &NodeManager) -> TypeNode {
        nm.booleanType()
    }
}

/// Type check returns the integer sort
pub struct RInteger;
impl ReturnType for RInteger {
    fn mkType(nm: &NodeManager) -> TypeNode {
        nm.integerType()
    }
}

/// Type check returns the real sort
pub struct RReal;
impl ReturnType for RReal {
    fn mkType(nm: &NodeManager) -> TypeNode {
        nm.realType()
    }
}

/// Type check returns the regexp sort
pub struct RRegExp;
impl ReturnType for RRegExp {
    fn mkType(nm: &NodeManager) -> TypeNode {
        nm.regExpType()
    }
}

/// Type check returns the string sort
pub struct RString;
impl ReturnType for RString {
    fn mkType(nm: &NodeManager) -> TypeNode {
        nm.stringType()
    }
}

/// Argument does not exist
pub struct ANone;
impl ArgType for ANone {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        Assert!(arg >= n.getNumChildren());
        true
    }
    const typeName: &'static str = "<none>";
}

/// Argument is optional
pub struct AOptional<A>(PhantomData<A>);
impl<A: ArgType> ArgType for AOptional<A> {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        if arg < n.getNumChildren() {
            return A::checkArg(n, arg);
        }
        true
    }
    const typeName: &'static str = A::typeName;
}

/// Argument is an integer
pub struct AInteger;
impl ArgType for AInteger {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        let t = n[arg].getTypeOrNull(None);
        t.isInteger() || t.isFullyAbstract()
    }
    const typeName: &'static str = "integer";
}

/// Argument is a real
pub struct AReal;
impl ArgType for AReal {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        let t = n[arg].getTypeOrNull(None);
        t.isReal() || t.isFullyAbstract()
    }
    const typeName: &'static str = "real";
}

/// Argument is a real or an integer
pub struct ARealOrInteger;
impl ArgType for ARealOrInteger {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        let t = n[arg].getTypeOrNull(None);
        t.isRealOrInt() || t.isFullyAbstract()
    }
    const typeName: &'static str = "real or integer";
}

/// Argument is a regexp
pub struct ARegExp;
impl ArgType for ARegExp {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        let t = n[arg].getTypeOrNull(None);
        t.isRegExp() || t.isFullyAbstract()
    }
    const typeName: &'static str = "regexp";
}

/// Argument is a string
pub struct AString;
impl ArgType for AString {
    fn checkArg(n: &TNode, arg: usize) -> bool {
        let t = n[arg].getTypeOrNull(None);
        t.isString() || t.isFullyAbstract()
    }
    const typeName: &'static str = "string";
}

/// The SimpleTypeRule template can be used to obtain a simple type rule by
/// defining a return type and the argument types (up to three arguments are
/// supported).
pub struct SimpleTypeRule<R, A0 = ANone, A1 = ANone, A2 = ANone>(PhantomData<(R, A0, A1, A2)>);

impl<R: ReturnType, A0: ArgType, A1: ArgType, A2: ArgType> SimpleTypeRule<R, A0, A1, A2> {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        R::mkType(nm)
    }

    pub fn computeType(
        nm: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if check {
            if !A0::checkArg(n, 0) {
                if let Some(errOut) = errOut {
                    stream!(
                        errOut,
                        "Expecting a ",
                        A0::typeName,
                        " term as the first argument in '",
                        n.getKind(),
                        "'"
                    );
                }
                return TypeNode::null();
            }
            if !A1::checkArg(n, 1) {
                if let Some(errOut) = errOut {
                    stream!(
                        errOut,
                        "Expecting a ",
                        A1::typeName,
                        " term as the second argument in '",
                        n.getKind(),
                        "'"
                    );
                }
                return TypeNode::null();
            }
            if !A2::checkArg(n, 2) {
                if let Some(errOut) = errOut {
                    stream!(
                        errOut,
                        "Expecting a ",
                        A2::typeName,
                        " term as the third argument in '",
                        n.getKind(),
                        "'"
                    );
                }
                return TypeNode::null();
            }
        }
        R::mkType(nm)
    }
}

/// The SimpleTypeRuleVar template can be used to obtain a simple type rule
/// for operators with a variable number of arguments. It takes the return
/// type and the type of the arguments as template parameters.
pub struct SimpleTypeRuleVar<R, A>(PhantomData<(R, A)>);

impl<R: ReturnType, A: ArgType> SimpleTypeRuleVar<R, A> {
    pub fn preComputeType(nm: &NodeManager, _n: &TNode) -> TypeNode {
        R::mkType(nm)
    }

    pub fn computeType(
        nm: &NodeManager,
        n: &TNode,
        check: bool,
        errOut: Option<&mut dyn ostream>,
    ) -> TypeNode {
        if check {
            for i in 0..n.getNumChildren() {
                if !A::checkArg(n, i) {
                    if let Some(errOut) = errOut {
                        stream!(
                            errOut,
                            "Expecting a ",
                            A::typeName,
                            " term as argument ",
                            i,
                            " in '",
                            n.getKind(),
                            "'"
                        );
                    }
                    return TypeNode::null();
                }
            }
        }
        R::mkType(nm)
    }
}
