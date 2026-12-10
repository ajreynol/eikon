//! Port of src/theory/bv/theory_bv_rewrite_rules.h.
//!
//! Incremental rule identifiers and the RewriteRule, ApplyRuleToChildren and
//! LinearRewriteStrategy templates, using the existing const-generic and
//! static-member trait conventions. Only identifiers with
//! active, ported implementations are declared.
//! The unused AllRewriteRules aggregate is omitted.
//! The 15 dead/undefined identifiers and the unused aggregate are omitted; see
//! "Dead BV constant-evaluation rules" in cvc5-changes.md.
//! Tracing is omitted, as in the safe build.

use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::{Assert, Kind, Unreachable};
use std::fmt;
use std::marker::PhantomData;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum RewriteRuleId {
    EmptyRule,
    ConcatFlatten,
    ConcatExtractMerge,
    ConcatConstantMerge,
    ExtractExtract,
    ExtractWhole,
    ExtractConcat,
    ExtractConstant,
    FailEq,
    SimplifyEq,
    ReflexivityEq,
    UgtEliminate,
    UgeEliminate,
    SgeEliminate,
    SgtEliminate,
    RedorEliminate,
    RedandEliminate,
    SubEliminate,
    SleEliminate,
    UleEliminate,
    RepeatEliminate,
    RotateLeftEliminate,
    RotateRightEliminate,
    NandEliminate,
    NorEliminate,
    XnorEliminate,
    SdivEliminate,
    SmodEliminate,
    SremEliminate,
    ZeroExtendEliminate,
    NegoEliminate,
    UaddoEliminate,
    SaddoEliminate,
    UmuloEliminate,
    SmuloEliminate,
    UsuboEliminate,
    SsuboEliminate,
    SdivoEliminate,
    SizeEliminate,
    EvalEquals,
    EvalConcat,
    EvalNot,
    EvalMult,
    EvalAdd,
    EvalUdiv,
    EvalUrem,
    EvalShl,
    EvalLshr,
    EvalAshr,
    EvalUlt,
    EvalUltBv,
    EvalUle,
    EvalExtract,
    EvalSignExtend,
    EvalNeg,
    EvalSlt,
    EvalSltBv,
    EvalSle,
    EvalITEBv,
    EvalComp,
    EvalConstBvSym,
    EvalEagerAtom,
    BvIteConstCond,
    BvIteEqualChildren,
    BvIteConstChildren,
    BvIteEqualCond,
    BvIteMergeThenIf,
    BvIteMergeElseIf,
    BvIteMergeThenElse,
    BvIteMergeElseElse,
    BvComp,
    ShlByConst,
    LshrByConst,
    AshrByConst,
    AndOrXorConcatPullUp,
    XorOnes,
    XorZero,
    NotIdemp,
    UltZero,
    UltSelf,
    UleZero,
    UleSelf,
    ZeroUle,
    UleMax,
    MultPow2,
    MultSlice,
    ExtractMultLeadingBit,
    NegIdemp,
    UdivPow2,
    UdivZero,
    UdivOne,
    UremPow2,
    UremOne,
    UremSelf,
    ShiftZero,
    UgtUrem,
    UltOne,
    UltOnes,
    SltSelf,
    MergeSignExtend,
    SignExtendEqConst,
    SignExtendUltConst,
    ZeroExtendUltConst,
    IneqElimConversion,
    ExtractNot,
    ExtractSignExtend,
    NegSub,
    NegAdd,
    FlattenAssocCommut,
    FlattenAssocCommutNoDuplicates,
    AddCombineLikeTerms,
    MultSimplify,
    MultDistribConst,
    MultDistrib,
    SolveEq,
    BitwiseEq,
    AndSimplify,
    OrSimplify,
    XorSimplify,
    BitwiseSlicing,
    UltAddOne,
    MultSltMult,
    BitConst,
}
pub use RewriteRuleId::*;

impl fmt::Display for RewriteRuleId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::EmptyRule => "EmptyRule",
            Self::ConcatFlatten => "ConcatFlatten",
            Self::ConcatExtractMerge => "ConcatExtractMerge",
            Self::ConcatConstantMerge => "ConcatConstantMerge",
            Self::ExtractExtract => "ExtractExtract",
            Self::ExtractWhole => "ExtractWhole",
            Self::ExtractConcat => "ExtractConcat",
            Self::ExtractConstant => "ExtractConstant",
            Self::FailEq => "FailEq",
            Self::SimplifyEq => "SimplifyEq",
            Self::ReflexivityEq => "ReflexivityEq",
            Self::UgtEliminate => "UgtEliminate",
            Self::UgeEliminate => "UgeEliminate",
            Self::SgeEliminate => "SgeEliminate",
            Self::SgtEliminate => "SgtEliminate",
            Self::RedorEliminate => "RedorEliminate",
            Self::RedandEliminate => "RedandEliminate",
            Self::SubEliminate => "SubEliminate",
            Self::SleEliminate => "SleEliminate",
            Self::UleEliminate => "UleEliminate",
            Self::RepeatEliminate => "RepeatEliminate",
            Self::RotateLeftEliminate => "RotateLeftEliminate",
            Self::RotateRightEliminate => "RotateRightEliminate",
            Self::NandEliminate => "NandEliminate",
            Self::NorEliminate => "NorEliminate",
            Self::XnorEliminate => "XnorEliminate",
            Self::SdivEliminate => "SdivEliminate",
            Self::SmodEliminate => "SmodEliminate",
            Self::SremEliminate => "SremEliminate",
            Self::ZeroExtendEliminate => "ZeroExtendEliminate",
            // Corrected upstream printer case; see "The BV rewrite-rule
            // printer omits EvalUltBv" in cvc5-changes.md.
            Self::NegoEliminate => "NegoEliminate",
            Self::UaddoEliminate => "UaddoEliminate",
            Self::SaddoEliminate => "SaddoEliminate",
            Self::UmuloEliminate => "UmuloEliminate",
            Self::SmuloEliminate => "SmuloEliminate",
            // Corrected upstream printer case; see "The BV rewrite-rule
            // printer omits EvalUltBv" in cvc5-changes.md.
            Self::UsuboEliminate => "UsuboEliminate",
            Self::SsuboEliminate => "SsuboEliminate",
            // Corrected upstream printer case; see "The BV rewrite-rule
            // printer omits EvalUltBv" in cvc5-changes.md.
            Self::SdivoEliminate => "SdivoEliminate",
            Self::SizeEliminate => "SizeEliminate",
            Self::EvalEquals => "EvalEquals",
            Self::EvalConcat => "EvalConcat",
            Self::EvalNot => "EvalNot",
            Self::EvalMult => "EvalMult",
            Self::EvalAdd => "EvalAdd",
            Self::EvalUdiv => "EvalUdiv",
            Self::EvalUrem => "EvalUrem",
            Self::EvalShl => "EvalShl",
            Self::EvalLshr => "EvalLshr",
            Self::EvalAshr => "EvalAshr",
            Self::EvalUlt => "EvalUlt",
            // Corrected upstream printer case; see "The BV rewrite-rule
            // printer omits EvalUltBv" in cvc5-changes.md.
            Self::EvalUltBv => "EvalUltBv",
            Self::EvalUle => "EvalUle",
            Self::EvalExtract => "EvalExtract",
            Self::EvalSignExtend => "EvalSignExtend",
            Self::EvalNeg => "EvalNeg",
            Self::EvalSlt => "EvalSlt",
            Self::EvalSltBv => "EvalSltBv",
            Self::EvalSle => "EvalSle",
            Self::EvalITEBv => "EvalITEBv",
            Self::EvalComp => "EvalComp",
            Self::EvalConstBvSym => "EvalConstBvSym",
            Self::EvalEagerAtom => "EvalEagerAtom",
            Self::BvIteConstCond => "BvIteConstCond",
            Self::BvIteEqualChildren => "BvIteEqualChildren",
            Self::BvIteConstChildren => "BvIteConstChildren",
            Self::BvIteEqualCond => "BvIteEqualCond",
            Self::BvIteMergeThenIf => "BvIteMergeThenIf",
            Self::BvIteMergeElseIf => "BvIteMergeElseIf",
            Self::BvIteMergeThenElse => "BvIteMergeThenElse",
            Self::BvIteMergeElseElse => "BvIteMergeElseElse",
            Self::BvComp => "BvComp",
            Self::ShlByConst => "ShlByConst",
            Self::LshrByConst => "LshrByConst",
            Self::AshrByConst => "AshrByConst",
            Self::AndOrXorConcatPullUp => "AndOrXorConcatPullUp",
            Self::XorOnes => "XorOnes",
            Self::XorZero => "XorZero",
            Self::NotIdemp => "NotIdemp",
            Self::UltZero => "UltZero",
            // Corrected upstream printer case; see "The BV rewrite-rule
            // printer omits EvalUltBv" in cvc5-changes.md.
            Self::UltSelf => "UltSelf",
            Self::UleZero => "UleZero",
            Self::UleSelf => "UleSelf",
            Self::ZeroUle => "ZeroUle",
            Self::UleMax => "UleMax",
            Self::MultPow2 => "MultPow2",
            Self::MultSlice => "MultSlice",
            Self::ExtractMultLeadingBit => "ExtractMultLeadingBit",
            Self::NegIdemp => "NegIdemp",
            Self::UdivPow2 => "UdivPow2",
            Self::UdivZero => "UdivZero",
            Self::UdivOne => "UdivOne",
            Self::UremPow2 => "UremPow2",
            Self::UremOne => "UremOne",
            Self::UremSelf => "UremSelf",
            Self::ShiftZero => "ShiftZero",
            Self::UgtUrem => "UgtUrem",
            Self::UltOne => "UltOne",
            Self::UltOnes => "UltOnes",
            // Corrected upstream printer case; see "The BV rewrite-rule
            // printer omits EvalUltBv" in cvc5-changes.md.
            Self::SltSelf => "SltSelf",
            Self::MergeSignExtend => "MergeSignExtend",
            Self::SignExtendEqConst => "SignExtendEqConst",
            Self::SignExtendUltConst => "SignExtendUltConst",
            Self::ZeroExtendUltConst => "ZeroExtendUltConst",
            Self::IneqElimConversion => "IneqElimConversion",
            Self::ExtractNot => "ExtractNot",
            Self::ExtractSignExtend => "ExtractSignExtend",
            Self::NegSub => "NegSub",
            Self::NegAdd => "NegAdd",
            Self::FlattenAssocCommut => "FlattenAssocCommut",
            Self::FlattenAssocCommutNoDuplicates => "FlattenAssocCommutNoDuplicates",
            Self::AddCombineLikeTerms => "AddCombineLikeTerms",
            Self::MultSimplify => "MultSimplify",
            Self::MultDistribConst => "MultDistribConst",
            Self::MultDistrib => "MultDistrib",
            Self::SolveEq => "SolveEq",
            Self::BitwiseEq => "BitwiseEq",
            Self::AndSimplify => "AndSimplify",
            Self::OrSimplify => "OrSimplify",
            Self::XorSimplify => "XorSimplify",
            Self::BitwiseSlicing => "BitwiseSlicing",
            Self::UltAddOne => "UltAddOne",
            Self::MultSltMult => "MultSltMult",
            Self::BitConst => "BitConst",
        })
    }
}

/// Static operations of a rule specialization or a child-rule adapter.
pub trait RewriteRuleImplementation {
    fn applies(node: &TNode) -> bool;
    fn apply(node: &TNode) -> Node;
    fn run<const checkApplies: bool>(node: &TNode) -> Node {
        if !checkApplies || Self::applies(node) {
            Assert!(checkApplies || Self::applies(node));
            Self::apply(node)
        } else {
            Node::from(node)
        }
    }
}

pub struct RewriteRule<const RULE: u32>(PhantomData<()>);
impl<const RULE: u32> RewriteRule<RULE>
where
    Self: RewriteRuleImplementation,
{
    pub fn applies(node: &TNode) -> bool {
        <Self as RewriteRuleImplementation>::applies(node)
    }
    pub fn run<const checkApplies: bool>(node: &TNode) -> Node {
        <Self as RewriteRuleImplementation>::run::<checkApplies>(node)
    }
}

impl RewriteRuleImplementation for RewriteRule<{ EmptyRule as u32 }> {
    fn applies(_node: &TNode) -> bool {
        false
    }
    fn apply(_node: &TNode) -> Node {
        Unreachable!()
    }
}

pub struct ApplyRuleToChildren<const KIND: i32, const RULE: u32>(PhantomData<()>);
impl<const KIND: i32, const RULE: u32> RewriteRuleImplementation for ApplyRuleToChildren<KIND, RULE>
where
    RewriteRule<RULE>: RewriteRuleImplementation,
{
    fn apply(node: &TNode) -> Node {
        let kind = Kind::new(KIND);
        if node.getKind() != kind {
            return RewriteRule::<RULE>::run::<true>(node);
        }
        let nm = node.getNodeManager();
        let mut result = NodeBuilder::new(&nm, Some(kind));
        for child in node {
            let _ = &mut result << &RewriteRule::<RULE>::run::<true>(child);
        }
        result.constructNode()
    }
    fn applies(node: &TNode) -> bool {
        if node.getKind() == Kind::new(KIND) {
            return true;
        }
        RewriteRule::<RULE>::applies(node)
    }
    fn run<const checkApplies: bool>(node: &TNode) -> Node {
        if !checkApplies || Self::applies(node) {
            Self::apply(node)
        } else {
            Node::from(node)
        }
    }
}
impl<const KIND: i32, const RULE: u32> ApplyRuleToChildren<KIND, RULE>
where
    RewriteRule<RULE>: RewriteRuleImplementation,
{
    pub fn apply(node: &TNode) -> Node {
        <Self as RewriteRuleImplementation>::apply(node)
    }
    pub fn applies(node: &TNode) -> bool {
        <Self as RewriteRuleImplementation>::applies(node)
    }
    pub fn run<const checkApplies: bool>(node: &TNode) -> Node {
        <Self as RewriteRuleImplementation>::run::<checkApplies>(node)
    }
}

pub struct LinearRewriteStrategy<
    R1,
    R2 = RewriteRule<{ EmptyRule as u32 }>,
    R3 = RewriteRule<{ EmptyRule as u32 }>,
    R4 = RewriteRule<{ EmptyRule as u32 }>,
    R5 = RewriteRule<{ EmptyRule as u32 }>,
    R6 = RewriteRule<{ EmptyRule as u32 }>,
    R7 = RewriteRule<{ EmptyRule as u32 }>,
    R8 = RewriteRule<{ EmptyRule as u32 }>,
    R9 = RewriteRule<{ EmptyRule as u32 }>,
    R10 = RewriteRule<{ EmptyRule as u32 }>,
    R11 = RewriteRule<{ EmptyRule as u32 }>,
    R12 = RewriteRule<{ EmptyRule as u32 }>,
    R13 = RewriteRule<{ EmptyRule as u32 }>,
    R14 = RewriteRule<{ EmptyRule as u32 }>,
    R15 = RewriteRule<{ EmptyRule as u32 }>,
    R16 = RewriteRule<{ EmptyRule as u32 }>,
    R17 = RewriteRule<{ EmptyRule as u32 }>,
    R18 = RewriteRule<{ EmptyRule as u32 }>,
    R19 = RewriteRule<{ EmptyRule as u32 }>,
    R20 = RewriteRule<{ EmptyRule as u32 }>,
>(
    PhantomData<(
        R1,
        R2,
        R3,
        R4,
        R5,
        R6,
        R7,
        R8,
        R9,
        R10,
        R11,
        R12,
        R13,
        R14,
        R15,
        R16,
        R17,
        R18,
        R19,
        R20,
    )>,
);
impl<
    R1: RewriteRuleImplementation,
    R2: RewriteRuleImplementation,
    R3: RewriteRuleImplementation,
    R4: RewriteRuleImplementation,
    R5: RewriteRuleImplementation,
    R6: RewriteRuleImplementation,
    R7: RewriteRuleImplementation,
    R8: RewriteRuleImplementation,
    R9: RewriteRuleImplementation,
    R10: RewriteRuleImplementation,
    R11: RewriteRuleImplementation,
    R12: RewriteRuleImplementation,
    R13: RewriteRuleImplementation,
    R14: RewriteRuleImplementation,
    R15: RewriteRuleImplementation,
    R16: RewriteRuleImplementation,
    R17: RewriteRuleImplementation,
    R18: RewriteRuleImplementation,
    R19: RewriteRuleImplementation,
    R20: RewriteRuleImplementation,
>
    LinearRewriteStrategy<
        R1,
        R2,
        R3,
        R4,
        R5,
        R6,
        R7,
        R8,
        R9,
        R10,
        R11,
        R12,
        R13,
        R14,
        R15,
        R16,
        R17,
        R18,
        R19,
        R20,
    >
{
    pub fn apply(node: &TNode) -> Node {
        let mut current = Node::from(node);
        if R1::applies(&current) {
            current = R1::run::<false>(&current);
        }
        if R2::applies(&current) {
            current = R2::run::<false>(&current);
        }
        if R3::applies(&current) {
            current = R3::run::<false>(&current);
        }
        if R4::applies(&current) {
            current = R4::run::<false>(&current);
        }
        if R5::applies(&current) {
            current = R5::run::<false>(&current);
        }
        if R6::applies(&current) {
            current = R6::run::<false>(&current);
        }
        if R7::applies(&current) {
            current = R7::run::<false>(&current);
        }
        if R8::applies(&current) {
            current = R8::run::<false>(&current);
        }
        if R9::applies(&current) {
            current = R9::run::<false>(&current);
        }
        if R10::applies(&current) {
            current = R10::run::<false>(&current);
        }
        if R11::applies(&current) {
            current = R11::run::<false>(&current);
        }
        if R12::applies(&current) {
            current = R12::run::<false>(&current);
        }
        if R13::applies(&current) {
            current = R13::run::<false>(&current);
        }
        if R14::applies(&current) {
            current = R14::run::<false>(&current);
        }
        if R15::applies(&current) {
            current = R15::run::<false>(&current);
        }
        if R16::applies(&current) {
            current = R16::run::<false>(&current);
        }
        if R17::applies(&current) {
            current = R17::run::<false>(&current);
        }
        if R18::applies(&current) {
            current = R18::run::<false>(&current);
        }
        if R19::applies(&current) {
            current = R19::run::<false>(&current);
        }
        if R20::applies(&current) {
            current = R20::run::<false>(&current);
        }
        current
    }
}
