//! Port of src/proof/method_id.{h,cpp}.

use std::fmt;

use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::{Node, NodeManager, Rational, TNode};

/// Rewriting and substitution methods used in proof rule arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum MethodId {
    RW_REWRITE,
    RW_EXT_REWRITE,
    RW_EXT_REWRITE_AGG,
    RW_REWRITE_EQ_EXT,
    RW_EVALUATE,
    RW_IDENTITY,
    RW_REWRITE_THEORY_PRE,
    RW_REWRITE_THEORY_POST,
    SB_DEFAULT,
    SB_LITERAL,
    SB_FORMULA,
    SBA_SEQUENTIAL,
    SBA_SIMUL,
    SBA_FIXPOINT,
}

use MethodId::*;

const METHODS: [MethodId; 14] = [
    RW_REWRITE,
    RW_EXT_REWRITE,
    RW_EXT_REWRITE_AGG,
    RW_REWRITE_EQ_EXT,
    RW_EVALUATE,
    RW_IDENTITY,
    RW_REWRITE_THEORY_PRE,
    RW_REWRITE_THEORY_POST,
    SB_DEFAULT,
    SB_LITERAL,
    SB_FORMULA,
    SBA_SEQUENTIAL,
    SBA_SIMUL,
    SBA_FIXPOINT,
];

impl fmt::Display for MethodId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

pub fn mkMethodId(nm: &NodeManager, id: MethodId) -> Node {
    nm.mkConstInt(&Rational::from(id as u32))
}

pub fn getMethodId(n: &TNode) -> Option<MethodId> {
    let mut index = 0;
    if !<dyn ProofRuleChecker>::getUInt32(n, &mut index) {
        return None;
    }
    METHODS.get(index as usize).copied()
}

pub fn getMethodIds(args: &[Node], index: usize) -> Option<(MethodId, MethodId, MethodId)> {
    let mut ids = [SB_DEFAULT, SBA_SEQUENTIAL, RW_REWRITE];
    if let Some(methods) = args.get(index..) {
        for (id, arg) in ids.iter_mut().zip(methods) {
            *id = getMethodId(arg)?;
        }
    }
    let [ids, ida, idr] = ids;
    Some((ids, ida, idr))
}

pub fn addMethodIds(
    nm: &NodeManager,
    args: &mut Vec<Node>,
    ids: MethodId,
    ida: MethodId,
    idr: MethodId,
) {
    let ndefRewriter = idr != RW_REWRITE;
    let ndefApply = ida != SBA_SEQUENTIAL;
    if ids != SB_DEFAULT || ndefRewriter || ndefApply {
        args.push(mkMethodId(nm, ids));
    }
    if ndefApply || ndefRewriter {
        args.push(mkMethodId(nm, ida));
    }
    if ndefRewriter {
        args.push(mkMethodId(nm, idr));
    }
}
