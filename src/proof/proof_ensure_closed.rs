//! Port of src/proof/proof_ensure_closed.{h,cpp}.
//!
//! Eager checks of proof closure, optionally relative to allowed assumptions.
//! The safe build has no tracing, so trace-only checks and dumps are omitted.

use crate::expr::node::Node;
use crate::options::options::Options;
use crate::options::proof_options::ProofCheckMode;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::ProofNode;
use crate::proof::proof_node_algorithm::getFreeAssumptions;
use crate::{AlwaysAssert, Assert, Unreachable};

pub(super) fn closureChecking(opts: &Options) -> bool {
    opts.smt().produceProofs && opts.proof().proofCheck == ProofCheckMode::EAGER
}

// Snapshot the enabling options before invoking a generator, so no options
// borrow is held across its callback. The public functions read the same gate.
pub(super) fn ensureClosedWrtInternal(
    enabled: bool,
    proven: &Node,
    pg: Option<&dyn ProofGenerator>,
    pnp: Option<&ProofNode>,
    assumps: &[Node],
    ctx: &str,
    reqGen: bool,
) {
    if !enabled {
        return;
    }
    let generated;
    let pnp = if let Some(pn) = pnp {
        Assert!(pg.is_none());
        Some(pn)
    } else if let Some(pg) = pg {
        Assert!(!proven.isNull());
        generated = pg.getProofFor(proven);
        AlwaysAssert!(generated.is_some(), "null proof from generator in {ctx}");
        generated.as_deref()
    } else {
        if reqGen {
            Unreachable!("no proof generator in {ctx}");
        }
        None
    };
    let Some(pn) = pnp else { return };
    let mut free = Vec::new();
    getFreeAssumptions(pn, &mut free);
    AlwaysAssert!(
        free.iter().all(|fa| assumps.contains(fa)),
        "open proof in {ctx}"
    );
}

pub fn pfgEnsureClosed(
    opts: &Options,
    proven: &Node,
    pg: Option<&dyn ProofGenerator>,
    c: &str,
    ctx: &str,
    reqGen: bool,
) {
    pfgEnsureClosedWrt(opts, proven, pg, &[], c, ctx, reqGen);
}

pub fn pfgEnsureClosedWrt(
    opts: &Options,
    proven: &Node,
    pg: Option<&dyn ProofGenerator>,
    assumps: &[Node],
    _c: &str,
    ctx: &str,
    reqGen: bool,
) {
    Assert!(!proven.isNull());
    ensureClosedWrtInternal(
        closureChecking(opts),
        proven,
        pg,
        None,
        assumps,
        ctx,
        reqGen,
    );
}

pub fn pfnEnsureClosed(opts: &Options, pn: Option<&ProofNode>, c: &str, ctx: &str) {
    pfnEnsureClosedWrt(opts, pn, &[], c, ctx);
}

pub fn pfnEnsureClosedWrt(
    opts: &Options,
    pn: Option<&ProofNode>,
    assumps: &[Node],
    _c: &str,
    ctx: &str,
) {
    ensureClosedWrtInternal(
        closureChecking(opts),
        &Node::null(),
        None,
        pn,
        assumps,
        ctx,
        false,
    );
}
