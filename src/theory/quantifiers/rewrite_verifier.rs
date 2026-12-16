//! Port of src/theory/quantifiers/rewrite_verifier.{h,cpp}.
//!
//! rewrite_verifier
//!
//! eikon: `RewriteVerifier` implements the trait `ExprMiner`, and holds
//! `ExprMiner_data` as its `base` (docs/porting.md, "Inheritance and virtual
//! methods"). The output stream of `checkEquivalent`, a possibly null
//! pointer in cvc5, is an `Option<&mut dyn ostream>`. The `Trace`
//! statements are not ported.

use std::rc::Rc;

use crate::base::ostream::{endl, ostream, stringstream};
use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::node_algorithm as expr;
use crate::smt::env::Env;
use crate::theory::quantifiers::expr_miner::{ExprMiner, ExprMiner_data};
use crate::util::hash::HashSet;
use crate::{Assert, DebugUnhandled, Warning, stream};

/// RewriteVerifier, which tests the rewritten form of terms provided to
/// addTerm.
pub struct RewriteVerifier {
    base: ExprMiner_data,
}

impl RewriteVerifier {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: ExprMiner_data::new(env),
        }
    }

    /// check equivalent
    ///
    /// Check whether bv and bvr are equivalent on all sample points, print
    /// an error if not. Used with --sygus-rr-verify.
    ///
    /// @param bv The original term
    /// @param bvr The rewritten form of bvr
    /// @param out The output stream to write if the rewrite was unsound.
    fn checkEquivalent(&self, bv: &Node, bvr: &Node, out: Option<&mut dyn ostream>) -> bool {
        if bv == bvr {
            return true;
        }
        let d_sampler = self.base.d_sampler.borrow().as_ref().map(|s| s.get());
        let Some(d_sampler) = d_sampler.filter(|s| s.getNumSamplePoints() != 0) else {
            DebugUnhandled!("Expected a sampler to test rewrites");
            return true;
        };
        let d_vars = self.base.d_vars.borrow();
        // check if it has variables from d_vars, if not, we only test one point
        let mut syms: HashSet<Node> = HashSet::default();
        expr::getFreeVariables(bv, &mut syms);
        let hasVar = syms.iter().any(|sym| d_vars.contains(sym));
        let npoints = if hasVar {
            d_sampler.getNumSamplePoints() as usize
        } else {
            1
        };

        // see if they evaluate to same thing on all sample points
        let mut ptDisequal = false;
        let mut ptDisequalConst = false;
        let mut pt_index = 0;
        let mut bve = Node::null();
        let mut bvre = Node::null();
        // if we don't have variables from sample, further points don't matter
        for i in 0..npoints {
            // do not use the rewriter in the calls to evaluate here
            let pt = d_sampler.getSamplePoint(i);
            Assert!(pt.len() == d_vars.len());
            bve = self.base.base.evaluate(bv, &d_vars, &pt, false);
            bvre = self.base.base.evaluate(bvr, &d_vars, &pt, false);
            if bve != bvre {
                ptDisequal = true;
                pt_index = i;
                if bve.isConst() && bvre.isConst() {
                    ptDisequalConst = true;
                    break;
                }
            }
        }
        // bv and bvr should be equivalent under examples
        if ptDisequal {
            let mut vars: Vec<Node> = Vec::new();
            d_sampler.getVariables(&mut vars);
            let pt = d_sampler.getSamplePoint(pt_index);
            Assert!(vars.len() == pt.len());
            let mut ptOut = stringstream::new();
            for (v, p) in vars.iter().zip(pt.iter()) {
                stream!(&mut ptOut, "  ", v, " -> ", p, endl);
            }
            if !ptDisequalConst {
                let out = self.base.base.verbose(1);
                stream!(
                    &mut *out.borrow_mut(),
                    "Warning: ",
                    bv,
                    " and ",
                    bvr,
                    " evaluate to different (non-constant) values on point:",
                    endl
                );
                stream!(&mut *out.borrow_mut(), ptOut.str());
                return true;
            }
            // we have detected unsoundness in the rewriter
            // debugging information
            if let Some(out) = out {
                stream!(
                    &mut *out,
                    "find-synth: terms ",
                    bv,
                    " and ",
                    bvr,
                    " are not equivalent for :",
                    endl
                );
                stream!(&mut *out, ptOut.str());
                Assert!(bve != bvre);
                stream!(
                    &mut *out,
                    "where they evaluate to ",
                    &bve,
                    " and ",
                    &bvre,
                    endl
                );
            }
            return false;
        }
        true
    }
}

impl ExprMiner for RewriteVerifier {
    fn ExprMiner_data(&self) -> &ExprMiner_data {
        &self.base
    }

    /// Add term to this module, which may add an equality of the form
    /// (= n Rewriter::rewrite(n)) to rewrites if we discover the rewrite is
    /// unsound.
    fn addTerm(&self, n: &Node, rewrites: &mut Vec<Node>) -> bool {
        let nr = self.base.base.rewrite(n);
        if !self.checkEquivalent(n, &nr, None) {
            let mut ss = stringstream::new();
            self.checkEquivalent(n, &nr, Some(&mut ss));
            Warning!(ss.str());
            rewrites.push(n.eqNode(&nr));
            return true;
        }
        false
    }
}
