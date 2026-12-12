//! Port of src/proof/conv_seq_proof_generator.{h,cpp}: the sequence of term
//! conversion proof generators, which proves t_0 = t_n for t_n the result of
//! converting t_0 by each of its components in turn.
//!
//! The context is required: cvc5's default, none, would make the map of
//! converted terms dereference a null context (see "Code that nothing
//! reaches" in docs/cvc5-changes.md). The components are nonowning links, as
//! a lazy proof's generators are: their owner keeps them in `Rc`s. Tracing is
//! not ported, and the error for a mismatched conclusion does not suggest the
//! trace that would list the conversions.

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::proof::trust_node::TrustNode;
use crate::{AlwaysAssert, Assert, Unhandled};
use std::rc::{Rc, Weak};

/// The map from a term and the index of a component to the term that
/// component converts it to.
type NodeIndexNodeMap = CDHashMap<(Node, usize), Node>;

pub struct TConvSeqProofGenerator {
    /// The proof node manager
    d_pnm: Rc<ProofNodeManager>,
    /// The term conversion generators
    d_tconvs: Vec<Weak<dyn ProofGenerator>>,
    /// the set of converted terms
    d_converted: NodeIndexNodeMap,
    /// Name identifier
    d_name: String,
}

impl TConvSeqProofGenerator {
    /// `pnm` constructs the proofs, `ts` are the component term conversion
    /// generators, applied in sequence, and `c` is the context that this
    /// class depends on.
    pub fn new(
        pnm: &Rc<ProofNodeManager>,
        ts: &[Rc<dyn ProofGenerator>],
        c: &Context,
        name: Option<&str>,
    ) -> Self {
        let d_tconvs: Vec<_> = ts.iter().map(Rc::downgrade).collect();
        AlwaysAssert!(
            !d_tconvs.is_empty(),
            "TConvSeqProofGenerator::TConvSeqProofGenerator: expecting non-empty sequence"
        );
        TConvSeqProofGenerator {
            d_pnm: pnm.clone(),
            d_tconvs,
            d_converted: CDHashMap::new(c),
            d_name: name.unwrap_or("TConvSeqProofGenerator").to_owned(),
        }
    }

    /// Indicate that the index^th proof generator converts term t to s. This
    /// should be called for a unique s for each (t, index). It must be the
    /// case that d_tconv[index] can provide a proof for t = s in the remainder
    /// of the context maintained by this class.
    pub fn registerConvertedTerm(&self, t: &Node, s: &Node, index: usize) {
        if t == s {
            // no need
            return;
        }
        let key = (t.clone(), index);
        self.d_converted.index(&key).set(s);
    }

    /// Get subsequence proof for f, with given start and end steps
    /// (inclusive).
    pub fn getSubsequenceProofFor(&self, f: &Node, start: usize, end: usize) -> Option<Pf> {
        Assert!(end < self.d_tconvs.len());
        if f.getKind() != Kind::EQUAL {
            Unhandled!(
                "TConvSeqProofGenerator::getProofFor: {}: fail, non-equality {}",
                self.identify(),
                f.toString()
            );
        }
        // start with the left hand side of the equality
        let mut curr = Node::from(&f[0]);
        // proofs forming transitivity chain
        let mut transChildren: Vec<Pf> = Vec::new();
        // convert the term in sequence
        for i in start..=end {
            let currKey = (curr.clone(), i);
            // if we provided a conversion at this index via
            // registerConvertedTerm
            if let Some(itc) = self.d_converted.find(&currKey) {
                let next = itc.get().clone();
                let eq = curr.eqNode(&next);
                let pf = self.d_tconvs[i].get().getProofFor(&eq);
                // a component must prove its step: with a null proof, cvc5's
                // mkTrans returns it for a single step (in a production
                // build) and dereferences it for several; eikon panics
                transChildren.push(pf.expect("conversion step without a proof"));
                curr = next;
            }
        }
        // should end up with the right hand side of the equality
        if curr != f[1] {
            // unexpected
            Unhandled!(
                "TConvSeqProofGenerator::getProofFor: {}: failed, mismatch\n                    source: {}\nexpected after conversions: {}\n  actual after conversions: {}\n",
                self.identify(),
                f[0].toString(),
                f[1].toString(),
                curr.toString()
            );
        }
        // otherwise, make transitivity
        self.d_pnm.mkTrans(&transChildren, f)
    }

    /// Make trust node from a sequence of converted terms. The number of
    /// terms in cterms should be 1 + the number of component proof generators
    /// maintained by this class. This selects a proof generator that is
    /// capable of proving cterms[0] = cterms[cterms.size()-1], which is either
    /// this generator, or one of the component proof generators, if only one
    /// step rewrote. In the former case, all steps are registered to this
    /// class.
    pub fn mkTrustRewriteSequence(self: &Rc<Self>, cterms: &[Node]) -> TrustNode {
        Assert!(cterms.len() == self.d_tconvs.len() + 1);
        if cterms[0] == cterms[cterms.len() - 1] {
            return TrustNode::null();
        }
        let mut useThis = false;
        let mut pg: Option<Rc<dyn ProofGenerator>> = None;
        for i in 0..self.d_tconvs.len() {
            if cterms[i] == cterms[i + 1] {
                continue;
            } else if pg.is_none() {
                // Maybe the i^th generator can explain it alone, which must be
                // the case if there is only one position in the sequence where
                // the term changes. We may overwrite pg with this class if
                // another step is encountered in this loop.
                pg = Some(self.d_tconvs[i].get());
            } else {
                // need more than a single generator, use this class
                useThis = true;
                break;
            }
        }
        if useThis {
            pg = Some(self.clone());
            // if more than two steps, we must register each conversion step
            for i in 0..self.d_tconvs.len() {
                self.registerConvertedTerm(&cterms[i], &cterms[i + 1], i);
            }
        }
        Assert!(pg.is_some());
        TrustNode::mkTrustRewrite(&cterms[0], &cterms[cterms.len() - 1], pg.as_ref())
    }
}

impl ProofGenerator for TConvSeqProofGenerator {
    /// Get the proof for formula f, which must be t_0 = t_n where t_n is
    /// obtained by converting t_0, in order, based on the calls to
    /// registerConvertedTerm.
    fn getProofFor(&self, f: &Node) -> Option<Pf> {
        self.getSubsequenceProofFor(f, 0, self.d_tconvs.len() - 1)
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}
