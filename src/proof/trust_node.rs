//! Port of src/proof/trust_node.{h,cpp}.
//!
//! Proof obligations for conflicts, lemmas, explanations and rewrites. A trust
//! node is not a verified result. Nonowning generator links use Weak, as in the
//! lazy proof generators; their owners must keep the generators alive.

use crate::base::ostream::{StreamOut, ostream};
use crate::options::options::Options;
use crate::proof::proof_ensure_closed::pfgEnsureClosed;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::{Assert, Kind, Node, stream};
use std::fmt;
use std::rc::{Rc, Weak};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TrustNodeKind {
    CONFLICT,
    LEMMA,
    PROP_EXP,
    REWRITE,
    INVALID,
}
impl TrustNodeKind {
    pub fn toString(self) -> &'static str {
        match self {
            Self::CONFLICT => "CONFLICT",
            Self::LEMMA => "LEMMA",
            Self::PROP_EXP => "PROP_EXP",
            Self::REWRITE => "REWRITE",
            Self::INVALID => "?",
        }
    }
}
impl fmt::Display for TrustNodeKind {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(self.toString())
    }
}

#[derive(Clone)]
pub struct TrustNode {
    d_tnk: TrustNodeKind,
    d_proven: Node,
    d_gen: Option<Weak<dyn ProofGenerator>>,
}
impl Default for TrustNode {
    fn default() -> Self {
        Self::null()
    }
}
impl TrustNode {
    pub fn mkTrustConflict(conf: &Node, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        let key = Self::getConflictProven(conf);
        Assert!(g.is_none_or(|g| g.hasProofFor(&key)));
        Self::new(TrustNodeKind::CONFLICT, key, g)
    }
    pub fn mkTrustLemma(lem: &Node, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        let key = Self::getLemmaProven(lem);
        Assert!(g.is_none_or(|g| g.hasProofFor(&key)));
        Self::new(TrustNodeKind::LEMMA, key, g)
    }
    pub fn mkTrustPropExp(lit: &Node, exp: &Node, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        let key = Self::getPropExpProven(lit, exp);
        Assert!(g.is_none_or(|g| g.hasProofFor(&key)));
        Self::new(TrustNodeKind::PROP_EXP, key, g)
    }
    pub fn mkTrustRewrite(n: &Node, nr: &Node, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        let key = Self::getRewriteProven(n, nr);
        Assert!(g.is_none_or(|g| g.hasProofFor(&key)));
        Self::new(TrustNodeKind::REWRITE, key, g)
    }
    pub fn mkReplaceGenTrustNode(orig: &Self, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        Self::new(orig.getKind(), orig.getProven(), g)
    }
    pub fn mkTrustNode(tnk: TrustNodeKind, p: &Node, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        Self::new(tnk, p.clone(), g)
    }
    pub fn null() -> Self {
        Self::new(TrustNodeKind::INVALID, Node::null(), None)
    }
    fn new(tnk: TrustNodeKind, p: Node, g: Option<&Rc<dyn ProofGenerator>>) -> Self {
        Assert!(!p.isNull() || g.is_none());
        Self {
            d_tnk: tnk,
            d_proven: p,
            d_gen: g.map(Rc::downgrade),
        }
    }
    pub fn getKind(&self) -> TrustNodeKind {
        self.d_tnk
    }
    pub fn getNode(&self) -> Node {
        match self.d_tnk {
            TrustNodeKind::LEMMA => self.d_proven.clone(),
            TrustNodeKind::REWRITE => Node::from(&self.d_proven[1]),
            _ => Node::from(&self.d_proven[0]),
        }
    }
    pub fn getProven(&self) -> Node {
        self.d_proven.clone()
    }
    pub fn getGenerator(&self) -> Option<Rc<dyn ProofGenerator>> {
        self.d_gen
            .as_ref()
            .map(|g| g.upgrade().expect("proof generator outlived its owner"))
    }
    pub fn isNull(&self) -> bool {
        self.d_proven.isNull()
    }
    pub fn toProofNode(&self) -> Option<Pf> {
        self.getGenerator()?.getProofFor(&self.d_proven)
    }
    pub fn getConflictProven(conf: &Node) -> Node {
        conf.notNode()
    }
    pub fn getLemmaProven(lem: &Node) -> Node {
        lem.clone()
    }
    pub fn getPropExpProven(lit: &Node, exp: &Node) -> Node {
        lit.getNodeManager().mkNode(Kind::IMPLIES, (exp, lit))
    }
    pub fn getRewriteProven(n: &Node, nr: &Node) -> Node {
        n.eqNode(nr)
    }
    pub fn debugCheckClosed(&self, opts: &Options, c: &str, ctx: &str, reqNullGen: bool) {
        let pg = self.getGenerator();
        pfgEnsureClosed(opts, &self.d_proven, pg.as_deref(), c, ctx, reqNullGen);
    }
    pub fn identifyGenerator(&self) -> String {
        self.getGenerator()
            .map_or_else(|| "null".to_string(), |g| g.identify())
    }
}
impl StreamOut for TrustNode {
    fn stream_out(&self, out: &mut dyn ostream) {
        stream!(
            out,
            "(",
            self.getKind(),
            " ",
            self.getProven(),
            " ",
            self.identifyGenerator(),
            ")"
        );
    }
}
