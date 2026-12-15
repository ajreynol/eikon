//! Port of src/proof/eo/eo_print_channel.{h,cpp}.
//!
//! Print channels for Eunoia proofs.
//!
//! eikon: the let binding is always given. The safe build does not accept
//! the expert option --proof-dag-global, which is true by default, and with
//! it the printer always uses one (docs/porting.md, "Safe mode decides the
//! scope"); the printing without it is left out. The channels share the printer's let binding
//! (`Rc<RefCell<LetBinding>>`), which cvc5's point at. cvc5's
//! `EoPrintChannelOut::d_termLetPrefix` and `EoPrintChannelPre::d_keep`,
//! which nothing reads, are left out (docs/cvc5-changes.md, "Code that
//! nothing reaches"); the constructor still takes the prefix.

use std::cell::RefCell;
use std::rc::Rc;

use crate::base::ostream::{endl, ostream};
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::printer::let_binding::LetBinding;
use crate::printer::printer::Printer;
use crate::proof::trust_id::{TrustId, getTrustId};
use crate::rewriter::rewrites::getRewriteRule;
use crate::util::hash::HashSet;
use crate::{Assert, ProofRewriteRule, ProofRule, stream};

/// Eunoia proofs are printed in two phases: the first phase computes the
/// letification of terms in the proof as well as other information that is
/// required for printing the preamble of the proof. The second phase prints
/// the proof to an output stream. This is the base class for these two
/// phases.
pub trait EoPrintChannel {
    /// Print node n
    fn printNode(&mut self, n: &Node);
    /// Print type node n
    fn printTypeNode(&mut self, tn: &TypeNode);
    /// Print assume
    fn printAssume(&mut self, n: &Node, i: usize, isPush: bool);
    /// Print step
    /// @param rname The rule name.
    /// @param n The (optional) conclusion.
    /// @param i The identifier for the step.
    /// @param premises The list of identifiers of premises
    /// @param args The arguments of the proof rule.
    /// @param isPop Whether this is a step-pop command.
    fn printStep(
        &mut self,
        rname: &str,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        isPop: bool,
    );
    /// Print trust step
    fn printTrustStep(
        &mut self,
        r: ProofRule,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        conc: &Node,
    );
    /// eikon: the stream of a channel that prints the proof as text, on
    /// which the printer also prints the declarations and the let list.
    /// pathos's channel (eo_pathos_channel) takes the proof as terms, and has
    /// none.
    fn getTextStream(&mut self) -> Option<&mut dyn ostream> {
        None
    }
}

/// Prints the proof to output stream d_out
pub struct EoPrintChannelOut<'a> {
    /// The output stream
    d_out: &'a mut dyn ostream,
    /// The let binding
    d_lbind: Rc<RefCell<LetBinding>>,
    /// The set of ProofRule that we have output a warning about, i.e. the
    /// rules associated with trusted steps.
    d_warnedRules: HashSet<ProofRule>,
    /// Are we tracking warned rules?
    d_trackWarn: bool,
}

impl<'a> EoPrintChannelOut<'a> {
    pub fn new(
        out: &'a mut dyn ostream,
        lbind: &Rc<RefCell<LetBinding>>,
        _tprefix: &str,
        trackWarn: bool,
    ) -> Self {
        Self {
            d_out: out,
            d_lbind: Rc::clone(lbind),
            d_warnedRules: HashSet::default(),
            d_trackWarn: trackWarn,
        }
    }

    /// Print node to stream in the expected Eunoia format.
    ///
    /// eikon: given the let binding, as the stream is often this channel's.
    pub fn printNodeInternal(out: &mut dyn ostream, lbind: &RefCell<LetBinding>, n: &Node) {
        // use the toStream with custom letification method
        <dyn Printer>::getPrinter(out).toStream_lbind(out, &n.into(), Some(&lbind.borrow()), true);
    }

    /// Print type node to stream in the expected Eunoia format.
    pub fn printTypeNodeInternal(out: &mut dyn ostream, tn: &TypeNode) {
        tn.toStream(out);
    }

    pub fn getOStream(&mut self) -> &mut dyn ostream {
        &mut *self.d_out
    }

    /// Helper for print steps. We set reqPremises to true if we require
    /// printing premises even if empty.
    #[allow(clippy::too_many_arguments)]
    fn printStepInternal(
        &mut self,
        rname: &str,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        isPop: bool,
        reqPremises: bool,
    ) {
        let out = &mut *self.d_out;
        stream!(out, "(", if isPop { "step-pop" } else { "step" }, " @p", i);
        if !n.isNull() {
            stream!(out, " ");
            Self::printNodeInternal(out, &self.d_lbind, n);
        }
        stream!(out, " :rule ", rname);
        // if reqPremises is true, we print even if empty
        if !premises.is_empty() || reqPremises {
            stream!(out, " :premises (");
            for (j, p) in premises.iter().enumerate() {
                if j > 0 {
                    stream!(out, " ");
                }
                stream!(out, "@p", p);
            }
            stream!(out, ")");
        }
        if !args.is_empty() {
            stream!(out, " :args (");
            for (j, a) in args.iter().enumerate() {
                if j > 0 {
                    stream!(out, " ");
                }
                Self::printNodeInternal(out, &self.d_lbind, a);
            }
            stream!(out, ")");
        }
        stream!(out, ")", endl);
    }
}

impl EoPrintChannel for EoPrintChannelOut<'_> {
    fn printNode(&mut self, n: &Node) {
        stream!(&mut *self.d_out, " ");
        Self::printNodeInternal(&mut *self.d_out, &self.d_lbind, n);
    }

    fn printTypeNode(&mut self, tn: &TypeNode) {
        stream!(&mut *self.d_out, " ");
        Self::printTypeNodeInternal(&mut *self.d_out, tn);
    }

    fn printAssume(&mut self, n: &Node, i: usize, isPush: bool) {
        Assert!(!n.isNull());
        stream!(
            &mut *self.d_out,
            "(",
            if isPush { "assume-push" } else { "assume" },
            " @p",
            i
        );
        self.printNode(n);
        stream!(&mut *self.d_out, ")", endl);
    }

    fn printStep(
        &mut self,
        rname: &str,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        isPop: bool,
    ) {
        self.printStepInternal(rname, n, i, premises, args, isPop, false);
    }

    fn printTrustStep(
        &mut self,
        r: ProofRule,
        n: &Node,
        i: usize,
        premises: &[usize],
        args: &[Node],
        nc: &Node,
    ) {
        Assert!(!nc.isNull());
        let out = &mut *self.d_out;
        if self.d_trackWarn && self.d_warnedRules.insert(r) {
            stream!(out, "; WARNING: add trust step for ", r, endl);
        }
        stream!(out, "; trust ", r);
        if r == ProofRule::DSL_REWRITE || r == ProofRule::THEORY_REWRITE {
            let mut di = ProofRewriteRule::NONE;
            if getRewriteRule(&args[0], &mut di) {
                stream!(out, " ", di);
            }
        } else if r == ProofRule::TRUST {
            let mut tid = TrustId::NONE;
            if getTrustId(&args[0], &mut tid) {
                stream!(out, " ", tid);
            }
        }
        stream!(out, endl);
        // trust takes a premise-list which must be specified even if empty
        self.printStepInternal(
            "trust",
            n,
            i,
            premises,
            std::slice::from_ref(nc),
            false,
            true,
        );
    }

    fn getTextStream(&mut self) -> Option<&mut dyn ostream> {
        Some(&mut *self.d_out)
    }
}

/// Run on the proof before it is printed, and does two preparation steps:
/// - Computes the letification of nodes that appear in the proof.
/// - Computes the set of variables that appear in the proof.
pub struct EoPrintChannelPre {
    /// The let binding
    d_lbind: Rc<RefCell<LetBinding>>,
}

impl EoPrintChannelPre {
    pub fn new(lbind: &Rc<RefCell<LetBinding>>) -> Self {
        Self {
            d_lbind: Rc::clone(lbind),
        }
    }

    /// Process that we will print node n in the final proof
    fn processInternal(&mut self, n: &Node) {
        self.d_lbind.borrow_mut().process(n);
    }
}

impl EoPrintChannel for EoPrintChannelPre {
    fn printNode(&mut self, n: &Node) {
        self.d_lbind.borrow_mut().process(n);
    }

    fn printTypeNode(&mut self, _tn: &TypeNode) {
        // current do nothing
    }

    fn printAssume(&mut self, n: &Node, _i: usize, _isPush: bool) {
        self.processInternal(n);
    }

    fn printStep(
        &mut self,
        _rname: &str,
        n: &Node,
        _i: usize,
        _premises: &[usize],
        args: &[Node],
        _isPop: bool,
    ) {
        if !n.isNull() {
            self.processInternal(n);
        }
        for a in args {
            self.processInternal(a);
        }
    }

    fn printTrustStep(
        &mut self,
        _r: ProofRule,
        _n: &Node,
        _i: usize,
        _premises: &[usize],
        _args: &[Node],
        nc: &Node,
    ) {
        Assert!(!nc.isNull());
        self.processInternal(nc);
    }
}
