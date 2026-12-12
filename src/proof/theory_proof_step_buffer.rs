//! Port of src/proof/theory_proof_step_buffer.{h,cpp}: a proof step buffer
//! with utilities for the builtin rules that apply substitutions and
//! rewriting, and for normalizing clauses.
//!
//! TheoryProofStepBuffer derives from ProofStepBuffer, which has no virtual
//! methods: it holds it as `base` and dereferences to it, as LazyCDProof
//! does to CDProof.

use std::ops::Deref;
use std::rc::Rc;

use crate::proof::method_id::{MethodId, addMethodIds};
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_step_buffer::ProofStepBuffer;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, ProofRule, TNode};

/// Class used to speculatively try and buffer a set of proof steps before
/// sending them to a proof object, extended with theory-specfic proof rule
/// utilities.
pub struct TheoryProofStepBuffer {
    base: ProofStepBuffer,
}

impl Deref for TheoryProofStepBuffer {
    type Target = ProofStepBuffer;
    fn deref(&self) -> &ProofStepBuffer {
        &self.base
    }
}

impl TheoryProofStepBuffer {
    pub fn new(
        pc: Option<&Rc<ProofChecker>>,
        ensureUnique: Option<bool>,
        autoSym: Option<bool>,
    ) -> Self {
        Self {
            base: ProofStepBuffer::new(pc, ensureUnique.unwrap_or(false), autoSym.unwrap_or(true)),
        }
    }

    //---------------------------- utilities builtin proof rules
    /// Apply equality introduction. If this method returns true, it adds
    /// proof step(s) to the buffer that conclude (= src tgt) from premises
    /// exp. In particular, it may attempt to apply the rule
    /// MACRO_SR_EQ_INTRO. This method should be applied when tgt is
    /// equivalent to src assuming exp.
    #[allow(clippy::too_many_arguments)]
    pub fn applyEqIntro(
        &self,
        src: &Node,
        tgt: &Node,
        exp: &[Node],
        ids: Option<MethodId>,
        ida: Option<MethodId>,
        idr: Option<MethodId>,
        useExpected: Option<bool>,
    ) -> bool {
        let mut args: Vec<Node> = Vec::new();
        args.push(src.clone());
        addMethodIds(
            &src.getNodeManager(),
            &mut args,
            ids.unwrap_or(MethodId::SB_DEFAULT),
            ida.unwrap_or(MethodId::SBA_SEQUENTIAL),
            idr.unwrap_or(MethodId::RW_REWRITE),
        );
        let mut added = false;
        let expected = src.eqNode(tgt);
        let res = self.tryStep_added(
            &mut added,
            ProofRule::MACRO_SR_EQ_INTRO,
            exp,
            &args,
            &if useExpected.unwrap_or(false) {
                expected.clone()
            } else {
                Node::null()
            },
        );
        if res.isNull() {
            // failed to apply
            return false;
        }
        // should have concluded the expected equality
        if res != expected {
            // did not provide the correct target
            if added {
                self.popStep();
            }
            return false;
        }
        // successfully proved src == tgt.
        true
    }

    /// Apply predicate transform. If this method returns true, it adds (at
    /// most one) proof step to the buffer that conclude tgt from premises src,
    /// exp. In particular, it may attempt to apply MACRO_SR_PRED_TRANSFORM.
    /// This method should be applied when src and tgt are equivalent formulas
    /// assuming exp.
    #[allow(clippy::too_many_arguments)]
    pub fn applyPredTransform(
        &self,
        src: &Node,
        tgt: &Node,
        exp: &[Node],
        ids: Option<MethodId>,
        ida: Option<MethodId>,
        idr: Option<MethodId>,
        useExpected: Option<bool>,
    ) -> bool {
        // symmetric equalities
        if self.d_autoSym && CDProof::isSame(&TNode::from(src), &TNode::from(tgt)) {
            return true;
        }
        let mut children: Vec<Node> = Vec::new();
        children.push(src.clone());
        let mut args: Vec<Node> = Vec::new();
        // try to prove that tgt rewrites to src
        children.extend_from_slice(exp);
        args.push(tgt.clone());
        addMethodIds(
            &src.getNodeManager(),
            &mut args,
            ids.unwrap_or(MethodId::SB_DEFAULT),
            ida.unwrap_or(MethodId::SBA_SEQUENTIAL),
            idr.unwrap_or(MethodId::RW_REWRITE),
        );
        let res = self.tryStep(
            ProofRule::MACRO_SR_PRED_TRANSFORM,
            &children,
            &args,
            &if useExpected.unwrap_or(false) {
                tgt.clone()
            } else {
                Node::null()
            },
        );
        if res.isNull() {
            // failed to apply
            return false;
        }
        // should definitely have concluded tgt
        Assert!(res == *tgt);
        true
    }

    /// Apply predicate introduction. If this method returns true, it adds
    /// proof step(s) to the buffer that conclude tgt from premises exp. In
    /// particular, it may attempt to apply the rule MACRO_SR_PRED_INTRO.
    /// This method should be applied when tgt is equivalent to true assuming
    /// exp.
    pub fn applyPredIntro(
        &self,
        tgt: &Node,
        exp: &[Node],
        ids: Option<MethodId>,
        ida: Option<MethodId>,
        idr: Option<MethodId>,
        useExpected: Option<bool>,
    ) -> bool {
        let mut args: Vec<Node> = Vec::new();
        args.push(tgt.clone());
        addMethodIds(
            &tgt.getNodeManager(),
            &mut args,
            ids.unwrap_or(MethodId::SB_DEFAULT),
            ida.unwrap_or(MethodId::SBA_SEQUENTIAL),
            idr.unwrap_or(MethodId::RW_REWRITE),
        );
        let res = self.tryStep(
            ProofRule::MACRO_SR_PRED_INTRO,
            exp,
            &args,
            &if useExpected.unwrap_or(false) {
                tgt.clone()
            } else {
                Node::null()
            },
        );
        if res.isNull() {
            return false;
        }
        Assert!(res == *tgt);
        true
    }

    /// Apply predicate elimination. This method returns the result of
    /// applying the rule MACRO_SR_PRED_ELIM on src, exp. The returned formula
    /// is equivalent to src assuming exp. If the return value is equivalent
    /// to src, then no proof step is added to this buffer, since this step
    /// is a no-op in this case.
    ///
    /// Notice that in contrast to the other rules above, predicate
    /// elimination never fails and proves a formula that is not
    /// necessarily provided by the caller.
    pub fn applyPredElim(
        &self,
        src: &Node,
        exp: &[Node],
        ids: Option<MethodId>,
        ida: Option<MethodId>,
        idr: Option<MethodId>,
    ) -> Node {
        let mut children: Vec<Node> = Vec::new();
        children.push(src.clone());
        children.extend_from_slice(exp);
        let mut args: Vec<Node> = Vec::new();
        addMethodIds(
            &src.getNodeManager(),
            &mut args,
            ids.unwrap_or(MethodId::SB_DEFAULT),
            ida.unwrap_or(MethodId::SBA_SEQUENTIAL),
            idr.unwrap_or(MethodId::RW_REWRITE),
        );
        let mut added = false;
        let srcRew = self.tryStep_added(
            &mut added,
            ProofRule::MACRO_SR_PRED_ELIM,
            &children,
            &args,
            &Node::null(),
        );
        if self.d_autoSym && added && CDProof::isSame(&TNode::from(src), &TNode::from(&srcRew)) {
            self.popStep();
        }
        srcRew
    }
    //---------------------------- end utilities builtin proof rules

    //---------------------------- utility methods for normalizing clauses
    /// Normalizes a non-unit clause (an OR node) according to factoring and
    /// reordering, i.e. removes duplicates and reorders literals (according
    /// to node ids). Moreover it eliminates double negations, which can be
    /// done also for unit clauses (a arbitrary Boolean node). All
    /// normalization steps are tracked via proof steps added to this proof
    /// step buffer.
    ///
    /// @param n the clause to be normalized
    /// @return the normalized clause node
    pub fn factorReorderElimDoubleNeg(&self, n: &Node) -> Node {
        if n.getKind() != Kind::OR {
            return self.elimDoubleNegLit(n);
        }
        let mut n = n.clone();
        let nm = n.getNodeManager();
        let mut children: Vec<Node> = (&n).into_iter().map(Node::from).collect();
        let mut childrenEqs: Vec<Node> = Vec::new();
        // eliminate double neg for each lit. Do it first because it may expose
        // duplicates
        let mut hasDoubleNeg = false;
        for child in &mut children {
            if child.getKind() == Kind::NOT && child[0].getKind() == Kind::NOT {
                hasDoubleNeg = true;
                childrenEqs.push(child.eqNode(&Node::from(&child[0][0])));
                let last = childrenEqs.last().unwrap();
                self.addStep(
                    ProofRule::MACRO_SR_PRED_INTRO,
                    &[],
                    std::slice::from_ref(last),
                    last,
                );
                // update child
                *child = Node::from(&child[0][0]);
            } else {
                childrenEqs.push(child.eqNode(child));
                let last = childrenEqs.last().unwrap();
                self.addStep(ProofRule::REFL, &[], std::slice::from_ref(child), last);
            }
        }
        if hasDoubleNeg {
            let oldn = n.clone();
            n = nm.mkNode(Kind::OR, &children[..]);
            // Create a congruence step to justify replacement of each doubly
            // negated literal. This is done to avoid having to use
            // MACRO_SR_PRED_TRANSFORM from the old clause to the new one,
            // which, under the standard rewriter, may not hold. An example is
            //
            //   -------------------------------------------------------------
            //   (or (or (not x2) x1 x2) (not (not x2))) = (or (or (not x2) x1 x2) x2)
            //
            // which fails due to factoring not happening after flattening.
            //
            // Using congruence only the
            //
            //  ------------------ MACRO_SR_PRED_INTRO
            //  (not (not t)) = t
            //
            // steps are added, which, since double negation is eliminated in a
            // pre-rewrite in the Boolean rewriter, will always hold under the
            // standard rewriter.
            let mut cargs: Vec<Node> = Vec::new();
            let cr = getCongRule(&oldn, &mut cargs);
            let congEq = oldn.eqNode(&n);
            self.addStep(cr, &childrenEqs, &cargs, &congEq);
            // add an equality resolution step to derive normalize clause
            self.addStep(ProofRule::EQ_RESOLVE, &[oldn, congEq], &[], &n);
        }
        children.clear();
        // remove duplicates while keeping the order of children
        let mut clauseSet: HashSet<TNode> = HashSet::default();
        let size = n.getNumChildren();
        for i in 0..size {
            if clauseSet.contains(&n[i]) {
                continue;
            }
            children.push(Node::from(&n[i]));
            clauseSet.insert(n[i].clone());
        }
        // if factoring changed
        if children.len() < size {
            let factored = if children.is_empty() {
                nm.mkConst(&false)
            } else if children.len() == 1 {
                children[0].clone()
            } else {
                nm.mkNode(Kind::OR, &children[..])
            };
            // don't overwrite what already has a proof step to avoid cycles
            self.addStep(ProofRule::FACTORING, &[n.clone()], &[], &factored);
            n = factored;
        }
        // nothing to order
        if children.len() < 2 {
            return n;
        }
        // order
        children.sort();
        let ordered = nm.mkNode(Kind::OR, &children[..]);
        // if ordering changed
        if ordered != n {
            // don't overwrite what already has a proof step to avoid cycles
            self.addStep(
                ProofRule::REORDERING,
                &[n.clone()],
                std::slice::from_ref(&ordered),
                &ordered,
            );
        }
        ordered
    }

    pub fn elimDoubleNegLit(&self, n: &Node) -> Node {
        // eliminate double neg
        if n.getKind() == Kind::NOT && n[0].getKind() == Kind::NOT {
            let r = Node::from(&n[0][0]);
            self.addStep(ProofRule::NOT_NOT_ELIM, std::slice::from_ref(n), &[], &r);
            return r;
        }
        n.clone()
    }
    //---------------------------- end utility methods for normalizing clauses
}
