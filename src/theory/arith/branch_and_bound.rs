//! Port of src/theory/arith/branch_and_bound.{h,cpp}.
//!
//! The state, inference manager and preprocess rewriter that cvc5's class
//! references are members of TheoryArith, which shares them (`Rc`); this
//! class follows them (`Weak`, docs/porting.md, "Mutual references"). The
//! proof generator is built only when proofs are enabled ("Trust nodes and
//! eager generators").

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::THEORY_ARITH;
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::pp_rewrite_eq::PreprocessRewriteEq;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::{Assert, Kind, Node, ProofRule, TNode};

/// Class is responsible for constructing branch and bound lemmas. It is
/// agnostic to the state of solver; instead is simply given (variable,
/// value) pairs in branchIntegerVariable below and constructs the
/// appropriate lemma.
pub struct BranchAndBound {
    base: EnvObj,
    /// Reference to the state
    d_astate: Weak<dyn TheoryState>,
    /// Reference to the inference manager
    d_im: Weak<InferenceManager>,
    /// Reference to the preprocess rewriter for equality
    d_ppre: Weak<PreprocessRewriteEq>,
    /// Proof generator.
    d_pfGen: Option<Rc<EagerProofGenerator>>,
}

impl BranchAndBound {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<dyn TheoryState>,
        im: &Weak<InferenceManager>,
        ppre: &Weak<PreprocessRewriteEq>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_pfGen = env.getProofNodeManager().map(|pnm| {
            Rc::new(EagerProofGenerator::new(
                &pnm,
                Some(&base.userContext()),
                "EagerProofGenerator",
            ))
        });
        Self {
            base,
            d_astate: s.clone(),
            d_im: im.clone(),
            d_ppre: ppre.clone(),
            d_pfGen,
        }
    }

    /// Branch variable, called when integer var has given value
    /// in the current model, returns a split to eliminate this model.
    ///
    /// @param var The variable to branch on
    /// @param value Its current model value
    pub fn branchIntegerVariable(&self, var: &TNode, value: &Rational) -> Vec<TrustNode> {
        let mut lems: Vec<TrustNode> = Vec::new();
        let nm = self.base.nodeManager();
        let floor = value.floor();
        if self.base.options().borrow().arith().brabTest {
            let ceil = value.ceiling();
            let f = value - &Rational::from(&floor);
            // Multiply by -1 to get abs value.
            let c = &(value - &Rational::from(&ceil)) * &Rational::from(-1);
            let nearest = if c > f { floor.clone() } else { ceil.clone() };

            // Prioritize trying a simple rounding of the real solution first,
            // it that fails, fall back on original branch and bound strategy.
            let ub = self.base.rewrite(&nm.mkNode(
                Kind::LEQ,
                (
                    var,
                    &nm.mkConstInt(&Rational::from(&(&nearest - &Integer::from(1)))),
                ),
            ));
            // The rewritten form should be a GEQ literal, otherwise the split
            // returned by this method will not have its intended effect
            Assert!(
                ub.getKind() == Kind::GEQ
                    || (ub.getKind() == Kind::NOT && ub[0].getKind() == Kind::GEQ)
            );
            let lb = self.base.rewrite(&nm.mkNode(
                Kind::GEQ,
                (
                    var,
                    &nm.mkConstInt(&Rational::from(&(&nearest + &Integer::from(1)))),
                ),
            ));
            let right = nm.mkNode(Kind::OR, (&ub, &lb));
            let rawEq = nm.mkNode(
                Kind::EQUAL,
                (var, &nm.mkConstInt(&Rational::from(&nearest))),
            );
            let mut eq = self.base.rewrite(&rawEq);
            // Also preprocess it before we send it out. This is important
            // since arithmetic may prefer eliminating equalities.
            let mut teq = TrustNode::null();
            if self.base.env().theoryOf_node(&TNode::from(&eq)) == THEORY_ARITH {
                teq = self.d_ppre.get().ppRewriteEq(&TNode::from(&eq));
                eq = if teq.isNull() { eq } else { teq.getNode() };
            }
            let literal = self
                .d_astate
                .get()
                .getValuation()
                .ensureLiteral(&TNode::from(&eq));
            self.d_im.get().preferPhase(&TNode::from(&literal), true);
            let l = nm.mkNode(Kind::OR, (&literal, &right));
            if self.proofsEnabled() {
                let pnm = self.base.env().getProofNodeManager().unwrap();
                let less = nm.mkNode(Kind::LT, (var, &nm.mkConstInt(&Rational::from(&nearest))));
                let greater = nm.mkNode(Kind::GT, (var, &nm.mkConstInt(&Rational::from(&nearest))));
                let mk = |id: ProofRule, children: &[Pf], args: &[Node], expected: &Node| -> Pf {
                    pnm.mkNode(id, children, args, expected)
                        .expect("a branch and bound proof step")
                };
                // TODO (project #37): justify. Thread proofs through
                // *ensureLiteral*.
                let pfNotLit = pnm.mkAssume(&literal.negate());
                // rewrite notLiteral to notRawEq, using teq.
                let pfNotRawEq = if literal == rawEq {
                    pfNotLit
                } else {
                    let teqPf = teq
                        .getGenerator()
                        .and_then(|g| g.getProofFor(&teq.getProven()))
                        .expect("a proof of the preprocessed equality");
                    mk(
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        &[pfNotLit, teqPf],
                        &[rawEq.negate()],
                        &Node::null(),
                    )
                };
                let pfBot = mk(
                    ProofRule::CONTRA,
                    &[
                        mk(
                            ProofRule::ARITH_TRICHOTOMY,
                            &[pnm.mkAssume(&less.negate()), pfNotRawEq],
                            &[],
                            &greater,
                        ),
                        pnm.mkAssume(&greater.negate()),
                    ],
                    &[],
                    &Node::null(),
                );
                let mut assumptions = vec![literal.negate(), less.negate(), greater.negate()];
                // Proof of (not (and (not (= v i)) (not (< v i)) (not (> v i))))
                let pfNotAnd = pnm
                    .mkScope(&pfBot, &mut assumptions, true, false, &Node::null())
                    .expect("a closed scope");
                let pfL = mk(
                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                    &[mk(ProofRule::NOT_AND, &[pfNotAnd], &[], &Node::null())],
                    std::slice::from_ref(&l),
                    &Node::null(),
                );
                lems.push(self.pfGen().mkTrustNode(&l, Some(&pfL), false));
            } else {
                lems.push(TrustNode::mkTrustLemma(&l, None));
            }
        } else {
            let ub = self
                .base
                .rewrite(&nm.mkNode(Kind::LEQ, (var, &nm.mkConstInt(&Rational::from(&floor)))));
            // Similar to above, the rewritten form should be a GEQ literal,
            // otherwise the split returned by this method will not have its
            // intended effect
            Assert!(
                ub.getKind() == Kind::GEQ
                    || (ub.getKind() == Kind::NOT && ub[0].getKind() == Kind::GEQ)
            );
            let lb = ub.notNode();
            if self.proofsEnabled() {
                lems.push(self.pfGen().mkTrustNode_step(
                    &nm.mkNode(Kind::OR, (&ub, &lb)),
                    ProofRule::SPLIT,
                    &[],
                    std::slice::from_ref(&ub),
                    false,
                ));
            } else {
                lems.push(TrustNode::mkTrustLemma(
                    &nm.mkNode(Kind::OR, (&ub, &lb)),
                    None,
                ));
            }
        }

        lems
    }

    /// Are proofs enabled?
    fn proofsEnabled(&self) -> bool {
        self.base.env().isTheoryProofProducing()
    }

    /// eikon: the proof generator, which exists when proofs are enabled.
    fn pfGen(&self) -> &Rc<EagerProofGenerator> {
        self.d_pfGen
            .as_ref()
            .expect("proofs without a proof generator")
    }
}
