//! Port of src/theory/builtin/theory_builtin.{h,cpp}.

use std::rc::{Rc, Weak};

use crate::TNode;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use crate::theory::output_channel::OutputChannel;
use crate::theory::theory::{Theory, Theory_data};
use crate::theory::theory_engine::TheoryClass;
use crate::theory::theory_id::THEORY_BUILTIN;
use crate::theory::theory_inference_manager::{
    TheoryInferenceManager, TheoryInferenceManager_data,
};
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use crate::theory::valuation::Valuation;

pub struct TheoryBuiltin {
    base: Theory_data,
    /// The theory rewriter for this theory.
    d_rewriter: Rc<TheoryBuiltinRewriter>,
    /// Proof rule checker
    d_checker: Rc<BuiltinProofRuleChecker>,
    /// A (default) theory state object. Owned here; Theory reaches it through
    /// `d_theoryState`.
    #[allow(dead_code)]
    d_state: Rc<TheoryState_data>,
    /// A (default) inference manager. Owned here; Theory reaches it through
    /// `d_inferManager`.
    #[allow(dead_code)]
    d_im: Rc<TheoryInferenceManager_data>,
}

impl TheoryBuiltin {
    pub fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<TheoryBuiltin>| {
            let base = Theory_data::new(THEORY_BUILTIN, env, out, &valuation, None);
            let d_rewriter = Rc::new(TheoryBuiltinRewriter::new(&env.getNodeManager()));
            let d_checker = Rc::new(BuiltinProofRuleChecker::new(
                &env.getNodeManager(),
                &env.getRewriter(),
                env,
            ));
            let d_state = Rc::new(TheoryState_data::new(env, &valuation));
            let theory: Weak<dyn Theory> = this.clone();
            let state: Weak<dyn TheoryState> = Rc::downgrade(&d_state) as Weak<dyn TheoryState>;
            let d_im = Rc::new(TheoryInferenceManager_data::new(
                env,
                &theory,
                &state,
                "theory::builtin::",
                None,
            ));
            // indicate we are using the default theory state and inference managers
            base.setTheoryState(state);
            base.setInferenceManager(Rc::downgrade(&d_im) as Weak<dyn TheoryInferenceManager>);
            Self {
                base,
                d_rewriter,
                d_checker,
                d_state,
                d_im,
            }
        })
    }
}

/// eikon: the constructor that `TheoryEngine::addTheory` calls.
impl TheoryClass for TheoryBuiltin {
    fn new(env: &Rc<Env>, out: &Rc<dyn OutputChannel>, valuation: Valuation) -> Rc<Self> {
        TheoryBuiltin::new(env, out, valuation)
    }
}

impl Theory for TheoryBuiltin {
    fn Theory_data(&self) -> &Theory_data {
        &self.base
    }

    /// get the official theory rewriter of this theory
    fn getTheoryRewriter(&self) -> Option<Rc<dyn TheoryRewriter>> {
        Some(self.d_rewriter.clone())
    }

    /// get the proof checker of this theory
    fn getProofChecker(&self) -> Option<Rc<dyn ProofRuleChecker>> {
        Some(self.d_checker.clone())
    }

    fn identify(&self) -> String {
        String::from("TheoryBuiltin")
    }

    /// finish initialization
    fn finishInit(&self) {
        // Notice that choice is an unevaluated kind belonging to this theory.
        // However, it should be set as an unevaluated kind where it is used, e.g.
        // in the quantifiers theory. This ensures that a logic like QF_LIA, which
        // includes the builtin theory, does not mark any kinds as unevaluated and
        // hence it is easy to check for illegal eliminations via TheoryModel
        // (see TheoryModel::isLegalElimination) since there are no unevaluated kinds
        // present.
    }

    /// Static rewrite. Note this is also called on terms n whose theories are
    /// not enabled by the logic. In particular, this is required to eliminate
    /// distinct in logics that do not include UF.
    fn ppStaticRewrite(&self, n: &TNode) -> TrustNode {
        if n.getKind() == Kind::DISTINCT {
            let bn = TheoryUfRewriter::blastDistinct(&self.base.base.nodeManager(), n);
            return TrustNode::mkTrustRewrite(&Node::from(n), &bn, None);
        }
        TrustNode::null()
    }
}
