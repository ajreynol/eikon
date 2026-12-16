//! Port of src/smt/model_core_builder.{h,cpp}.
//!
//! Utility for building model cores.
//!
//! eikon: the set of visited terms is a `std::unordered_set` in cvc5, which
//! is not iterated, so its order does not matter. Trace output is omitted,
//! as in the safe build.

use std::rc::Rc;

use crate::Unreachable;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::options::ModelCoresMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::subs_minimize::SubstitutionMinimize;
use crate::theory::theory_model::TheoryModel;
use crate::util::hash::HashSet;

/// A utility for building model cores.
pub struct ModelCoreBuilder {
    base: EnvObj,
}

impl ModelCoreBuilder {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }

    /// set model core
    ///
    /// This function updates model m so that it has information regarding
    /// its "model core". A model core for m is a substitution of the form
    ///    { s1 -> m(s1), ..., sn -> m(sn) }
    ///
    /// The criteria for what consistutes a model core given by mode. For
    /// example, if mode is ModelCoresMode::SIMPLE, then a model core
    /// corresponds to a subset of assignments from the model that suffice to
    /// show that the set of assertions, interpreted conjunctively, evaluates
    /// to true under the substitution corresponding to the model core.
    ///
    /// The model core is recorded on the model object m via calls to
    /// m->setUsingModelCore, m->recordModelCoreSymbol, for details see
    /// smt/model.h. In particular, we call:
    ///   m->usingModelCore();
    ///   m->recordModelCoreSymbol(s1); ... m->recordModelCoreSymbol(sn);
    /// such that { s1 -> m(s1), ..., sn -> m(sn) } is the model core computed
    /// by this class.
    ///
    /// If m is not a model for assertions, this method returns false and m is
    /// left unchanged.
    pub fn setModelCore(
        &self,
        assertions: &[Node],
        m: &Rc<dyn TheoryModel>,
        mode: ModelCoresMode,
    ) -> bool {
        if m.isUsingModelCore() {
            // already computed
            return true;
        }

        // convert to nodes
        let nm = self.base.nodeManager();

        let formula = nm.mkAnd(assertions);
        let mut vars: Vec<Node> = Vec::new();
        let mut subs: Vec<Node> = Vec::new();
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(&formula)];
        while let Some(cur) = visit.pop() {
            if !visited.contains(&cur) {
                visited.insert(cur.clone());
                if cur.isVar() {
                    let vcur = m.getValue(&cur);
                    vars.push(Node::from(&cur));
                    subs.push(vcur);
                }
                if cur.getMetaKind() == metakind::PARAMETERIZED {
                    visit.push(TNode::from(&cur.getOperator()));
                }
                visit.extend(cur.begin().cloned());
            }
        }

        let truen = nm.mkConst(&true);

        let mut coreVars: Vec<Node> = Vec::new();
        let mut impliedVars: Vec<Node> = Vec::new();
        let sm = SubstitutionMinimize::new(&self.base.env());
        if mode == ModelCoresMode::NON_IMPLIED {
            sm.findWithImplied(&formula, &vars, &subs, &mut coreVars, &mut impliedVars);
        } else if mode == ModelCoresMode::SIMPLE {
            sm.find(&formula, &truen, &vars, &subs, &mut coreVars);
        } else {
            Unreachable!("Unknown model cores mode");
        }
        m.setUsingModelCore();

        for cv in &coreVars {
            m.recordModelCoreSymbol(cv);
        }
        true
    }
}
