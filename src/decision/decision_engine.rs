//! Port of src/decision/decision_engine.{h,cpp}.

use std::rc::Rc;

use crate::TNode;
use crate::prop::sat_solver_types::{SatLiteral, undefSatLiteral};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::resource_manager::Resource;

pub trait DecisionEngine {
    fn envObj(&self) -> &EnvObj;

    fn presolve(&self) {}

    fn getNext(&self, stopSearch: &mut bool) -> SatLiteral {
        self.envObj()
            .resourceManager()
            .spendResource(Resource::DecisionStep);
        self.getNextInternal(stopSearch)
    }

    fn isDone(&self) -> bool;

    fn addAssertions(&self, lems: &[TNode]);

    fn addLocalAssertions(&self, _lems: &[TNode]) {}

    fn getNextInternal(&self, stopSearch: &mut bool) -> SatLiteral;
}

/// Lets all decisions come from the SAT backend's own heuristic.
pub struct DecisionEngineEmpty {
    base: EnvObj,
}

impl DecisionEngineEmpty {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }
}

impl DecisionEngine for DecisionEngineEmpty {
    fn envObj(&self) -> &EnvObj {
        &self.base
    }

    fn isDone(&self) -> bool {
        false
    }

    fn addAssertions(&self, _lems: &[TNode]) {}

    fn getNextInternal(&self, _stopSearch: &mut bool) -> SatLiteral {
        undefSatLiteral
    }
}
