//! Port of src/theory/quantifiers/solution_filter.{h,cpp}.
//!
//! Utility for filtering sygus solutions.
//!
//! eikon: the filter is an expression miner, so it implements `ExprMiner`
//! with its members after `ExprMiner_data` (docs/porting.md, "Inheritance and
//! virtual methods"); its own state is in `RefCell`s and `Cell`s, as the
//! miners' methods take `&self`. The `Trace` statements are not ported.
//!
//! Left out, as safe mode refuses the expert option and cvc5 never sets it:
//! `--sygus-filter-sol-rev` is false, so `addTerm` never checks which
//! previous solutions the new one would have filtered.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::expr::node::Node;
use crate::options::options::Options;
use crate::smt::env::Env;
use crate::smt::logic_exception::LogicException;
use crate::smt::set_defaults::SetDefaults;
use crate::theory::quantifiers::expr_miner::{ExprMiner, ExprMiner_data, ExprMiner_initialize};
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::theory::smt_engine_subsolver::SubsolverSetupInfo;
use crate::util::result::Status;
use crate::{Kind, throw};

/// This class is used to filter solutions based on logical strength.
///
/// Currently, it is used to filter predicate solutions that are collectively
/// entailed by the previous predicate solutions (if we are looking for
/// logically stronger solutions), or to filter predicate solutions that
/// entail any previous predicate (if we are looking for logically weaker
/// solutions).
pub struct SolutionFilterStrength {
    base: ExprMiner_data,
    /// Set of all (non-filtered) terms registered to this class. We store the
    /// negation of these terms if d_isStrong is false.
    d_curr_sols: RefCell<Vec<Node>>,
    /// whether we are trying to find the logically strongest solutions
    d_isStrong: Cell<bool>,
    /// The options for subsolver calls
    d_subOptions: Options,
}

impl SolutionFilterStrength {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = ExprMiner_data::new(env);
        let mut d_subOptions = Options::default();
        d_subOptions.copyValues(&base.base.options().borrow());
        SetDefaults::disableChecking(&mut d_subOptions);
        SolutionFilterStrength {
            base,
            d_curr_sols: RefCell::new(Vec::new()),
            d_isStrong: Cell::new(true),
            d_subOptions,
        }
    }

    /// set logically strong
    pub fn setLogicallyStrong(&self, isStrong: bool) {
        self.d_isStrong.set(isStrong);
    }
}

impl ExprMiner for SolutionFilterStrength {
    fn ExprMiner_data(&self) -> &ExprMiner_data {
        &self.base
    }

    /// initialize
    fn initialize(&self, vars: &[Node], ss: Option<&Rc<SygusSampler>>) {
        ExprMiner_initialize(self, vars, ss);
    }

    /// Add term to this miner. It is expected that n has Boolean type.
    ///
    /// If d_isStrong is true, then if this method returns false, then the
    /// entailment n_1 ^ ... ^ n_m |= n holds, where n_1, ..., n_m are the
    /// terms previously registered to this class.
    ///
    /// Dually, if d_isStrong is false, then if this method returns false,
    /// then the entailment n |= n_1 V ... V n_m holds.
    fn addTerm(&self, n: &Node, _filtered: &mut Vec<Node>) -> bool {
        if !n.getType(None).isBoolean() {
            // currently, should not register non-Boolean terms here
            throw!(LogicException::new(
                "SyGuS solution filtering requires the grammar to generate Boolean terms only"
                    .to_string()
            ));
        }
        let isStrong = self.d_isStrong.get();
        let basen = if isStrong { n.clone() } else { n.negate() };
        let nm = self.base.base.nodeManager();
        // Do i subsume the disjunction of all previous solutions? If so, we
        // discard this immediately
        let curr_sols = self.d_curr_sols.borrow().clone();
        if !curr_sols.is_empty() {
            let curr = if curr_sols.len() == 1 {
                curr_sols[0].clone()
            } else {
                nm.mkNode(if isStrong { Kind::OR } else { Kind::AND }, &curr_sols)
            };
            let imp = nm.mkNode(Kind::AND, vec![basen.negate(), curr]);
            // check the satisfiability query
            let ssi = SubsolverSetupInfo::new_env_opts(&self.base.base.env(), &self.d_subOptions);
            let r = self.doCheck(&imp, &ssi);
            if r.getStatus() == Status::UNSAT {
                // it is subsumed by the current, discard this
                return false;
            }
        }
        self.d_curr_sols.borrow_mut().push(basen);
        true
    }
}
