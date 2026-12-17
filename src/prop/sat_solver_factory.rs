//! Port of src/prop/sat_solver_factory.{h,cpp}: the CDCL(T) factories.
//!
//! eikon: CaDiCaL is not ported yet (docs/porting.md, "What must match"), so
//! its factories stop with an error. The factories of SAT solvers without
//! theories are left out: only `--bv-solver=bitblast` uses them, which safe
//! mode replaces with `bitblast-internal`. Of their back ends, Kissat and
//! CryptoMiniSat are not in the safe build, and CaDiCaL is the one above.
//! The statistics registry, which only the solvers' statistics use, is not
//! passed, and neither is the name, which only CaDiCaL's statistics use.

use std::rc::Rc;

use crate::Unimplemented;
use crate::options::prop_options::SatSolverMode;
use crate::prop::minisat::minisat::MinisatSatSolver;
use crate::prop::sat_solver::CDCLTSatSolver;
use crate::prop::theory_proxy::TheoryProxy;
use crate::smt::env::Env;
use crate::util::resource_manager::ResourceManager;

pub struct SatSolverFactory;

pub type CDCLTFactory =
    fn(&Rc<Env>, &Rc<ResourceManager>, &Rc<TheoryProxy>) -> Rc<dyn CDCLTSatSolver>;

impl SatSolverFactory {
    pub fn getFactory(mode: SatSolverMode) -> CDCLTFactory {
        match mode {
            SatSolverMode::CADICAL => Self::createCDCLTSatSolver_CADICAL,
            SatSolverMode::MINISAT => Self::createCDCLTSatSolver_MINISAT,
        }
    }

    fn createCDCLTSatSolver_MINISAT(
        env: &Rc<Env>,
        _resmgr: &Rc<ResourceManager>,
        theory_proxy: &Rc<TheoryProxy>,
    ) -> Rc<dyn CDCLTSatSolver> {
        let res = Rc::new(MinisatSatSolver::new(env));
        res.initialize_proxy(theory_proxy);
        res
    }

    fn createCDCLTSatSolver_CADICAL(
        _env: &Rc<Env>,
        _resmgr: &Rc<ResourceManager>,
        _theory_proxy: &Rc<TheoryProxy>,
    ) -> Rc<dyn CDCLTSatSolver> {
        Unimplemented!("CaDiCaL is not ported yet; use --sat-solver=minisat")
    }
}
