//! Port of src/theory/quantifiers/quantifiers_modules.{h,cpp}.
//!
//! Class for initializing the modules of quantifiers engine.
//!
//! The modules are in `Rc`s, which this class owns; the quantifiers engine
//! is given `Weak`s to them.
//!
//! Left out, for options that safe mode refuses and never sets: the
//! sub-conflict strategy (`d_issc`; `--sub-cbqi` cannot be set in safe mode),
//! the conjecture generator (`d_sg_gen`; `--conjecture-gen` and
//! `--conjecture-gen-per-round`, which would set it, are expert) and the
//! oracle engine (`d_oracleEngine`; `--oracles` is expert). Simplified, as
//! safe mode fixes the option: `--pool-inst` is expert and on, so the pool
//! strategy is always made.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::options::QuantDSplitMode;
use crate::smt::env::Env;
use crate::theory::quantifiers::alpha_equivalence::AlphaEquivalence;
use crate::theory::quantifiers::cegqi::inst_strategy_cegqi::InstStrategyCegqi;
use crate::theory::quantifiers::ematching::instantiation_engine::InstantiationEngine;
use crate::theory::quantifiers::fmf::bounded_integers::BoundedIntegers;
use crate::theory::quantifiers::fmf::model_builder::QModelBuilder;
use crate::theory::quantifiers::fmf::model_engine::ModelEngine;
use crate::theory::quantifiers::inst_strategy_enumerative::InstStrategyEnum;
use crate::theory::quantifiers::inst_strategy_mbqi::InstStrategyMbqi;
use crate::theory::quantifiers::inst_strategy_pool::InstStrategyPool;
use crate::theory::quantifiers::quant_conflict_find::QuantConflictFind;
use crate::theory::quantifiers::quant_module::QuantifiersModule;
use crate::theory::quantifiers::quant_split::QuantDSplit;
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::relevant_domain::RelevantDomain;
use crate::theory::quantifiers::sygus::synth_engine::SynthEngine;
use crate::theory::quantifiers::sygus_inst::SygusInst;
use crate::theory::quantifiers::term_registry::TermRegistry;

/// This class is responsible for constructing the vector of modules to be
/// used by quantifiers engine. It generates this list of modules in its
/// initialize method, which is based on the options.
#[derive(Default)]
pub struct QuantifiersModules {
    //------------------------------ quantifier utilities
    /// relevant domain
    pub(crate) d_rel_dom: Option<Rc<RelevantDomain>>,
    //------------------------------ quantifiers modules
    /// alpha equivalence
    pub(crate) d_alpha_equiv: Option<Rc<AlphaEquivalence>>,
    /// instantiation engine
    d_inst_engine: Option<Rc<InstantiationEngine>>,
    /// model engine
    d_model_engine: Option<Rc<ModelEngine>>,
    /// bounded integers utility
    pub(crate) d_bint: Option<Rc<BoundedIntegers>>,
    /// conflict find mechanism for quantifiers
    d_qcf: Option<Rc<QuantConflictFind>>,
    /// ceg instantiation
    pub(crate) d_synth_e: Option<Rc<SynthEngine>>,
    /// full saturation
    d_fs: Option<Rc<InstStrategyEnum>>,
    /// pool-based instantiation
    d_ipool: Option<Rc<InstStrategyPool>>,
    /// counterexample-based quantifier instantiation
    d_i_cbqi: Option<Rc<InstStrategyCegqi>>,
    /// quantifiers splitting
    d_qsplit: Option<Rc<QuantDSplit>>,
    /// SyGuS instantiation engine
    d_sygus_inst: Option<Rc<SygusInst>>,
    /// model-based quantifier instantiation
    pub(crate) d_mbqi: Option<Rc<InstStrategyMbqi>>,
}

impl QuantifiersModules {
    pub fn new() -> Self {
        Self {
            d_rel_dom: None,
            d_alpha_equiv: None,
            d_inst_engine: None,
            d_model_engine: None,
            d_bint: None,
            d_qcf: None,
            d_synth_e: None,
            d_fs: None,
            d_ipool: None,
            d_i_cbqi: None,
            d_qsplit: None,
            d_sygus_inst: None,
            d_mbqi: None,
        }
    }

    /// initialize
    ///
    /// This constructs the above modules based on the current options. It adds
    /// a pointer to each module it constructs to modules.
    #[allow(clippy::too_many_arguments)]
    pub fn initialize(
        &mut self,
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        builder: &Weak<dyn QModelBuilder>,
        modules: &mut Vec<Weak<dyn QuantifiersModule>>,
    ) {
        // add quantifiers modules
        let options = env.getOptions();
        let options = options.borrow();
        if options.quantifiers().conflictBasedInst {
            let qcf = QuantConflictFind::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = qcf.clone();
            modules.push(Rc::downgrade(&m));
            self.d_qcf = Some(qcf);
        }
        // eikon: the sub-conflict strategy (quantSubCbqi) and the conjecture
        // generator (conjectureGen) are left out (see the header).
        if options.quantifiers().eMatching {
            let ie = InstantiationEngine::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = ie.clone();
            modules.push(Rc::downgrade(&m));
            self.d_inst_engine = Some(ie);
        }
        if options.quantifiers().cegqi {
            let i_cbqi = InstStrategyCegqi::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = i_cbqi.clone();
            modules.push(Rc::downgrade(&m));
            qim.get()
                .getInstantiate()
                .addRewriter(&i_cbqi.getInstRewriter());
            self.d_i_cbqi = Some(i_cbqi);
        }
        if options.quantifiers().sygus {
            let synth_e = SynthEngine::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = synth_e.clone();
            modules.push(Rc::downgrade(&m));
            self.d_synth_e = Some(synth_e);
        }
        // bounded integer instantiation is used when the user requests it via
        // fmfBound, or if strings are enabled.
        if options.quantifiers().fmfBound || options.strings().stringExp {
            let bint = BoundedIntegers::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = bint.clone();
            modules.push(Rc::downgrade(&m));
            self.d_bint = Some(bint);
        }

        if options.quantifiers().finiteModelFind
            || options.quantifiers().fmfBound
            || options.strings().stringExp
        {
            let me = ModelEngine::new(env, qs, qim, qr, tr, builder);
            let m: Rc<dyn QuantifiersModule> = me.clone();
            modules.push(Rc::downgrade(&m));
            self.d_model_engine = Some(me);
        }
        if options.quantifiers().quantDynamicSplit != QuantDSplitMode::NONE {
            let qsplit = QuantDSplit::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = qsplit.clone();
            modules.push(Rc::downgrade(&m));
            self.d_qsplit = Some(qsplit);
        }
        if options.quantifiers().quantAlphaEquiv {
            self.d_alpha_equiv = Some(Rc::new(AlphaEquivalence::new(env)));
        }
        // full saturation : instantiate from relevant domain, then arbitrary terms
        if options.quantifiers().enumInst || options.quantifiers().enumInstInterleave {
            let rel_dom = Rc::new(RelevantDomain::new(env, qs, qr, tr));
            let fs = InstStrategyEnum::new(env, qs, qim, qr, tr, &Rc::downgrade(&rel_dom));
            let m: Rc<dyn QuantifiersModule> = fs.clone();
            modules.push(Rc::downgrade(&m));
            self.d_rel_dom = Some(rel_dom);
            self.d_fs = Some(fs);
        }
        // eikon: poolInst is always on (see the header).
        let ipool = InstStrategyPool::new(env, qs, qim, qr, tr);
        let m: Rc<dyn QuantifiersModule> = ipool.clone();
        modules.push(Rc::downgrade(&m));
        self.d_ipool = Some(ipool);
        if options.quantifiers().sygusInst {
            let sygus_inst = SygusInst::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = sygus_inst.clone();
            modules.push(Rc::downgrade(&m));
            self.d_sygus_inst = Some(sygus_inst);
        }
        if options.quantifiers().mbqi {
            let mbqi = InstStrategyMbqi::new(env, qs, qim, qr, tr);
            let m: Rc<dyn QuantifiersModule> = mbqi.clone();
            modules.push(Rc::downgrade(&m));
            self.d_mbqi = Some(mbqi);
        }
        // eikon: the oracle engine (oracles) is left out (see the header).
    }
}
