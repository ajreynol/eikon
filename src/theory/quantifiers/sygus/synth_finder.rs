//! Port of src/theory/quantifiers/sygus/synth_finder.{h,cpp}.
//!
//! Synth finder, which finds terms from sygus enumeration.
//!
//! eikon: the finder's owner, the find-synth solver, owns it alone, so its
//! methods take `&mut self`. The expression miners that cvc5 owns by
//! `unique_ptr`s and points to by `d_current` are `Rc`s, and `d_current` an
//! `Rc<dyn ExprMiner>`; the sampler, which the miners keep by a `Weak`, and
//! the enumerator callback, which the enumerator keeps by a `Weak`, are
//! `Rc`s (docs/porting.md, "Mutual references").
//! `SygusEnumeratorCallbackNoSym` implements the trait
//! `SygusEnumeratorCallback` (docs/porting.md, "Inheritance and virtual
//! methods"). The `Trace` statements are not ported.
//!
//! Not ported: the query generators of `--sygus-query-gen` other than
//! `basic`, its default, as the option is expert (query_generator.rs); so the
//! target `:query` needs no sampler.
//!
//! cvc5 makes the enumerator before the callback of `:rewrite_unsound`, which
//! it then never uses (docs/cvc5-changes.md, "find-synth :rewrite_unsound
//! skips the terms that rewriting makes redundant"); eikon makes the callback
//! first.

use std::rc::Rc;

use crate::Assert;
use crate::Unhandled;
use crate::base::ostream::endl;
use crate::expr::node::Node;
use crate::expr::sygus_term_enumerator::{SygusTermEnumerator, SygusTermEnumeratorCallback};
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_types::modes::FindSynthTarget;
use crate::options::base_options::OutputTag;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::stream;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::quantifiers::candidate_rewrite_database::CandidateRewriteDatabase;
use crate::theory::quantifiers::expr_miner::{ExprMiner, ExprMinerId};
use crate::theory::quantifiers::query_generator::QueryGeneratorBasic;
use crate::theory::quantifiers::rewrite_verifier::RewriteVerifier;
use crate::theory::quantifiers::sygus::print_sygus_to_builtin::getPrintableSygusToBuiltin;
use crate::theory::quantifiers::sygus::sygus_enumerator_callback::{
    SygusEnumeratorCallback, SygusEnumeratorCallback_addTerm, SygusEnumeratorCallback_data,
};
use crate::theory::quantifiers::sygus_sampler::SygusSampler;
use crate::util::hash::HashSet;

/// Algorithms for finding terms from sygus enumeration. This can be
/// seen as a wrapper around a (fast) sygus enumerator
pub struct SynthFinder {
    base: EnvObj,
    /// An identity expression miner
    d_eid: Option<Rc<ExprMinerId>>,
    /// The enumerator callback
    d_ecb: Option<Rc<dyn SygusTermEnumeratorCallback>>,
    /// candidate rewrite database
    d_crd: Option<Rc<CandidateRewriteDatabase>>,
    /// The query generator we are using
    d_qg: Option<Rc<QueryGeneratorBasic>>,
    /// Rewrite verifier
    d_rrv: Option<Rc<RewriteVerifier>>,
    /// sygus sampler object
    d_sampler: Option<Rc<SygusSampler>>,
    /// The enumerator
    d_enum: Option<SygusTermEnumerator>,
    /// The active expression miner
    d_current: Option<Rc<dyn ExprMiner>>,
    /// The current target we are given as input
    d_fst: FindSynthTarget,
    /// The current target we are using
    d_fstu: FindSynthTarget,
    /// The current buffer of terms returned by expression mining
    d_buffer: Vec<Node>,
    /// The index in the buffer that is next to process
    d_bufferIndex: usize,
}

impl SynthFinder {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_eid: None,
            d_ecb: None,
            d_crd: None,
            d_qg: None,
            d_rrv: None,
            d_sampler: None,
            d_enum: None,
            d_current: None,
            // eikon: set by initialize, which the owner calls first.
            d_fst: FindSynthTarget::ENUM,
            d_fstu: FindSynthTarget::ENUM,
            d_buffer: Vec::new(),
            d_bufferIndex: 0,
        }
    }

    /// Initialize find synth for the given target and provided grammar.
    pub fn initialize(&mut self, fst: FindSynthTarget, gtn: &TypeNode) {
        // should be a sygus datatype
        Assert!(!gtn.isNull() && gtn.isDatatype() && gtn.getDType().isSygus());
        self.d_fst = fst;
        self.d_fstu = fst;
        // rewrites from input use the same algorithm
        if self.d_fstu == FindSynthTarget::REWRITE_INPUT {
            self.d_fstu = FindSynthTarget::REWRITE;
        }

        // clear the buffer
        self.d_bufferIndex = 0;
        self.d_buffer.clear();

        // eikon: cvc5 makes the callback in initializeInternal, after the
        // enumerator below, which so never has it (docs/cvc5-changes.md,
        // "find-synth :rewrite_unsound skips the terms that rewriting makes
        // redundant").
        // initialize the sygus enumerator callback if necessary
        self.d_ecb = None;
        if self.d_fstu == FindSynthTarget::REWRITE_UNSOUND {
            self.d_ecb = Some(Rc::new(SygusEnumeratorCallbackNoSym::new(&self.base.env())));
        }

        // initialize the enumerator with the given callback, which also will
        // ensure that expanded definition forms are set on gtn.
        self.d_enum = Some(SygusTermEnumerator::new(
            &self.base.env(),
            gtn,
            self.d_ecb.as_ref(),
            None,
            None,
            None,
        ));

        // initialize the expression miner
        self.initializeInternal(self.d_fstu, gtn);
    }

    /// Increment the enumerator of this class, returns false if the
    /// enumerator is finished generating values.
    pub fn increment(&mut self) -> bool {
        self.d_enum
            .as_ref()
            .expect("made by initialize")
            .increment()
    }

    /// Get the current found term based on the enumeration, or null if none
    /// is available.
    pub fn getCurrent(&mut self) -> Node {
        let curr = self
            .d_enum
            .as_ref()
            .expect("made by initialize")
            .getCurrent();
        if curr.isNull() {
            // enumerator does not yet have a term
            return curr;
        }
        self.runNext(&curr, self.d_fstu)
    }

    /// Initialize find synthesis target
    fn initializeInternal(&mut self, fst: FindSynthTarget, gtn: &TypeNode) {
        // get the sygus variables from the type of the enumerator
        Assert!(gtn.isDatatype());
        let dt = gtn.getDType();
        Assert!(dt.isSygus());
        let vlist = dt.getSygusVarList();
        let mut vars: Vec<Node> = Vec::new();
        if !vlist.isNull() {
            for sv in vlist.begin() {
                vars.push(Node::from(sv));
            }
        }

        // initialize the sampler if necessary
        // eikon: --sygus-samples is expert, so its value is its default.
        let nsamples: u32 = 1000;
        // eikon: :query needs one only with the expert --sygus-query-gen's
        // sample-sat, which is not ported.
        let needsSampler =
            fst == FindSynthTarget::REWRITE || fst == FindSynthTarget::REWRITE_UNSOUND;
        self.d_sampler = None;
        if needsSampler {
            let sampler = Rc::new(SygusSampler::new(&self.base.env()));
            sampler.initializeSygus(gtn, nsamples);
            self.d_sampler = Some(sampler);
        }

        // now, setup the handlers
        if fst == FindSynthTarget::ENUM {
            let eid = Rc::new(ExprMinerId::new(&self.base.env()));
            self.d_current = Some(eid.clone());
            self.d_eid = Some(eid);
        } else if fst == FindSynthTarget::REWRITE {
            let crd = Rc::new(CandidateRewriteDatabase::new(&self.base.env(), Some(true)));
            self.d_current = Some(crd.clone());
            self.d_crd = Some(crd);
        } else if fst == FindSynthTarget::REWRITE_UNSOUND {
            let rrv = Rc::new(RewriteVerifier::new(&self.base.env()));
            self.d_current = Some(rrv.clone());
            self.d_rrv = Some(rrv);
        } else if fst == FindSynthTarget::QUERY {
            // eikon: the generator of --sygus-query-gen's default, basic.
            let qg = Rc::new(QueryGeneratorBasic::new(&self.base.env()));
            self.d_current = Some(qg.clone());
            self.d_qg = Some(qg);
        } else {
            Unhandled!("Unknown find synthesis target {}", fst);
        }
        // initialize
        if let Some(current) = &self.d_current {
            current.initialize(&vars, self.d_sampler.as_ref());
        }
    }

    /// Run find synthesis target
    fn runNext(&mut self, n: &Node, fst: FindSynthTarget) -> Node {
        // if we already have a solution from a previous call that was buffered
        if self.d_bufferIndex < self.d_buffer.len() {
            let ret = self.d_buffer[self.d_bufferIndex].clone();
            self.d_bufferIndex += 1;
            return ret;
        }
        self.d_bufferIndex = 0;
        self.d_buffer.clear();
        let bn = dt_sygus_utils::sygusToBuiltin(n, Some(true));
        // run the expression miner
        Assert!(self.d_current.is_some());
        self.d_current
            .as_ref()
            .expect("set by initializeInternal")
            .addTerm(&bn, &mut self.d_buffer);
        // return null if empty
        if self.d_buffer.is_empty() {
            return Node::null();
        }
        // ENUM is the only find synth target that makes sense to print
        // grammar terms with; the others return terms that do not coincide
        // with the enumerated term.
        if fst == FindSynthTarget::ENUM && self.base.isOutputOn(OutputTag::SYGUS_SOL_GTERM) {
            let psol = getPrintableSygusToBuiltin(n);
            let out = self.base.output(OutputTag::SYGUS_SOL_GTERM);
            stream!(
                &mut *out.borrow_mut(),
                "(sygus-sol-gterm ",
                &psol,
                " :",
                fst,
                ")",
                endl
            );
        }
        self.d_bufferIndex = 1;
        self.d_buffer[0].clone()
    }
}

/// A callback that does not do symmetry breaking based on rewriting.
pub struct SygusEnumeratorCallbackNoSym {
    base: SygusEnumeratorCallback_data,
}

impl SygusEnumeratorCallbackNoSym {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: SygusEnumeratorCallback_data::new(env, None, None, None),
        }
    }
}

impl SygusEnumeratorCallback for SygusEnumeratorCallbackNoSym {
    fn SygusEnumeratorCallback_data(&self) -> &SygusEnumeratorCallback_data {
        &self.base
    }

    /// Get the cache value for the given candidate, which returns bn itself,
    /// without invoking the rewriter.
    fn getCacheValue(&self, _n: &Node, bn: &Node) -> Node {
        bn.clone()
    }
}

impl SygusTermEnumeratorCallback for SygusEnumeratorCallbackNoSym {
    fn addTerm(&self, n: &Node, bterms: &mut HashSet<Node>) -> bool {
        SygusEnumeratorCallback_addTerm(self, n, bterms)
    }
}
