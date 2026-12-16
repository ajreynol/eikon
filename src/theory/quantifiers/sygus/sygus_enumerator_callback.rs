//! Port of src/theory/quantifiers/sygus/sygus_enumerator_callback.{h,cpp}.
//!
//! sygus_enumerator_callback
//!
//! eikon: the callback implements the trait `SygusTermEnumeratorCallback`
//! (docs/porting.md, "Inheritance and virtual methods"). It does not own the
//! term database it is given, which it keeps by a `Weak` (docs/porting.md,
//! "Mutual references"). `getCacheValue`, which cvc5 declares virtual for
//! `SygusEnumeratorCallbackNoSym` in synth_finder.cpp, is an inherent
//! method until that class is ported. The statistics and the example
//! evaluation cache, which cvc5 passes by possibly null pointers, are
//! `Option<Rc<_>>`s. The `Trace` statements are not ported.

use std::rc::{Rc, Weak};

use crate::AssertEqual;
use crate::base::pointer::Pointer;
use crate::expr::node::Node;
use crate::expr::sygus_term_enumerator::SygusTermEnumeratorCallback;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::quantifiers::sygus::example_eval_cache::ExampleEvalCache;
use crate::theory::quantifiers::sygus::sygus_stats::SygusStatistics;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::hash::HashSet;

/// Class for callbacks in the fast enumerator. This class provides custom
/// criteria for whether or not enumerated values should be considered.
pub struct SygusEnumeratorCallback {
    base: EnvObj,
    /// Term database sygus
    d_tds: Option<Weak<TermDbSygus>>,
    /// pointer to the statistics
    d_stats: Option<Rc<SygusStatistics>>,
    /// Pointer to the example evaluation cache utility (used for symmetry
    /// breaking).
    d_eec: Option<Rc<ExampleEvalCache>>,
}

impl SygusEnumeratorCallback {
    pub fn new(
        env: &Rc<Env>,
        tds: Option<&Rc<TermDbSygus>>,
        s: Option<&Rc<SygusStatistics>>,
        eec: Option<&Rc<ExampleEvalCache>>,
    ) -> Self {
        SygusEnumeratorCallback {
            base: EnvObj::new(env),
            d_tds: tds.map(Rc::downgrade),
            d_stats: s.cloned(),
            d_eec: eec.cloned(),
        }
    }

    /// Get the cache value for the given candidate
    fn getCacheValue(&self, _n: &Node, bn: &Node) -> Node {
        // By default, we cache based on the rewritten form.
        // Further criteria for uniqueness (e.g. weights) may go here.
        match &self.d_tds {
            None => self.base.extendedRewrite(bn, None),
            Some(tds) => tds.get().rewriteNode(bn),
        }
    }

    /// Callback-specific add term
    ///
    /// @param n The SyGuS term
    /// @param bn The builtin version of the enumerated term
    /// @param bnr The (extended) rewritten form of bn
    /// @return true if the term should be considered in the enumeration.
    fn addTermInternal(&self, n: &Node, bn: &Node, cval: &Node) -> bool {
        // if we are doing PBE symmetry breaking
        if let Some(eec) = &self.d_eec {
            if let Some(stats) = &self.d_stats {
                stats.d_enumTermsExampleEval.add(1);
            }
            // Is it equivalent under examples?
            // NOTE: currently assumes the cache value is the rewritten form
            // of bn
            AssertEqual!(cval.getType(None), bn.getType(None));
            let bne = eec.addSearchVal(&n.getType(None), cval);
            if !bne.isNull() && *cval != bne {
                return false;
            }
        }
        true
    }
}

impl SygusTermEnumeratorCallback for SygusEnumeratorCallback {
    /// Add term, return true if the term should be considered in the
    /// enumeration. Notice that returning false indicates that n should not be
    /// considered as a subterm of any other term in the enumeration.
    ///
    /// @param n The SyGuS term
    /// @param bterms The (rewritten, builtin) terms we have already enumerated
    /// @return true if n should be considered in the enumeration.
    fn addTerm(&self, n: &Node, bterms: &mut HashSet<Node>) -> bool {
        let bn = dt_sygus_utils::sygusToBuiltin(n, None);
        if let Some(stats) = &self.d_stats {
            stats.d_enumTermsRewrite.add(1);
        }

        // check whether we should keep the term, which is based on the
        // callback, and the builtin terms
        // First, must be unique up to rewriting
        let cval = self.getCacheValue(n, &bn);
        if bterms.contains(&cval) {
            return false;
        }
        // insert to builtin term cache, regardless of whether it is redundant
        // based on the callback
        bterms.insert(cval.clone());

        // callback-specific add term
        self.addTermInternal(n, &bn, &cval)
    }
}
