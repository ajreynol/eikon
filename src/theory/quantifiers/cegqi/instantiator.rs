//! Port of src/theory/quantifiers/cegqi/instantiator.{h,cpp}.
//!
//! Instantiator class: methods for constructing substitutions for
//! individual variables in counterexample-guided instantiation.
//!
//! eikon: `Instantiator` declares virtual methods, so it is a trait, and its
//! members are in `Instantiator_data`, which is also the default
//! instantiator that `CegInstantiator` makes for a type no other handles,
//! as `QModelBuilder_data` is the plain model builder (docs/porting.md,
//! "Inheritance and virtual methods"). The two overloads of
//! `hasProcessAssertion` are `hasProcessAssertion` and
//! `hasProcessAssertion_lit`. Instantiators are shared (`Rc`) and their
//! methods take `&self`, since they call back into the `CegInstantiator`
//! that owns them, which calls them again on the way down; what they change
//! is in `Cell`s and `RefCell`s. `InstantiatorPreprocess` is a trait with
//! no members.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::{
    CEG_INST_EFFORT_STANDARD, CEG_TT_EQUAL, CegInstEffort, SolvedForm, TermProperties,
};

/// The members of Instantiator.
pub struct Instantiator_data {
    pub base: EnvObj,
    /// the type of the variable we are instantiating
    pub d_type: TypeNode,
    /// whether d_type is a closed enumerable type
    pub d_closed_enum_type: bool,
}

impl Instantiator_data {
    pub fn new(env: &Rc<Env>, tn: &TypeNode) -> Self {
        Self {
            base: EnvObj::new(env),
            d_type: tn.clone(),
            d_closed_enum_type: tn.isClosedEnumerable(),
        }
    }
}

/// Instantiator class
/// This is a virtual class that is used for methods for constructing
/// substitutions for individual variables in counterexample-guided
/// instantiation techniques.
/// This class contains a set of interface functions below, which are called
/// based on a fixed instantiation method implemented by CegInstantiator.
/// In these calls, the Instantiator in turn makes calls to methods in
/// CegInstanatior (primarily constructInstantiationInc).
pub trait Instantiator {
    fn Instantiator_data(&self) -> &Instantiator_data;

    /// reset
    /// This is called once, prior to any of the below methods are called.
    /// This function sets up any initial information necessary for
    /// constructing instantiations for pv based on the current context.
    fn reset(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) {
    }

    /// has process equal term
    ///
    /// Whether this instantiator implements processEqualTerm and
    /// processEqualTerms.
    fn hasProcessEqualTerm(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// process equal term
    ///
    /// This method is called when the entailment:
    ///   E |= pv_prop.getModifiedTerm(pv) = n
    /// holds in the current context E, and n is eligible for instantiation.
    ///
    /// Returns true if an instantiation was successfully added via a call to
    /// CegInstantiator::constructInstantiationInc.
    fn processEqualTerm(
        &self,
        ci: &CegInstantiator,
        sf: &mut SolvedForm,
        pv: &Node,
        pv_prop: &mut TermProperties,
        n: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        pv_prop.d_type = CEG_TT_EQUAL;
        ci.constructInstantiationInc(pv, n, pv_prop, sf, None)
    }

    /// process equal terms
    ///
    /// This method is called after process equal term, where eqc is the list
    /// of eligible terms in the equivalence class of pv.
    ///
    /// Returns true if an instantiation was successfully added via a call to
    /// CegInstantiator::constructInstantiationInc.
    fn processEqualTerms(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _eqc: &[Node],
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// whether the instantiator implements processEquality
    fn hasProcessEquality(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// process equality
    ///  The input is such that term_props.size() = terms.size() = 2
    ///  This method is called when the entailment:
    ///    E ^ term_props[0].getModifiedTerm(x0) =
    ///    terms[0] ^ term_props[1].getModifiedTerm(x1) = terms[1] |= x0 = x1
    ///  holds in current context E for fresh variables xi, terms[i] are
    ///  eligible, and at least one terms[i] contains pv for i = 0,1.
    ///  Notice in the basic case, E |= terms[0] = terms[1].
    ///
    ///  Returns true if an instantiation was successfully added via a call to
    ///  CegInstantiator::constructInstantiationInc.
    fn processEquality(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _term_props: &mut Vec<TermProperties>,
        _terms: &mut Vec<Node>,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// whether the instantiator implements processAssertion for any literal
    fn hasProcessAssertion(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// has process assertion
    ///
    /// This method is called when the entailment:
    ///   E |= lit
    /// holds in current context E. Typically, lit belongs to the list of
    /// current assertions.
    ///
    /// This method is used to determine whether the instantiator implements
    /// processAssertion for literal lit.
    ///   If this method returns null, then this intantiator does not handle
    ///   the literal lit. Otherwise, this method returns a literal lit' such
    ///   that:
    ///   (1) lit' is true in the current model,
    ///   (2) lit' implies lit.
    ///   where typically lit' = lit.
    fn hasProcessAssertion_lit(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _lit: &Node,
        _effort: CegInstEffort,
    ) -> Node {
        Node::null()
    }

    /// process assertion
    /// This method processes the assertion slit for variable pv.
    /// lit : the substituted form (under sf) of a literal returned by
    ///       hasProcessAssertion
    /// alit : the asserted literal, given as input to hasProcessAssertion
    ///
    ///  Returns true if an instantiation was successfully added via a call to
    ///  CegInstantiator::constructInstantiationInc.
    fn processAssertion(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _lit: &Node,
        _alit: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// process assertions
    ///
    /// Called after processAssertion is called for each literal asserted to
    /// the instantiator.
    ///
    /// Returns true if an instantiation was successfully added via a call to
    /// CegInstantiator::constructInstantiationInc.
    fn processAssertions(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// do we use the model value as instantiation for pv?
    /// This method returns true if we use model value instantiations
    /// at the same effort level as those determined by this instantiator.
    fn useModelValue(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        effort: CegInstEffort,
    ) -> bool {
        effort > CEG_INST_EFFORT_STANDARD
    }

    /// do we allow the model value as instantiation for pv?
    fn allowModelValue(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        self.Instantiator_data().d_closed_enum_type
    }

    /// do we need to postprocess the solved form for pv?
    fn needsPostProcessInstantiationForVariable(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        false
    }

    /// postprocess the solved form for pv
    ///
    /// This method returns true if we successfully postprocessed the solved
    /// form. lemmas is a set of lemmas we wish to return along with the
    /// instantiation.
    fn postProcessInstantiationForVariable(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        true
    }

    /// Identify this module (for debugging)
    fn identify(&self) -> String {
        "Default".to_string()
    }
}

/// The default instantiator, for types that no other instantiator handles.
impl Instantiator for Instantiator_data {
    fn Instantiator_data(&self) -> &Instantiator_data {
        self
    }
}

pub struct ModelValueInstantiator {
    base: Instantiator_data,
}

impl ModelValueInstantiator {
    pub fn new(env: &Rc<Env>, tn: &TypeNode) -> Self {
        Self {
            base: Instantiator_data::new(env, tn),
        }
    }
}

impl Instantiator for ModelValueInstantiator {
    fn Instantiator_data(&self) -> &Instantiator_data {
        &self.base
    }

    fn useModelValue(
        &self,
        _ci: &CegInstantiator,
        _sf: &mut SolvedForm,
        _pv: &Node,
        _effort: CegInstEffort,
    ) -> bool {
        true
    }

    fn identify(&self) -> String {
        "ModelValue".to_string()
    }
}

/// instantiator preprocess
/// This class implements techniques for preprocessing the counterexample
/// lemma generated for counterexample-guided quantifier instantiation.
pub trait InstantiatorPreprocess {
    /// register counterexample lemma
    /// This implements theory-specific preprocessing and registration
    /// of counterexample lemmas, with the same contract as
    /// CegInstantiation::registerCounterexampleLemma.
    fn registerCounterexampleLemma(
        &self,
        _lem: &Node,
        _ceVars: &mut Vec<Node>,
        _auxLems: &mut Vec<Node>,
    ) {
    }
}
