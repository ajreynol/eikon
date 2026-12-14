//! Port of src/theory/theory_model_builder.{h,cpp}. No tracing.
//!
//! TheoryEngineModelBuilder declares virtual methods (`preProcessBuildModel`,
//! `processBuildModel`, `debugModel`), which the quantifiers' model builder
//! overrides, and cvc5 makes objects of it too, so it is a trait whose members
//! are in `TheoryEngineModelBuilder_data`, which implements it
//! (docs/porting.md, "Inheritance and virtual methods"). Its caches change in
//! methods that the model manager calls through a shared pointer, so they are
//! in `RefCell`s and the methods take `&self`. The nested `Assigner` is beside
//! it. It is a friend of TheoryModel, whose members are `pub(crate)`.
//!
//! The loops of `buildModel` that erase from the set they walk walk a copy
//! of it, and erase from the set; nothing else changes the set in the loop.
//!
//! eikon leaves out what only codatatypes reach (`isExcludedCdtValue`,
//! `isCdtValueMatch` and the corecursive check where values are enumerated),
//! as eikon has no codatatypes (docs/cvc5-changes.md, "Codatatypes get past
//! safe mode"); the branches on `isHigherOrder()`, as eikon's LogicInfo
//! rejects higher-order logic (docs/porting.md, "Logic-name spellings"); and
//! the case of `FLOATINGPOINT_COMPONENT_SIGN` and `SEP_NIL` in
//! `isAssignable`, kinds that the term layer excludes.
//!
//! The maps of nodes are `BTreeMap`s; their order of destruction has not been
//! audited (docs/porting.md, "Order of destruction").

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory_model::TheoryModel;
use crate::theory::type_enumerator::{TypeEnumerator, TypeEnumeratorProperties};
use crate::theory::type_set::TypeSet;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::util::hash::{HashMap, HashSet};
use crate::util::integer::Integer;
use crate::util::uninterpreted_sort_value::UninterpretedSortValue;
use crate::{AlwaysAssert, Assert, DebugUnhandled, stream};

/// Theory engine model builder assigner class
///
/// This manages the assignment of values to terms of a given type.
/// In particular, it is a wrapper around a type enumerator that is restricted
/// by a set of values that it cannot generate, called an "assignment exclusion
/// set".
#[derive(Default)]
pub struct Assigner {
    /// The type enumerator
    pub d_te: Option<TypeEnumerator>,
    /// The assignment exclusion set of this Assigner
    pub d_assignExcSet: Vec<Node>,
    /// Is active, flag set to true when all values in d_assignExcSet are
    /// constant.
    pub d_isActive: bool,
}

impl Assigner {
    pub fn new() -> Self {
        Self::default()
    }

    /// Initialize this assigner to generate values of type tn, with properties
    /// tep and assignment exclusion set aes.
    pub fn initialize(
        &mut self,
        tn: &TypeNode,
        tep: Option<&Rc<TypeEnumeratorProperties>>,
        aes: &[Node],
    ) {
        self.d_te = Some(TypeEnumerator::new(tn, tep));
        self.d_assignExcSet.extend_from_slice(aes);
    }

    /// get the next term in the enumeration
    ///
    /// This method returns the next legal term based on type enumeration, where
    /// a term is legal it does not belong to the assignment exclusion set of
    /// this assigner. If no more terms exist, this method returns null. This
    /// should never be the case due to the conditions ensured by theory solvers
    /// for finite types. If it is the case, we give an assertion failure.
    pub fn getNextAssignment(&mut self) -> Node {
        Assert!(self.d_te.is_some());
        let te = self
            .d_te
            .as_mut()
            .expect("an assigner without an enumerator");
        // Check if we have run out of elements. This should never happen; if it
        // does we assert false and return null.
        if te.isFinished() {
            DebugUnhandled!();
            return Node::null();
        }
        // must increment until we find one that is not in the assignment
        // exclusion set
        loop {
            let n = te.star();
            let success = !self.d_assignExcSet.contains(&n);
            // increment regardless of fail or succeed, to set up the next value
            te.inc();
            if success {
                return n;
            }
        }
    }
}

/// TheoryEngineModelBuilder class
///
/// This is the class used by TheoryEngine
/// for constructing TheoryModel objects, which is the class
/// that represents models for a set of assertions.
///
/// A call to TheoryEngineModelBuilder::buildModel(...) is made
/// after a full effort check passes with no theory solvers
/// adding lemmas or conflicts, and theory combination passes
/// with no splits on shared terms. If buildModel is successful,
/// this will set up the data structures in TheoryModel to represent
/// a model for the current set of assertions.
pub trait TheoryEngineModelBuilder {
    fn TheoryEngineModelBuilder_data(&self) -> &TheoryEngineModelBuilder_data;

    /// Should be called only on models m after they have been prepared
    /// (e.g. using ModelManager). In other words, the equality engine of model
    /// m contains all relevant information from each theory that is needed
    /// for building a model. This class is responsible simply for ensuring
    /// that all equivalence classes of the equality engine of m are assigned
    /// constants.
    ///
    /// This constructs the model m, via the following steps:
    /// (1) builder-specified pre-processing,
    /// (2) find the equivalence classes of m's
    ///     equality engine that initially contain constants,
    /// (3) assign constants to all equivalence classes
    ///     of m's equality engine, through alternating
    ///     iterations of evaluation and enumeration,
    /// (4) builder-specific processing, which includes assigning total
    ///     interpretations to uninterpreted functions.
    ///
    /// This function returns false if any of the above
    /// steps results in a lemma sent on an output channel.
    /// Lemmas may be sent on an output channel by this
    /// builder in steps (2) or (5), for instance, if the model we
    /// are building fails to satisfy a quantified formula.
    ///
    /// @param m The model to build
    /// @return true if the model was successfully built.
    fn buildModel(&self, tm: &dyn TheoryModel) -> bool {
        let d = self.TheoryEngineModelBuilder_data();
        // model-builder specific initialization
        if !self.preProcessBuildModel(tm) {
            return false;
        }

        let (finiteModelFind, stringsAlphaCard) = {
            let options = d.base.options();
            let options = options.borrow();
            (
                options.quantifiers().finiteModelFind,
                options.strings().stringsAlphaCard,
            )
        };
        // type enumerator properties
        let tepFixUSortCard = finiteModelFind;
        // the option is at most 1114112, so it fits
        let tepStrAlphaCard = stringsAlphaCard as u32;
        let tep = Rc::new(TypeEnumeratorProperties::new(
            tepFixUSortCard,
            tepStrAlphaCard,
        ));

        // In the first step of model building, we do a traversal of the
        // equality engine and record the information in the following:

        // The constant representatives, per equivalence class
        d.d_constantReps.borrow_mut().clear();
        // The normalized forms computed in a previous call to this method may be
        // stale, e.g. the normalized form of a lambda depends on the values of the
        // free variables in its body.
        d.d_normalizedCache.borrow_mut().clear();
        // The representatives that have been asserted by theories. This includes
        // non-constant "skeletons" that have been specified by parametric theories.
        let mut assertedReps: BTreeMap<Node, Node> = BTreeMap::new();
        // A parition of the set of equivalence classes that have:
        // (1) constant representatives,
        // (2) an assigned representative specified by a theory in collectModelInfo,
        // (3) no assigned representative.
        let mut typeConstSet = TypeSet::new();
        let mut typeRepSet = TypeSet::new();
        let mut typeNoRepSet = TypeSet::new();
        // An ordered list of types, such that T1 comes before T2 if T1 is a
        // "component type" of T2, e.g. U comes before (Set U). This is only strictly
        // necessary for finite model finding + parametric types instantiated with
        // uninterpreted sorts, but is probably a good idea to do in general since it
        // leads to models with smaller term sizes. -AJR
        let mut type_list: Vec<TypeNode> = Vec::new();
        // The count of equivalence classes per sort (for finite model finding).
        let mut eqc_usort_count: BTreeMap<TypeNode, u32> = BTreeMap::new();

        // the set of equivalence classes that are "assignable", i.e. those that have
        // an assignable expression in them (see isAssignable), and have not already
        // been assigned a constant.
        let mut assignableEqc: HashSet<Node> = HashSet::default();
        // The set of equivalence classes that are "evaluable", i.e. those that have
        // an expression in them that is not assignable, and have not already been
        // assigned a constant.
        let mut evaluableEqc: HashSet<Node> = HashSet::default();
        // Assigner objects for relevant equivalence classes that require special
        // ways of assigning values, e.g. those that take into account assignment
        // exclusion sets.
        let mut eqcToAssigner: BTreeMap<Node, Assigner> = BTreeMap::new();
        // A map from equivalence classes to the equivalence class that it shares an
        // assigner object with (all elements in the range of this map are in the
        // domain of eqcToAssigner).
        let mut eqcToAssignerMaster: BTreeMap<Node, Node> = BTreeMap::new();

        // Loop through equivalence classes of the equality engine of the model.
        let ee = tm.TheoryModel_data().ee();
        let mut assignableCache: HashSet<Node> = HashSet::default();
        // should we compute assigner objects?
        let computeAssigners = tm.hasAssignmentExclusionSets();
        // the set of exclusion sets we have processed
        let mut processedExcSet: HashSet<Node> = HashSet::default();
        for eqc in EqClassesIterator::new(&ee) {
            // Information computed for each equivalence class

            // The assigned represenative and constant representative
            let mut rep = Node::null();
            let mut constRep = Node::null();
            // is constant rep a "base model value" (see TheoryModel::isBaseModelValue)
            let mut constRepBaseModelValue = false;
            // A flag set to true if the current equivalence class is assignable (see
            // assignableEqc).
            let mut assignable = false;
            // Set to true if the current equivalence class is evaluatable (see
            // evaluableEqc).
            let mut evaluable = false;
            // Set to true if a term in the current equivalence class has been given an
            // assignment exclusion set.
            let mut hasESet = false;
            // Set to true if we found that a term in the current equivalence class has
            // been given an assignment exclusion set, and we have not seen this term
            // as part of a previous assignment exclusion group. In other words, when
            // this flag is true we construct a new assigner object with the current
            // equivalence class as its master.
            let mut foundESet = false;
            // The assignment exclusion set for the current equivalence class.
            let mut eset: Vec<Node> = Vec::new();
            // The group to which this equivalence class belongs when exclusion sets
            // were assigned (see the argument group of
            // TheoryModel::getAssignmentExclusionSet).
            let mut esetGroup: Vec<Node> = Vec::new();

            // Loop through terms in this EC
            for n in EqClassIterator::new(&eqc, &ee) {
                // For each term n in this equivalence class, below we register its
                // assignable subterms, compute whether it is a constant or assigned
                // representative, then if we don't have a constant representative,
                // compute information regarding how we will assign values.

                // (1) Add assignable subterms, which ensures that e.g. models for
                // uninterpreted functions take into account all subterms in the
                // equality engine of the model
                self.addAssignableSubterms(&n, tm, &mut assignableCache);
                // model-specific processing of the term
                tm.addTermInternal(&n);

                // compute whether n is assignable
                if !self.isAssignable(&n) {
                    // (2) Record constant representative or assign representative, if
                    // applicable. We check if n is a value here, e.g. a term for which
                    // isConst returns true, or a lambda. The latter is required only for
                    // higher-order.
                    if tm.isValue(&n) {
                        // In some cases, there can be multiple terms in the same equivalence
                        // class are considered values, e.g., when real algebraic numbers did
                        // not simplify to rational values or real.pi was used as a model
                        // value. We distinguish three kinds of model values: constants,
                        // non-constant base values and non-base values, and we use them in
                        // this order of preference.
                        // We throw a debug failure if there are
                        // at least two base model values in the same equivalence class that
                        // do not compare equal.
                        let mut assignConstRep = false;
                        let isBaseValue = tm.isBaseModelValue(&n);
                        if constRep.isNull() {
                            assignConstRep = true;
                        } else if !constRepBaseModelValue {
                            assignConstRep = isBaseValue;
                        } else if isBaseValue {
                            let isEqual = d.base.rewrite(&constRep.eqNode(&n));
                            if isEqual.isConst() && *isEqual.getConst::<bool>() {
                                assignConstRep = n.isConst();
                            } else {
                                DebugUnhandled!(
                                    "Distinct base model values in the same equivalence class {} {}",
                                    constRep.toString(),
                                    n.toString()
                                );
                            }
                        }
                        if assignConstRep {
                            constRep = n.clone();
                            constRepBaseModelValue = isBaseValue;
                        }
                        // if we have a constant representative, nothing else matters
                        continue;
                    }

                    // If we don't have a constant rep, check if this is an assigned rep.
                    let itm = tm.TheoryModel_data().d_reps.borrow().get(&n).cloned();
                    if let Some(r) = itm {
                        // Notice that this equivalence class may contain multiple terms that
                        // were specified as being a representative, since e.g. datatypes may
                        // assert representative for two constructor terms that are not in the
                        // care graph and are merged during collectModeInfo due to equality
                        // information from another theory. We overwrite the value of rep in
                        // these cases here.
                        rep = r;
                    }

                    // (3) Finally, process assignable information
                    // We are evaluable typically if we are not assignable. However the
                    // one exception is that higher-order variables when in HOL should be
                    // considered neither assignable nor evaluable, which we check for here.
                    evaluable = !n.isVar();
                    // expressions that are not assignable should not be given assignment
                    // exclusion sets
                    Assert!(!tm.getAssignmentExclusionSet(&n, &mut esetGroup, &mut eset));
                    continue;
                }
                assignable = true;
                if !computeAssigners {
                    // we don't compute assigners, skip
                    continue;
                }
                // process the assignment exclusion set for term n
                // was it processed based on a master exclusion group (see
                // eqcToAssignerMaster)?
                if processedExcSet.contains(&n) {
                    // Should not have two assignment exclusion sets for the same
                    // equivalence class
                    Assert!(!hasESet);
                    Assert!(eqcToAssignerMaster.contains_key(&eqc));
                    // already processed as a slave term
                    hasESet = true;
                    continue;
                }
                // was it assigned one?
                if tm.getAssignmentExclusionSet(&n, &mut esetGroup, &mut eset) {
                    // Should not have two assignment exclusion sets for the same
                    // equivalence class
                    Assert!(!hasESet);
                    foundESet = true;
                    hasESet = true;
                }
            }

            // finished traversing the equality engine
            let eqct = eqc.getType(None);
            // count the number of equivalence classes of sorts in finite model finding
            if finiteModelFind && eqct.isUninterpretedSort() {
                // we never assign uninterpreted sorts a priori.
                Assert!(constRep.isNull());
                *eqc_usort_count.entry(eqct.clone()).or_insert(0) += 1;
                // For uninterpreted sorts when finite model finding is enabled,
                // we preemptively assign the next value in the enumeration here.
                // This is important because uninterpreted sorts are considered
                // "INTERPRETED_FINITE" cardinality when finite model finding is
                // enabled, and hence would otherwise be assigned using the finite
                // case below (assigning them to the first value), which we do not
                // want. Instead, all initial equivalence classes of uninterpreted
                // sorts are assigned distinct values, and all further values
                // (e.g. terms introduced as subfields of datatypes) are assign
                // arbitrary values.
                constRep = typeConstSet.nextTypeEnum(&eqct);
            }
            // Assign representative for this equivalence class
            if !constRep.isNull() {
                // Theories should not specify a rep if there is already a constant in the
                // equivalence class. However, it may be the case that the representative
                // specified by a theory may be merged with a constant based on equality
                // information from another class. Thus, rep may be non-null here.
                // Regardless, we assign constRep as the representative here.
                self.assignConstantRep(tm, &eqc, &constRep);
                typeConstSet.add(&eqct, &constRep);
                continue;
            } else if !rep.isNull() {
                assertedReps.insert(eqc.clone(), rep);
                typeRepSet.add(&eqct, &eqc);
                let mut visiting: HashSet<TypeNode> = HashSet::default();
                self.addToTypeList(&eqct, &mut type_list, &mut visiting);
            } else {
                typeNoRepSet.add(&eqct, &eqc);
                let mut visiting: HashSet<TypeNode> = HashSet::default();
                self.addToTypeList(&eqct, &mut type_list, &mut visiting);
            }

            if assignable {
                assignableEqc.insert(eqc.clone());
            }
            if evaluable {
                evaluableEqc.insert(eqc.clone());
            }
            // If we found an assignment exclusion set, we construct a new assigner
            // object.
            if foundESet {
                // we don't accept assignment exclusion sets for evaluable eqc
                Assert!(!evaluable);
                // Take the representatives of each term in the assignment exclusion
                // set, which ensures we can look up their value in d_constReps later.
                let mut aes: Vec<Node> = Vec::new();
                for e in &eset {
                    // Should only supply terms that occur in the model or constants
                    // in assignment exclusion sets.
                    Assert!(tm.hasTerm(e) || e.isConst());
                    let er = if tm.hasTerm(e) {
                        tm.getRepresentative(e)
                    } else {
                        e.clone()
                    };
                    aes.push(er);
                }
                // construct the assigner, and initialize it
                eqcToAssigner.entry(eqc.clone()).or_default().initialize(
                    &eqc.getType(None),
                    Some(&tep),
                    &aes,
                );
                // all others in the group are slaves of this
                for g in &esetGroup {
                    Assert!(self.isAssignable(g));
                    if !tm.hasTerm(g) {
                        // Ignore those that aren't in the model, in the case the user
                        // has supplied an assignment exclusion set to a variable not in
                        // the model.
                        continue;
                    }
                    let gr = tm.getRepresentative(g);
                    if gr != eqc {
                        eqcToAssignerMaster.insert(gr, eqc.clone());
                        // remember that this term has been processed
                        processedExcSet.insert(g.clone());
                    }
                }
            }
        }

        // Now finished initialization

        // Compute type enumerator properties. This code ensures we do not
        // enumerate terms that have uninterpreted constants that violate the
        // bounds imposed by finite model finding. For example, if finite
        // model finding insists that there are only 2 values { U1, U2 } of type U,
        // then the type enumerator for list of U should enumerate:
        //   nil, (cons U1 nil), (cons U2 nil), (cons U1 (cons U1 nil)), ...
        // instead of enumerating (cons U3 nil).
        if finiteModelFind {
            tep.d_fixed_usort_card.set(true);
            for (tn, count) in &eqc_usort_count {
                tep.d_fixed_card
                    .borrow_mut()
                    .insert(tn.clone(), Integer::from(*count));
            }
            typeConstSet.setTypeEnumeratorProperties(&tep);
        }

        // Need to ensure that each EC has a constant representative.

        let mut changed: bool;
        let mut unassignedAssignable: bool;
        let mut assignOne = false;
        let mut evaluableSet: BTreeSet<TypeNode> = BTreeSet::new();

        // Double-fixed-point loop
        // Outer loop handles a special corner case (see code at end of loop for
        // details)
        loop {
            // Inner fixed-point loop: we are trying to learn constant values for every
            // EC.  Each time through this loop, we process all of the
            // types by type and may learn some new EC values.  EC's in one type may
            // depend on EC's in another type, so we need a fixed-point loop
            // to ensure that we learn as many EC values as possible
            loop {
                changed = false;
                unassignedAssignable = false;
                evaluableSet.clear();

                // Iterate over all types we've seen
                for t in &type_list {
                    let tb = t.clone();
                    let noRepSet: Vec<Node> = typeNoRepSet
                        .getSet(t)
                        .map(|s| s.iter().cloned().collect())
                        .unwrap_or_default();

                    // 1. Try to evaluate the EC's in this type
                    if !noRepSet.is_empty() {
                        d.d_normalizedCache.borrow_mut().clear();
                        for i2 in &noRepSet {
                            let mut normalized = Node::null();
                            // only possible to normalize if we are evaluable
                            let evaluable = evaluableEqc.contains(i2);
                            if evaluable {
                                normalized = self.evaluateEqc(tm, i2);
                            }
                            if !normalized.isNull() {
                                Assert!(tm.isValue(&normalized));
                                typeConstSet.add(&tb, &normalized);
                                self.assignConstantRep(tm, i2, &normalized);
                                changed = true;
                                if let Some(s) = typeNoRepSet.getSet(t) {
                                    s.remove(i2);
                                }
                            } else {
                                if evaluable {
                                    evaluableSet.insert(tb.clone());
                                }
                                // If assignable, remember there is an equivalence class that is
                                // not assigned and assignable.
                                if assignableEqc.contains(i2) {
                                    unassignedAssignable = true;
                                }
                            }
                        }
                    }

                    // 2. Normalize any non-const representative terms for this type
                    let repSet: Vec<Node> = typeRepSet
                        .getSet(t)
                        .map(|s| s.iter().cloned().collect())
                        .unwrap_or_default();
                    if !repSet.is_empty() {
                        d.d_normalizedCache.borrow_mut().clear();
                        for i in &repSet {
                            Assert!(assertedReps.contains_key(i));
                            let rep = assertedReps
                                .entry(i.clone())
                                .or_insert_with(Node::null)
                                .clone();
                            let normalized = self.normalize(tm, &rep, false);
                            if tm.isValue(&normalized) {
                                changed = true;
                                typeConstSet.add(&tb, &normalized);
                                self.assignConstantRep(tm, i, &normalized);
                                assertedReps.remove(i);
                                if let Some(s) = typeRepSet.getSet(t) {
                                    s.remove(i);
                                }
                            } else if normalized != rep {
                                assertedReps.insert(i.clone(), normalized);
                                changed = true;
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }

            if !unassignedAssignable {
                break;
            }

            // 3. Assign unassigned assignable EC's using type enumeration - assign a
            // value *different* from all other EC's if the type is infinite
            // Assign first value from type enumerator otherwise - for finite types, we
            // rely on polite framework to ensure that EC's that have to be
            // different are different.

            // Only make assignments on a type if:
            // 1. there are no terms that share the same base type with un-normalized
            // representatives
            // 2. there are no terms that share teh same base type that are unevaluated
            // evaluable terms
            // Alternatively, if 2 or 3 don't hold but we are in a special
            // deadlock-breaking mode where assignOne is true, go ahead and make one
            // assignment
            changed = false;
            // must iterate over the ordered type list to ensure that we do not
            // enumerate values with subterms
            //  having types that we are currently enumerating (when possible)
            //  for example, this ensures we enumerate uninterpreted sort U before (List
            //  of U) and (Array U U)
            //  however, it does not break cyclic type dependencies for mutually
            //  recursive datatypes, but this is handled
            //  by recording all subterms of enumerated values in TypeSet::addSubTerms.
            for t in &type_list {
                // continue if there are no more equivalence classes of this type to
                // assign
                let noRepSet: Vec<Node> = match typeNoRepSet.getSet(t) {
                    None => continue,
                    Some(s) => s.iter().cloned().collect(),
                };
                if noRepSet.is_empty() {
                    continue;
                }

                // get properties of this type
                #[cfg(feature = "assertions")]
                let isUSortFiniteRestricted =
                    finiteModelFind && !t.isUninterpretedSort() && self.involvesUSort(t);

                let tb = t.clone();
                if !assignOne {
                    if typeRepSet.getSet(&tb).is_some_and(|s| !s.is_empty()) {
                        continue;
                    }
                    if evaluableSet.contains(&tb) {
                        continue;
                    }
                }
                for i2 in &noRepSet {
                    if evaluableEqc.contains(i2) {
                        // we never assign to evaluable equivalence classes
                        continue;
                    }
                    // check whether it has an assigner object
                    let itAssigner: Option<Node> = match eqcToAssignerMaster.get(i2) {
                        // Take the master's assigner. Notice we don't care which order
                        // equivalence classes are assigned. For instance, the master can
                        // be assigned after one of its slaves.
                        Some(master) => Some(master.clone()),
                        None => Some(i2.clone()),
                    }
                    .filter(|k| eqcToAssigner.contains_key(k));
                    let assignable = match &itAssigner {
                        Some(k) => {
                            let a = eqcToAssigner.get_mut(k).expect("an assigner");
                            self.isAssignerActive(tm, a)
                        }
                        None => assignableEqc.contains(i2),
                    };
                    if assignable {
                        // this assertion ensures that if we are assigning to a term of
                        // Boolean type, then the term must be assignable.
                        // Note we only assign to terms of Boolean type if the term occurs in
                        // a singleton equivalence class; otherwise the term would have been
                        // in the equivalence class of true or false and would not need
                        // assigning.
                        Assert!(!t.isBoolean() || self.isAssignable(i2));
                        let mut n: Node;
                        if let Some(k) = &itAssigner {
                            // if it has an assigner, get the value from the assigner.
                            n = eqcToAssigner
                                .get_mut(k)
                                .expect("an assigner")
                                .getNextAssignment();
                            Assert!(!n.isNull());
                        } else if !d.base.env().isFiniteType(t) {
                            // If its infinite, we get a fresh value that does not occur in the
                            // model. Note that uninterpreted sorts are handled in the finite
                            // case below in the case that finite model finding is enabled.
                            loop {
                                n = typeConstSet.nextTypeEnum(t);
                                //--- AJR: this code checks whether n is a legal value
                                Assert!(!n.isNull());
                                #[allow(unused_mut)]
                                let mut success = true;
                                #[cfg(feature = "assertions")]
                                if isUSortFiniteRestricted {
                                    // must not involve uninterpreted constants beyond cardinality
                                    // bound (which assumed to coincide with #eqc)
                                    // this is just an assertion now, since TypeEnumeratorProperties
                                    // should ensure that only legal values are enumerated wrt this
                                    // constraint.
                                    let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
                                    success = !self.isExcludedUSortValue(
                                        &eqc_usort_count,
                                        &n,
                                        &mut visited,
                                    );
                                    Assert!(success);
                                }
                                //---
                                if success {
                                    break;
                                }
                            }
                            Assert!(!n.isNull());
                        } else {
                            // Otherwise, we get the first value from the type enumerator.
                            // Note that uninterpreted sorts in finite model finding assign
                            // an arbitrary constant when unassigned. This case is applied
                            // e.g. for datatypes over uninterpreted sorts, where subfields
                            // of the datatype may be introduced when assigning arbitrary
                            // values.
                            let mut te = TypeEnumerator::new(t, None);
                            n = te.star();
                        }
                        self.assignConstantRep(tm, i2, &n);
                        changed = true;
                        if let Some(s) = typeNoRepSet.getSet(t) {
                            s.remove(i2);
                        }
                        if assignOne {
                            assignOne = false;
                            break;
                        }
                    }
                }
            }

            // Corner case - I'm not sure this can even happen - but it's theoretically
            // possible to have a cyclical dependency
            // in EC assignment/evaluation, e.g. EC1 = {a, b + 1}; EC2 = {b, a - 1}.  In
            // this case, neither one will get assigned because we are waiting
            // to be able to evaluate.  But we will never be able to evaluate because
            // the variables that need to be assigned are in
            // these same EC's.  In this case, repeat the whole fixed-point computation
            // with the difference that the first EC
            // that has both assignable and evaluable expressions will get assigned.
            if !changed {
                // Avoid infinite loops: if we are in a deadlock, we abort model building
                // unsuccessfully here.
                if assignOne {
                    Assert!(false, "Reached a deadlock during model construction");
                    return false;
                }
                assignOne = true;
            }
        }

        #[cfg(feature = "assertions")]
        {
            // Assert that all representatives have been converted to constants
            for (_, repSet) in typeRepSet.begin() {
                if !repSet.is_empty() {
                    DebugUnhandled!();
                }
            }
        }

        tm.TheoryModel_data().d_reps.borrow_mut().clear();
        let constantReps: Vec<(Node, Node)> = d
            .d_constantReps
            .borrow()
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        for (eqc, c) in &constantReps {
            // The "constant" representative is a model value, which may be a lambda
            // if higher-order. We now can go back and normalize its subterms.
            // This is necessary if we assigned a lambda value whose body contains
            // a free constant symbol that was assigned in this method.
            let mut normc = c.clone();
            if !normc.isConst() {
                normc = self.normalize(tm, &normc, true);
            }
            // mark this as the final representative
            tm.assignRepresentative(eqc, &normc, Some(true));
        }

        // Make sure every EC has a rep
        for (eqc, r) in &assertedReps {
            tm.assignRepresentative(eqc, r, Some(false));
        }
        for (_, noRepSet) in typeNoRepSet.begin() {
            for node in noRepSet {
                tm.assignRepresentative(node, node, Some(false));
            }
        }

        // modelBuilder-specific initialization
        if !self.processBuildModel(tm) {
            return false;
        }
        true
    }

    /// postprocess model
    ///
    /// This is called when m is a model that will be returned to the user. This
    /// method checks the internal consistency of the model if we are in a debug
    /// build.
    fn postProcessModel(&self, incomplete: bool, m: &dyn TheoryModel) {
        // Note that we do not insist that functions are assigned here, they can
        // continue to be built on demand in the theory model.
        // if we are incomplete, there is no guarantee on the model.
        // thus, we do not check the model here.
        if incomplete {
            return;
        }
        // debug-check the model if the checkModels() is enabled.
        let debugCheckModels = self
            .TheoryEngineModelBuilder_data()
            .base
            .options()
            .borrow()
            .smt()
            .debugCheckModels;
        if debugCheckModels {
            self.debugCheckModel(m);
        }
    }

    //-----------------------------------virtual functions
    /// pre-process build model
    /// Do pre-processing specific to this model builder.
    /// Called in step (2) of the build construction,
    /// described above.
    fn preProcessBuildModel(&self, _m: &dyn TheoryModel) -> bool {
        true
    }

    /// process build model
    /// Do processing specific to this model builder.
    /// Called in step (5) of the build construction,
    /// described above.
    /// By default, this assigns values to each function
    /// that appears in m's equality engine.
    fn processBuildModel(&self, _m: &dyn TheoryModel) -> bool {
        true
    }

    /// debug the model
    /// Check assertions and printing debug information for the model.
    /// Calls after step (5) described above is complete.
    fn debugModel(&self, _m: &dyn TheoryModel) {}
    //-----------------------------------end virtual functions

    /// Debug check model.
    ///
    /// This throws an assertion failure if the model contains an equivalence
    /// class with two terms t1 and t2 such that t1^M != t2^M.
    fn debugCheckModel(&self, tm: &dyn TheoryModel) {
        let d = self.TheoryEngineModelBuilder_data();
        let ee = tm.TheoryModel_data().ee();
        // Check that every term evaluates to its representative in the model
        for eqc in EqClassesIterator::new(&ee) {
            // eqc is the equivalence class representative
            // get the representative
            let mut rep = tm.getRepresentative(&eqc);
            if !rep.isConst() && eqc.getType(None).isBoolean() {
                // if Boolean, it does not necessarily have a constant representative, use
                // get value instead
                rep = tm.getValue(&eqc);
                AlwaysAssert!(rep.isConst());
            }
            for n in EqClassIterator::new(&eqc, &ee) {
                if n.getKind() == Kind::FORALL && TermUtil::hasInstConstAttr(&n) {
                    // Quantified formulas with instantiation constants are internal to
                    // counterexample-guided quantifier instantiation. They are assigned a
                    // value by the SAT solver, but need not be satisfied by the model,
                    // e.g. if the counterexample lemma they occur in is disabled.
                    continue;
                }
                AlwaysAssert!(
                    rep.getType(None) == n.getType(None),
                    "Representative {} of {} violates type constraints ({} and {})",
                    rep.toString(),
                    n.toString(),
                    rep.getType(None).toString(),
                    n.getType(None).toString()
                );
                let val = tm.getValue(&n);
                if val != rep {
                    let err = format!(
                        "Failed representative check:\nn: {}\ngetValue(n): {}\nrep: {}\n",
                        n.toString(),
                        val.toString(),
                        rep.toString()
                    );
                    if val.isConst() && rep.isConst() {
                        AlwaysAssert!(val == rep, "{err}");
                    } else if d.base.rewrite(&val) != d.base.rewrite(&rep) {
                        // if it does not evaluate, it is just a warning, which may be the
                        // case for non-constant values, e.g. lambdas. Furthermore we only
                        // throw this warning if rewriting cannot show they are equal.
                        let warning = d.base.warning();
                        stream!(&mut *warning.borrow_mut(), err.as_str());
                    }
                }
            }
        }

        // builder-specific debugging
        self.debugModel(tm);
    }

    /// Evaluate equivalence class
    ///
    /// If this method returns a non-null node c, then c is a constant and some
    /// term in the equivalence class of r evaluates to c based on the current
    /// state of the model m.
    fn evaluateEqc(&self, m: &dyn TheoryModel, r: &TNode) -> Node {
        let ee = m.TheoryModel_data().ee();
        for n in EqClassIterator::new(r, &ee) {
            if !self.isAssignable(&n) {
                let normalized = self.normalize(m, &n, true);
                if m.isValue(&normalized) {
                    return normalized;
                }
            }
        }
        Node::null()
    }

    /// Is the given Assigner ready to assign values?
    ///
    /// This returns true if all values in the assignment exclusion set of a have
    /// a known value according to the state of this model builder (via a lookup
    /// in d_constantReps). It updates the assignment exclusion vector of a to
    /// these values whenever possible.
    fn isAssignerActive(&self, tm: &dyn TheoryModel, a: &mut Assigner) -> bool {
        if a.d_isActive {
            return true;
        }
        let d = self.TheoryEngineModelBuilder_data();
        for er in a.d_assignExcSet.iter_mut() {
            // Members of exclusion set must have values, otherwise we are not yet
            // assignable.
            if tm.isValue(er) {
                // already processed
                continue;
            }
            // Assignable members of assignment exclusion set should be representatives
            // of their equivalence classes. This ensures we look up the constant
            // representatives for assignable members of assignment exclusion sets.
            Assert!(*er == tm.getRepresentative(er));
            let Some(c) = d.d_constantReps.borrow().get(er).cloned() else {
                return false;
            };
            // update
            *er = c;
        }
        a.d_isActive = true;
        true
    }

    /// is n an assignable expression?
    ///
    /// A term n is an assignable expression if its value is unconstrained by a
    /// standard model. Examples of assignable terms are:
    /// - variables,
    /// - applications of array select,
    /// - applications of datatype selectors,
    /// - applications of uninterpreted functions.
    /// Assignable terms must be first-order, that is, all instances of the above
    /// terms are not assignable if they have a higher-order (function) type.
    fn isAssignable(&self, n: &TNode) -> bool {
        let k = n.getKind();
        if k == Kind::SELECT
            || k == Kind::APPLY_SELECTOR
            || k == Kind::SEQ_NTH
            || k == Kind::SET_CHOOSE
        {
            // selectors (and set.choose) are always assignable (where we guarantee
            // that they are not evaluatable here)
            Assert!(!n.getType(None).isFunction());
            true
        } else {
            // non-function variables, and fully applied functions
            // no functions exist, all functions are fully applied
            Assert!(k != Kind::HO_APPLY);
            Assert!(!n.getType(None).isFunction());
            n.isVar() || k == Kind::APPLY_UF
        }
    }

    /// add assignable subterms
    /// Adds all assignable subterms of n to tm's equality engine.
    fn addAssignableSubterms(&self, n: &TNode, tm: &dyn TheoryModel, cache: &mut HashSet<Node>) {
        if n.isClosure() {
            return;
        }
        let nn = Node::from(n);
        if cache.contains(&nn) {
            return;
        }
        if self.isAssignable(n) {
            tm.TheoryModel_data().ee().addTerm(n);
        }
        for child in n.begin() {
            self.addAssignableSubterms(child, tm, cache);
        }
        cache.insert(nn);
    }

    /// normalize representative r
    ///
    /// This returns a term that is equivalent to r's
    /// interpretation in the model m. It may do so
    /// by rewriting the application of r's operator to the
    /// result of normalizing each of r's children, if
    /// each child is constant.
    fn normalize(&self, m: &dyn TheoryModel, r: &TNode, evalOnly: bool) -> Node {
        let d = self.TheoryEngineModelBuilder_data();
        let mut r = Node::from(r);
        let itMap = d.d_constantReps.borrow().get(&r).cloned();
        if let Some(c) = itMap {
            r = c;
            // if d_constantReps stores a constant, we are done, otherwise we process
            // it below.
            if r.isConst() {
                return r;
            }
        }
        let it = d.d_normalizedCache.borrow().get(&r).cloned();
        if let Some(normalized) = it {
            return normalized;
        }
        let mut retNode = r.clone();
        if r.getNumChildren() > 0 {
            let ee = m.TheoryModel_data().ee();
            let mut children: Vec<Node> = Vec::new();
            if r.getMetaKind() == metakind::PARAMETERIZED {
                children.push(r.getOperator());
            }
            for i in 0..r.getNumChildren() {
                let mut ri = Node::from(&r[i]);
                let mut recurse = true;
                if !ri.isConst() {
                    if ee.hasTerm(&ri) {
                        let rir = Node::from(ee.getRepresentative(&ri));
                        let itMap = d.d_constantReps.borrow().get(&rir).cloned();
                        if let Some(c) = itMap {
                            ri = c;
                            // need to recurse if d_constantReps stores a non-constant
                            recurse = !ri.isConst();
                        } else if !evalOnly {
                            recurse = false;
                        }
                    }
                    if recurse {
                        ri = self.normalize(m, &ri, evalOnly);
                    }
                }
                children.push(ri);
            }
            retNode = d.base.nodeManager().mkNode(r.getKind(), &children);
            retNode = d.base.rewrite(&retNode);
        }
        d.d_normalizedCache.borrow_mut().insert(r, retNode.clone());
        retNode
    }

    /// assign constant representative
    ///
    /// Called when equivalence class eqc is assigned a constant
    /// representative const_rep.
    ///
    /// eqc should be a representative of tm's equality engine.
    fn assignConstantRep(&self, tm: &dyn TheoryModel, eqc: &Node, constRep: &Node) {
        self.TheoryEngineModelBuilder_data()
            .d_constantReps
            .borrow_mut()
            .insert(eqc.clone(), constRep.clone());
        tm.TheoryModel_data()
            .d_rep_set
            .borrow_mut()
            .setTermForRepresentative(constRep, eqc);
    }

    /// add to type list
    ///
    /// This adds to type_list the list of types that tn is built from.
    /// For example, if tn is (Array Int Bool) and type_list is empty,
    /// then we append ( Int, Bool, (Array Int Bool) ) to type_list.
    fn addToTypeList(
        &self,
        tn: &TypeNode,
        type_list: &mut Vec<TypeNode>,
        visiting: &mut HashSet<TypeNode>,
    ) {
        if !type_list.contains(tn) && visiting.insert(tn.clone()) {
            // This must make a recursive call on all types that are subterms of
            // values of the current type.
            // Note that recursive traversal here is over enumerated expressions
            // (very low expression depth).
            if tn.isArray() {
                self.addToTypeList(&tn.getArrayIndexType(), type_list, visiting);
                self.addToTypeList(&tn.getArrayConstituentType(), type_list, visiting);
            } else if tn.isSet() {
                self.addToTypeList(&tn.getSetElementType(), type_list, visiting);
            } else if tn.isDatatype() {
                let dt = tn.getDType();
                for i in 0..dt.getNumConstructors() {
                    // Note that we may be a parameteric datatype, in which case the
                    // instantiated sorts need to be considered.
                    let ctn = dt.index(i).getInstantiatedConstructorType(tn);
                    for ctnc in ctn.begin() {
                        self.addToTypeList(&ctnc, type_list, visiting);
                    }
                }
            }
            Assert!(!type_list.contains(tn));
            type_list.push(tn.clone());
        }
    }

    //---------------------------------for debugging finite model finding
    /// does type tn involve an uninterpreted sort?
    fn involvesUSort(&self, tn: &TypeNode) -> bool {
        if tn.isUninterpretedSort() {
            true
        } else if tn.isArray() {
            self.involvesUSort(&tn.getArrayIndexType())
                || self.involvesUSort(&tn.getArrayConstituentType())
        } else if tn.isSet() {
            self.involvesUSort(&tn.getSetElementType())
        } else if tn.isDatatype() {
            tn.getDType().involvesUninterpretedType()
        } else {
            false
        }
    }

    /// is v an excluded value based on uninterpreted sorts?
    /// This gives an assertion failure in the case that v contains
    /// an uninterpreted constant whose index is out of the bounds
    /// specified by eqc_usort_count.
    fn isExcludedUSortValue(
        &self,
        eqc_usort_count: &BTreeMap<TypeNode, u32>,
        v: &Node,
        visited: &mut BTreeMap<Node, bool>,
    ) -> bool {
        Assert!(v.isConst());
        if !visited.contains_key(v) {
            visited.insert(v.clone(), true);
            let tn = v.getType(None);
            if tn.isUninterpretedSort() {
                // eikon: cvc5 reads the count with operator[], which inserts a
                // zero for a sort it has not counted; a zero is read here.
                let card = eqc_usort_count.get(&tn).copied().unwrap_or(0);
                let index = v
                    .getConst::<UninterpretedSortValue>()
                    .getIndex()
                    .toUnsignedInt();
                return index > 0 && index >= card;
            }
            for i in 0..v.getNumChildren() {
                if self.isExcludedUSortValue(eqc_usort_count, &Node::from(&v[i]), visited) {
                    return true;
                }
            }
        }
        false
    }
    //---------------------------------end for debugging finite model finding
}

pub struct TheoryEngineModelBuilder_data {
    pub(crate) base: EnvObj,
    /// normalized cache
    /// A temporary cache mapping terms to their
    /// normalized form, used during buildModel.
    d_normalizedCache: RefCell<HashMap<Node, Node>>,
    /// mapping from terms to the constant associated with their equivalence class
    d_constantReps: RefCell<BTreeMap<Node, Node>>,
}

impl TheoryEngineModelBuilder_data {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_normalizedCache: RefCell::new(HashMap::default()),
            d_constantReps: RefCell::new(BTreeMap::new()),
        }
    }
}

impl TheoryEngineModelBuilder for TheoryEngineModelBuilder_data {
    fn TheoryEngineModelBuilder_data(&self) -> &TheoryEngineModelBuilder_data {
        self
    }
}
