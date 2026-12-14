//! Port of src/theory/theory_model.{h,cpp}. No tracing.
//!
//! TheoryModel declares virtual methods (`reset`, `addTermInternal`), which
//! FirstOrderModel overrides, and cvc5 makes objects of it too, so it is a
//! trait whose members are in `TheoryModel_data`, which implements it
//! (docs/porting.md, "Inheritance and virtual methods"). Its `const` methods
//! change `mutable` members, so every member that changes is in a `Cell` or a
//! `RefCell`, and the methods take `&self`. TheoryEngineModelBuilder, a
//! friend, reaches the members, which are `pub(crate)`.
//!
//! eikon leaves out what only higher-order logic reaches, which eikon's
//! LogicInfo rejects (docs/porting.md, "Logic-name spellings"):
//! `assignFunctionDefaultHo`, `d_ho_uf_terms`, and the branches on
//! `isHigherOrder()`. It also leaves out the separation-logic heap model
//! (`setHeapModel`, `getHeapModel`, `d_sep_heap`, `d_sep_nil_eq`), which only
//! the separation logic theory, disabled in safe mode, sets. `isValue` and
//! `isBaseModelValue` leave out `PI` and `REAL_ALGEBRAIC_NUMBER`, kinds that
//! the term layer excludes. `debugPrintModelEqc`, which only traces call, is
//! not ported.
//!
//! The maps of nodes are `BTreeMap`s; their order of destruction has not been
//! audited (docs/porting.md, "Order of destruction").

use std::cell::{Cell, Ref, RefCell, RefMut};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::cardinality_constraint::CardinalityConstraint;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::{getSymbols, hasBoundVar, hasSubtermKinds};
use crate::expr::node_manager::NodeManager;
use crate::expr::node_trie::NodeTrie;
use crate::expr::sort_to_term::SortToTerm;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::options::theory_options::DefaultFunctionValueMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::rep_set::RepSet;
use crate::theory::type_enumerator::TypeEnumerator;
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::theory::uf::function_const::FunctionConst;
use crate::theory::uf::theory_uf_model::UfModelTree;
use crate::util::hash::{HashMap, HashSet};
use crate::util::integer::Integer;
use crate::util::uninterpreted_sort_value::UninterpretedSortValue;
use crate::{Assert, AssertEqual, SkolemId, Unreachable, attribute};

/// Theory Model class.
///
/// This class represents a model produced by the TheoryEngine.
/// The data structures used to represent a model are:
/// (1) d_equalityEngine : an equality engine object, which stores
///     an equivalence relation over all terms that exist in
///     the current set of assertions.
/// (2) d_reps : a map from equivalence class representatives of
///     the equality engine to the (constant) representatives
///     assigned to that equivalence class.
/// (3) d_uf_models : a map from uninterpreted functions to their
///     lambda representation.
/// (4) d_rep_set : a data structure that allows interpretations
///     for types to be represented as terms. This is useful for
///     finite model finding.
/// Additionally, models are dependent on top-level substitutions stored in the
/// d_env class.
///
/// These data structures are built after a full effort check with no lemmas
/// sent, within a call to:
///    TheoryEngineModelBuilder::buildModel(...)
/// which includes subcalls to TheoryX::collectModelInfo(...) calls.
///
/// These calls may modify the model object using the interface
/// functions below, including:
/// - assertEquality, assertPredicate, assertSkeleton,
///   assertEqualityEngine.
/// - assignFunctionDefinition
///
/// This class provides several interface functions:
/// - hasTerm, getRepresentative, areEqual, areDisequal
/// - getEqualityEngine
/// - getRepSet
/// - hasAssignedFunctionDefinition, getFunctionsToAssign
/// - getValue
///
/// The above functions can be used for a model m after it is either
/// "built", which is to say after a call to buildModel, or
/// "assigned", which is to say after a call to assignModel.
pub trait TheoryModel {
    fn TheoryModel_data(&self) -> &TheoryModel_data;

    /// finish init
    fn finishInit(&self, ee: &Rc<EqualityEngine>) {
        let d = self.TheoryModel_data();
        *d.d_equalityEngine.borrow_mut() = Some(Rc::downgrade(ee));
        // we do not do congruence on any kind in the model equality engine, with
        // the exception of HO_APPLY for the sake of higher-order.
        ee.addFunctionKind(Kind::HO_APPLY, false, false);
        // do not interpret APPLY_UF if we are not assigning function values
        if !d.d_enableFuncModels {
            self.setSemiEvaluatedKind(Kind::APPLY_UF);
        }
        // Equal and not terms are not relevant terms. In other words, asserted
        // equalities and negations of predicates (as terms) do not need to be sent
        // to the model. Regardless, theories should send information to the model
        // that ensures that all assertions are satisfied.
        self.setIrrelevantKind(Kind::EQUAL);
        self.setIrrelevantKind(Kind::NOT);
    }

    /// reset the model
    fn reset(&self) {
        TheoryModel_reset(self)
    }

    //---------------------------- for building the model
    /// assert equality holds in the model
    ///
    /// This method returns true if and only if the equality engine of this model
    /// is consistent after asserting the equality to this model.
    fn assertEquality(&self, a: &TNode, b: &TNode, polarity: bool) -> bool {
        let ee = self.TheoryModel_data().ee();
        Assert!(ee.consistent());
        if a == b && polarity {
            return true;
        }
        ee.assertEquality(&a.eqNode(b), polarity, &TNode::null());
        ee.consistent()
    }

    /// assert predicate holds in the model
    ///
    /// This method returns true if and only if the equality engine of this model
    /// is consistent after asserting the predicate to this model.
    fn assertPredicate(&self, a: &TNode, polarity: bool) -> bool {
        let d = self.TheoryModel_data();
        let ee = d.ee();
        Assert!(ee.consistent());
        if (*a == d.d_true && polarity) || (*a == d.d_false && !polarity) {
            return true;
        }
        if a.getKind() == Kind::EQUAL {
            ee.assertEquality(a, polarity, &TNode::null());
        } else {
            ee.assertPredicate(a, polarity, &TNode::null());
        }
        ee.consistent()
    }

    /// assert all equalities/predicates in equality engine hold in the model
    ///
    /// This method returns true if and only if the equality engine of this model
    /// is consistent after asserting the equality engine to this model.
    fn assertEqualityEngine(&self, ee: &EqualityEngine, termSet: Option<&BTreeSet<Node>>) -> bool {
        let d = self.TheoryModel_data();
        let mee = d.ee();
        Assert!(mee.consistent());
        for eqc in EqClassesIterator::new(ee) {
            let mut predicate = false;
            let mut predTrue = false;
            let mut predFalse = false;
            if eqc.getType(None).isBoolean() {
                predicate = true;
                predTrue = ee.areEqual(&eqc, &d.d_true);
                predFalse = ee.areEqual(&eqc, &d.d_false);
            }
            let mut first = true;
            let mut rep = Node::null();
            for n in EqClassIterator::new(&eqc, ee) {
                // notice that constants are always relevant
                if let Some(termSet) = termSet
                    && !termSet.contains(&n)
                    && !n.isConst()
                {
                    continue;
                }
                if predicate {
                    if predTrue || predFalse {
                        if !self.assertPredicate(&n, predTrue) {
                            return false;
                        }
                    } else if first {
                        rep = n;
                        first = false;
                    } else {
                        let eq = n.eqNode(&rep);
                        mee.assertEquality(&eq, true, &TNode::null());
                        if !mee.consistent() {
                            return false;
                        }
                    }
                } else if first {
                    rep = n;
                    // add the term (this is specifically for the case of singleton
                    // equivalence classes)
                    if !rep.getType(None).isRegExp() {
                        mee.addTerm(&rep);
                    }
                    first = false;
                } else if !self.assertEquality(&n, &rep, true) {
                    return false;
                }
            }
        }
        true
    }

    /// assert skeleton
    ///
    /// This method gives a "skeleton" for the model value of the equivalence
    /// class containing n. This should be an application of interpreted function
    /// (e.g. datatype constructor, array store, set union chain). The subterms of
    /// this term that are variables or terms that belong to other theories will
    /// be filled in with model values.
    ///
    /// For example, if we call assertSkeleton on (C x y) where C is a datatype
    /// constructor and x and y are variables, then the equivalence class of
    /// (C x y) will be interpreted in m as (C x^m y^m) where
    /// x^m = m->getValue( x ) and y^m = m->getValue( y ).
    ///
    /// It should be called during model generation, before final representatives
    /// are chosen. In the case of TheoryEngineModelBuilder, it should be called
    /// during Theory's collectModelInfo( ... ) functions.
    fn assertSkeleton(&self, n: &TNode) {
        self.TheoryModel_data()
            .d_reps
            .borrow_mut()
            .insert(Node::from(n), Node::from(n));
    }

    /// set assignment exclusion set
    ///
    /// This method sets the "assignment exclusion set" for term n. This is a
    /// set of terms whose value n must be distinct from in the model.
    ///
    /// This method should be used sparingly, and in a way such that model
    /// building is still guaranteed to succeed. Term n is intended to be an
    /// assignable term, typically of finite type. Thus, for example, this method
    /// should not be called with a vector eset that is greater than the
    /// cardinality of the type of n. Additionally, this method should not be
    /// called in a way that introduces cyclic dependencies on the assignment order
    /// of terms in the model. For example, providing { y } as the assignment
    /// exclusion set of x and { x } as the assignment exclusion set of y will
    /// cause model building to fail.
    ///
    /// The vector eset should contain only terms that occur in the model, or
    /// are constants.
    ///
    /// Additionally, we (currently) require that an assignment exclusion set
    /// should not be set for two terms in the same equivalence class, or to
    /// equivalence classes with an assignable term. Otherwise the model builder
    /// will throw an error. This limitation can be overcome by computing the
    /// intersection of the sets.
    fn setAssignmentExclusionSet(&self, n: &TNode, eset: &[Node]) {
        let d = self.TheoryModel_data();
        let mut excSet = d.d_assignExcSet.borrow_mut();
        // should not be assigned yet
        Assert!(!excSet.contains_key(&Node::from(n)));
        excSet
            .entry(Node::from(n))
            .or_default()
            .extend_from_slice(eset);
    }

    /// set assignment exclusion set group
    ///
    /// Given group = { x_1, ..., x_n }, this is semantically equivalent to calling
    /// the above method on the following pairs of arguments:
    ///   x1, eset
    ///   x2, eset + { x_1 }
    ///   ...
    ///   xn, eset + { x_1, ..., x_{n-1} }
    /// Similar restrictions should be considered as above when applying this
    /// method to ensure that model building will succeed. Currently, for
    /// simplicity, the terms in group must be variables.
    fn setAssignmentExclusionSetGroup(&self, group: &[TNode], eset: &[Node]) {
        if group.is_empty() {
            return;
        }
        // for efficiency, we store a single copy of eset and set a slave/master
        // relationship
        self.setAssignmentExclusionSet(&group[0], eset);
        let d = self.TheoryModel_data();
        let master = Node::from(&group[0]);
        let mut aesSlaves = d.d_aesSlaves.borrow_mut();
        let gslaves = aesSlaves.entry(master.clone()).or_default();
        for g in &group[1..] {
            let gs = Node::from(g);
            // set master
            d.d_aesMaster
                .borrow_mut()
                .insert(gs.clone(), master.clone());
            // add to slaves
            gslaves.push(gs);
        }
    }

    /// get assignment exclusion set for term n
    ///
    /// If n has been given an assignment exclusion set, then this method returns
    /// true and the set is added to eset. Otherwise, the method returns false.
    ///
    /// Additionally, if n was assigned an assignment exclusion set via a call to
    /// setAssignmentExclusionSetGroup, it adds all members that were passed
    /// in the first argument of that call to the vector group. Otherwise, it
    /// adds n itself to group.
    fn getAssignmentExclusionSet(
        &self,
        n: &TNode,
        group: &mut Vec<Node>,
        eset: &mut Vec<Node>,
    ) -> bool {
        let d = self.TheoryModel_data();
        let nn = Node::from(n);
        // does it have a master?
        let master = d.d_aesMaster.borrow().get(&nn).cloned();
        if let Some(master) = master {
            return self.getAssignmentExclusionSet(&master, group, eset);
        }
        match d.d_assignExcSet.borrow().get(&nn) {
            None => return false,
            Some(set) => eset.extend_from_slice(set),
        }
        group.push(nn.clone());
        // does it have slaves?
        if let Some(slaves) = d.d_aesSlaves.borrow().get(&nn) {
            group.extend_from_slice(slaves);
        }
        true
    }

    /// have any assignment exclusion sets been created?
    fn hasAssignmentExclusionSets(&self) -> bool {
        !self.TheoryModel_data().d_assignExcSet.borrow().is_empty()
    }

    /// set unevaluate/semi-evaluated kind
    ///
    /// This informs this model how it should interpret applications of terms with
    /// kind k in getModelValue. We distinguish four categories of kinds:
    ///
    /// [1] "Evaluated"
    /// This includes (standard) interpreted symbols like NOT, ADD, UNION, etc.
    /// These operators can be characterized by the invariant that they are
    /// "evaluatable". That is, if they are applied to only constants, the rewriter
    /// is guaranteed to rewrite the application to a constant. When getting
    /// the model value of <k>( t1...tn ) where k is a kind of this category, we
    /// compute the (constant) value of t1...tn, say this returns c1...cn, we
    /// return the (constant) result of rewriting <k>( c1...cn ).
    ///
    /// [2] "Unevaluated"
    /// This includes interpreted symbols like FORALL, EXISTS,
    /// CARDINALITY_CONSTRAINT, that are not evaluatable. When getting a model
    /// value for a term <k>( t1...tn ) where k is a kind of this category, we
    /// check whether <k>( t1...tn ) exists in the equality engine of this model.
    /// If it does, we return its representative, otherwise we return the term
    /// itself.
    ///
    /// [3] "Semi-evaluated"
    /// This includes kinds like BITVECTOR_ACKERMANNIZE_UDIV and others, typically
    /// those that correspond to abstractions. Like unevaluated kinds, these
    /// kinds do not have an evaluator for (constant) arguments. In contrast to
    /// unevaluated kinds, we interpret a term <k>( t1...tn ) not appearing in
    /// the equality engine as an arbitrary value instead of the term itself.
    ///
    /// [4] APPLY_UF, where getting the model value depends on an internally
    /// constructed representation of a lambda model value (d_uf_models).
    /// It is optional whether this kind is "evaluated" or "semi-evaluated".
    /// In the case that it is "evaluated", get model rewrites the application
    /// of the lambda model value of its operator to its evaluated arguments.
    ///
    /// By default, all kinds are considered "evaluated". The following methods
    /// change the interpretation of various (non-APPLY_UF) kinds to one of the
    /// above categories and should be called by the theories that own the kind
    /// during Theory::finishInit. We set APPLY_UF to be semi-interpreted when
    /// this model does not enabled function values (this is the case for the model
    /// of TheoryEngine when the option assignFunctionValues is set to false, or
    /// when useFunctionValues is set to false).
    fn setUnevaluatedKind(&self, k: Kind) {
        self.TheoryModel_data()
            .d_unevaluated_kinds
            .borrow_mut()
            .insert(k);
    }

    fn setSemiEvaluatedKind(&self, k: Kind) {
        self.TheoryModel_data()
            .d_semi_evaluated_kinds
            .borrow_mut()
            .insert(k);
    }

    /// set irrelevant kind
    ///
    /// If k is set to irrelevant, then terms of kind k are not considered
    /// relevant for model building. For example, if this is called on k = NOT,
    /// then (not t) is not considered relevant for model building.
    fn setIrrelevantKind(&self, k: Kind) {
        self.TheoryModel_data().d_irrKinds.borrow_mut().insert(k);
    }

    /// Get the set of irrelevant kinds that have been registered by the above
    /// method.
    fn getIrrelevantKinds(&self) -> Ref<'_, BTreeSet<Kind>> {
        self.TheoryModel_data().d_irrKinds.borrow()
    }

    /// Is the node n a "legal elimination" of this model? Formally, this
    /// method returns true if n does not contain an unevaluated kind.
    fn isLegalElimination(&self, val: &TNode) -> bool {
        !hasSubtermKinds(&self.TheoryModel_data().d_unevaluated_kinds.borrow(), val)
    }
    //---------------------------- end building the model

    // ------------------- general equality queries
    /// does the equality engine of this model have term a?
    fn hasTerm(&self, a: &TNode) -> bool {
        self.TheoryModel_data().ee().hasTerm(a)
    }

    /// get the representative set object
    fn getRepresentative(&self, a: &TNode) -> Node {
        let d = self.TheoryModel_data();
        let ee = d.ee();
        if ee.hasTerm(a) {
            let r = Node::from(&ee.getRepresentative(a));
            // note that d_reps[r]=r for equivalence classes that haven't been assigned
            if let Some(v) = d.d_reps.borrow().get(&r)
                && *v != r
            {
                return v.clone();
            }
            return r;
        }
        Node::from(a)
    }

    /// are a and b equal in this model?
    fn areEqual(&self, a: &TNode, b: &TNode) -> bool {
        let ee = self.TheoryModel_data().ee();
        if a == b {
            true
        } else if ee.hasTerm(a) && ee.hasTerm(b) {
            ee.areEqual(a, b)
        } else {
            false
        }
    }

    /// are a and b disequal in this model?
    fn areDisequal(&self, a: &TNode, b: &TNode) -> bool {
        let ee = self.TheoryModel_data().ee();
        if ee.hasTerm(a) && ee.hasTerm(b) {
            ee.areDisequal(a, b, false)
        } else {
            false
        }
    }

    /// get the equality engine for this model
    fn getEqualityEngine(&self) -> Option<Rc<EqualityEngine>> {
        self.TheoryModel_data()
            .d_equalityEngine
            .borrow()
            .as_ref()
            .map(Pointer::get)
    }
    // ------------------- end general equality queries

    /// Get value function.
    /// This should be called only after a ModelBuilder
    /// has called buildModel(...) on this model.
    /// @param n The term to get the value of.
    /// @return The value of n.
    fn getValue(&self, n: &TNode) -> Node {
        let d = self.TheoryModel_data();
        // apply substitutions
        let mut nn = d
            .base
            .env()
            .getTopLevelSubstitutions()
            .apply(&Node::from(n), None);
        nn = d.base.rewrite(&nn);
        // get value in model
        nn = self.getModelValue(&nn);
        if nn.isNull() {
            return nn;
        }
        if nn.getKind() == Kind::FUNCTION_ARRAY_CONST {
            // return the lambda instead
            nn = FunctionConst::toLambda(&nn);
        }
        if nn.getKind() == Kind::LAMBDA {
            if d.base.options().borrow().theory().condenseFunctionValues {
                // normalize the body. Do not normalize the entire node, which
                // involves array normalization.
                let nm = d.base.nodeManager();
                nn = nm.mkNode(Kind::LAMBDA, (&nn[0], &d.base.rewrite(&nn[1])));
            }
        } else {
            // normalize
            nn = d.base.rewrite(&nn);
        }
        AssertEqual!(nn.getType(None), n.getType(None));
        nn
    }

    /// Simplify n based on the current model.
    /// This replaces all free symbols in n with their model values.
    fn simplify(&self, n: &TNode) -> Node {
        let mut syms: HashSet<Node> = HashSet::default();
        getSymbols(n, &mut syms);
        // if there are free symbols
        if !syms.is_empty() {
            // apply a substitution mapping those symbols to their model values
            let subs = Subs::default();
            for s in &syms {
                subs.add(s, Some(&self.getValue(s)));
            }
            // rewrite the result
            return self
                .TheoryModel_data()
                .base
                .rewrite(&subs.apply(&Node::from(n)));
        }
        Node::from(n)
    }

    /// Get domain elements for uninterpreted sort t.
    fn getDomainElements(&self, tn: &TypeNode) -> Vec<Node> {
        // must be an uninterpreted sort
        Assert!(tn.isUninterpretedSort());
        let d = self.TheoryModel_data();
        let mut elements: Vec<Node> = Vec::new();
        let rs = d.d_rep_set.borrow();
        let type_reps = rs.getTypeRepsOrNull(tn);
        let Some(type_reps) = type_reps.filter(|r| !r.is_empty()) else {
            // This is called when t is a sort that does not occur in this model.
            // Sorts are always interpreted as non-empty, thus we add a single element.
            // We use mkGroundValue here, since domain elements must all be
            // of UNINTERPRETED_SORT_VALUE kind.
            elements.push(NodeManager::mkGroundValue(tn));
            return elements;
        };
        // The representatives are skolems. We convert them to uninterpreted sort
        // values here for printing purposes.
        let nm = d.base.nodeManager();
        for i in 0..type_reps.len() {
            let usv = UninterpretedSortValue::new(tn, &Integer::from(i as u64));
            elements.push(nm.mkConst(&usv));
        }
        elements
    }

    /// get the representative set object
    fn getRepSet(&self) -> Ref<'_, RepSet> {
        self.TheoryModel_data().d_rep_set.borrow()
    }

    /// get the representative set object
    fn getRepSetPtr(&self) -> RefMut<'_, RepSet> {
        self.TheoryModel_data().d_rep_set.borrow_mut()
    }

    //---------------------------- model cores
    /// True if a model core has been computed for this model.
    fn isUsingModelCore(&self) -> bool {
        self.TheoryModel_data().d_using_model_core.get()
    }

    /// Set using model core
    fn setUsingModelCore(&self) {
        let d = self.TheoryModel_data();
        d.d_using_model_core.set(true);
        d.d_model_core.borrow_mut().clear();
    }

    /// Record model core symbol
    fn recordModelCoreSymbol(&self, sym: &Node) {
        self.TheoryModel_data()
            .d_model_core
            .borrow_mut()
            .insert(sym.clone());
    }

    /// Return whether symbol expr is in the model core.
    fn isModelCoreSymbol(&self, s: &Node) -> bool {
        let d = self.TheoryModel_data();
        if !d.d_using_model_core.get() {
            return true;
        }
        Assert!(s.isVar() && s.getKind() != Kind::BOUND_VARIABLE);
        d.d_model_core.borrow().contains(s)
    }
    //---------------------------- end model cores

    //---------------------------- function values
    /// Does this model have terms for the given uninterpreted function?
    fn hasUfTerms(&self, f: &Node) -> bool {
        self.TheoryModel_data().d_uf_terms.borrow().contains_key(f)
    }

    /// Get the terms for uninterpreted function f
    fn getUfTerms(&self, f: &Node) -> Ref<'_, Vec<Node>> {
        Ref::map(self.TheoryModel_data().d_uf_terms.borrow(), |m| {
            let it = m.get(f);
            Assert!(it.is_some());
            it.expect("the terms of a function that has none")
        })
    }

    /// are function values enabled?
    fn areFunctionValuesEnabled(&self) -> bool {
        self.TheoryModel_data().d_enableFuncModels
    }

    /// assign function value f to definition f_def
    fn assignFunctionDefinition(&self, f: &Node, f_def: &Node) {
        let d = self.TheoryModel_data();
        let mut ufModels = d.d_uf_models.borrow_mut();
        Assert!(!ufModels.contains_key(f));
        ufModels.insert(f.clone(), f_def.clone());
    }

    /// have we assigned function f?
    fn hasAssignedFunctionDefinition(&self, f: &Node) -> bool {
        self.TheoryModel_data().d_uf_models.borrow().contains_key(f)
    }
    //---------------------------- end function values

    /// Get the name of this model
    fn getName(&self) -> &str {
        &self.TheoryModel_data().d_name
    }

    /// Is the node n a "value"? This is true if n is constant, a constant-like
    /// value (e.g. a real algebraic number) or if n is a lambda or witness
    /// term.
    ///
    /// We also return true for rewritten nodes whose leafs are constants, e.g.
    /// (str.++ "A" (str.unit 2)) or (seq.unit (seq.unit 0)).
    fn isValue(&self, n: &TNode) -> bool {
        let d = self.TheoryModel_data();
        // The list of nodes we are processing, and the current child index of that
        // node we are inspecting. This vector always specifies a single path in the
        // original term n. Notice this index accounts for operators, where the
        // operator of a term is treated as the first child, and subsequently all
        // other children are shifted up by one.
        let mut visit: Vec<(TNode, usize)> = Vec::new();
        // the last computed value of whether a node was a value
        let mut currentReturn = false;
        visit.push((n.clone(), 0));
        while let Some(v) = visit.last().cloned() {
            let cur = v.0.clone();
            let mut finishedComputing = false;
            // if we just pushed to the stack, do initial checks
            if v.1 == 0 {
                if cur.getAttribute(IsModelValueComputedAttr) {
                    // already cached
                    visit.pop();
                    currentReturn = cur.getAttribute(IsModelValueAttr);
                    continue;
                }
                if self.isBaseModelValue(&cur) {
                    finishedComputing = true;
                    currentReturn = true;
                } else if cur.getNumChildren() == 0 {
                    // PI is a (non-base) value. We require it as a special case here
                    // since nullary operators are represented internal as variables.
                    // All other non-constant terms with zero children are not values.
                    // eikon: the term layer excludes PI.
                    finishedComputing = true;
                    currentReturn = false;
                } else if d.base.rewrite(&cur) != cur {
                    // non-rewritten terms are never model values
                    finishedComputing = true;
                    currentReturn = false;
                }
            } else if !currentReturn {
                // if the last child was not a value, we are not a value
                finishedComputing = true;
            }
            if !finishedComputing {
                // The only non-constant operators we consider are APPLY_UF and
                // APPLY_SELECTOR. All other operators are either builtin, or should be
                // considered constants, e.g. constructors.
                let k = cur.getKind();
                let hasOperator = k == Kind::APPLY_UF || k == Kind::APPLY_SELECTOR;
                let mut nextChildIndex = v.1;
                if hasOperator && nextChildIndex > 0 {
                    // if have an operator, we shift the child index we are looking at
                    nextChildIndex -= 1;
                }
                if nextChildIndex == cur.getNumChildren() {
                    // finished, we are a value
                    currentReturn = true;
                } else {
                    visit.last_mut().expect("the node being visited").1 += 1;
                    if hasOperator && v.1 == 0 {
                        // if we have an operator, process it as the first child
                        visit.push((TNode::from(&cur.getOperator()), 0));
                    } else {
                        Assert!(nextChildIndex < cur.getNumChildren());
                        // process the next child, which may be shifted from v.second to
                        // account for the operator
                        visit.push((cur[nextChildIndex].clone(), 0));
                    }
                    continue;
                }
            }
            visit.pop();
            cur.setAttribute(IsModelValueAttr, currentReturn);
            cur.setAttribute(IsModelValueComputedAttr, true);
        }
        Assert!(n.getAttribute(IsModelValueComputedAttr));
        currentReturn
    }

    /// Get cardinality for sort
    fn getCardinality(&self, tn: &TypeNode) -> usize {
        // for now, we only handle cardinalities for uninterpreted sorts
        Assert!(tn.isUninterpretedSort());
        let rs = self.TheoryModel_data().d_rep_set.borrow();
        if rs.hasType(tn) {
            return rs.getNumRepresentatives(tn);
        }
        1
    }

    /// Assign that n is the representative of the equivalence class r.
    /// We should call this method on all equivalence classes for this
    /// model. In particular, the representative should be assigned to
    /// all equivalence classes before any call to getValue, as this
    /// method will determine the values of the representatives.
    fn assignRepresentative(&self, r: &Node, n: &Node, isFinal: Option<bool>) {
        // eikon: isFinal matters only for functions in higher-order logic.
        let _isFinal = isFinal.unwrap_or(true);
        let d = self.TheoryModel_data();
        AssertEqual!(r.getType(None), n.getType(None));
        let tn = r.getType(None);
        d.d_reps.borrow_mut().insert(r.clone(), n.clone());
        d.d_rep_set.borrow_mut().add(&tn, n);
    }

    /// Assign function f a default value.
    fn assignFunctionDefault(&self, f: &Node) {
        let d = self.TheoryModel_data();
        if d.d_uf_models.borrow().contains_key(f) {
            return;
        }
        let mut ufmt = UfModelTree::new(f);
        let dfvm = d.base.options().borrow().theory().defaultFunctionValueMode;
        let mut default_v = Node::null();
        let terms: Option<Vec<Node>> = d.d_uf_terms.borrow().get(f).cloned();
        if let Some(terms) = terms {
            for un in &terms {
                let mut children: Vec<Node> = vec![f.clone()];
                for j in 0..un.getNumChildren() {
                    let rc = self.getRepresentative(&un[j]);
                    Assert!(d.base.rewrite(&rc) == rc);
                    children.push(rc);
                }
                let simp = d.base.nodeManager().mkNode(un.getKind(), &children);
                let v = self.getRepresentative(un);
                ufmt.setValue(d, &simp, &v, None);
                if dfvm == DefaultFunctionValueMode::FIRST {
                    default_v = v;
                }
            }
        }
        let rangeType = f.getType(None).getRangeType();
        if dfvm == DefaultFunctionValueMode::HOLE {
            let nm = d.base.nodeManager();
            let sm = nm.getSkolemManager();
            let cacheVals = [nm.mkConst(&SortToTerm::new(&rangeType))];
            default_v = sm.mkSkolemFunction_cacheVals(SkolemId::GROUND_TERM, &cacheVals);
        } else if default_v.isNull() {
            // choose default value from model if none exists
            let mut te = TypeEnumerator::new(&rangeType, None);
            default_v = te.star();
        }
        ufmt.setDefaultValue(d, &default_v);
        let condenseFuncValues = d.base.options().borrow().theory().condenseFunctionValues;
        if condenseFuncValues {
            ufmt.simplify();
        }
        let rew = d.base.env().getRewriter();
        let r = if condenseFuncValues {
            Some(&*rew)
        } else {
            None
        };
        let val = ufmt.getFunctionValue_prefix("_arg_", r);
        self.assignFunctionDefinition(f, &val);
    }

    /// Get model value function.
    ///
    /// This function is a helper function for getValue.
    fn getModelValue(&self, n: &TNode) -> Node {
        let d = self.TheoryModel_data();
        let nn = Node::from(n);
        if let Some(v) = d.d_modelCache.borrow().get(&nn) {
            return v.clone();
        }
        let nk = n.getKind();
        if n.isConst() || nk == Kind::BOUND_VARIABLE {
            d.d_modelCache.borrow_mut().insert(nn.clone(), nn.clone());
            return nn;
        }

        let mut ret: Node;
        let nm = d.base.nodeManager();

        // If it has children, evaluate them. We do this even if n is an unevaluatable
        // or semi-unevaluatable operator. Notice this includes quantified
        // formulas. It may not be possible in general to evaluate bodies of
        // quantified formulas, because they have free variables. Regardless, we
        // may often be able to evaluate the body of a quantified formula to true,
        // e.g. forall x. P(x) where P = lambda x. true.
        if n.getNumChildren() > 0 {
            let mut children: Vec<Node> = Vec::new();
            if n.getKind() == Kind::APPLY_UF {
                let op = self.getModelValue(&n.getOperator());
                children.push(op);
            } else if n.getMetaKind() == metakind::PARAMETERIZED {
                children.push(n.getOperator());
            }
            // evaluate the children
            for i in 0..n.getNumChildren() {
                if n.isClosure() && i == 0 {
                    // do not evaluate bound variable lists
                    ret = Node::from(&n[0]);
                } else {
                    ret = self.getModelValue(&n[i]);
                }
                children.push(ret);
            }
            ret = nm.mkNode(nk, &children);
            ret = d.base.rewrite(&ret);
            // special cases
            if ret.getKind() == Kind::CARDINALITY_CONSTRAINT {
                let cc = ret
                    .getOperator()
                    .getConst::<CardinalityConstraint>()
                    .clone();
                let cval = self.getCardinality(cc.getType());
                Assert!(cval > 0);
                // eikon: `Integer(cval) <= cc.getUpperBound()`, compared
                // without making the Integer.
                ret = nm.mkConst(&(*cc.getUpperBound() >= cval as u64));
            }
            // if the value was constant, we return it. If it was non-constant,
            // we only return it if we are an evaluated kind. This can occur if the
            // children of n failed to evaluate.
            if ret.isConst()
                || (!d.d_unevaluated_kinds.borrow().contains(&nk)
                    && !d.d_semi_evaluated_kinds.borrow().contains(&nk))
            {
                d.d_modelCache.borrow_mut().insert(nn, ret.clone());
                return ret;
            }
            // Note that we discard the evaluation of the arguments here
        }
        // We revert to the original rewritten form of n here.
        ret = d.base.rewrite(n);
        // return the representative of the term in the equality engine, if it exists
        let t = ret.getType(None);
        if t.isFunction() {
            // functions are in the equality engine, but *not* as first-class members
            // when higher-order is disabled. In this case, we cannot query
            // representatives for functions since they are "internal" nodes according
            // to the equality engine despite hasTerm returning true. However, they are
            // first class members when higher-order is enabled. Hence, the special
            // case here.
        } else if d.ee().hasTerm(&ret) {
            ret = self.getRepresentative(&ret);
            d.d_modelCache.borrow_mut().insert(nn, ret.clone());
            return ret;
        }

        let rk = ret.getKind();
        // If we are a ground term that is *not* unevaluated, we assign an arbitrary
        // value.
        if !d.d_unevaluated_kinds.borrow().contains(&rk) && !hasBoundVar(&ret) {
            // If we are a semi-evaluated kind, then we need to check whether we are
            // entailed equal to an existing term. For example, if we are a datatype
            // selector S(x), x is equal to y, and S(y) is a term in the equality
            // engine of this model, then the value of S(x) must be equal to the value
            // of S(y).
            if d.d_semi_evaluated_kinds.borrow().contains(&rk) {
                let mut retSev = self.evaluateSemiEvalTerm(&ret);
                if retSev.isNull() {
                    // If null, if an argument is not constant, then it *might* be the
                    // same as a constrained application of rk. In this case, we cannot
                    // evaluate to an arbitrary value, and instead we use ret itself
                    // (unevaluated) as the model value.
                    for rc in ret.begin() {
                        if !rc.isConst() {
                            retSev = ret.clone();
                            break;
                        }
                    }
                }
                // if the result was entailed, return it
                if !retSev.isNull() {
                    d.d_modelCache.borrow_mut().insert(nn, retSev.clone());
                    return retSev;
                }
                // otherwise we return an arbtirary value below.
            }
            if t.isFunction() {
                if d.d_enableFuncModels {
                    // If we have not assigned the function, assign it now
                    if !d.d_uf_models.borrow().contains_key(&nn) {
                        self.assignFunctionDefault(&nn);
                        Assert!(d.d_uf_models.borrow().contains_key(&nn));
                    }
                    ret = d.d_uf_models.borrow()[&nn].clone();
                } else {
                    // if func models not enabled, throw an error
                    Unreachable!();
                }
            } else if !t.isFirstClass() || t.isRegExp() {
                // this is the class for regular expressions
                // we simply invoke the rewriter on them
                ret = d.base.rewrite(&ret);
            } else {
                // Unknown term - return first enumerated value for this type
                let mut te = TypeEnumerator::new(&n.getType(None), None);
                ret = te.star();
            }
            d.d_modelCache.borrow_mut().insert(nn, ret.clone());
            return ret;
        }

        d.d_modelCache.borrow_mut().insert(nn.clone(), nn.clone());
        nn
    }

    /// add term internal
    ///
    /// This will do any model-specific processing necessary for n,
    /// such as constraining the interpretation of uninterpreted functions.
    /// This is called once for all terms in the equality engine, just before
    /// a model builder constructs representatives of the model.
    fn addTermInternal(&self, n: &TNode) {
        TheoryModel_addTermInternal(self, n)
    }

    /// Is n a base model value? This is true if n is constant, a constant-like
    /// value (e.g. a real algebraic number) or if n is a lambda or witness
    /// term.
    fn isBaseModelValue(&self, n: &TNode) -> bool {
        if n.isConst() {
            return true;
        }
        let k = n.getKind();
        if k == Kind::LAMBDA || k == Kind::WITNESS {
            // we are a value if we are one of the above kinds
            return true;
        }
        false
    }

    /// Is assignable function. This returns true if n is not a lambda.
    fn isAssignableUf(&self, n: &Node) -> bool {
        n.getKind() != Kind::LAMBDA
    }

    /// Evaluate semi-evaluated term. This determines whether the term n is
    /// entailed equal to a term in the equality engine of this model, and if
    /// so returns its model value. Otherwise, this returns the null term.
    fn evaluateSemiEvalTerm(&self, n: &TNode) -> Node {
        let d = self.TheoryModel_data();
        Assert!(d.d_semi_evaluated_kinds.borrow().contains(&n.getKind()));
        if !d.d_semiEvalCacheSet.get() {
            d.d_semiEvalCacheSet.set(true);
            // traverse
            let ee = d.ee();
            for eqc in EqClassesIterator::new(&ee) {
                for t in EqClassIterator::new(&eqc, &ee) {
                    let k = t.getKind();
                    if !d.d_semi_evaluated_kinds.borrow().contains(&k) {
                        continue;
                    }
                    let eqcv = self.getModelValue(&eqc);
                    Assert!(t.hasOperator());
                    let op = t.getOperator();
                    let targs = self.getModelValueArgs(&t);
                    d.d_semiEvalCache
                        .borrow_mut()
                        .entry(op)
                        .or_default()
                        .addOrGetTerm(&eqcv, &targs);
                }
            }
        }
        let op = n.getOperator();
        if d.d_semiEvalCache.borrow().contains_key(&op) {
            let nargs = self.getModelValueArgs(n);
            return d.d_semiEvalCache.borrow()[&op].existsTerm(&nargs);
        }
        Node::null()
    }

    /// Get model value args
    fn getModelValueArgs(&self, n: &TNode) -> Vec<Node> {
        n.begin().map(|nc| self.getModelValue(nc)).collect()
    }
}

/// `TheoryModel::reset`, which overrides call.
pub fn TheoryModel_reset<T: TheoryModel + ?Sized>(this: &T) {
    let d = this.TheoryModel_data();
    d.d_modelCache.borrow_mut().clear();
    d.d_semiEvalCacheSet.set(false);
    d.d_semiEvalCache.borrow_mut().clear();
    d.d_reps.borrow_mut().clear();
    d.d_assignExcSet.borrow_mut().clear();
    d.d_aesMaster.borrow_mut().clear();
    d.d_aesSlaves.borrow_mut().clear();
    d.d_rep_set.borrow_mut().clear();
    d.d_uf_terms.borrow_mut().clear();
    d.d_uf_models.borrow_mut().clear();
    d.d_using_model_core.set(false);
    d.d_model_core.borrow_mut().clear();
}

/// `TheoryModel::addTermInternal`, which overrides call.
pub fn TheoryModel_addTermInternal<T: TheoryModel + ?Sized>(this: &T, n: &TNode) {
    let d = this.TheoryModel_data();
    Assert!(d.ee().hasTerm(n));
    // must collect UF terms
    if n.getKind() == Kind::APPLY_UF {
        let op = n.getOperator();
        let nn = Node::from(n);
        let mut ufTerms = d.d_uf_terms.borrow_mut();
        let terms = ufTerms.entry(op).or_default();
        if !terms.contains(&nn) {
            terms.push(nn);
        }
    }
    // all functions must be included, marked as higher-order
    if n.getType(None).isFunction() {
        d.d_uf_terms.borrow_mut().entry(Node::from(n)).or_default();
    }
}

struct IsModelValueTag;
struct IsModelValueComputedTag;
// Attribute true for expressions that are quasi-values
attribute!(IsModelValueAttr = Attribute<IsModelValueTag, bool>);
attribute!(IsModelValueComputedAttr = Attribute<IsModelValueComputedTag, bool>);

pub struct TheoryModel_data {
    pub(crate) base: EnvObj,
    /// Unique name of this model
    pub(crate) d_name: String,
    /// equality engine containing all known equalities/disequalities
    pub(crate) d_equalityEngine: RefCell<Option<Weak<EqualityEngine>>>,
    /// a set of kinds that are unevaluated
    pub(crate) d_unevaluated_kinds: RefCell<HashSet<Kind>>,
    /// a set of kinds that are semi-evaluated
    pub(crate) d_semi_evaluated_kinds: RefCell<HashSet<Kind>>,
    /// The set of kinds that are not considered relevant for model building.
    pub(crate) d_irrKinds: RefCell<BTreeSet<Kind>>,
    /// Map of representatives of equality engine to used representatives in
    /// representative set
    pub(crate) d_reps: RefCell<BTreeMap<Node, Node>>,
    /// Map of terms to their assignment exclusion set.
    pub(crate) d_assignExcSet: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// Map of terms to their "assignment exclusion set master". After a call to
    /// setAssignmentExclusionSetGroup, the master of each term in group
    /// (except group[0]) is set to group[0], which stores the assignment
    /// exclusion set for that group in the above map.
    pub(crate) d_aesMaster: RefCell<BTreeMap<Node, Node>>,
    /// Reverse of the above map
    pub(crate) d_aesSlaves: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// stores set of representatives for each type
    pub(crate) d_rep_set: RefCell<RepSet>,
    /// true/false nodes
    pub(crate) d_true: Node,
    pub(crate) d_false: Node,
    /// true if we are using model cores
    pub(crate) d_using_model_core: Cell<bool>,
    /// symbols that are in the model core
    pub(crate) d_model_core: RefCell<HashSet<Node>>,
    /// a cache for getModelValue
    d_modelCache: RefCell<HashMap<Node, Node>>,
    /// whether we have computed d_semiEvalCache yet
    d_semiEvalCacheSet: Cell<bool>,
    /// cache used for evaluateSemiEvalTerm
    d_semiEvalCache: RefCell<HashMap<Node, NodeTrie>>,
    //---------------------------- function values
    /// a map from functions f to a list of all APPLY_UF terms with operator f
    pub(crate) d_uf_terms: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// whether function models are enabled
    pub(crate) d_enableFuncModels: bool,
    /// map from function terms to the (lambda) definitions
    /// After the model is built, the domain of this map is all terms of function
    /// type that appear as terms in d_equalityEngine.
    pub(crate) d_uf_models: RefCell<BTreeMap<Node, Node>>,
    //---------------------------- end function values
}

impl TheoryModel_data {
    pub fn new(env: &Rc<Env>, name: &str, enableFuncModels: bool) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        Self {
            d_name: name.to_owned(),
            d_equalityEngine: RefCell::new(None),
            d_unevaluated_kinds: RefCell::new(HashSet::default()),
            d_semi_evaluated_kinds: RefCell::new(HashSet::default()),
            d_irrKinds: RefCell::new(BTreeSet::new()),
            d_reps: RefCell::new(BTreeMap::new()),
            d_assignExcSet: RefCell::new(BTreeMap::new()),
            d_aesMaster: RefCell::new(BTreeMap::new()),
            d_aesSlaves: RefCell::new(BTreeMap::new()),
            d_rep_set: RefCell::new(RepSet::new()),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_using_model_core: Cell::new(false),
            d_model_core: RefCell::new(HashSet::default()),
            d_modelCache: RefCell::new(HashMap::default()),
            d_semiEvalCacheSet: Cell::new(false),
            d_semiEvalCache: RefCell::new(HashMap::default()),
            d_uf_terms: RefCell::new(BTreeMap::new()),
            d_enableFuncModels: enableFuncModels,
            d_uf_models: RefCell::new(BTreeMap::new()),
            base,
        }
    }

    /// The equality engine, which finishInit must have set.
    pub(crate) fn ee(&self) -> Rc<EqualityEngine> {
        self.d_equalityEngine
            .borrow()
            .as_ref()
            .map(Pointer::get)
            .expect("a model without an equality engine")
    }
}

impl TheoryModel for TheoryModel_data {
    fn TheoryModel_data(&self) -> &TheoryModel_data {
        self
    }
}
