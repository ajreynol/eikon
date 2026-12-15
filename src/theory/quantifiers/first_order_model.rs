//! Port of src/theory/quantifiers/first_order_model.{h,cpp}.
//!
//! Model extended classes.
//!
//! FirstOrderModel declares virtual methods, so it is a trait whose members
//! are in `FirstOrderModel_data`, which implements it for the class itself
//! (docs/porting.md, "Inheritance and virtual methods"). The theory model,
//! which finishInit sets once, is kept in a `OnceCell`, so that getRepSet
//! can lend its set. The equality query, a utility that the quantifiers
//! engine also holds, is in an `Rc`, and points back to the model with a
//! `Weak`, which the constructor is given. The quantifiers state, registry
//! and term registry are `Weak`s.
//!
//! Left out, as nothing reaches them: getModelBasis and the map
//! d_model_basis_body (docs/cvc5-changes.md, "Code that nothing reaches").

use std::cell::{Cell, OnceCell, Ref, RefCell, RefMut};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::attribute;
use crate::base::pointer::Pointer;
use crate::context::cdlist::CDList;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::equality_query::EqualityQuery;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::rep_set::RepSet;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine::EqualityEngine;

/// Attribute true for quantifiers that do not need to be partially
/// instantiated
pub struct ModelBasisAttributeId;
attribute!(pub ModelBasisAttribute = Attribute<ModelBasisAttributeId, bool>);
/// for APPLY_UF terms, 1 : term has direct child with model basis attribute,
///                     0 : term has no direct child with model basis
///                     attribute.
pub struct ModelBasisArgAttributeId;
attribute!(pub ModelBasisArgAttribute = Attribute<ModelBasisArgAttributeId, u64>);

/// The members of FirstOrderModel.
pub struct FirstOrderModel_data {
    pub base: EnvObj,
    /// Pointer to the underyling theory model
    d_model: OnceCell<Rc<dyn TheoryModel>>,
    /// Reference to the quantifiers state
    pub d_qstate: Weak<QuantifiersState>,
    /// The quantifiers registry
    pub d_qreg: Weak<QuantifiersRegistry>,
    /// Reference to the term registry
    pub d_treg: Weak<TermRegistry>,
    /// equality query class
    d_eq_query: Rc<EqualityQuery>,
    /// list of quantifiers asserted in the current context
    d_forall_asserts: CDList<Node>,
    /// The (ordered) list of quantified formulas marked as relevant using
    /// markRelevant, where the quantified formula q in the most recent
    /// call to markRelevant comes last in the list.
    d_forall_rlv_vec: RefCell<Vec<Node>>,
    /// The last quantified formula marked as relevant, if one exists.
    d_last_forall_rlv: RefCell<Node>,
    /// The list of asserted quantified formulas, ordered by relevance.
    /// Relevance is a dynamic partial ordering where q1 < q2 if there has
    /// been a call to markRelevant( q1 ) after the last call to markRelevant(
    /// q2 ) (or no call to markRelevant( q2 ) has been made).
    ///
    /// This list is used primarily as an optimization for conflict-based
    /// instantiation so that quantifed formulas that have been instantiated
    /// most recently are processed first, since these are (statistically)
    /// more likely to have conflicting instantiations.
    d_forall_rlv_assert: RefCell<Vec<Node>>,
    /// Whether the above list has been computed. This flag is updated during
    /// reset_round and is valid within a full effort check.
    d_forallRlvComputed: Cell<bool>,
    /// get variable id
    pub d_quant_var_id: RefCell<BTreeMap<Node, BTreeMap<Node, i32>>>,
    // list of inactive quantified formulas
    d_quant_active: RefCell<BTreeMap<TNode, bool>>,
    /// map from types to model basis terms
    d_model_basis_term: RefCell<BTreeMap<TypeNode, Node>>,
    /// map from ops to model basis terms
    d_model_basis_op_term: RefCell<BTreeMap<Node, Node>>,
}

impl FirstOrderModel_data {
    /// `this` is the model being made, to which its equality query points.
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
        this: &Weak<dyn FirstOrderModel>,
    ) -> Self {
        let base = EnvObj::new(env);
        let d_forall_asserts = CDList::new(&base.context(), None, None);
        Self {
            d_model: OnceCell::new(),
            d_qstate: qs.clone(),
            d_qreg: qr.clone(),
            d_treg: tr.clone(),
            d_eq_query: Rc::new(EqualityQuery::new(env, qs, this)),
            d_forall_asserts,
            d_forall_rlv_vec: RefCell::new(Vec::new()),
            d_last_forall_rlv: RefCell::new(Node::null()),
            d_forall_rlv_assert: RefCell::new(Vec::new()),
            d_forallRlvComputed: Cell::new(false),
            d_quant_var_id: RefCell::new(BTreeMap::new()),
            d_quant_active: RefCell::new(BTreeMap::new()),
            d_model_basis_term: RefCell::new(BTreeMap::new()),
            d_model_basis_op_term: RefCell::new(BTreeMap::new()),
            base,
        }
    }
}

impl FirstOrderModel for FirstOrderModel_data {
    fn FirstOrderModel_data(&self) -> &FirstOrderModel_data {
        self
    }
}

impl dyn FirstOrderModel {
    /// Has the term been marked as a model basis term?
    pub fn isModelBasis(n: &TNode) -> bool {
        n.getAttribute(ModelBasisAttribute)
    }
}

// TODO (#1301) : document and refactor this class
pub trait FirstOrderModel {
    fn FirstOrderModel_data(&self) -> &FirstOrderModel_data;

    /// finish init
    fn finishInit(&self, m: &Rc<dyn TheoryModel>) {
        let d = self.FirstOrderModel_data();
        Assert!(d.d_model.get().is_none());
        let _ = d.d_model.set(m.clone());
    }

    //---------------------------------- access functions for underlying model
    /// Get value in the underlying theory model
    fn getValue(&self, n: &TNode) -> Node {
        self.getTheoryModel().getValue(n)
    }

    /// does the equality engine of this model have term a?
    fn hasTerm(&self, a: &TNode) -> bool {
        self.getTheoryModel().hasTerm(a)
    }

    /// get the representative of a in the equality engine of this model
    fn getRepresentative(&self, a: &TNode) -> Node {
        self.getTheoryModel().getRepresentative(a)
    }

    /// are a and b equal in the equality engine of this model?
    fn areEqual(&self, a: &TNode, b: &TNode) -> bool {
        self.getTheoryModel().areEqual(a, b)
    }

    /// are a and b disequal in the equality engine of this model?
    fn areDisequal(&self, a: &TNode, b: &TNode) -> bool {
        self.getTheoryModel().areDisequal(a, b)
    }

    /// get the equality engine for this model
    fn getEqualityEngine(&self) -> Option<Rc<EqualityEngine>> {
        self.getTheoryModel().getEqualityEngine()
    }

    /// get the representative set object
    fn getRepSet(&self) -> Ref<'_, RepSet> {
        self.FirstOrderModel_data()
            .d_model
            .get()
            .expect("finishInit sets the model")
            .getRepSet()
    }

    /// get the representative set object
    fn getRepSetPtr(&self) -> RefMut<'_, RepSet> {
        self.FirstOrderModel_data()
            .d_model
            .get()
            .expect("finishInit sets the model")
            .getRepSetPtr()
    }

    /// get the entire theory model
    fn getTheoryModel(&self) -> Rc<dyn TheoryModel> {
        self.FirstOrderModel_data()
            .d_model
            .get()
            .expect("finishInit sets the model")
            .clone()
    }
    //---------------------------------- end access functions for underlying model

    /// get internal representative
    ///
    /// Choose a term that is equivalent to a in the current context that is
    /// the best term for instantiating the index^th variable of quantified
    /// formula q. If no legal term can be found, we return null. This can
    /// occur if:
    /// - a's type is not the type of the index^th variable of q,
    /// - a is in an equivalent class with all terms that are restricted not to
    ///   appear in instantiations of q, e.g. INST_CONSTANT terms for
    ///   counterexample guided instantiation.
    fn getInternalRepresentative(&self, a: &Node, q: &Node, index: usize) -> Node {
        self.FirstOrderModel_data()
            .d_eq_query
            .getInternalRepresentative(a, q, index)
    }

    /// assert quantifier
    fn assertQuantifier(&self, n: &Node) {
        if n.getKind() == Kind::FORALL {
            self.FirstOrderModel_data().d_forall_asserts.push_back(n);
        } else if n.getKind() == Kind::NOT {
            Assert!(n[0].getKind() == Kind::FORALL);
        }
    }

    /// get number of asserted quantifiers
    fn getNumAssertedQuantifiers(&self) -> usize {
        self.FirstOrderModel_data().d_forall_asserts.size()
    }

    /// get asserted quantifier
    fn getAssertedQuantifier(&self, i: usize, ordered: Option<bool>) -> Node {
        let d = self.FirstOrderModel_data();
        if !ordered.unwrap_or(false) || !d.d_forallRlvComputed.get() {
            return d.d_forall_asserts.index(i).clone();
        }
        // If we computed the relevant forall assertion vector, in reset_round,
        // then it should have the same size as the default assertion vector.
        Assert!(d.d_forall_rlv_assert.borrow().len() == d.d_forall_asserts.size());
        d.d_forall_rlv_assert.borrow()[i].clone()
    }

    /// initialize model for term
    fn initializeModelForTerm(&self, n: &Node, visited: &mut BTreeMap<Node, bool>) {
        if !visited.contains_key(n) {
            visited.insert(n.clone(), true);
            self.processInitializeModelForTerm(n);
            for i in 0..n.getNumChildren() {
                self.initializeModelForTerm(&Node::from(&n[i]), visited);
            }
        }
    }

    // initialize the model
    fn initialize(&self) {
        self.processInitialize(true);
        // this is called after representatives have been chosen and the
        // equality engine has been built for each quantifier, collect all
        // operators we care about
        for i in 0..self.getNumAssertedQuantifiers() {
            let f = self.getAssertedQuantifier(i, None);
            {
                let d = self.FirstOrderModel_data();
                let mut qvid = d.d_quant_var_id.borrow_mut();
                if !qvid.contains_key(&f) {
                    let m = qvid.entry(f.clone()).or_default();
                    for j in 0..f[0].getNumChildren() {
                        m.insert(Node::from(&f[0][j]), j as i32);
                    }
                }
            }
            self.processInitializeQuantifier(&f);
            // initialize relevant models within bodies of all quantifiers
            let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
            self.initializeModelForTerm(&Node::from(&f[1]), &mut visited);
        }
        self.processInitialize(false);
    }

    /// get variable id
    fn getVariableId(&self, q: &TNode, n: &TNode) -> i32 {
        let d = self.FirstOrderModel_data();
        let mut qvid = d.d_quant_var_id.borrow_mut();
        match qvid.get_mut(&Node::from(q)) {
            Some(m) => *m.entry(Node::from(n)).or_insert(0),
            None => -1,
        }
    }

    /// do we need to do any work?
    fn checkNeeded(&self) -> bool {
        self.FirstOrderModel_data().d_forall_asserts.size() > 0
    }

    /// reset round
    fn reset_round(&self) {
        let d = self.FirstOrderModel_data();
        d.d_quant_active.borrow_mut().clear();

        // compute which quantified formulas are asserted if necessary
        let mut qassert: BTreeMap<Node, bool> = BTreeMap::new();
        let rlv_vec = d.d_forall_rlv_vec.borrow().clone();
        if !rlv_vec.is_empty() {
            for q in d.d_forall_asserts.begin() {
                qassert.insert(q.clone(), true);
            }
        }
        // order the quantified formulas
        let mut rlv_assert = d.d_forall_rlv_assert.borrow_mut();
        rlv_assert.clear();
        d.d_forallRlvComputed.set(false);
        if !rlv_vec.is_empty() {
            d.d_forallRlvComputed.set(true);
            for q in rlv_vec.iter().rev() {
                if qassert.remove(q).is_some() {
                    rlv_assert.push(q.clone());
                }
            }
            for q in d.d_forall_asserts.begin() {
                // if we didn't include it above
                if qassert.contains_key(&*q) {
                    rlv_assert.push(q.clone());
                }
            }
            Assert!(rlv_assert.len() == d.d_forall_asserts.size());
        }
    }

    /// mark quantified formula relevant
    fn markRelevant(&self, q: &Node) {
        let d = self.FirstOrderModel_data();
        // Put q on the back of the vector d_forall_rlv_vec.
        // If we were the last quantifier marked relevant, this is a no-op,
        // return.
        if *q != *d.d_last_forall_rlv.borrow() {
            let mut v = d.d_forall_rlv_vec.borrow_mut();
            if let Some(i) = v.iter().position(|x| x == q) {
                v.remove(i);
            }
            v.push(q.clone());
            *d.d_last_forall_rlv.borrow_mut() = q.clone();
        }
    }

    /// set quantified formula active/inactive
    ///
    /// This indicates that quantified formula is "inactive", that is, it need
    /// not be considered during this instantiation round.
    ///
    /// A quantified formula may be set inactive if for instance:
    ///   - It is entailed by other quantified formulas, or
    ///   - All of its instances are known to be true in the current model.
    ///
    /// This method should be called after a call to
    /// FirstOrderModel::reset_round, and before calls to QuantifiersModule
    /// check calls. A common place to call this method is during
    /// QuantifiersModule reset_round calls.
    fn setQuantifierActive(&self, q: &TNode, active: bool) {
        self.FirstOrderModel_data()
            .d_quant_active
            .borrow_mut()
            .insert(q.clone(), active);
    }

    /// is quantified formula active?
    ///
    /// Returns false if there has been a call to setQuantifierActive( q, false
    /// ) during this instantiation round.
    fn isQuantifierActive(&self, q: &TNode) -> bool {
        self.FirstOrderModel_data()
            .d_quant_active
            .borrow()
            .get(q)
            .copied()
            .unwrap_or(true)
    }

    /// is quantified formula asserted
    fn isQuantifierAsserted(&self, q: &TNode) -> bool {
        // check if asserted true
        let qr = self
            .FirstOrderModel_data()
            .d_qstate
            .get()
            .getValuation()
            .getSatValue(q);
        qr.isConst() && *qr.getConst::<bool>()
    }

    /// get model basis term
    fn getModelBasisTerm(&self, tn: &TypeNode) -> Node {
        let d = self.FirstOrderModel_data();
        if let Some(mbt) = d.d_model_basis_term.borrow().get(tn) {
            return mbt.clone();
        }
        let treg = d.d_treg.get();
        let mbt = if tn.isClosedEnumerable() {
            treg.getTermEnumeration().getEnumerateTerm(tn, 0)
        } else {
            // The model basis term cannot be an interpreted function, or else
            // we may produce an inconsistent model by choosing an arbitrary
            // equivalence class for it. Hence, we require that it be an
            // existing or fresh variable.
            treg.getTermDatabase()
                .getOrMakeTypeGroundTerm(tn, Some(true))
        };
        mbt.setAttribute(ModelBasisAttribute, true);
        d.d_model_basis_term
            .borrow_mut()
            .insert(tn.clone(), mbt.clone());
        mbt
    }

    /// is model basis term
    fn isModelBasisTerm(&self, n: &Node) -> bool {
        *n == self.getModelBasisTerm(&n.getType(None))
    }

    /// get model basis term for op
    fn getModelBasisOpTerm(&self, op: &Node) -> Node {
        let d = self.FirstOrderModel_data();
        if let Some(t) = d.d_model_basis_op_term.borrow().get(op) {
            return t.clone();
        }
        let t = op.getType(None);
        let mut children: Vec<Node> = vec![op.clone()];
        for i in 0..t.getNumChildren().saturating_sub(1) {
            children.push(self.getModelBasisTerm(&t.index(i)));
        }
        let ret = if children.len() == 1 {
            op.clone()
        } else {
            d.base.nodeManager().mkNode(Kind::APPLY_UF, &children)
        };
        d.d_model_basis_op_term
            .borrow_mut()
            .insert(op.clone(), ret.clone());
        ret
    }

    /// get model basis arg
    fn getModelBasisArg(&self, n: &Node) -> u32 {
        self.computeModelBasisArgAttribute(n);
        n.getAttribute(ModelBasisArgAttribute) as u32
    }

    /// get some domain element
    fn getSomeDomainElement(&self, tn: &TypeNode) -> Node {
        // check if there is even any domain elements at all
        let empty = {
            let rs = self.getRepSet();
            !rs.hasType(tn) || rs.getNumRepresentatives(tn) == 0
        };
        if empty {
            let mbt = self.getModelBasisTerm(tn);
            self.getRepSetPtr().add(tn, &mbt);
        }
        self.getRepSet().getRepresentative(tn, 0)
    }

    /// initialize representative set for type
    ///
    /// This ensures that TheoryModel::d_rep_set
    /// is initialized for type tn. In particular:
    /// (1) If tn is an uninitialized (unconstrained)
    /// uninterpreted sort, then we interpret it
    /// as a set of size one,
    /// (2) If tn is a "small" enumerable finite type,
    /// then we ensure that all its values are in
    /// TheoryModel::d_rep_set.
    ///
    /// Returns true if the initialization was complete,
    /// in that the set for tn in TheoryModel::d_rep_set
    /// has all representatives of type tn.
    fn initializeRepresentativesForType(&self, tn: &TypeNode) -> bool {
        if tn.isUninterpretedSort() {
            // must ensure uninterpreted type is non-empty.
            let hasType = self.getRepSet().hasType(tn);
            if !hasType {
                // terms in rep_set are now constants which mapped to terms
                // through TheoryModel. Thus, should introduce a constant and a
                // term. For now, we just add an arbitrary term.
                let var = self.getSomeDomainElement(tn);
                self.getRepSetPtr().add(tn, &var);
            }
            return true;
        }
        // can we complete it?
        let qreg = self.FirstOrderModel_data().d_qreg.get();
        if qreg.getQuantifiersBoundInference().mayComplete(tn) {
            self.getRepSetPtr().complete(tn);
            // must have succeeded
            Assert!(self.getRepSet().hasType(tn));
            return true;
        }
        false
    }

    /// Get the equality query
    fn getEqualityQuery(&self) -> Rc<EqualityQuery> {
        self.FirstOrderModel_data().d_eq_query.clone()
    }

    /// process initialize model for term
    fn processInitializeModelForTerm(&self, _n: &Node) {}

    /// process initialize quantifier
    fn processInitializeQuantifier(&self, _q: &Node) {}

    /// process initialize
    fn processInitialize(&self, _ispre: bool) {}

    /// compute model basis arg
    fn computeModelBasisArgAttribute(&self, n: &Node) {
        if !n.hasAttribute(ModelBasisArgAttribute) {
            // ensure that the model basis terms have been defined
            if n.getKind() == Kind::APPLY_UF {
                self.getModelBasisOpTerm(&n.getOperator());
            }
            let mut val: u64 = 0;
            // determine if it has model basis attribute
            for j in 0..n.getNumChildren() {
                if n[j].getAttribute(ModelBasisAttribute) {
                    val += 1;
                }
            }
            n.setAttribute(ModelBasisArgAttribute, val);
        }
    }
}
