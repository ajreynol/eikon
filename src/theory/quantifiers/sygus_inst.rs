//! Port of src/theory/quantifiers/sygus_inst.{h,cpp}.
//!
//! SyGuS instantiator class.
//!
//! eikon: SygusInst is a QuantifiersModule, so it implements that trait,
//! holding `QuantifiersModule_data` as `base` (docs/porting.md,
//! "Inheritance and virtual methods"); its maps are in `RefCell`s, so that
//! its methods take `&self`. The `Trace` statements are not ported.
//!
//! Left out, for options safe mode never changes: `--sygus-inst-mode`,
//! `--sygus-inst-scope` and `--sygus-inst-term-sel` are expert, so safe
//! mode refuses them, and cvc5 sets none of them; they are always
//! `priority-inst`, `in` and `min`. So `check` instantiates first and sends
//! the evaluation unfolding lemmas only if no instance is added;
//! `registerQuantifier` takes the ground terms of the quantified formula
//! only, so the global terms (`d_global_terms`), the assertions that
//! `ppNotifyAssertions` records for them (`d_notified_assertions`, the only
//! thing `ppNotifyAssertions` does) and the `skip_quant` argument go; and
//! the minimal ground terms only, so `getMaxGroundTerms` goes, with the
//! test of the option in `getMinGroundTerms`.
//!
//! cvc5 collects the ground terms of each type in a hash set and adds them
//! to the grammars in its order, and checks the active quantified formulas
//! in the order of another; eikon's orders are those of its own hash sets
//! (docs/porting.md, "Hash tables iterate in their own order").

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::context::cdhashset::CDHashSet;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::bv::theory_bv_utils as bv;
use crate::theory::datatypes::utils as dt_utils;
use crate::theory::decision_manager::StrategyId;
use crate::theory::decision_strategy::{DecisionStrategy, DecisionStrategySingleton};
use crate::theory::inference_id::InferenceId;
use crate::theory::inference_manager_buffered::InferenceManagerBuffered;
use crate::theory::quantifiers::quant_module::{
    QEffort, QuantifiersModule, QuantifiersModule_data,
};
use crate::theory::quantifiers::quantifiers_inference_manager::QuantifiersInferenceManager;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::sygus::sygus_explain::SygusExplain;
use crate::theory::quantifiers::sygus::sygus_grammar_cons::SygusGrammarCons;
use crate::theory::quantifiers::sygus::term_database_sygus::EnumeratorRole;
use crate::theory::quantifiers::term_registry::TermRegistry;
use crate::theory::quantifiers::term_util::InstConstantAttribute;
use crate::theory::theory::{EFFORT_LAST_CALL, Effort};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind};

/// Collect minimal ground terms with type tn in node n.
///
/// @param n: Node to traverse.
/// @param tn: Collects only terms with type tn.
/// @param terms: Collected terms.
/// @param cache: Caches visited nodes and flags indicating whether a minimal
///               term was already found in a subterm.
///
/// eikon: `--sygus-inst-term-sel` is always `min`, and `skip_quant` always
/// false (see the header).
fn getMinGroundTerms(
    n: &TNode,
    tn: &TypeNode,
    terms: &mut HashSet<Node>,
    cache: &mut HashMap<TNode, (bool, bool)>,
) {
    let mut visit: Vec<TNode> = vec![n.clone()];
    while let Some(cur) = visit.pop() {
        match cache.get(&cur).copied() {
            None => {
                cache.insert(cur.clone(), (false, false));
                visit.push(cur.clone());
                for c in cur.begin() {
                    visit.push(c.clone());
                }
            }
            // up-traversal
            Some((false, _)) => {
                let mut found_min_term = false;

                // Check if we found a minimal term in one of the children.
                for c in cur.begin() {
                    found_min_term |= cache.entry(c.clone()).or_default().1;
                    if found_min_term {
                        break;
                    }
                }

                // If we haven't found a minimal term yet, add this term if it
                // has the right type.
                if cur.getType(None) == *tn && !expr::hasBoundVar(&cur) && !found_min_term {
                    terms.insert(Node::from(&cur));
                    found_min_term = true;
                }

                cache.insert(cur, (true, found_min_term));
            }
            Some(_) => {}
        }
    }
}

/// Add special values for a given type.
///
/// @param tn: The type node.
/// @param extra_cons: A map of TypeNode to constants, which are added in
///                    addition to the default grammar.
fn addSpecialValues(tn: &TypeNode, extra_cons: &mut Vec<Node>) {
    if tn.isBitVector() {
        let size = tn.getBitVectorSize();
        let nm = tn.getNodeManager();
        extra_cons.push(bv::utils::mkOnes(&nm, size));
        extra_cons.push(bv::utils::mkMinSigned(&nm, size));
        extra_cons.push(bv::utils::mkMaxSigned(&nm, size));
    }
}

/// Check whether all datatypes of a sygus datatype type are well-founded.
///
/// It is not enough to check the sygus datatype type itself, since it is
/// well-founded as soon as one of its constructors has well-founded
/// arguments. The other datatypes of the grammar, i.e. the ones for its other
/// non-terminals, may still have no ground terms.
///
/// @param tn: The sygus datatype type.
/// @return True if tn and all datatypes it depends on are well-founded.
fn isWellFoundedGrammar(tn: &TypeNode) -> bool {
    let mut visited: HashSet<TypeNode> = HashSet::default();
    let mut visit: Vec<TypeNode> = vec![tn.clone()];
    while let Some(cur) = visit.pop() {
        if !cur.isDatatype() || !visited.insert(cur.clone()) {
            continue;
        }
        let dt = cur.getDType();
        if !dt.isWellFounded() {
            return false;
        }
        for stn in dt.getSubfieldTypes() {
            visit.push(stn);
        }
    }
    true
}

/// SygusInst class.
///
/// SyGuS instantiator (syqi) is a quantifier instantiation approach that
/// constructs, for each quantified formula, a datatype of sygus terms for
/// each of its variables, and solves for its instantiation with these
/// datatypes, using the default grammar of the variable's type extended
/// with ground terms of the formula.
pub struct SygusInst {
    base: QuantifiersModule_data,
    /// Maps quantifiers to a vector of instantiation constants.
    d_inst_constants: RefCell<HashMap<Node, Vec<Node>>>,
    /// Maps quantifiers to a vector of DT_SYGUS_EVAL terms.
    d_var_eval: RefCell<HashMap<Node, Vec<Node>>>,
    /// Maps quantified formulas to registered counterexample literals.
    d_ce_lits: RefCell<HashMap<Node, Node>>,
    /// Decision strategies registered for quantified formulas.
    d_dstrat: RefCell<HashMap<Node, Rc<dyn DecisionStrategy>>>,
    /// Currently active quantifiers.
    d_active_quant: RefCell<HashSet<Node>>,
    /// Currently inactive quantifiers.
    d_inactive_quant: RefCell<HashSet<Node>>,
    /// Registered counterexample lemma cache.
    d_ce_lemmas: RefCell<HashMap<Node, Node>>,
    /// Indicates whether a counterexample lemma was added for a quantified
    /// formula in the current context.
    d_ce_lemma_added: CDHashSet<Node>,
}

impl SygusInst {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qim: &Weak<QuantifiersInferenceManager>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        let base = QuantifiersModule_data::new(env, qs, qim, qr, tr);
        let d_ce_lemma_added = CDHashSet::new(&base.base.userContext());
        Rc::new(Self {
            base,
            d_inst_constants: RefCell::new(HashMap::default()),
            d_var_eval: RefCell::new(HashMap::default()),
            d_ce_lits: RefCell::new(HashMap::default()),
            d_dstrat: RefCell::new(HashMap::default()),
            d_active_quant: RefCell::new(HashSet::default()),
            d_inactive_quant: RefCell::new(HashSet::default()),
            d_ce_lemmas: RefCell::new(HashMap::default()),
            d_ce_lemma_added,
        })
    }

    /// Send evaluation unfolding lemmas and cache them.
    /// Returns true if a new lemma (not cached) was added, and false
    /// otherwise.
    fn sendEvalUnfoldLemmas(&self, lemmas: &[Node]) -> bool {
        let qim = self.getInferenceManager();
        let mut added_lemma = false;
        for lem in lemmas {
            added_lemma |= qim.addPendingLemma(
                lem,
                InferenceId::QUANTIFIERS_SYQI_EVAL_UNFOLD,
                None,
                None,
                None,
            );
        }
        added_lemma
    }

    /// Return true if this module should process quantified formula q.
    fn shouldProcess(&self, q: &Node) -> bool {
        // Note that we currently process quantified formulas that other
        // modules e.g. CEGQI have taken full ownership over.
        // ignore internal quantifiers
        let qr = self.getQuantifiersRegistry();
        let qattr = qr.getQuantAttributes();
        if qattr.isQuantBounded(q) {
            return false;
        }
        true
    }

    /// Lookup counterexample literal or create a new one for quantifier 'q'.
    fn getCeLiteral(&self, q: &Node) -> Node {
        if let Some(lit) = self.d_ce_lits.borrow().get(q) {
            return lit.clone();
        }

        let nm = self.base.base.nodeManager();
        let sk = NodeManager::mkDummySkolem("CeLiteral", &nm.booleanType(), None);
        let lit = self.getState().getValuation().ensureLiteral(&sk);
        self.d_ce_lits.borrow_mut().insert(q.clone(), lit.clone());
        lit
    }

    /// Generate counterexample lemma for quantifier 'q'. This is done once per
    /// quantifier on registerQuantifier() calls.
    fn registerCeLemma(&self, q: &Node, types: &[TypeNode]) {
        Assert!(q[0].getNumChildren() == types.len());
        Assert!(!self.d_ce_lemmas.borrow().contains_key(q));
        Assert!(!self.d_inst_constants.borrow().contains_key(q));
        Assert!(!self.d_var_eval.borrow().contains_key(q));

        // Generate counterexample lemma for 'q'.
        let nm = self.base.base.nodeManager();
        let db = self
            .getTermRegistry()
            .getTermDatabaseSygus()
            .expect("a sygus term database");

        // For each variable x_i of \forall x_i . P[x_i], create a fresh
        // datatype instantiation constant ic_i with type types[i], and a
        // Skolem eval_i whose type is is the same as x_i, and whose value will
        // be used to instantiate x_i
        let mut evals: Vec<Node> = Vec::new();
        let mut inst_constants: Vec<Node> = Vec::new();
        for tn in types {
            // Create the instantiation constant and set attribute
            // accordingly.
            let ic = NodeManager::mkInstConstant(tn);
            ic.setAttribute(InstConstantAttribute, q.clone());

            db.registerEnumerator(&ic, &ic, EnumeratorRole::ROLE_ENUM_MULTI_SOLUTION);

            let mut args: Vec<Node> = vec![ic.clone()];
            let svl = tn.getDType().getSygusVarList();
            if !svl.isNull() {
                for v in svl.begin() {
                    args.push(Node::from(v));
                }
            }
            let eval = nm.mkNode(Kind::DT_SYGUS_EVAL, &args);
            // we use a Skolem constant here, instead of an application of an
            // evaluation function, since we are not using the builtin support
            // for evaluation functions. We use the DT_SYGUS_EVAL term so that
            // the skolem construction here is deterministic and reproducible.
            let k = SkolemManager::mkPurifySkolem(&eval);
            // Requires instantiation constant attribute as well. This ensures
            // that other instantiation methods, e.g. E-matching do not
            // consider this term for instantiation, as it is model-unsound to
            // do so.
            k.setAttribute(InstConstantAttribute, q.clone());

            inst_constants.push(ic);
            evals.push(k);
        }

        self.d_inst_constants
            .borrow_mut()
            .insert(q.clone(), inst_constants);
        self.d_var_eval
            .borrow_mut()
            .insert(q.clone(), evals.clone());

        let lit = self.getCeLiteral(q);
        let qim = self.getInferenceManager();
        qim.addPendingPhaseRequirement(&lit, true);

        // The decision strategy for quantified formula 'q' ensures that its
        // counterexample literal is decided on first. It is user-context
        // dependent.
        Assert!(!self.d_dstrat.borrow().contains_key(q));
        let ds: Rc<dyn DecisionStrategy> = Rc::new(DecisionStrategySingleton::new(
            &self.base.base.env(),
            "CeLiteral",
            &lit,
            self.getState().getValuation(),
        ));

        self.d_dstrat.borrow_mut().insert(q.clone(), ds.clone());
        qim.getDecisionManager()
            .expect("a decision manager")
            .registerStrategy(StrategyId::STRAT_QUANT_CEGQI_FEASIBLE, &ds, None);

        // Add counterexample lemma (lit => ~P[x_i/eval_i])
        let vars: Vec<TNode> = q[0].begin().cloned().collect();
        let body = q[1].substitute_iter(&vars, &evals, None);
        let lem = nm.mkNode(Kind::OR, (&lit.negate(), &body.negate()));

        self.d_ce_lemmas.borrow_mut().insert(q.clone(), lem);
    }

    /// Add counterexample lemma for quantifier 'q'. This is done on every
    /// preRegisterQuantifier() call.
    fn addCeLemma(&self, q: &Node) {
        Assert!(self.d_ce_lemmas.borrow().contains_key(q));

        // Already added in previous contexts.
        if self.d_ce_lemma_added.contains(q) {
            return;
        }

        let lem = self
            .d_ce_lemmas
            .borrow()
            .get(q)
            .cloned()
            .unwrap_or_default();
        self.getInferenceManager().addPendingLemma(
            &lem,
            InferenceId::QUANTIFIERS_SYQI_CEX,
            None,
            None,
            None,
        );
        self.d_ce_lemma_added.insert(q);
    }
}

impl QuantifiersModule for SygusInst {
    fn QuantifiersModule_data(&self) -> &QuantifiersModule_data {
        &self.base
    }

    fn needsCheck(&self, e: Effort) -> bool {
        e >= EFFORT_LAST_CALL
    }

    fn needsModel(&self, _e: Effort) -> QEffort {
        QEffort::QEFFORT_STANDARD
    }

    fn reset_round(&self, _e: Effort) {
        self.d_active_quant.borrow_mut().clear();
        self.d_inactive_quant.borrow_mut().clear();

        let model = self.getTermRegistry().getModel();
        let nasserted = model.getNumAssertedQuantifiers();
        let qstate = self.getState();

        for i in 0..nasserted {
            let q = model.getAssertedQuantifier(i, None);
            if !self.d_ce_lits.borrow().contains_key(&q) {
                // did not handle this quantified formula, skip
                continue;
            }
            if model.isQuantifierActive(&q) {
                self.d_active_quant.borrow_mut().insert(q.clone());
                let lit = self.getCeLiteral(&q);

                let mut value = false;
                if qstate.getValuation().hasSatValue(&lit, Some(&mut value))
                    && !value
                    && !qstate.getValuation().isDecision(&lit)
                {
                    model.setQuantifierActive(&q, false);
                    self.d_active_quant.borrow_mut().remove(&q);
                    self.d_inactive_quant.borrow_mut().insert(q);
                }
            }
        }
    }

    fn check(&self, _e: Effort, quant_e: QEffort) {
        if quant_e != QEffort::QEFFORT_STANDARD {
            return;
        }

        self.beginCallDebug();
        let model = self.getTermRegistry().getModel();
        let inst = self.getInferenceManager().getInstantiate();
        let db = self
            .getTermRegistry()
            .getTermDatabaseSygus()
            .expect("a sygus term database");
        let syexplain = SygusExplain::new(&self.base.base.env(), Rc::downgrade(&db));
        let nm = self.base.base.nodeManager();
        // eikon: --sygus-inst-mode is always priority-inst (see the header)

        let active: Vec<Node> = self.d_active_quant.borrow().iter().cloned().collect();
        for q in &active {
            let inst_constants = self
                .d_inst_constants
                .borrow()
                .get(q)
                .cloned()
                .unwrap_or_default();
            let dt_evals = self.d_var_eval.borrow().get(q).cloned().unwrap_or_default();
            Assert!(inst_constants.len() == dt_evals.len());
            Assert!(inst_constants.len() == q[0].getNumChildren());

            let mut terms: Vec<Node> = Vec::new();
            let mut values: Vec<Node> = Vec::new();
            let mut eval_unfold_lemmas: Vec<Node> = Vec::new();
            for i in 0..q[0].getNumChildren() {
                let dt_var = &inst_constants[i];
                let dt_eval = &dt_evals[i];
                let value = model.getValue(dt_var);
                let t = dt_utils::sygusToBuiltin(&value, None);
                terms.push(t.clone());
                values.push(value.clone());

                let mut exp: Vec<Node> = Vec::new();
                syexplain.getExplanationForEquality(dt_var, &value, &mut exp, None);
                let lem = if exp.is_empty() {
                    dt_eval.eqNode(&t)
                } else {
                    let ant = if exp.len() == 1 {
                        exp[0].clone()
                    } else {
                        nm.mkNode(Kind::AND, &exp)
                    };
                    nm.mkNode(Kind::IMPLIES, (&ant, &dt_eval.eqNode(&t)))
                };
                eval_unfold_lemmas.push(lem);
            }

            let pfArg = nm.mkNode(Kind::SEXPR, &values);
            if !inst.addInstantiation(
                q,
                &mut terms,
                InferenceId::QUANTIFIERS_INST_SYQI,
                Some(&pfArg),
                None,
            ) {
                self.sendEvalUnfoldLemmas(&eval_unfold_lemmas);
            }
        }
        self.endCallDebug();
    }

    fn checkCompleteFor(&self, q: &Node) -> bool {
        self.d_inactive_quant.borrow().contains(q)
    }

    /// Called once for every quantifier 'q' globally (not dependent on
    /// context).
    fn registerQuantifier(&self, q: &Node) {
        Assert!(!self.d_ce_lemmas.borrow().contains_key(q));

        if !self.shouldProcess(q) {
            return;
        }

        let mut extra_cons: Vec<Node> = Vec::new();

        // Collect relevant local ground terms for each variable type.
        // eikon: --sygus-inst-scope is always `in` (see the header)
        let mut relevant_terms: HashMap<TypeNode, HashSet<Node>> = HashMap::default();
        for var in q[0].begin() {
            let tn = var.getType(None);

            // Collect relevant ground terms for type tn.
            if !relevant_terms.contains_key(&tn) {
                let mut terms: HashSet<Node> = HashSet::default();
                let mut cache_min: HashMap<TNode, (bool, bool)> = HashMap::default();

                getMinGroundTerms(&TNode::from(q), &tn, &mut terms, &mut cache_min);
                relevant_terms.insert(tn.clone(), terms);
            }

            // Add relevant ground terms to grammar.
            for t in &relevant_terms[&tn] {
                extra_cons.push(t.clone());
            }
        }

        // Construct grammar for each bound variable of 'q'.
        let mut types: Vec<TypeNode> = Vec::new();
        let env = self.base.base.env();
        for var in q[0].begin() {
            addSpecialValues(&var.getType(None), &mut extra_cons);
            let tn = SygusGrammarCons::mkDefaultSygusType_trules(
                &env,
                &var.getType(None),
                &Node::null(),
                &extra_cons,
            );
            types.push(tn.clone());

            // In the rare case that the sygus grammar is not well-founded, we
            // abort. This can happen, e.g. for datatypes whose only values
            // involve uninterpreted sort subfields. We check this for all
            // non-terminals of the grammar. For example, for a variable of
            // type (-> (-> U U) Bool) where U has no ground terms, the
            // non-terminal for U has the single rule (f A_U) apart from ITE,
            // where f is the variable of the lambda.
            if !isWellFoundedGrammar(&tn) {
                return;
            }
        }

        self.registerCeLemma(q, &types);
    }

    /// Called once for every quantifier 'q' per context.
    fn preRegisterQuantifier(&self, q: &Node) {
        if !self.d_ce_lemmas.borrow().contains_key(q) {
            // did not allocate a cex lemma for this
            return;
        }
        self.addCeLemma(q);
    }

    // eikon: ppNotifyAssertions only records the assertions for the global
    // terms, which are left out (see the header).

    fn identify(&self) -> String {
        "sygus-inst".to_owned()
    }
}
