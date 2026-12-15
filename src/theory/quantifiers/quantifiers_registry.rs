//! Port of src/theory/quantifiers/quantifiers_registry.{h,cpp}.
//!
//! The quantifiers registry.
//!
//! The owner of a quantified formula, which cvc5 keeps as a pointer to a
//! module that QuantifiersModules owns, is a `Weak`; modules are compared by
//! address, as cvc5 compares the pointers. The maps that cvc5 changes in
//! non-`const` methods are behind `RefCell`s, and so is the attributes
//! class. The bound inference, to which the term enumeration utility may
//! point, is in an `Rc`.

use std::cell::{Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quant_bound_inference::QuantifiersBoundInference;
use crate::theory::quantifiers::quant_module::QuantifiersModule;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::theory::quantifiers::quantifiers_preprocess::QuantifiersPreprocess;
use crate::theory::quantifiers::term_util::{InstConstantAttribute, InstVarNumAttribute};
use crate::theory::theory::Effort;

/// The quantifiers registry, which manages basic information about which
/// quantifiers modules have ownership of quantified formulas, and manages
/// the allocation of instantiation constants per quantified formula.
pub struct QuantifiersRegistry {
    base: EnvObj,
    /// Map from quantified formulas to the module that owns them.
    d_owner: RefCell<BTreeMap<Node, Weak<dyn QuantifiersModule>>>,
    /// The priority value associated with the ownership of quantified
    /// formulas in the domain of the above map, where higher values take
    /// higher precendence.
    d_owner_priority: RefCell<BTreeMap<Node, i32>>,
    /// map from universal quantifiers to the list of variables
    pub(crate) d_vars: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// map from universal quantifiers to their inst constant body
    d_inst_const_body: RefCell<BTreeMap<Node, Node>>,
    /// instantiation constants to universal quantifiers
    d_inst_constants_map: RefCell<BTreeMap<Node, Node>>,
    /// map from universal quantifiers to the list of instantiation constants
    pub(crate) d_inst_constants: RefCell<BTreeMap<Node, Vec<Node>>>,
    /// The quantifiers attributes class
    d_quantAttr: RefCell<QuantAttributes>,
    /// The quantifiers bound inference class
    d_quantBoundInf: Rc<QuantifiersBoundInference>,
    /// The quantifiers preprocessor utility
    d_quantPreproc: QuantifiersPreprocess,
}

impl QuantifiersRegistry {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let (thresh, fmf) = {
            let opts = base.options();
            let opts = opts.borrow();
            (
                opts.quantifiers().fmfTypeCompletionThresh,
                opts.quantifiers().finiteModelFind,
            )
        };
        Self {
            d_owner: RefCell::new(BTreeMap::new()),
            d_owner_priority: RefCell::new(BTreeMap::new()),
            d_vars: RefCell::new(BTreeMap::new()),
            d_inst_const_body: RefCell::new(BTreeMap::new()),
            d_inst_constants_map: RefCell::new(BTreeMap::new()),
            d_inst_constants: RefCell::new(BTreeMap::new()),
            d_quantAttr: RefCell::new(QuantAttributes::new()),
            d_quantBoundInf: Rc::new(QuantifiersBoundInference::new(thresh as u32, Some(fmf))),
            d_quantPreproc: QuantifiersPreprocess::new(env),
            base,
        }
    }

    //----------------------------- ownership
    /// get the owner of quantified formula q
    pub fn getOwner(&self, q: &Node) -> Option<Rc<dyn QuantifiersModule>> {
        self.d_owner.borrow().get(q).and_then(Weak::upgrade)
    }

    /// Set owner of quantified formula q to module m with given priority. If
    /// the quantified formula has previously been assigned an owner with
    /// lower priority, that owner is overwritten.
    pub fn setOwner(&self, q: &Node, m: &Weak<dyn QuantifiersModule>, priority: Option<i32>) {
        let priority = priority.unwrap_or(0);
        let mo = self.getOwner(q);
        if let Some(mo) = &mo {
            if std::ptr::addr_eq(Rc::as_ptr(mo), m.as_ptr()) {
                return;
            }
            if priority <= *self.d_owner_priority.borrow().get(q).unwrap_or(&0) {
                return;
            }
        }
        self.d_owner.borrow_mut().insert(q.clone(), m.clone());
        self.d_owner_priority
            .borrow_mut()
            .insert(q.clone(), priority);
    }

    /// Return true if module q has no owner registered or if its registered
    /// owner is m.
    pub fn hasOwnership(&self, q: &Node, m: &dyn QuantifiersModule) -> bool {
        match self.getOwner(q) {
            None => true,
            Some(mo) => std::ptr::addr_eq(Rc::as_ptr(&mo), m as *const dyn QuantifiersModule),
        }
    }
    //----------------------------- end ownership

    //----------------------------- instantiation constants
    /// get the i^th instantiation constant of q
    pub fn getInstantiationConstant(&self, q: &Node, i: usize) -> Node {
        match self.d_inst_constants.borrow().get(q) {
            Some(ics) => ics[i].clone(),
            None => Node::null(),
        }
    }

    /// get number of instantiation constants for q
    pub fn getNumInstantiationConstants(&self, q: &Node) -> usize {
        match self.d_inst_constants.borrow().get(q) {
            Some(ics) => ics.len(),
            None => 0,
        }
    }

    /// get the ce body q[e/x]
    pub fn getInstConstantBody(&self, q: &Node) -> Node {
        if let Some(n) = self.d_inst_const_body.borrow().get(q) {
            return n.clone();
        }
        let n = self.substituteBoundVariablesToInstConstants(&Node::from(&q[1]), q);
        self.d_inst_const_body
            .borrow_mut()
            .insert(q.clone(), n.clone());
        n
    }

    /// returns node n with bound vars of q replaced by instantiation
    /// constants of q node n : is the future pattern node q : is the
    /// quantifier containing which bind the variable return a pattern where
    /// the variable are replaced by variable for instantiation.
    pub fn substituteBoundVariablesToInstConstants(&self, n: &Node, q: &Node) -> Node {
        self.registerQuantifier(q);
        let vars = self
            .d_vars
            .borrow()
            .get(q)
            .cloned()
            .expect("registered quantifier");
        let consts = self
            .d_inst_constants
            .borrow()
            .get(q)
            .cloned()
            .expect("registered quantifier");
        Assert!(vars.len() == q[0].getNumChildren());
        Assert!(vars.len() == consts.len());
        n.substitute_iter(&vars, &consts, None)
    }

    /// substitute { instantiation constants of q -> bound variables of q } in
    /// n
    pub fn substituteInstConstantsToBoundVariables(&self, n: &Node, q: &Node) -> Node {
        self.registerQuantifier(q);
        let vars = self
            .d_vars
            .borrow()
            .get(q)
            .cloned()
            .expect("registered quantifier");
        let consts = self
            .d_inst_constants
            .borrow()
            .get(q)
            .cloned()
            .expect("registered quantifier");
        Assert!(vars.len() == q[0].getNumChildren());
        Assert!(vars.len() == consts.len());
        n.substitute_iter(&consts, &vars, None)
    }

    /// substitute { variables of q -> terms } in n
    pub fn substituteBoundVariables(&self, n: &Node, q: &Node, terms: &[Node]) -> Node {
        self.registerQuantifier(q);
        let vars = self
            .d_vars
            .borrow()
            .get(q)
            .cloned()
            .expect("registered quantifier");
        Assert!(vars.len() == q[0].getNumChildren());
        Assert!(vars.len() == terms.len());
        n.substitute_iter(&vars, terms, None)
    }

    /// substitute { instantiation constants of q -> terms } in n
    pub fn substituteInstConstants(&self, n: &Node, q: &Node, terms: &[Node]) -> Node {
        self.registerQuantifier(q);
        let consts = self
            .d_inst_constants
            .borrow()
            .get(q)
            .cloned()
            .expect("registered quantifier");
        Assert!(consts.len() == q[0].getNumChildren());
        Assert!(consts.len() == terms.len());
        n.substitute_iter(&consts, terms, None)
    }
    //----------------------------- end instantiation constants

    /// Get quantifiers attributes utility class
    pub fn getQuantAttributes(&self) -> Ref<'_, QuantAttributes> {
        self.d_quantAttr.borrow()
    }

    /// Get quantifiers bound inference utility
    pub fn getQuantifiersBoundInference(&self) -> &Rc<QuantifiersBoundInference> {
        &self.d_quantBoundInf
    }

    /// Get the preprocess utility
    pub fn getPreprocess(&self) -> &QuantifiersPreprocess {
        &self.d_quantPreproc
    }

    /// Get quantifiers name, which returns a variable corresponding to the
    /// name of quantified formula q if q has a name, or otherwise returns q
    /// itself.
    pub fn getNameForQuant(&self, q: &Node) -> Node {
        let name = self.d_quantAttr.borrow().getQuantName(q);
        if !name.isNull() {
            return name;
        }
        q.clone()
    }

    /// Get name for quantified formula. Returns true if q has a name or if
    /// req is false. Sets name to the result of the above method.
    pub fn getNameForQuant_out(&self, q: &Node, name: &mut Node, req: Option<bool>) -> bool {
        *name = self.getNameForQuant(q);
        // if we have a name, or we did not require one
        *name != *q || !req.unwrap_or(true)
    }

    fn nm(&self) -> Rc<NodeManager> {
        self.base.nodeManager()
    }
}

impl QuantifiersUtil for QuantifiersRegistry {
    /// Register quantifier, which allocates the instantiation constants for
    /// q.
    fn registerQuantifier(&self, q: &Node) {
        if self.d_inst_constants.borrow().contains_key(q) {
            return;
        }
        Assert!(q.getKind() == Kind::FORALL);
        let _nm = self.nm();
        let mut vars: Vec<Node> = Vec::new();
        let mut ics: Vec<Node> = Vec::new();
        for i in 0..q[0].getNumChildren() {
            vars.push(Node::from(&q[0][i]));
            // make instantiation constants
            let ic = NodeManager::mkInstConstant(&q[0][i].getType(None));
            self.d_inst_constants_map
                .borrow_mut()
                .insert(ic.clone(), q.clone());
            ics.push(ic.clone());
            // set the var number attribute
            ic.setAttribute(InstVarNumAttribute, i as u64);
            ic.setAttribute(InstConstantAttribute, q.clone());
        }
        self.d_vars
            .borrow_mut()
            .entry(q.clone())
            .or_default()
            .extend(vars);
        self.d_inst_constants.borrow_mut().insert(q.clone(), ics);
        // compute attributes
        self.d_quantAttr.borrow_mut().computeAttributes(q);
    }

    /// reset
    fn reset(&self, _e: Effort) -> bool {
        true
    }

    /// identify
    fn identify(&self) -> String {
        "QuantifiersRegistry".to_string()
    }
}
