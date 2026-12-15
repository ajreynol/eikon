//! Port of src/theory/quantifiers/fmf/first_order_model_fmc.{h,cpp}.
//!
//! First order model for full model check.
//!
//! eikon: FirstOrderModelFmc is a FirstOrderModel, so it implements the
//! trait and holds `FirstOrderModel_data` as `base` (docs/porting.md,
//! "Inheritance and virtual methods"). It is made in an `Rc` knowing
//! itself, as its equality query points back to it. Its definitions,
//! which cvc5 allocates and deletes in its destructor, are in
//! `Rc<RefCell<..>>`s, so that the full model checker can take one out of
//! the map for the length of a computation; the maps are in `RefCell`s.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::attribute;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::quantifiers::first_order_model::{FirstOrderModel, FirstOrderModel_data};
use crate::theory::quantifiers::fmf::full_model_check::Def;
use crate::theory::quantifiers::quantifiers_registry::QuantifiersRegistry;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_registry::TermRegistry;

/// Marks that a term represents the entire domain of quantified formula for
/// the finite model finding fmc algorithm.
struct IsStarAttributeId;
attribute!(IsStarAttribute = Attribute<IsStarAttributeId, bool>);

pub struct FirstOrderModelFmc {
    base: FirstOrderModel_data,
    /// models for UF
    pub(crate) d_models: RefCell<BTreeMap<Node, Rc<RefCell<Def>>>>,
    d_type_star: RefCell<BTreeMap<TypeNode, Node>>,
}

impl FirstOrderModelFmc {
    pub fn new(
        env: &Rc<Env>,
        qs: &Weak<QuantifiersState>,
        qr: &Weak<QuantifiersRegistry>,
        tr: &Weak<TermRegistry>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|w: &Weak<FirstOrderModelFmc>| {
            let this: Weak<dyn FirstOrderModel> = w.clone();
            Self {
                base: FirstOrderModel_data::new(env, qs, qr, tr, &this),
                d_models: RefCell::new(BTreeMap::new()),
                d_type_star: RefCell::new(BTreeMap::new()),
            }
        })
    }

    pub fn isStar(n: &Node) -> bool {
        n.getAttribute(IsStarAttribute)
    }

    pub fn getStar(&self, tn: &TypeNode) -> Node {
        if let Some(st) = self.d_type_star.borrow().get(tn) {
            return st.clone();
        }
        let st = NodeManager::mkDummySkolem("star", tn, None);
        self.d_type_star.borrow_mut().insert(tn.clone(), st.clone());
        st.setAttribute(IsStarAttribute, true);
        st
    }

    pub fn getFunctionValue(&self, op: &Node, argPrefix: &str) -> Node {
        let nm = self.base.base.nodeManager();
        let r#type = op.getType(None);
        let mut vars: Vec<Node> = Vec::new();
        for i in 0..r#type.getNumChildren() - 1 {
            let ss = format!("{}{}", argPrefix, i + 1);
            let b = NodeManager::mkBoundVar(&ss, &r#type.index(i));
            vars.push(b);
        }
        let boundVarList = nm.mkNode(Kind::BOUND_VAR_LIST, &vars);
        let mut curr = Node::null();
        let odef = self.d_models.borrow()[op].clone();
        let odef = odef.borrow();
        let ncond = odef.d_cond.len();
        for i in 0..ncond {
            let ii = (ncond - 1) - i;
            let v = odef.d_value[ii].clone();
            if curr.isNull() {
                curr = v;
            } else {
                // make the condition
                let cond = &odef.d_cond[ii];
                let mut children: Vec<Node> = Vec::new();
                for j in 0..cond.getNumChildren() {
                    if !Self::isStar(&Node::from(&cond[j])) {
                        let c = self.getRepresentative(&cond[j]);
                        let c = self.getRepresentative(&TNode::from(&c));
                        children.push(nm.mkNode(Kind::EQUAL, (&vars[j], &c)));
                    }
                }
                Assert!(!children.is_empty());
                let cc = nm.mkAnd(&children);
                curr = nm.mkNode(Kind::ITE, (&cc, &v, &curr));
            }
        }
        let curr = self.base.base.rewrite(&curr);
        nm.mkNode(Kind::LAMBDA, (&boundVarList, &curr))
    }
}

impl FirstOrderModel for FirstOrderModelFmc {
    fn FirstOrderModel_data(&self) -> &FirstOrderModel_data {
        &self.base
    }

    // initialize the model
    fn processInitialize(&self, ispre: bool) {
        if !ispre {
            return;
        }
        let defs: Vec<Rc<RefCell<Def>>> = self.d_models.borrow().values().cloned().collect();
        for d in defs {
            d.borrow_mut().reset();
        }
    }

    /// get current model value
    fn processInitializeModelForTerm(&self, n: &Node) {
        if n.getKind() == Kind::APPLY_UF {
            // cannot be a bound variable
            let op = n.getOperator();
            if op.getKind() != Kind::BOUND_VARIABLE {
                self.d_models
                    .borrow_mut()
                    .entry(op)
                    .or_insert_with(|| Rc::new(RefCell::new(Def::new())));
            }
        }
    }
}
