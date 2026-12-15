//! Port of src/theory/quantifiers/equality_query.{h,cpp}.
//!
//! Equality query class.
//!
//! The model, whose member this is, is a `Weak`. Left out, for option values
//! that safe mode never has (`--quant-rep-mode` and `--inst-max-level` are
//! expert, so they keep their defaults, `first` and -1): the scores of the
//! modes `ee` and `depth`, and the score by instantiation level. Left out,
//! as nothing reaches them: `d_eqi_counter`, which nothing reads, and
//! `processInferences`, which cvc5 declares and never defines (docs/
//! cvc5-changes.md, "Code that nothing reaches").

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::first_order_model::FirstOrderModel;
use crate::theory::quantifiers::quant_util::QuantifiersUtil;
use crate::theory::quantifiers::quantifiers_state::QuantifiersState;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory::Effort;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, DebugUnhandled};

/// EqualityQuery class
///
/// The main method of this class is the function
/// getInternalRepresentative, which is used by instantiation-based methods
/// that are agnostic with respect to choosing terms within an equivalence
/// class. Examples of such methods are finite model finding and enumerative
/// instantiation. Method getInternalRepresentative returns the "best"
/// representative based on the internal heuristic, which is currently based
/// on choosing the term that was previously chosen as a representative
/// earliest.
pub struct EqualityQuery {
    base: EnvObj,
    /// the quantifiers state
    d_qstate: Weak<QuantifiersState>,
    /// Pointer to the model
    d_model: Weak<dyn FirstOrderModel>,
    /// internal representatives
    d_int_rep: RefCell<BTreeMap<TypeNode, BTreeMap<Node, Node>>>,
    /// rep score
    d_rep_score: RefCell<BTreeMap<Node, i32>>,
    /// the number of times reset( e ) has been called
    d_reset_count: Cell<usize>,
}

impl EqualityQuery {
    pub fn new(env: &Rc<Env>, qs: &Weak<QuantifiersState>, m: &Weak<dyn FirstOrderModel>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_qstate: qs.clone(),
            d_model: m.clone(),
            d_int_rep: RefCell::new(BTreeMap::new()),
            d_rep_score: RefCell::new(BTreeMap::new()),
            d_reset_count: Cell::new(0),
        }
    }

    /// gets the current best representative in the equivalence
    /// class of a, based on some heuristic. Currently, the default heuristic
    /// chooses terms that were previously chosen as representatives
    /// on the earliest instantiation round.
    ///
    /// If q is non-null, then q/index is the quantified formula
    /// and variable position that we are choosing for instantiation.
    ///
    /// This function avoids picking particular terms that are not
    /// legal for instantiation of the index^th variable of q, e.g.
    /// INST_CONSTANT nodes for counterexample-guided instantiation.
    pub fn getInternalRepresentative(&self, a: &Node, q: &Node, index: usize) -> Node {
        Assert!(q.isNull() || q.getKind() == Kind::FORALL);
        let qstate = self.d_qstate.get();
        let mut r = Node::from(qstate.getRepresentative(a));
        if self.base.options().borrow().quantifiers().finiteModelFind
            && r.isConst()
            && TermUtil::containsUninterpretedConstant(&r)
        {
            // map back from values assigned by model, if any
            if let Some(model) = self.d_model.upgrade() {
                let tr = model.getRepSet().getTermForRepresentative(&r);
                if !tr.isNull() {
                    r = Node::from(qstate.getRepresentative(&tr));
                } else if r.getType(None).isUninterpretedSort() {
                    // should never happen : UF constants should never escape
                    // model
                    DebugUnhandled!();
                }
            }
        }
        let v_tn = if q.isNull() {
            a.getType(None)
        } else {
            q[0][index].getType(None)
        };
        if let Some(rb) = self.d_int_rep.borrow().get(&v_tn).and_then(|m| m.get(&r)) {
            return rb.clone();
        }
        // find best selection for representative
        let mut r_best = Node::null();
        let mut eqc: Vec<Node> = Vec::new();
        qstate.getEquivalenceClass(&r, &mut eqc);
        let mut r_best_score: i32 = -1;
        for n in &eqc {
            let score = self.getRepScore(n, &v_tn);
            if score != -2
                && (r_best.isNull() || (score >= 0 && (r_best_score < 0 || score < r_best_score)))
            {
                r_best = n.clone();
                r_best_score = score;
            }
        }
        if r_best.isNull() {
            return Node::null();
        }
        // now, make sure that no other member of the class is an instance
        let mut cache: HashMap<TNode, Node> = HashMap::new();
        r_best = Self::getInstance(&r_best, &eqc, &mut cache);
        // store that this representative was chosen at this point
        self.d_rep_score
            .borrow_mut()
            .entry(r_best.clone())
            .or_insert(self.d_reset_count.get() as i32);
        Assert!(r_best.getType(None) == v_tn);
        self.d_int_rep
            .borrow_mut()
            .entry(v_tn)
            .or_default()
            .insert(r, r_best.clone());
        r_best
    }

    /// node contains
    fn getInstance(n: &Node, eqc: &[Node], cache: &mut HashMap<TNode, Node>) -> Node {
        if let Some(c) = cache.get(&TNode::from(n)) {
            return c.clone();
        }
        for i in 0..n.getNumChildren() {
            let nn = Self::getInstance(&Node::from(&n[i]), eqc, cache);
            if !nn.isNull() {
                cache.insert(TNode::from(n), nn.clone());
                return nn;
            }
        }
        let ret = if eqc.contains(n) {
            n.clone()
        } else {
            Node::null()
        };
        cache.insert(TNode::from(n), ret.clone());
        ret
    }

    /// get score
    /// -2 : invalid, -1 : undesired, otherwise : smaller the score, the
    /// better
    fn getRepScore(&self, n: &Node, v_tn: &TypeNode) -> i32 {
        if TermUtil::hasInstConstAttr(n) {
            // reject
            return -2;
        } else if n.getType(None) != *v_tn {
            // reject if incorrect type
            return -2;
        }
        // score prefers earliest use of this term as a representative
        self.d_rep_score.borrow().get(n).copied().unwrap_or(-1)
    }
}

impl QuantifiersUtil for EqualityQuery {
    /// reset
    fn reset(&self, _e: Effort) -> bool {
        self.d_int_rep.borrow_mut().clear();
        self.d_reset_count.set(self.d_reset_count.get() + 1);
        true
    }

    /// identify
    fn identify(&self) -> String {
        "EqualityQuery".to_string()
    }
}
