//! Port of src/theory/arith/nl/ext/ext_state.{h,cpp}: common state shared
//! by the checks of the nonlinear extension.
//!
//! ExtState is owned by NonlinearExtension, which holds it in an `Rc`; the
//! checks hold it by `Weak` (cvc5's `ExtState*`), and its inference manager
//! and model, which others own, are `Weak` too (docs/porting.md,
//! "Ownership"). Its public members are read and written by the checks, so
//! those that change are in cells.
//!
//! Left out: the local `argTrie` of `init`, "for computing congruence",
//! which nothing fills or reads, and the printing of model values, which
//! only tracing uses.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::proof::proof::CDProof;
use crate::proof::proof_set::CDProofSet;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::nl::ext::monomial::MonomialDb;
use crate::theory::arith::nl::nl_model::NlModel;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, Rational};

pub struct ExtState {
    base: EnvObj,
    pub d_false: Node,
    pub d_true: Node,
    pub d_zero: Node,
    pub d_one: Node,
    pub d_neg_one: Node,

    /// The inference manager that we push conflicts and lemmas to.
    pub d_im: Weak<InferenceManager>,
    /// Reference to the non-linear model object
    pub d_model: Weak<NlModel>,
    /// A CDProofSet that hands out CDProof objects for lemmas.
    pub d_proof: Option<CDProofSet<CDProof>>,

    // information about monomials
    pub d_ms: RefCell<Vec<Node>>,
    pub d_ms_vars: RefCell<Vec<Node>>,
    pub d_mterms: RefCell<Vec<Node>>,

    /// Context-independent database of monomial information (in an `Rc`, as
    /// the constraint database of MonomialBoundsCheck refers to it)
    pub d_mdb: Rc<MonomialDb>,

    // ( x*y, x*z, y ) for each pair of monomials ( x*y, x*z ) with common
    // factors
    pub d_mono_diff: RefCell<BTreeMap<Node, BTreeMap<Node, Node>>>,
    /// the set of monomials we should apply tangent planes to
    pub d_tplane_refine: RefCell<HashSet<Node>>,
}

impl ExtState {
    pub fn new(env: &Rc<Env>, im: &Weak<InferenceManager>, model: &Weak<NlModel>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let d_proof = if env.isTheoryProofProducing() {
            Some(CDProofSet::new(env, &env.getUserContext(), Some("nl-ext")))
        } else {
            None
        };
        Self {
            d_false: nm.mkConst(&false),
            d_true: nm.mkConst(&true),
            d_zero: nm.mkConstInt(&Rational::from(0)),
            d_one: nm.mkConstInt(&Rational::from(1)),
            d_neg_one: nm.mkConstInt(&Rational::from(-1)),
            d_im: im.clone(),
            d_model: model.clone(),
            d_proof,
            d_ms: RefCell::new(Vec::new()),
            d_ms_vars: RefCell::new(Vec::new()),
            d_mterms: RefCell::new(Vec::new()),
            d_mdb: Rc::new(MonomialDb::new()),
            d_mono_diff: RefCell::new(BTreeMap::new()),
            d_tplane_refine: RefCell::new(HashSet::default()),
            base,
        }
    }

    pub fn init(&self, xts: &[Node]) {
        self.d_ms_vars.borrow_mut().clear();
        self.d_ms.borrow_mut().clear();
        self.d_mterms.borrow_mut().clear();
        self.d_tplane_refine.borrow_mut().clear();
        let model = self.d_model.get();
        for a in xts {
            model.computeConcreteModelValue(a);
            model.computeAbstractModelValue(a);
            let ak = a.getKind();
            if ak == Kind::NONLINEAR_MULT {
                self.d_ms.borrow_mut().push(a.clone());

                // context-independent registration
                self.d_mdb.registerMonomial(a);

                let varList = self.d_mdb.getVariableList(a);
                for v in &varList {
                    if !self.d_ms_vars.borrow().contains(v) {
                        self.d_ms_vars.borrow_mut().push(v.clone());
                    }
                }
                // mark processed if has a "one" factor (will look at reduced
                // monomial)?
            }
        }

        // register constants
        self.d_mdb.registerMonomial(&self.d_one);

        // register variables
        let ms_vars = self.d_ms_vars.borrow().clone();
        for v in &ms_vars {
            self.d_mdb.registerMonomial(v);
            model.computeConcreteModelValue(v);
            model.computeAbstractModelValue(v);
        }
    }

    /// Checks whether proofs are enabled.
    pub fn isProofEnabled(&self) -> bool {
        self.d_proof.is_some()
    }

    /// Creates and returns a new LazyCDProof that can be used to prove some
    /// lemma.
    pub fn getProof(&self) -> Rc<CDProof> {
        Assert!(self.isProofEnabled());
        let uc = self.base.userContext();
        self.d_proof
            .as_ref()
            .expect("proofs are enabled")
            .allocateProof(|env, name| {
                CDProof::new(
                    &env.getProofNodeManager().expect("a proof node manager"),
                    Some(&uc),
                    name,
                    true,
                )
            })
    }
}
