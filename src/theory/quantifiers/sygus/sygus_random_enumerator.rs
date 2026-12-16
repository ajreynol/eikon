//! Port of src/theory/quantifiers/sygus/sygus_random_enumerator.{h,cpp}.
//!
//! Random sygus enumerator class.
//!
//! eikon: `SygusRandomEnumerator` implements the trait `EnumValGenerator`,
//! whose methods take `&self`, so its state is in `RefCell`s; it holds its
//! base `EnvObj` itself (see enum_val_generator.rs). The term database,
//! which it does not own, is a `Weak` (docs/porting.md, "Mutual
//! references"). Where cvc5 indexes a map with `operator[]`, which inserts a
//! default value, eikon does the same; `noArgCons` and `argCons` stand for
//! `d_noArgCons[tn]` and `d_argCons[tn]`, and return a copy of the list, so
//! that no borrow is held while a term is built. C++'s `rnd()` is
//! `rnd.call()`.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::sygus_datatype_utils as utils;
use crate::theory::quantifiers::sygus::enum_val_generator::EnumValGenerator;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::sygus::type_info::SygusTypeInfo;
use crate::util::hash::{HashMap, HashSet};
use crate::util::random::Random;

pub type TypeConsMap = HashMap<TypeNode, Vec<Rc<DTypeConstructor>>>;

/// A random sygus value generator.
///
/// This class is a random term generator for sygus conjectures. The sizes of
/// the generated terms approximate a geometric distribution with an expected
/// size of 1 / p, where p is a parameter specified by the user (defaults to
/// 0.5).
pub struct SygusRandomEnumerator {
    base: EnvObj,
    /// Pointer to term database sygus.
    d_tds: Weak<TermDbSygus>,
    /// The type to enumerate.
    d_tn: RefCell<TypeNode>,
    /// The current term.
    d_currTerm: RefCell<Node>,
    /// Cache of no-argument constructors for each sygus datatype type.
    d_noArgCons: RefCell<TypeConsMap>,
    /// Cache of argument constructors for each sygus datatype type.
    d_argCons: RefCell<TypeConsMap>,
    /// Cache of builtin terms we have enumerated so far.
    d_cache: RefCell<HashSet<Node>>,
    /// Cache of smallest (in terms of size) term equivalent (up to rewriting)
    /// to the given sygus term, per sygus datatatype type.
    d_minSygus: RefCell<HashMap<TypeNode, HashMap<Node, Node>>>,
    /// Cache of the size of a sygus term.
    d_size: RefCell<HashMap<Node, u32>>,
}

impl SygusRandomEnumerator {
    /// Constructor. Initializes the enumerator.
    ///
    /// @param tds pointer to term database sygus.
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tds: Rc::downgrade(tds),
            d_tn: RefCell::new(TypeNode::null()),
            d_currTerm: RefCell::new(Node::null()),
            d_noArgCons: RefCell::new(HashMap::default()),
            d_argCons: RefCell::new(HashMap::default()),
            d_cache: RefCell::new(HashSet::default()),
            d_minSygus: RefCell::new(HashMap::default()),
            d_size: RefCell::new(HashMap::default()),
        }
    }

    /// `d_noArgCons[tn]`, which makes an empty list for tn if there is none.
    fn noArgCons(&self, tn: &TypeNode) -> Vec<Rc<DTypeConstructor>> {
        self.d_noArgCons
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .clone()
    }

    /// `d_argCons[tn]`, likewise.
    fn argCons(&self, tn: &TypeNode) -> Vec<Rc<DTypeConstructor>> {
        self.d_argCons
            .borrow_mut()
            .entry(tn.clone())
            .or_default()
            .clone()
    }

    /// Generates a random sygus term.
    ///
    /// S ::= 0 | x | (+ S S)
    ///
    /// Assuming we are provided the above grammar, we generate random terms
    /// by starting with a skolem, `z0`, of the given sygus datatype type
    /// (grammar non-terminal). We then flip a coin to determine whether or
    /// not we should replace the skolem with a random constructor that takes
    /// arguments (`(+ S S)` above). For example, if the first 2 coin flips
    /// are heads, then we will replace `z0` with `(+ z1 z2)` and either `z1`
    /// or `z2` (randomly chosen) with `(+ z3 z4)`. So, we will end up with
    /// either `(+ (+ z3 z4) z2)` or `(+ z1 (+ z3 z4))`. We keep doing so until
    /// we get a tails. At which point, we replace all remaining skolems with
    /// random no-argument constructors (`0` and `x` above) and return the
    /// resulting sygus term. So, if we get a tails at the third flip in the
    /// previous example, then `incrementH` may return `(+ 1 (+ x x))`,
    /// `(+ (+ 1 1) 1)`, or any of the other 14 possible terms.
    ///
    /// \note If a skolem's datatype type does not have a no-argument
    /// constructor, it is replaced with a ground value using `mkGroundValue`
    /// utility.
    /// \note If a skolem's datatype type does not have a constructor that
    /// takes an argument (e.g., `S ::= 0 | 1 | x | (+ 2 y)`), it is replaced
    /// with a random no-argument constructor. So `incrementH` may return a
    /// term before getting a tails.
    ///
    /// @return a randomly generated sygus term.
    fn incrementH(&self) -> Node {
        let nm = self.base.nodeManager();
        let rnd = Random::getRandom();
        // eikon: --sygus-enum-random-p is expert, so its value is its
        // default.
        let p: f64 = 0.5;

        let mainSkolem = NodeManager::mkDummySkolem("sygus_rand", &self.d_tn.borrow(), None);
        // List of skolems with no corresponding constructor.
        let mut remainingSkolems: Vec<Node> = Vec::new();
        remainingSkolems.push(mainSkolem.clone());
        // List of terms with corresponding constructors. We do not
        // immediately construct sygus terms (possibly containing holes) for
        // those skolems. Instead, we wait until we are done picking
        // constructors for all skolems. We do so to immediately construct
        // ground terms for all of them following their order in this stack.
        let mut stack: Vec<Node> = Vec::new();
        // Constructors corresponding to each skolem.
        let mut skolemCons: HashMap<Node, Rc<DTypeConstructor>> = HashMap::default();
        // Ground terms corresponding to each skolem.
        let mut groundTerm: HashMap<Node, Node> = HashMap::default();
        // Sub-skolems needed for skolems with constructors that take
        // arguments.
        let mut subSkolems: HashMap<Node, Vec<Node>> = HashMap::default();

        // We stop when we get a tails or there are no more skolems to process.
        while rnd.pickWithProb(p) && !remainingSkolems.is_empty() {
            // Pick a random skolem from the remaining ones and remove it from
            // the list.
            let r = (rnd.call() % remainingSkolems.len() as u64) as usize;
            let currSkolem = remainingSkolems.remove(r);
            // Add the picked skolem to stack for later processing.
            let currSkolemType = currSkolem.getType(None);
            // If the type current skolem is not a subfield type of `d_tn`, we
            // replace it with a ground value of its type.
            if self.argCons(&currSkolemType).is_empty()
                && self.noArgCons(&currSkolemType).is_empty()
            {
                groundTerm.insert(currSkolem, NodeManager::mkGroundValue(&currSkolemType));
                continue;
            }
            stack.push(currSkolem.clone());
            // Pick a random constructor that takes arguments for this skolem.
            // If there is none, pick a random no-argument constructor.
            let argCons = self.argCons(&currSkolemType);
            let cons = if argCons.is_empty() {
                let noArgCons = self.noArgCons(&currSkolemType);
                noArgCons[(rnd.call() % noArgCons.len() as u64) as usize].clone()
            } else {
                argCons[(rnd.call() % argCons.len() as u64) as usize].clone()
            };
            skolemCons.insert(currSkolem.clone(), cons.clone());
            // Create a sub-skolem for each constructor argument and add them
            // to the list of remaining skolems.
            for i in 0..cons.getNumArgs() {
                let subSkolemType = cons.getArgType(i);
                let subSkolem = NodeManager::mkDummySkolem("sygus_rand", &subSkolemType, None);
                remainingSkolems.push(subSkolem.clone());
                subSkolems
                    .entry(currSkolem.clone())
                    .or_default()
                    .push(subSkolem);
            }
        }

        // If we get a tail, we need to pick no-argument constructors for the
        // remaining skolems. If all constructors take arguments, we use the
        // ground value for the skolems' sygus datatype type.
        for skolem in &remainingSkolems {
            let skolemType = skolem.getType(None);
            let noArgCons = self.noArgCons(&skolemType);
            if noArgCons.is_empty() {
                groundTerm.insert(skolem.clone(), NodeManager::mkGroundValue(&skolemType));
            } else {
                let cons = noArgCons[(rnd.call() % noArgCons.len() as u64) as usize].clone();
                skolemCons.insert(skolem.clone(), cons);
                stack.push(skolem.clone());
            }
        }

        // Build up ground values starting from leaf skolems up to the
        // root/main skolem.
        while let Some(currSkolem) = stack.pop() {
            let mut args: Vec<Node> = Vec::new();
            args.push(skolemCons[&currSkolem].getConstructor());
            for subSkolem in subSkolems.entry(currSkolem.clone()).or_default().iter() {
                args.push(groundTerm.entry(subSkolem.clone()).or_default().clone());
            }
            // We may have already generated a sygus term equivalent to the one
            // we are generating now. In that case, pick the smaller term of
            // the two. This operation allows us to generate more refined terms
            // over time.
            let g = self.getMin(&nm.mkNode(Kind::APPLY_CONSTRUCTOR, &args));
            groundTerm.insert(currSkolem, g);
        }

        groundTerm.entry(mainSkolem).or_default().clone()
    }

    /// Returns smallest (in terms of size) term equivalent (up to rewriting)
    /// to the given sygus term.
    fn getMin(&self, n: &Node) -> Node {
        let tn = n.getType(None);
        let mut bn = self.d_tds.get().sygusToBuiltin_self(n);
        bn = self.base.extendedRewrite(&bn, None);
        // Did we calculate the size of `n` before?
        if !self.d_size.borrow().contains_key(n) {
            // If not, calculate its size and cache it.
            let size = utils::getSygusTermSize(n);
            self.d_size.borrow_mut().insert(n.clone(), size);
        }
        // Did we come across an equivalent term before? If so, is the
        // equivalent term smaller than `n`?
        let mut minSygus = self.d_minSygus.borrow_mut();
        let m = minSygus.entry(tn).or_default().entry(bn).or_default();
        let mut size = self.d_size.borrow_mut();
        let nsize = *size.entry(n.clone()).or_default();
        if m.isNull() || nsize < *size.entry(m.clone()).or_default() {
            *m = n.clone();
            n.clone()
        } else {
            m.clone()
        }
    }
}

impl EnumValGenerator for SygusRandomEnumerator {
    /// Initialize this class with enumerator `e`.
    fn initialize(&self, e: &Node) {
        *self.d_tn.borrow_mut() = e.getType(None);
        let d_tn = self.d_tn.borrow().clone();
        Assert!(d_tn.isDatatype());
        Assert!(d_tn.getDType().isSygus());
        let sti = SygusTypeInfo::new();
        sti.initialize(&self.d_tds.get(), &d_tn);
        let mut stns: Vec<TypeNode> = Vec::new();
        sti.getSubfieldTypes(&mut stns);
        // We will be using the datatype constructors a lot, so we cache them
        // here.
        for stn in &stns {
            let conses = stn.getDType().getConstructors().clone();
            for cons in &conses {
                if cons.getNumArgs() == 0 {
                    self.d_noArgCons
                        .borrow_mut()
                        .entry(stn.clone())
                        .or_default()
                        .push(cons.clone());
                } else {
                    self.d_argCons
                        .borrow_mut()
                        .entry(stn.clone())
                        .or_default()
                        .push(cons.clone());
                }
            }
        }
    }

    /// Inform this generator that abstract value `v` was enumerated.
    fn addValue(&self, v: &Node) {
        self.d_cache.borrow_mut().insert(v.clone());
    }

    /// Get next the next random (T-rewriter-unique) value.
    ///
    /// @return true if a new value is found and loop otherwise.
    fn increment(&self) -> bool {
        let mut n;
        let mut bn;
        loop {
            // Generate the next sygus term.
            n = self.incrementH();
            bn = self.d_tds.get().sygusToBuiltin_self(&n);
            bn = self.base.extendedRewrite(&bn, None);
            // Ensure that the builtin counterpart is unique (up to rewriting).
            if !self.d_cache.borrow().contains(&bn) {
                break;
            }
        }
        self.d_cache.borrow_mut().insert(bn);
        *self.d_currTerm.borrow_mut() = n;
        true
    }

    /// @return the current term.
    fn getCurrent(&self) -> Node {
        self.d_currTerm.borrow().clone()
    }
}
