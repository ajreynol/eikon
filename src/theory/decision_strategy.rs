//! Port of src/theory/decision_strategy.{h,cpp}.
//!
//! DecisionStrategyFmf implements two of DecisionStrategy's methods for the
//! classes derived from it, which do not override them; its versions are the
//! functions `DecisionStrategyFmf_initialize` and
//! `DecisionStrategyFmf_getNextDecisionRequest`, which those classes call
//! (docs/porting.md, "Conventions decided by an agent").

use std::cell::RefCell;
use std::rc::Rc;

use crate::context::cdo::CDO;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::valuation::Valuation;
use crate::{Assert, Node, TNode};

/// Virtual base class for decision strategies.
pub trait DecisionStrategy {
    /// Initalize this strategy, This is called once per satisfiability call by
    /// the DecisionManager, prior to using this strategy.
    fn initialize(&self);
    /// If this method returns a non-null node n, then n is the required next
    /// decision of this strategy. It must be the case that n is a literal in
    /// the current CNF stream.
    fn getNextDecisionRequest(&self) -> Node;
    /// identify this strategy (for debugging)
    fn identify(&self) -> String;
}

/// Decision strategy finite model finding.
///
/// This is a virtual base class for decision strategies that follow the
/// "finite model finding" pattern for decisions. Such strategies have the
/// distinguishing feature that they are interested in a stream of literals
/// L_1, L_2, L_3, ... and so on. At any given time, they request that L_i is
/// asserted true for a minimal i.
///
/// To enforce this strategy, this class maintains a SAT-context dependent
/// index d_curr_literal, which corresponds to the minimal index of a literal
/// in the above list that is not asserted false. A call to
/// getNextDecisionRequest increments this value until we find a literal L_j
/// that is not assigned false. If L_j is unassigned, we return it as a decision,
/// otherwise we return no decisions.
pub trait DecisionStrategyFmf: DecisionStrategy {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data;

    /// Make the n^th literal of this strategy
    fn mkLiteral(&self, n: u32) -> Node;

    /// This method returns true iff there exists a (minimal) i such that L_i
    /// is a literal allocated by this class, and is asserted true in the current
    /// context. If it returns true, the argument i is set to this i.
    fn getAssertedLiteralIndex(&self, i: &mut u32) -> bool {
        let d = self.DecisionStrategyFmf_data();
        if *d.d_has_curr_literal.get() {
            *i = *d.d_curr_literal.get();
            return true;
        }
        false
    }

    /// This method returns the literal L_i allocated by this class that
    /// has been asserted true in the current context and is such that i is
    /// minimal. It returns null if no such literals exist.
    fn getAssertedLiteral(&self) -> Node {
        let d = self.DecisionStrategyFmf_data();
        if *d.d_has_curr_literal.get() {
            let curr = *d.d_curr_literal.get();
            Assert!((curr as usize) < d.d_literals.borrow().len());
            return self.getLiteral(curr);
        }
        Node::null()
    }

    /// Get the n^th literal of this strategy
    fn getLiteral(&self, n: u32) -> Node {
        let d = self.DecisionStrategyFmf_data();
        // allocate until the index is valid
        loop {
            let size = d.d_literals.borrow().len();
            if (n as usize) < size {
                break;
            }
            let mut lit = self.mkLiteral(size as u32);
            if lit.isNull() {
                // literal is not ready yet, return null
                // note we assume that mkLiteral is dynamic here.
                return lit;
            }
            lit = d.base.rewrite(&lit);
            d.d_literals.borrow_mut().push(lit);
        }
        let ret = d.d_literals.borrow()[n as usize].clone();
        // always ensure it is in the CNF stream
        d.d_valuation.ensureLiteral(&ret)
    }
}

pub struct DecisionStrategyFmf_data {
    pub(crate) base: EnvObj,
    /// The valuation of this class, used for knowing what literals are asserted,
    /// and with what polarity.
    pub(crate) d_valuation: Valuation,
    /// The (SAT-context-dependent) flag that is true if there exists a literal
    /// of this class that is asserted true in the current context, according to
    /// d_valuation.
    pub(crate) d_has_curr_literal: CDO<bool>,
    /// The (SAT-context-dependent) index of the current literal of this strategy.
    /// This corresponds to the first literal that is not asserted false in the
    /// current context, according to d_valuation.
    pub(crate) d_curr_literal: CDO<u32>,
    /// the list of literals of this strategy
    pub(crate) d_literals: RefCell<Vec<Node>>,
}

impl DecisionStrategyFmf_data {
    pub fn new(env: &Rc<Env>, valuation: &Valuation) -> Self {
        let base = EnvObj::new(env);
        let context = base.context();
        Self {
            d_valuation: valuation.clone(),
            d_has_curr_literal: CDO::new(&context, Some(&false)),
            d_curr_literal: CDO::new(&context, Some(&0)),
            d_literals: RefCell::new(Vec::new()),
            base,
        }
    }
}

/// `DecisionStrategyFmf::initialize`.
pub fn DecisionStrategyFmf_initialize<T: DecisionStrategyFmf + ?Sized>(this: &T) {
    this.DecisionStrategyFmf_data()
        .d_literals
        .borrow_mut()
        .clear();
}

/// `DecisionStrategyFmf::getNextDecisionRequest`.
pub fn DecisionStrategyFmf_getNextDecisionRequest<T: DecisionStrategyFmf + ?Sized>(
    this: &T,
) -> Node {
    let d = this.DecisionStrategyFmf_data();
    if *d.d_has_curr_literal.get() {
        return Node::null();
    }
    let mut success;
    let mut curr_lit = *d.d_curr_literal.get();
    loop {
        success = true;
        // get the current literal
        let lit = this.getLiteral(curr_lit);
        // if out of literals, we are done in the current SAT context
        if !lit.isNull() {
            let mut value = false;
            if !d
                .d_valuation
                .hasSatValue(&TNode::from(&lit), Some(&mut value))
            {
                // if it has not been decided, return it
                return lit;
            } else if !value {
                // asserted false, the current literal is incremented
                curr_lit = *d.d_curr_literal.get() + 1;
                d.d_curr_literal.set(&curr_lit);
                // repeat
                success = false;
            } else {
                // the current literal has been decided with the right polarity, we are
                // done
                d.d_has_curr_literal.set(&true);
            }
        }
        if success {
            break;
        }
    }
    Node::null()
}

/// Special case of above where we only wish to allocate a single literal L_1.
pub struct DecisionStrategySingleton {
    base: DecisionStrategyFmf_data,
    /// the name of this strategy
    d_name: String,
    /// the literal to decide on
    d_literal: Node,
}

impl DecisionStrategySingleton {
    pub fn new(env: &Rc<Env>, name: &str, lit: &Node, valuation: &Valuation) -> Self {
        Self {
            base: DecisionStrategyFmf_data::new(env, valuation),
            d_name: name.to_owned(),
            d_literal: lit.clone(),
        }
    }

    /// Get single literal
    pub fn getSingleLiteral(&self) -> Node {
        self.d_literal.clone()
    }
}

impl DecisionStrategy for DecisionStrategySingleton {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }
    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }
    /// identify
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}

impl DecisionStrategyFmf for DecisionStrategySingleton {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// Make the n^th literal of this strategy. This method returns d_literal if
    /// n=0, null otherwise.
    fn mkLiteral(&self, n: u32) -> Node {
        if n == 0 {
            return self.d_literal.clone();
        }
        Node::null()
    }
}

/// Special case of above where we only wish to allocate a (dynamic) vector
/// of literals.
pub struct DecisionStrategyVector {
    base: DecisionStrategyFmf_data,
    /// the name of this strategy
    d_name: String,
    /// the literal to decide on
    d_literals: RefCell<Vec<Node>>,
}

impl DecisionStrategyVector {
    pub fn new(env: &Rc<Env>, name: &str, valuation: &Valuation) -> Self {
        Self {
            base: DecisionStrategyFmf_data::new(env, valuation),
            d_name: name.to_owned(),
            d_literals: RefCell::new(Vec::new()),
        }
    }

    /// Add that literal n should be decided after the current list of literals
    pub fn addLiteral(&self, n: &Node) {
        self.d_literals.borrow_mut().push(n.clone());
    }
}

impl DecisionStrategy for DecisionStrategyVector {
    fn initialize(&self) {
        DecisionStrategyFmf_initialize(self);
    }
    fn getNextDecisionRequest(&self) -> Node {
        DecisionStrategyFmf_getNextDecisionRequest(self)
    }
    /// identify
    fn identify(&self) -> String {
        self.d_name.clone()
    }
}

impl DecisionStrategyFmf for DecisionStrategyVector {
    fn DecisionStrategyFmf_data(&self) -> &DecisionStrategyFmf_data {
        &self.base
    }

    /// Make the n^th literal of this strategy. This method returns d_literal if
    /// n=0, null otherwise.
    fn mkLiteral(&self, n: u32) -> Node {
        let literals = self.d_literals.borrow();
        if (n as usize) < literals.len() {
            return literals[n as usize].clone();
        }
        Node::null()
    }
}
