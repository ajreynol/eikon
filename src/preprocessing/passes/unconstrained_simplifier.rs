//! Port of src/preprocessing/passes/unconstrained_simplifier.{h,cpp}.
//!
//! Simplifications based on unconstrained variables.
//!
//! This module implements a preprocessing phase which replaces certain
//! "unconstrained" expressions by variables.  Based on Roberto
//! Bruttomesso's PhD thesis.
//!
//! The work list is taken from eikon's hash set of unconstrained terms,
//! which iterates in its own order (docs/porting.md, "Hash tables iterate in
//! their own order"): which of several unconstrained terms is replaced, and
//! by what, may differ from cvc5's. Trace output is omitted, as in the safe
//! build.

use std::cell::RefCell;
use std::rc::Rc;

use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::proof::trust_id::TrustId;
use crate::smt::logic_exception::LogicException;
use crate::theory::substitutions::SubstitutionMap;
use crate::util::bitvector::{BitVector, BitVectorExtract};
use crate::util::cardinality_class::CardinalityClass;
use crate::util::hash::{HashMap, HashSet};
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::util::resource_manager::Resource;
use crate::util::statistics_stats::IntStat;
use crate::{Assert, AssertEqual, CVC5_EQUAL, Kind, Unreachable, throw};

type TNodeCountMap = HashMap<TNode, u32>;
type TNodeMap = HashMap<TNode, TNode>;
type TNodeSet = HashSet<TNode>;

pub struct UnconstrainedSimplifier {
    base: PreprocessingPass_data,
    /// number of expressions eliminated due to unconstrained simplification
    d_numUnconstrainedElim: IntStat,

    d_visited: RefCell<TNodeCountMap>,
    d_visitedOnce: RefCell<TNodeMap>,
    d_unconstrained: RefCell<TNodeSet>,

    d_context: Rc<Context>,
    d_substitutions: SubstitutionMap,
}

struct unc_preprocess_stack_element {
    node: TNode,
    parent: TNode,
}

impl unc_preprocess_stack_element {
    fn new(n: TNode) -> Self {
        Self {
            node: n,
            parent: TNode::null(),
        }
    }

    fn new_parent(n: TNode, p: TNode) -> Self {
        Self { node: n, parent: p }
    }
}

impl UnconstrainedSimplifier {
    pub fn new(preprocContext: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(preprocContext, "unconstrained-simplifier");
        let d_numUnconstrainedElim = base
            .base
            .statisticsRegistry()
            .registerInt("preprocessor::number of unconstrained elims", None);
        let d_context = base.base.context();
        let d_substitutions = SubstitutionMap::new(Some(&d_context));
        Self {
            base,
            d_numUnconstrainedElim,
            d_visited: RefCell::new(TNodeCountMap::default()),
            d_visitedOnce: RefCell::new(TNodeMap::default()),
            d_unconstrained: RefCell::new(TNodeSet::default()),
            d_context,
            d_substitutions,
        }
    }

    /// Visit all subterms in assertion. This method throws a LogicException
    /// if there is a subterm that is unhandled by this preprocessing pass
    /// (e.g. a quantified formula).
    fn visitAll(&self, assertion: &TNode) {
        let mut d_visited = self.d_visited.borrow_mut();
        let mut d_visitedOnce = self.d_visitedOnce.borrow_mut();
        let mut d_unconstrained = self.d_unconstrained.borrow_mut();
        // Do a topological sort of the subexpressions and substitute them
        let mut toVisit: Vec<unc_preprocess_stack_element> =
            vec![unc_preprocess_stack_element::new(assertion.clone())];

        while let Some(top) = toVisit.pop() {
            // The current node we are processing
            let current = top.node;
            let parent = top.parent;

            if let Some(find) = d_visited.get_mut(&current) {
                if *find == 1 {
                    d_visitedOnce.remove(&current);
                    if current.isVar() {
                        d_unconstrained.remove(&current);
                    } else {
                        // Also erase the children from the visited-once set
                        // when we visit a node a second time, otherwise
                        // variables in this node are not erased from the set
                        // of unconstrained variables.
                        for childNode in current.begin() {
                            toVisit.push(unc_preprocess_stack_element::new_parent(
                                childNode.clone(),
                                current.clone(),
                            ));
                        }
                    }
                }
                *find += 1;
                continue;
            }

            d_visited.insert(current.clone(), 1);
            d_visitedOnce.insert(current.clone(), parent);

            if current.getNumChildren() == 0 {
                if current.isVar() {
                    d_unconstrained.insert(current);
                }
            } else if current.isClosure() {
                // Throw an exception. This should never happen in practice
                // unless the user specifically enabled unconstrained
                // simplification in an illegal logic.
                throw!(LogicException::new(
                    "Cannot use unconstrained simplification in this logic, due to \
                     (possibly internally introduced) quantified formula."
                        .to_owned()
                ));
            } else {
                for childNode in current.begin() {
                    toVisit.push(unc_preprocess_stack_element::new_parent(
                        childNode.clone(),
                        current.clone(),
                    ));
                }
            }
        }
    }

    fn newUnconstrainedVar(&self, t: &TypeNode) -> Node {
        NodeManager::mkDummySkolem("unconstrained", t, None)
    }

    /// Is `n` in the set of unconstrained terms?
    fn isUnconstrained(&self, n: &TNode) -> bool {
        self.d_unconstrained.borrow().contains(n)
    }

    /// The substitution of `n`, a variable or a term with a substitution.
    fn subOf(&self, n: &TNode) -> Node {
        if n.isVar() {
            Node::from(n)
        } else {
            Assert!(self.d_substitutions.hasSubstitution(n));
            self.d_substitutions.apply(n, None)
        }
    }

    fn processUnconstrained(&self) {
        let nm = self.base.base.nodeManager();

        let mut workList: Vec<TNode> = self.d_unconstrained.borrow().iter().cloned().collect();
        let mut currentSub = Node::null();
        let mut parent: TNode;
        let mut swap: bool;
        let mut isSigned: bool;
        let mut strict: bool;
        let mut delayQueueLeft: Vec<TNode> = Vec::new();
        let mut delayQueueRight: Vec<Node> = Vec::new();

        let mut current = workList.pop().expect("an unconstrained term");
        loop {
            Assert!(self.d_visitedOnce.borrow().contains_key(&current));
            parent = self.d_visitedOnce.borrow()[&current].clone();
            if !parent.isNull() {
                swap = false;
                isSigned = false;
                strict = false;
                let mut checkParent = false;
                match parent.getKind() {
                    // If-then-else operator - any two unconstrained children
                    // makes the parent unconstrained
                    Kind::ITE => {
                        Assert!(
                            parent[0] == current || parent[1] == current || parent[2] == current
                        );
                        let uCond = parent[0] == current || self.isUnconstrained(&parent[0]);
                        let uThen = parent[1] == current || self.isUnconstrained(&parent[1]);
                        let uElse = parent[2] == current || self.isUnconstrained(&parent[2]);
                        if (uCond && uThen) || (uCond && uElse) || (uThen && uElse) {
                            if !self.isUnconstrained(&parent)
                                && !self.d_substitutions.hasSubstitution(&parent)
                            {
                                self.d_numUnconstrainedElim.inc();
                                if uThen {
                                    if parent[1] != current {
                                        currentSub = self.subOf(&parent[1]);
                                    } else if currentSub.isNull() {
                                        currentSub = Node::from(&current);
                                    }
                                } else if parent[2] != current {
                                    currentSub = self.subOf(&parent[2]);
                                } else if currentSub.isNull() {
                                    currentSub = Node::from(&current);
                                }
                                current = parent.clone();
                            } else {
                                currentSub = Node::null();
                            }
                        } else if uCond {
                            let card = parent.getType(None).getCardinality();
                            if card.isFinite()
                                && !card.isLargeFinite()
                                && card.getFiniteCardinality() == 2
                            {
                                // Special case: condition is unconstrained,
                                // then and else are different, and total
                                // cardinality of the type is 2, then the
                                // result is unconstrained
                                let test = self.base.base.rewrite(&parent[1].eqNode(&parent[2]));
                                if test == nm.mkConst(&false) {
                                    self.d_numUnconstrainedElim.inc();
                                    // cvc5 first sets currentSub to current
                                    // when it is null, which the next
                                    // assignment overwrites
                                    currentSub = self.newUnconstrainedVar(&parent.getType(None));
                                    current = parent.clone();
                                }
                            }
                        }
                    }

                    // Comparisons that return a different type - assuming
                    // domains are larger than 1, any unconstrained child
                    // makes parent unconstrained as well
                    Kind::EQUAL
                    | Kind::BITVECTOR_COMP
                    | Kind::LT
                    | Kind::LEQ
                    | Kind::GT
                    | Kind::GEQ => 'comparison: {
                        if parent.getKind() == Kind::EQUAL {
                            // equality uses strict type rule
                            AssertEqual!(parent[0].getType(None), parent[1].getType(None));
                            let c = parent[0].getType(None).getCardinalityClass();
                            if c == CardinalityClass::ONE {
                                break 'comparison;
                            }
                            // Otherwise if the cardinality class is
                            // INTERPRETED_ONE, then the type may be one if
                            // finite model finding is enabled. We abort in
                            // this case.
                            if c == CardinalityClass::INTERPRETED_ONE
                                && self
                                    .base
                                    .base
                                    .options()
                                    .borrow()
                                    .quantifiers()
                                    .finiteModelFind
                            {
                                break 'comparison;
                            }
                            if parent[0].getType(None).isBoolean() {
                                checkParent = true;
                                break 'comparison;
                            }
                        }
                        if !self.isUnconstrained(&parent)
                            && !self.d_substitutions.hasSubstitution(&parent)
                        {
                            self.d_numUnconstrainedElim.inc();
                            Assert!(
                                parent[0] != parent[1]
                                    && (parent[0] == current || parent[1] == current)
                            );
                            currentSub = self.newUnconstrainedVar(&parent.getType(None));
                            current = parent.clone();
                        } else {
                            currentSub = Node::null();
                        }
                    }

                    // Unary operators that propagate unconstrainedness
                    Kind::NOT | Kind::BITVECTOR_NOT | Kind::BITVECTOR_NEG | Kind::NEG => {
                        self.d_numUnconstrainedElim.inc();
                        Assert!(parent[0] == current);
                        if currentSub.isNull() {
                            currentSub = Node::from(&current);
                        }
                        current = parent.clone();
                    }

                    // Unary operators that propagate unconstrainedness and
                    // return a different type
                    Kind::BITVECTOR_EXTRACT => {
                        self.d_numUnconstrainedElim.inc();
                        Assert!(parent[0] == current);
                        currentSub = self.newUnconstrainedVar(&parent.getType(None));
                        current = parent.clone();
                    }

                    // Operators returning same type requiring all children to
                    // be unconstrained
                    Kind::AND
                    | Kind::OR
                    | Kind::IMPLIES
                    | Kind::BITVECTOR_AND
                    | Kind::BITVECTOR_OR
                    | Kind::BITVECTOR_NAND
                    | Kind::BITVECTOR_NOR => {
                        let allUnconstrained =
                            parent.begin().all(|child| self.isUnconstrained(child));
                        if allUnconstrained {
                            checkParent = true;
                        }
                    }

                    // Require all children to be unconstrained and different
                    Kind::BITVECTOR_SHL
                    | Kind::BITVECTOR_LSHR
                    | Kind::BITVECTOR_ASHR
                    | Kind::BITVECTOR_UDIV
                    | Kind::BITVECTOR_UREM
                    | Kind::BITVECTOR_SDIV
                    | Kind::BITVECTOR_SREM
                    | Kind::BITVECTOR_SMOD => {
                        let (allUnconstrained, allDifferent) =
                            self.allUnconstrainedAndDifferent(&parent);
                        if allUnconstrained && allDifferent {
                            checkParent = true;
                        }
                    }

                    // Requires all children to be unconstrained and different,
                    // and returns a different type
                    Kind::BITVECTOR_CONCAT => {
                        let (allUnconstrained, allDifferent) =
                            self.allUnconstrainedAndDifferent(&parent);
                        if allUnconstrained && allDifferent {
                            if !self.isUnconstrained(&parent)
                                && !self.d_substitutions.hasSubstitution(&parent)
                            {
                                self.d_numUnconstrainedElim.inc();
                                currentSub = self.newUnconstrainedVar(&parent.getType(None));
                                current = parent.clone();
                            } else {
                                currentSub = Node::null();
                            }
                        }
                    }

                    // N-ary operators returning same type requiring at least
                    // one child to be unconstrained
                    Kind::ADD
                    | Kind::SUB
                    | Kind::XOR
                    | Kind::BITVECTOR_XOR
                    | Kind::BITVECTOR_XNOR
                    | Kind::BITVECTOR_ADD
                    | Kind::BITVECTOR_SUB => {
                        if !(matches!(parent.getKind(), Kind::ADD | Kind::SUB)
                            && current.getType(None).isInteger()
                            && !parent.getType(None).isInteger())
                        {
                            checkParent = true;
                        }
                    }

                    // Multiplication/division: must be non-integer and other
                    // operand must be non-zero
                    Kind::MULT | Kind::DIVISION => 'mult: {
                        Assert!(parent.getNumChildren() == 2);
                        let other: TNode = if parent[0] == current {
                            parent[1].clone()
                        } else {
                            Assert!(parent[1] == current);
                            parent[0].clone()
                        };
                        if self.isUnconstrained(&other) {
                            if !self.isUnconstrained(&parent)
                                && !self.d_substitutions.hasSubstitution(&parent)
                            {
                                if current.getType(None).isInteger()
                                    && other.getType(None).isInteger()
                                {
                                    Assert!(
                                        parent.getKind() == Kind::DIVISION
                                            || parent.getType(None).isInteger()
                                    );
                                    if parent.getKind() == Kind::DIVISION {
                                        break 'mult;
                                    }
                                }
                                self.d_numUnconstrainedElim.inc();
                                if currentSub.isNull() {
                                    currentSub = Node::from(&current);
                                }
                                current = parent.clone();
                            } else {
                                currentSub = Node::null();
                            }
                        } else {
                            // if only the denominator of a division is
                            // unconstrained, can't set it to 0 so the result
                            // is not unconstrained
                            if parent.getKind() == Kind::DIVISION && current == parent[1] {
                                break 'mult;
                            }
                            // if we are an integer, the only way we are
                            // unconstrained is if we are a MULT by -1
                            if current.getType(None).isInteger() {
                                // div/mult by 1 should have been simplified
                                Assert!(*nm.mkConstInt(&Rational::from(1)) != other);
                                // div by -1 should have been simplified
                                if *nm.mkConstInt(&Rational::from(-1)) != other {
                                    break 'mult;
                                } else {
                                    Assert!(parent.getKind() == Kind::MULT);
                                    Assert!(parent.getType(None).isInteger());
                                }
                            } else {
                                // TODO(#2377): could build ITE here
                                let test = other.eqNode(&NodeManager::mkConstRealOrInt_type(
                                    &other.getType(None),
                                    &Rational::from(0),
                                ));
                                if !CVC5_EQUAL!(self.base.base.rewrite(&test), nm.mkConst(&false)) {
                                    break 'mult;
                                }
                            }
                            self.d_numUnconstrainedElim.inc();
                            if currentSub.isNull() {
                                currentSub = Node::from(&current);
                            }
                            current = parent.clone();
                        }
                    }

                    // Bitvector MULT - current must only appear once in the
                    // children: all other children must be unconstrained or
                    // odd
                    Kind::BITVECTOR_MULT => {
                        let mut found = false;
                        let mut done = false;

                        for child in parent.begin() {
                            if *child == current {
                                if found {
                                    done = true;
                                    break;
                                }
                                found = true;
                                continue;
                            } else if !self.isUnconstrained(child) {
                                let extractOp = nm.mkConst(&BitVectorExtract::new(0, 0));
                                let mut test = nm.mkNode(&extractOp, child);
                                let one = BitVector::new(1, 1u32);
                                test = test.eqNode(&nm.mkConst(&one));
                                if !CVC5_EQUAL!(self.base.base.rewrite(&test), nm.mkConst(&true)) {
                                    done = true;
                                    break;
                                }
                            }
                        }
                        if !done {
                            checkParent = true;
                        }
                    }

                    // Uninterpreted function - if domain is infinite, no
                    // quantifiers are used, and any child is unconstrained,
                    // result is unconstrained
                    Kind::APPLY_UF => {
                        if !(self.base.base.logicInfo().isQuantified()
                            || !current.getType(None).getCardinality().isInfinite())
                        {
                            if !self.isUnconstrained(&parent)
                                && !self.d_substitutions.hasSubstitution(&parent)
                            {
                                self.d_numUnconstrainedElim.inc();
                                // always introduce a new variable; it is
                                // unsound to try to reuse currentSub as the
                                // variable, see issue #4469.
                                currentSub = self.newUnconstrainedVar(&parent.getType(None));
                                current = parent.clone();
                            } else {
                                currentSub = Node::null();
                            }
                        }
                    }

                    // Array select - if array is unconstrained, so is result
                    Kind::SELECT => {
                        if parent[0] == current {
                            self.d_numUnconstrainedElim.inc();
                            Assert!(current.getType(None).isArray());
                            currentSub = self.newUnconstrainedVar(
                                &current.getType(None).getArrayConstituentType(),
                            );
                            current = parent.clone();
                        }
                    }

                    // Array store - if both store and value are
                    // unconstrained, so is resulting store
                    Kind::STORE => {
                        if (parent[0] == current && self.isUnconstrained(&parent[2]))
                            || (parent[2] == current && self.isUnconstrained(&parent[0]))
                        {
                            if !self.isUnconstrained(&parent)
                                && !self.d_substitutions.hasSubstitution(&parent)
                            {
                                self.d_numUnconstrainedElim.inc();
                                if parent[0] != current {
                                    currentSub = self.subOf(&parent[0]);
                                } else if currentSub.isNull() {
                                    currentSub = Node::from(&current);
                                }
                                current = parent.clone();
                            } else {
                                currentSub = Node::null();
                            }
                        }
                    }

                    // Bit-vector comparisons: replace with new Boolean
                    // variable, but have to also conjoin with a side
                    // condition as there is always one case when the
                    // comparison is forced to be false
                    Kind::BITVECTOR_ULT
                    | Kind::BITVECTOR_UGE
                    | Kind::BITVECTOR_UGT
                    | Kind::BITVECTOR_ULE
                    | Kind::BITVECTOR_SLT
                    | Kind::BITVECTOR_SGE
                    | Kind::BITVECTOR_SGT
                    | Kind::BITVECTOR_SLE => 'bvcomp: {
                        // Tuples over (signed, swap, strict).
                        match parent.getKind() {
                            Kind::BITVECTOR_UGE => {}
                            Kind::BITVECTOR_ULT => strict = true,
                            Kind::BITVECTOR_ULE => swap = true,
                            Kind::BITVECTOR_UGT => {
                                swap = true;
                                strict = true;
                            }
                            Kind::BITVECTOR_SGE => isSigned = true,
                            Kind::BITVECTOR_SLT => {
                                isSigned = true;
                                strict = true;
                            }
                            Kind::BITVECTOR_SLE => {
                                isSigned = true;
                                swap = true;
                            }
                            Kind::BITVECTOR_SGT => {
                                isSigned = true;
                                swap = true;
                                strict = true;
                            }
                            _ => Unreachable!(),
                        }
                        let other: TNode;
                        let mut left = false;
                        if parent[0] == current {
                            other = parent[1].clone();
                            left = true;
                        } else {
                            Assert!(parent[1] == current);
                            other = parent[0].clone();
                        }
                        if self.isUnconstrained(&other) {
                            if !self.isUnconstrained(&parent)
                                && !self.d_substitutions.hasSubstitution(&parent)
                            {
                                self.d_numUnconstrainedElim.inc();
                                currentSub = self.newUnconstrainedVar(&parent.getType(None));
                                current = parent.clone();
                            } else {
                                currentSub = Node::null();
                            }
                        } else {
                            let size = current.getType(None).getBitVectorSize();
                            let mut bv = if isSigned {
                                BitVector::new(size, Integer::from(1).multiplyByPow2(size - 1))
                            } else {
                                BitVector::new(size, 0u32)
                            };
                            if swap == left {
                                bv = !bv;
                            }
                            currentSub = self.newUnconstrainedVar(&parent.getType(None));
                            current = parent.clone();
                            let test = self.base.base.rewrite(&other.eqNode(&nm.mkConst(&bv)));
                            if test == nm.mkConst(&false) {
                                break 'bvcomp;
                            }
                            currentSub = if strict {
                                currentSub.andNode(&test.notNode())
                            } else {
                                currentSub.orNode(&test)
                            };
                            // Delay adding this substitution - see comment at
                            // end of function
                            delayQueueLeft.push(current.clone());
                            delayQueueRight.push(currentSub);
                            currentSub = Node::null();
                            parent = TNode::null();
                        }
                    }

                    // Do nothing: BITVECTOR_SIGN_EXTEND,
                    // BITVECTOR_ZERO_EXTEND, BITVECTOR_REPEAT,
                    // BITVECTOR_ROTATE_LEFT, BITVECTOR_ROTATE_RIGHT
                    _ => {}
                }
                if checkParent {
                    // run for various cases from above
                    if !self.isUnconstrained(&parent)
                        && !self.d_substitutions.hasSubstitution(&parent)
                    {
                        self.d_numUnconstrainedElim.inc();
                        if currentSub.isNull() {
                            currentSub = Node::from(&current);
                        }
                        current = parent.clone();
                    } else {
                        currentSub = Node::null();
                    }
                }
                if current == parent && self.d_visited.borrow().get(&parent).copied() == Some(1) {
                    self.d_unconstrained.borrow_mut().insert(parent.clone());
                    continue;
                }
            }
            if !currentSub.isNull() {
                Assert!(currentSub.isVar());
                self.d_substitutions
                    .addSubstitution(&current, &currentSub, Some(false));
            }
            match workList.pop() {
                None => break,
                Some(next) => {
                    current = next;
                    currentSub = Node::null();
                }
            }
        }
        // All substitutions except those arising from bitvector comparisons
        // are substitutions t -> x where x is a variable.  This allows us to
        // build the substitution very quickly (never invalidating the
        // substitution cache). Bitvector comparisons are more complicated and
        // may require back-substitution and cache-invalidation.  So we do
        // these last.
        while let Some(left) = delayQueueLeft.pop() {
            let rightQueued = delayQueueRight.pop().expect("a delayed substitution");
            if !self.d_substitutions.hasSubstitution(&left) {
                let right = self.d_substitutions.apply(&rightQueued, None);
                self.d_substitutions.addSubstitution(&left, &right, None);
            }
        }
    }

    /// Are all children of `parent` unconstrained, and are they pairwise
    /// different? As cvc5's loops, the second is only computed while the
    /// first holds.
    fn allUnconstrainedAndDifferent(&self, parent: &TNode) -> (bool, bool) {
        let mut allUnconstrained = true;
        let mut allDifferent = true;
        let n = parent.getNumChildren();
        for i in 0..n {
            if !self.isUnconstrained(&parent[i]) {
                allUnconstrained = false;
                break;
            }
            for j in (i + 1)..n {
                if parent[i] == parent[j] {
                    allDifferent = false;
                    break;
                }
            }
        }
        (allUnconstrained, allDifferent)
    }
}

impl PreprocessingPass for UnconstrainedSimplifier {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(
        &self,
        assertionsToPreprocess: &mut AssertionPipeline,
    ) -> PreprocessingPassResult {
        self.base
            .preprocContext()
            .spendResource(Resource::PreprocessStep);

        self.d_context.push();

        let assertions: Vec<Node> = assertionsToPreprocess.begin().cloned().collect();
        for assertion in &assertions {
            self.visitAll(&TNode::from(assertion));
        }

        if !self.d_unconstrained.borrow().is_empty() {
            self.processUnconstrained();
            for (i, a) in assertions.iter().enumerate() {
                let r#as = self.d_substitutions.apply(&TNode::from(a), None);
                // nothing to do if substitutions has no effect, skip
                if r#as != *a {
                    // replace the assertion
                    assertionsToPreprocess.replace(
                        i,
                        &r#as,
                        None,
                        Some(TrustId::PREPROCESS_UNCONSTRAINED_SIMP),
                    );
                    assertionsToPreprocess.ensureRewritten(i);
                }
            }
        }

        // to clear substitutions map
        self.d_context.pop();

        self.d_visited.borrow_mut().clear();
        self.d_visitedOnce.borrow_mut().clear();
        self.d_unconstrained.borrow_mut().clear();

        PreprocessingPassResult::NO_CONFLICT
    }
}
