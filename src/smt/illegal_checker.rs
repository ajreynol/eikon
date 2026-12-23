//! Port of src/smt/illegal_checker.{h,cpp}.
//! Checks the kinds retained for internal use and the first-order restriction
//! on function terms. The excluded theories, types and kinds have no nodes
//! to check. Safe mode fixes the extension options and excludes higher-order
//! and cardinality-constraint logics. Tracing is omitted.
//!
//! eikon: `d_illegalAssertionError`, which keeps the first legality error in
//! the user context and throws it again on the next check, is not ported.
//! cvc5 needs it because its traversals mark terms visited before checking
//! them, so that a second check would skip what the failed one marked; that
//! was its fix of "Illegal assertions can pass a second check"
//! (docs/cvc5-changes.md). eikon's traversals publish their marks only when
//! they succeed, as `checkTerm`, which cvc5 does not have, shares them: a
//! second check of the same assertions finds the same first error, which is
//! the error cvc5 keeps.

use std::rc::Rc;

use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::expr::metakind::metakind;
use crate::smt::assertions::Assertions;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::{LogicException, SafeLogicException};
use crate::theory::{THEORY_ARITH, THEORY_ARRAYS, THEORY_DATATYPES};
use crate::util::hash::HashSet;
use crate::{Kind, Node, TNode, throw};

/// Checks new assertions in the user context before preprocessing can rewrite them.
pub struct IllegalChecker {
    base: EnvObj,
    d_visited: CDHashSet<Node>,
    d_visitedFun: CDHashSet<Node>,
    d_illegalKinds: HashSet<Kind>,
    d_assertionIndex: CDO<usize>,
}

impl IllegalChecker {
    pub fn new(env: &Rc<Env>) -> Self {
        let logic = env.getLogicInfo();
        let mut d_illegalKinds = HashSet::default();
        if logic.isTheoryEnabled(THEORY_ARRAYS) {
            d_illegalKinds.insert(Kind::STORE_ALL);
        }
        if logic.isTheoryEnabled(THEORY_ARITH) {
            d_illegalKinds.extend([Kind::POW2, Kind::INTS_LOG2]);
        }
        if logic.isTheoryEnabled(THEORY_DATATYPES) {
            // tuple projections are eliminated by the rewriter via the rule
            // ProofRewriteRule::DT_TUPLE_PROJECT_ELIM, which is only supported
            // in the expert signature
            d_illegalKinds.insert(Kind::TUPLE_PROJECT);
        }
        let user = env.getUserContext();
        Self {
            base: EnvObj::new(env),
            d_visited: CDHashSet::new(&user),
            d_visitedFun: CDHashSet::new(&user),
            d_illegalKinds,
            d_assertionIndex: CDO::new(&user, Some(&0)),
        }
    }

    /// Check new assertions and throw the first legality error in the active
    /// user context, if any.
    pub fn checkAssertions(&self, assertions: &Assertions) {
        self.checkAssertionsInternal(assertions);
    }

    /// Scan unchecked assertions, throwing on the first illegal assertion.
    fn checkAssertionsInternal(&self, assertions: &Assertions) {
        let list = assertions.getAssertionList();
        let size = list.size();
        let start = *self.d_assertionIndex.get();
        let mut defs = None;
        for i in start..size {
            let n = list.index(i).clone();
            if !self.d_illegalKinds.is_empty() {
                let k = self.checkInternal(&n);
                if k != Kind::UNDEFINED_KIND {
                    throw!(SafeLogicException::new(format!(
                        "Cannot handle assertion with term of kind {} in this configuration.",
                        k.toString()
                    )));
                }
            }
            let mut term: &TNode = &n;
            // A define-fun assertion wraps its body in an equality and a
            // lambda. Only the body is subject to the function-term check.
            if n.getKind() == Kind::EQUAL
                && n[1].getKind() == Kind::LAMBDA
                && defs
                    .get_or_insert_with(|| assertions.getCurrentAssertionListDefitions())
                    .contains(&n)
            {
                term = &n[1][1];
            }
            self.checkFunctionTerms(term);
        }
        self.d_assertionIndex.set(&size);
    }

    /// eikon: check a term that a command other than an assertion takes
    /// (`simplify`, `get-value`) as assertions are checked. cvc5 checks only
    /// assertions (docs/cvc5-changes.md, "`simplify` and `get-value` accept
    /// operators safe mode refuses").
    pub fn checkTerm(&self, n: &Node) {
        if !self.d_illegalKinds.is_empty() {
            let k = self.checkInternal(n);
            if k != Kind::UNDEFINED_KIND {
                throw!(SafeLogicException::new(format!(
                    "Cannot handle term of kind {} in this configuration.",
                    k.toString()
                )));
            }
        }
        self.checkFunctionTerms(n);
    }

    fn checkFunctionTerms(&self, n: &TNode) {
        let tsm = self.base.env().getTopLevelSubstitutions();
        let mut visit = vec![n.clone()];
        let mut pending = HashSet::default();
        let mut checked = Vec::new();
        while let Some(cur) = visit.pop() {
            let owned = Node::from(&cur);
            if self.d_visitedFun.contains(&owned) || !pending.insert(cur.clone()) {
                continue;
            }
            checked.push(owned);
            // An application's operator may be a function. Any children of
            // the operator still need to be visited.
            if cur.getMetaKind() == metakind::PARAMETERIZED {
                visit.extend(cur.getOperator().begin().cloned());
            }
            for cc in &cur {
                // Synthesis can bind function variables and compare function
                // terms that do not refer to a defined symbol.
                if cc.getKind() != Kind::BOUND_VARIABLE
                    && cc.getType(None).isFunction()
                    && (cur.getKind() != Kind::EQUAL
                        || (cc.isVar() && tsm.get().hasSubstitution(cc)))
                {
                    throw!(LogicException::new(
                        "Function terms are only supported with higher-order logic."
                    ));
                }
                visit.push(cc.clone());
            }
        }
        // Cache the traversal only after it succeeds. See
        // docs/cvc5-changes.md, "Illegal assertions can pass a second check".
        for term in &checked {
            self.d_visitedFun.insert(term);
        }
    }

    fn checkInternal(&self, n: &TNode) -> Kind {
        let mut visit = vec![n.clone()];
        let mut pending = HashSet::default();
        let mut checked = Vec::new();
        while let Some(cur) = visit.pop() {
            let owned = Node::from(&cur);
            if self.d_visited.contains(&owned) || !pending.insert(cur.clone()) {
                continue;
            }
            let k = cur.getKind();
            if self.d_illegalKinds.contains(&k) {
                return k;
            }
            checked.push(owned);
            if cur.hasOperator() {
                visit.push(TNode::from(&cur.getOperator()));
            }
            visit.extend(cur.begin().cloned());
        }
        for term in &checked {
            self.d_visited.insert(term);
        }
        Kind::UNDEFINED_KIND
    }
}
