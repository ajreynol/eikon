//! Port of src/theory/quantifiers/sygus/example_min_eval.{h,cpp}.
//!
//! Utility for minimizing the number of calls to evaluate a term
//! on substitutions with a fixed domain.
//!
//! eikon: `ExampleMinEval` borrows its evaluator, which cvc5 passes as a
//! pointer to an object that outlives it (the one caller makes both on its
//! stack), and `EmeEvalTds` borrows the sygus term database likewise. Trace
//! output is omitted, as in the safe build.

use crate::Assert;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_trie::NodeTrie;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::hash::HashSet;

/// Virtual evaluator class for Example Minimize Eval.
pub trait EmeEval {
    /// Evaluate n given substitution { args -> vals }.
    fn eval(&self, n: &TNode, args: &[Node], vals: &[Node]) -> Node;
}

/// Example Minimize Eval
///
/// This class is designed to evaluate a term on a set of substitutions
/// with a fixed domain.
///
/// Its key feature is that substitutions that are identical over the free
/// variables of the term are not recomputed. For example, say I wish to
/// evaluate x+5 on substitutions having the domain { x, y }. Then, for the
/// substitutions:
///  { x -> 0, y -> 1 }
///  { x -> 0, y -> 2 }
///  { x -> 0, y -> 3 }
///  { x -> 1, y -> 3 }
/// I would only compute the result of 0+5 once. On the other hand, evaluating
/// x+y for the above substitutions would require 4 evaluations.
///
/// To use this class, call initialize(n,vars) first and then
/// evaluate(subs_1) ... evaluate(subs_n) as desired. Details on these methods
/// can be found below.
pub struct ExampleMinEval<'a> {
    /// The node to evaluate
    d_evalNode: Node,
    /// The domain of substitutions
    d_vars: Vec<Node>,
    /// The indices in d_vars that occur free in n
    d_indices: Vec<usize>,
    /// The trie of results. This maps subs[d_indices[0]] ..
    /// subs[d_indices[j]] to the result of the evaluation. For the example at
    /// the top of this class, this trie would map (0) -> 5, (1) -> 6.
    d_trie: NodeTrie,
    /// Pointer to the evaluator object
    d_ece: &'a dyn EmeEval,
}

impl<'a> ExampleMinEval<'a> {
    /// Initialize this cache to evaluate n on substitutions with domain vars.
    /// Argument ece is the evaluator object.
    pub fn new(n: &Node, vars: &[Node], ece: &'a dyn EmeEval) -> Self {
        // eikon: cvc5 first checks that its member, made null, is null
        let d_evalNode = n.clone();
        let d_vars: Vec<Node> = vars.to_vec();
        // compute its free variables
        let mut fvs: HashSet<Node> = HashSet::default();
        expr::getFreeVariables(&TNode::from(n), &mut fvs);
        let mut d_indices: Vec<usize> = Vec::new();
        for (i, v) in vars.iter().enumerate() {
            if fvs.contains(v) {
                // will use this index
                d_indices.push(i);
            }
        }
        Self {
            d_evalNode,
            d_vars,
            d_indices,
            d_trie: NodeTrie::default(),
            d_ece: ece,
        }
    }

    /// Return the result of evaluating n * { vars -> subs } where vars is the
    /// set of variables passed to initialize above.
    pub fn evaluate(&mut self, subs: &[Node]) -> Node {
        Assert!(self.d_vars.len() == subs.len());
        if self.d_indices.len() == self.d_vars.len() {
            // no sharing is possible since all variables are relevant, just
            // evaluate
            return self
                .d_ece
                .eval(&TNode::from(&self.d_evalNode), &self.d_vars, subs);
        }
        // get the subsequence of subs that is relevant
        let relSubs: Vec<Node> = self.d_indices.iter().map(|&i| subs[i].clone()).collect();
        let mut res = self.d_trie.existsTerm(&relSubs);
        if res.isNull() {
            // not already cached, must evaluate
            res = self
                .d_ece
                .eval(&TNode::from(&self.d_evalNode), &self.d_vars, subs);
            // add to trie
            self.d_trie.addTerm(&res, &relSubs);
        }
        res
    }
}

/// An example cache evaluator based on the term database sygus utility
pub struct EmeEvalTds<'a> {
    /// Pointer to the sygus term database
    d_tds: &'a TermDbSygus,
    /// The sygus type of the node we will be evaluating
    d_tn: TypeNode,
}

impl<'a> EmeEvalTds<'a> {
    pub fn new(tds: &'a TermDbSygus, tn: &TypeNode) -> Self {
        Self {
            d_tds: tds,
            d_tn: tn.clone(),
        }
    }
}

impl EmeEval for EmeEvalTds<'_> {
    /// Evaluate n given substitution { args -> vals } using the term database
    /// sygus evaluateBuiltin function.
    fn eval(&self, n: &TNode, _args: &[Node], vals: &[Node]) -> Node {
        self.d_tds
            .evaluateBuiltin(&self.d_tn, &Node::from(n), vals, None)
    }
}
