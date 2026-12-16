//! Port of src/expr/match_trie.{h,cpp}.
//!
//! Implements a match trie, also known as a discrimination tree.
//!
//! eikon: `getMatches` walks the trie as cvc5's does, with a stack of the
//! trie nodes it is in, and inserts an empty map of children for an operator
//! that the trie does not index (cvc5's `curr->d_children[op].find(nchild)`),
//! so that the trie keeps that operator, as cvc5's does. A trie node on the
//! stack is the path of keys that leads to it from the root, since Rust does
//! not let the stack hold pointers into the trie while it inserts. Trace
//! output (`Trace("match-debug")`) is not ported.

use std::collections::BTreeMap;

use crate::expr::node::Node;
use crate::{Assert, CVC5_EQUAL};

/// A virtual class for notifications regarding matches.
pub trait NotifyMatch {
    /// A notification that s is equal to n * { vars -> subs }. This function
    /// should return false if we do not wish to be notified of further matches.
    fn notify(&mut self, s: Node, n: Node, vars: &mut Vec<Node>, subs: &mut Vec<Node>) -> bool;
}

/// A trie (discrimination tree) storing a set of terms S, that can be used to
/// query, for a given term t, all terms s from S that are matchable with t,
/// that is s*sigma = t for some substitution sigma.
#[derive(Default)]
pub struct MatchTrie {
    /// The children of this node in the trie. Terms t are indexed by a
    /// depth-first (right to left) traversal on its subterms, where the
    /// top-symbol of t is indexed by:
    /// - (operator, #children) if t has an operator, or
    /// - (t, 0) if t does not have an operator.
    d_children: BTreeMap<Node, BTreeMap<usize, MatchTrie>>,
    /// The set of variables in the domain of d_children
    d_vars: Vec<Node>,
    /// The data of this node in the trie
    d_data: Node,
}

impl MatchTrie {
    /// Get matches
    ///
    /// This calls ntm->notify( n, s, vars, subs ) for each term s stored in this
    /// trie that is matchable with n where s = n * { vars -> subs } for some
    /// vars, subs. This function returns false if one of these calls to notify
    /// returns false.
    pub fn getMatches(&mut self, n: &Node, ntm: &mut dyn NotifyMatch) -> bool {
        let mut vars: Vec<Node> = Vec::new();
        let mut subs: Vec<Node> = Vec::new();
        let mut smap: BTreeMap<Node, Node> = BTreeMap::new();

        let mut visit: Vec<Vec<Node>> = Vec::new();
        // eikon: the path from this trie to each trie of cvc5's visit_trie
        let mut visit_trie: Vec<Vec<(Node, usize)>> = Vec::new();
        let mut visit_var_index: Vec<i32> = Vec::new();
        let mut visit_bound_var: Vec<bool> = Vec::new();

        visit.push(vec![n.clone()]);
        visit_trie.push(Vec::new());
        visit_var_index.push(-1);
        visit_bound_var.push(false);
        while !visit.is_empty() {
            let mut cvisit = visit.last().expect("not empty").clone();
            let currPath = visit_trie.last().expect("not empty").clone();
            if cvisit.is_empty() {
                let d_data = self.at(&currPath).d_data.clone();
                Assert!(*n == d_data.substitute_iter(&vars, &subs, None));
                if !ntm.notify(n.clone(), d_data, &mut vars, &mut subs) {
                    return false;
                }
                visit.pop();
                visit_trie.pop();
                visit_var_index.pop();
                visit_bound_var.pop();
            } else {
                let cn = cvisit.last().expect("not empty").clone();
                let index = visit.len() - 1;
                let vindex = visit_var_index[index];
                if vindex == -1 {
                    if !cn.isVar() {
                        let op = if cn.hasOperator() {
                            cn.getOperator()
                        } else {
                            cn.clone()
                        };
                        let nchild = if cn.hasOperator() {
                            cn.getNumChildren()
                        } else {
                            0
                        };
                        let found = self
                            .at(&currPath)
                            .d_children
                            .entry(op.clone())
                            .or_default()
                            .contains_key(&nchild);
                        if found {
                            // recurse on the operator or self
                            cvisit.pop();
                            if cn.hasOperator() {
                                for cnc in &cn {
                                    cvisit.push(Node::from(cnc));
                                }
                            }
                            visit.push(cvisit);
                            let mut path = currPath;
                            path.push((op, nchild));
                            visit_trie.push(path);
                            visit_var_index.push(-1);
                            visit_bound_var.push(false);
                        }
                    }
                    visit_var_index[index] += 1;
                } else {
                    // clean up if we previously bound a variable
                    if visit_bound_var[index] {
                        Assert!(!vars.is_empty());
                        smap.remove(vars.last().expect("not empty"));
                        vars.pop();
                        subs.pop();
                        visit_bound_var[index] = false;
                    }

                    let curr = self.at(&currPath);
                    if vindex == curr.d_vars.len() as i32 {
                        // finished
                        visit.pop();
                        visit_trie.pop();
                        visit_var_index.pop();
                        visit_bound_var.pop();
                    } else {
                        Assert!(vindex < curr.d_vars.len() as i32);
                        // recurse on variable?
                        let var = curr.d_vars[vindex as usize].clone();
                        let mut recurse = true;
                        // check if it is already bound
                        if let Some(its) = smap.get(&var) {
                            if *its != cn {
                                recurse = false;
                            }
                        } else if !CVC5_EQUAL!(var.getType(None), cn.getType(None)) {
                            recurse = false;
                        } else {
                            vars.push(var.clone());
                            subs.push(cn.clone());
                            smap.insert(var.clone(), cn.clone());
                            visit_bound_var[index] = true;
                        }
                        if recurse {
                            cvisit.pop();
                            visit.push(cvisit);
                            let mut path = currPath;
                            path.push((var, 0));
                            visit_trie.push(path);
                            visit_var_index.push(-1);
                            visit_bound_var.push(false);
                        }
                        visit_var_index[index] += 1;
                    }
                }
            }
        }
        true
    }

    /// Adds node n to this trie
    pub fn addTerm(&mut self, n: &Node) {
        Assert!(!n.isNull());
        let mut visit: Vec<Node> = vec![n.clone()];
        let mut curr: &mut MatchTrie = self;
        while let Some(cn) = visit.pop() {
            if cn.hasOperator() {
                curr = curr
                    .d_children
                    .entry(cn.getOperator())
                    .or_default()
                    .entry(cn.getNumChildren())
                    .or_default();
                for cnc in &cn {
                    visit.push(Node::from(cnc));
                }
            } else {
                if cn.isVar() && !curr.d_vars.contains(&cn) {
                    curr.d_vars.push(cn.clone());
                }
                curr = curr.d_children.entry(cn).or_default().entry(0).or_default();
            }
        }
        curr.d_data = n.clone();
    }

    /// Clear this trie
    pub fn clear(&mut self) {
        self.d_children.clear();
        self.d_vars.clear();
        self.d_data = Node::null();
    }

    /// eikon: the trie at the end of `path`, which the walk of `getMatches`
    /// has entered.
    fn at(&mut self, path: &[(Node, usize)]) -> &mut MatchTrie {
        let mut curr: &mut MatchTrie = self;
        for (k, nchild) in path {
            curr = curr
                .d_children
                .get_mut(k)
                .and_then(|m| m.get_mut(nchild))
                .expect("a child the walk entered");
        }
        curr
    }
}
