//! Port of src/expr/nary_match_trie.{h,cpp}.
//!
//! Implements a match trie for n-ary terms, also known as a discrimination
//! tree.
//!
//! Trace output (`Trace("match-debug")`) is not ported.

use std::collections::BTreeMap;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::match_trie::NotifyMatch;
use crate::expr::nary_term_util::{isListVar, narySubstitute};
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;

/// A trie used for matching n-ary terms. We use the null node as a terminator
/// when adding terms to this trie to signify the end of n-ary symbols.
///
/// For example:
/// Adding the terms (or a b c), (or a b), (or a a) would create this index:
///
/// OR
///   a
///     a
///       null -> (or a a)
///     b
///       c
///         null -> (or a b c)
///       null -> (or a b)
#[derive(Default, Clone)]
pub struct NaryMatchTrie {
    /// The children of this node in the trie. Terms t are indexed by a
    /// depth-first (right to left) traversal on its subterms, where the
    /// top-symbol of t is indexed by:
    /// - operator, if t has an operator, or
    /// - t, if t does not have an operator
    ///
    /// Additionally we use "null" to mark the end of applications of n-ary
    /// symbols.
    d_children: BTreeMap<Node, NaryMatchTrie>,
    /// The set of variables in the domain of d_children
    d_vars: Vec<Node>,
    /// The data of this node in the trie
    d_data: Node,
}

struct NaryMatchFrame<'a> {
    /// Symbols to match
    d_syms: Vec<Node>,
    /// The match trie
    d_trie: &'a NaryMatchTrie,
    /// The index we are considering, 0 = operator, n>0 = variable # (n-1)
    d_index: usize,
    /// List length considering
    d_variant: usize,
    /// Whether we just bound a variable
    d_boundVar: bool,
}

impl<'a> NaryMatchFrame<'a> {
    fn new(syms: Vec<Node>, t: &'a NaryMatchTrie) -> Self {
        NaryMatchFrame {
            d_syms: syms,
            d_trie: t,
            d_index: 0,
            d_variant: 0,
            d_boundVar: false,
        }
    }
}

impl NaryMatchTrie {
    /// Get matches
    ///
    /// This calls ntm->notify( n, s, vars, subs ) for each term s stored in this
    /// trie that is matchable with n where s = n * { vars -> subs } for some
    /// vars, subs, where * has list semantics for substitution (see
    /// listSubstitute in expr/nary_term_util.h).
    ///
    /// This function returns false if one of these calls to notify
    /// returns false.
    pub fn getMatches(&self, n: &Node, ntm: &mut dyn NotifyMatch) -> bool {
        let nm = n.getNodeManager();
        let mut vars: Vec<Node> = Vec::new();
        let mut subs: Vec<Node> = Vec::new();
        let mut smap: BTreeMap<Node, Node> = BTreeMap::new();

        let mut visit: Vec<NaryMatchFrame<'_>> = vec![NaryMatchFrame::new(vec![n.clone()], self)];

        while !visit.is_empty() {
            let ci = visit.len() - 1;
            // currently, copy the symbols from previous frame TODO: improve?
            let mut syms = visit[ci].d_syms.clone();
            let mt = visit[ci].d_trie;
            if syms.is_empty() {
                // if we matched, there must be a data member at this node
                Assert!(!mt.d_data.isNull());
                // notify match?
                Assert!(*n == narySubstitute(&mt.d_data, &vars, &subs));
                if !ntm.notify(n.clone(), mt.d_data.clone(), &mut vars, &mut subs) {
                    return false;
                }
                visit.pop();
                continue;
            }

            // clean up if we previously bound a variable
            if visit[ci].d_boundVar {
                Assert!(!vars.is_empty());
                Assert!(smap.contains_key(vars.last().unwrap()));
                smap.remove(vars.last().unwrap());
                vars.pop();
                subs.pop();
                visit[ci].d_boundVar = false;
            }

            if visit[ci].d_index == 0 {
                visit[ci].d_index += 1;
                // finished matching variables, try to match the operator
                let next = syms.last().unwrap().clone();
                let op = if !next.isNull() && next.hasOperator() {
                    next.getOperator()
                } else {
                    next.clone()
                };
                if let Some(itc) = mt.d_children.get(&op) {
                    syms.pop();
                    // push the children + null termination marker, in reverse order
                    if NodeManager::isNAryKind(next.getKind()) {
                        syms.push(Node::null());
                    }
                    if next.hasOperator() {
                        syms.extend(next.rbegin().map(Node::from));
                    }
                    // new frame
                    visit.push(NaryMatchFrame::new(syms, itc));
                }
            } else if visit[ci].d_index <= mt.d_vars.len() {
                // try to match the next (variable, length)
                let mut var;
                let mut next;
                loop {
                    var = mt.d_vars[visit[ci].d_index - 1].clone();
                    Assert!(mt.d_children.contains_key(&var));
                    let mut currChildren: Vec<Node> = Vec::new();
                    next = Node::null();
                    if isListVar(&TNode::from(&var)) {
                        // get the length of the list we want to consider
                        let l = visit[ci].d_variant;
                        visit[ci].d_variant += 1;
                        // match with l, or increment d_index otherwise
                        let mut foundChildren = true;
                        // We are in a state where the children of an n-ary child
                        // have been pused to syms. We try to extract l children here. If
                        // we encounter the null symbol, then we do not have sufficient
                        // children to match for this variant and fail.
                        for _ in 0..l {
                            Assert!(!syms.is_empty());
                            let s = syms.last().unwrap().clone();
                            // we currently reject the term if it does not have the same
                            // type as the list variable. This rejects certain corner cases of
                            // arithmetic operators which are permissive for subtyping.
                            // For example, if x is a list variable of type Real, y is a list
                            // variable of type Real, then (+ x y) does *not* match
                            // (+ 1.0 2 1.5), despite { x -> (+ 1.0 2), y -> 1.5 } being
                            // a well-typed match.
                            if s.isNull() || !s.getType(None).isComparableTo(&var.getType(None)) {
                                foundChildren = false;
                                break;
                            }
                            currChildren.push(s);
                            syms.pop();
                        }
                        if foundChildren {
                            // we are matching the next list
                            next = nm.mkNode(Kind::SEXPR, &currChildren);
                        } else {
                            // otherwise, we have run out of variants, go to next variable
                            visit[ci].d_index += 1;
                            visit[ci].d_variant = 0;
                        }
                    } else {
                        next = syms.last().unwrap().clone();
                        visit[ci].d_index += 1;
                        // we could be at the end of an n-ary operator, in which case we
                        // do not match
                        if !next.isNull() {
                            currChildren.push(next.clone());
                            syms.pop();
                            // check types in the (non-list) case
                            if !var.getType(None).isComparableTo(&next.getType(None)) {
                                next = Node::null();
                            }
                        }
                    }
                    if !next.isNull() {
                        // check if it is already bound, do the binding if necessary
                        if let Some(its) = smap.get(&var) {
                            if *its != next {
                                // failed to match
                                next = Node::null();
                            }
                            // otherwise, successfully matched, nothing to do
                        } else {
                            // add to binding
                            vars.push(var.clone());
                            subs.push(next.clone());
                            smap.insert(var.clone(), next.clone());
                            visit[ci].d_boundVar = true;
                        }
                    }
                    if next.isNull() {
                        // if we failed, revert changes to syms
                        syms.extend(currChildren.into_iter().rev());
                    }
                    if !(next.isNull() && visit[ci].d_index <= mt.d_vars.len()) {
                        break;
                    }
                }
                if next.isNull() {
                    // we are out of variables to match, finished with this frame
                    visit.pop();
                    continue;
                }
                let itc = mt.d_children.get(&var);
                Assert!(itc.is_some());
                visit.push(NaryMatchFrame::new(syms, itc.unwrap()));
            } else {
                // no variables to match, we are done
                visit.pop();
            }
        }
        true
    }

    /// Adds node n to this trie
    pub fn addTerm(&mut self, n: &Node) {
        Assert!(!n.isNull());
        let mut visit: Vec<Node> = vec![n.clone()];
        let mut curr: &mut NaryMatchTrie = self;
        while let Some(cn) = visit.pop() {
            if cn.isNull() {
                curr = curr.d_children.entry(cn).or_default();
            } else if cn.hasOperator() {
                curr = curr.d_children.entry(cn.getOperator()).or_default();
                // add null terminator if an n-ary kind
                if NodeManager::isNAryKind(cn.getKind()) {
                    visit.push(Node::null());
                }
                // note children are processed left to right
                visit.extend(cn.rbegin().map(Node::from));
            } else {
                if cn.isVar() && !curr.d_vars.contains(&cn) {
                    curr.d_vars.push(cn.clone());
                }
                curr = curr.d_children.entry(cn).or_default();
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

    /// debug print
    pub fn debugPrint(&self) -> String {
        let mut ss = String::new();
        let mut visit: Vec<(&NaryMatchTrie, usize, Node)> = vec![(self, 0, Node::null())];
        loop {
            let (mt, indent, n) = visit.pop().unwrap();
            for _ in 0..indent {
                ss.push_str("  ");
            }
            if indent == 0 {
                ss.push('.');
            } else {
                ss.push_str(&n.toString());
            }
            ss.push_str(if !n.isNull() && isListVar(&TNode::from(&n)) {
                " [*]"
            } else {
                ""
            });
            ss.push('\n');
            for (k, c) in &mt.d_children {
                visit.push((c, indent + 1, k.clone()));
            }
            if visit.is_empty() {
                break;
            }
        }
        ss
    }
}
