//! Port of src/theory/strings/regexp_eval.{h,cpp}.
//!
//! Evaluator for regular expression membership.
//!
//! eikon: cvc5's states point to one another, in cycles, and a vector of
//! `shared_ptr` owns them. Here the vector owns the states and a state is
//! its index in it (docs/porting.md, "Where Rust forces a difference"), so
//! the methods that follow edges take the vector. The accepting state, a
//! local of `evaluate` in cvc5, is the vector's first.

use std::collections::BTreeMap;

use super::theory_strings_utils::utils;
use crate::expr::node::{Node, TNode};
use crate::util::hash::HashSet;
use crate::util::string::String;
use crate::{Assert, Kind, Unreachable};

/// An NFA state.
///
/// Edges can be annotated with constant characters, re.allchar or re.range
/// regular expressions.
///
/// Regular expressions can be compiled to an NFA via construct. Evaluation
/// is computed via addToNext and processNextChar.
#[derive(Default)]
struct NfaState {
    /// Edges from this state. Maps constant characters, re.allchar or re.range
    /// to the list of children connected via an edge with that label.
    d_children: BTreeMap<Node, Vec<usize>>,
    /// Current dangling pointers
    d_arrows: Vec<(usize, Node)>,
}

impl NfaState {
    /// Returns the NFA for regular expression r, connects the dangling arrows
    /// to the given accept state.
    fn construct(r: &TNode, accept: usize, scache: &mut Vec<NfaState>) -> usize {
        let rs = Self::constructInternal(r, scache);
        Self::connectTo(scache, rs, accept);
        rs
    }

    /// Adds this state and all children connected by null to next.
    fn addToNext(scache: &[NfaState], this: usize, next: &mut HashSet<usize>) {
        // have property that all child states are also added to next if this
        // state has been added to next
        if !next.insert(this) {
            return;
        }
        if let Some(cs) = scache[this].d_children.get(&Node::null()) {
            for &cs in cs {
                Self::addToNext(scache, cs, next);
            }
        }
    }

    /// Processes the next input character nextChar from this state. Adds all
    /// next states to process to the next set.
    fn processNextChar(scache: &[NfaState], this: usize, nextChar: u32, next: &mut HashSet<usize>) {
        for (r, states) in &scache[this].d_children {
            if r.isNull() {
                continue;
            }
            let accepts = match r.getKind() {
                Kind::CONST_STRING => {
                    Assert!(r.getConst::<String>().size() == 1);
                    nextChar == r.getConst::<String>().front()
                }
                Kind::REGEXP_RANGE => {
                    let a = r[0].getConst::<String>().front();
                    let b = r[1].getConst::<String>().front();
                    a <= nextChar && nextChar <= b
                }
                Kind::REGEXP_ALLCHAR => true,
                _ => Unreachable!("Unknown NFA edge {:?}", r),
            };
            if accepts {
                for &cs in states {
                    Self::addToNext(scache, cs, next);
                }
            }
        }
    }

    /// Returns the (partial) NFA for regular expression r, whose dangling arrows
    /// are in d_arrows of the returned NfaState.
    fn constructInternal(r: &TNode, scache: &mut Vec<NfaState>) -> usize {
        let k = r.getKind();
        // Concatenation does not introduce a new state, instead returns the
        // state of the first child.
        if k == Kind::REGEXP_CONCAT {
            let first = Self::constructInternal(&r[0], scache);
            let mut curr = first;
            for rc in r.begin().skip(1) {
                let rcs = Self::constructInternal(rc, scache);
                // connect previous to next
                Self::connectTo(scache, curr, rcs);
                // update current
                curr = rcs;
            }
            // should have had 2+ arguments
            Assert!(curr != first);
            // copy arrows from last to first
            scache[first].d_arrows = std::mem::take(&mut scache[curr].d_arrows);
            return first;
        }
        // Otherwise allocate a state.
        let s = Self::allocateState(scache);
        match k {
            Kind::STRING_TO_REGEXP => {
                Assert!(r[0].isConst());
                let str = r[0].getConst::<String>();
                if str.size() == 0 {
                    // The regular expression is a no-op.
                    scache[s].d_arrows.push((s, Node::null()));
                } else {
                    // this constructs N states in concatenation, where N is the length of
                    // the string, each connected via single characters
                    let vec = str.getVec();
                    let mut curr = s;
                    let nm = r.getNodeManager();
                    for (i, &c) in vec.iter().enumerate() {
                        let nextChar = nm.mkConst(&String::new(vec![c]));
                        if i + 1 == vec.len() {
                            // the last edge is the dangling pointer of the first
                            scache[s].d_arrows.push((curr, nextChar));
                        } else {
                            let next = Self::allocateState(scache);
                            scache[curr]
                                .d_children
                                .entry(nextChar)
                                .or_default()
                                .push(next);
                            curr = next;
                        }
                    }
                }
            }
            Kind::REGEXP_ALLCHAR | Kind::REGEXP_RANGE => {
                scache[s].d_arrows.push((s, Node::from(r)));
            }
            Kind::REGEXP_UNION => {
                // connect to all children via null, take union of arrows
                for rc in r {
                    let rcs = Self::constructInternal(rc, scache);
                    let rcsarrows = std::mem::take(&mut scache[rcs].d_arrows);
                    let s = &mut scache[s];
                    s.d_children.entry(Node::null()).or_default().push(rcs);
                    s.d_arrows.extend(rcsarrows);
                }
            }
            Kind::REGEXP_STAR => {
                let body = Self::constructInternal(&r[0], scache);
                scache[s]
                    .d_children
                    .entry(Node::null())
                    .or_default()
                    .push(body);
                // body loops back to this state
                Self::connectTo(scache, body, s);
                // skip moves on
                scache[s].d_arrows.push((s, Node::null()));
            }
            _ => Unreachable!("Unknown regular expression {:?}", r),
        }
        s
    }

    /// Connect dangling arrows of this to state s and clear
    fn connectTo(scache: &mut [NfaState], this: usize, s: usize) {
        for (from, label) in std::mem::take(&mut scache[this].d_arrows) {
            scache[from].d_children.entry(label).or_default().push(s);
        }
    }

    /// Allocate state, add to cache (for memory management)
    fn allocateState(scache: &mut Vec<NfaState>) -> usize {
        scache.push(NfaState::default());
        scache.len() - 1
    }
}

/// Evaluation of regular expressions via compilation to NFA. This class
/// handles only a class of regular expressions that do not contain
/// intersections or complements.
///
/// For details, see <https://swtch.com/~rsc/regexp/regexp1.html>.
pub struct RegExpEval;

impl RegExpEval {
    /// Checks whether it is possible to evaluate regular expression r via
    /// a simple compilation to NFA. This is the case if r contains only
    /// re.*, re.++, re.union, re.allchar, and constant re.range and str.to_re.
    pub fn canEvaluate(r: &TNode) -> bool {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![r.clone()];
        while let Some(cur) = visit.pop() {
            // if not already visited
            if visited.insert(cur.clone()) {
                match cur.getKind() {
                    Kind::STRING_TO_REGEXP => {
                        if !cur[0].isConst() {
                            return false;
                        }
                    }
                    Kind::REGEXP_RANGE => {
                        if !utils::isCharacterRange(&cur) {
                            return false;
                        }
                    }
                    Kind::REGEXP_ALLCHAR => (),
                    Kind::REGEXP_UNION | Kind::REGEXP_CONCAT | Kind::REGEXP_STAR => {
                        visit.extend(cur.begin().cloned());
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    /// Return true if string s is in r, where r can be evaluated via compilation
    /// to NFA.
    ///
    /// This constructs an NFA for r whose states are roughly equivalent to the
    /// number of subterms of r. It evaluates whether s is in r, which is a
    /// linear scan through s while tracking the (set of) states in the NFA.
    ///
    /// Note that the NFA construction is not cached. Moreover, for this reason we
    /// do not compile the NFA to a DFA, which would lead to faster evaluation if
    /// testing many strings in the same regular expression.
    pub fn evaluate(s: &String, r: &TNode) -> bool {
        // no intersection, complement, and r must be constant.
        Assert!(Self::canEvaluate(r));
        let mut scache: Vec<NfaState> = Vec::new();
        let accept = NfaState::allocateState(&mut scache);
        let rs = NfaState::construct(r, accept, &mut scache);
        let result = Self::evaluateInternal(s, &scache, rs, accept);
        // libc++ destroys the vector from the back, which frees the states'
        // labels in that order (docs/porting.md, "Order of destruction").
        while scache.pop().is_some() {}
        result
    }

    /// eikon: the scan of `evaluate`, apart so that the states are destroyed
    /// in one place whichever way it returns.
    fn evaluateInternal(s: &String, scache: &[NfaState], rs: usize, accept: usize) -> bool {
        let mut curr: HashSet<usize> = HashSet::default();
        NfaState::addToNext(scache, rs, &mut curr);
        for &c in s.getVec() {
            let mut next: HashSet<usize> = HashSet::default();
            for &cs in &curr {
                NfaState::processNextChar(scache, cs, c, &mut next);
            }
            // if there are no more states, we are done
            if next.is_empty() {
                return false;
            }
            curr = next;
        }
        curr.contains(&accept)
    }
}
