//! Port of src/theory/subs_minimize.{h,cpp}.
//!
//! Substitution minimization.
//!
//! eikon: `findInternal`'s map of values and set of relevant variables are
//! `std::unordered_map` and `std::unordered_set` in cvc5, which it iterates
//! to list the required variables; they iterate here in their own order
//! (docs/porting.md, "Hash tables iterate in their own order"), which
//! changes the order of the variables listed, not which. Trace output is
//! omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::bv::theory_bv_utils::utils as bv_utils;
use crate::theory::strings::word::Word;
use crate::util::hash::{HashMap, HashSet};
use crate::util::rational::Rational;

/// SubstitutionMinimize
///
/// This class is used for finding a minimal substitution under which an
/// evaluation holds.
pub struct SubstitutionMinimize {
    base: EnvObj,
}

/// The conjuncts of `n`: its children if it is a conjunction, otherwise
/// itself.
fn getConjuncts(n: &Node, conj: &mut Vec<Node>) {
    if n.getKind() == Kind::AND {
        for nc in n.begin() {
            conj.push(Node::from(nc));
        }
    } else {
        conj.push(n.clone());
    }
}

impl SubstitutionMinimize {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }

    /// find
    ///
    /// If t { vars -> subs } rewrites to target, this method returns true, and
    /// vars[i_1], ..., vars[i_n] are added to reqVars, such that i_1, ..., i_n
    /// are distinct, and t { vars[i_1] -> subs[i_1], ..., vars[i_n] ->
    /// subs[i_n] } rewrites to target.
    ///
    /// If t { vars -> subs } does not rewrite to target, this method returns
    /// false.
    pub fn find(
        &self,
        t: &Node,
        target: &Node,
        vars: &[Node],
        subs: &[Node],
        reqVars: &mut Vec<Node>,
    ) -> bool {
        self.findInternal(t, target, vars, subs, reqVars)
    }

    /// find with implied
    ///
    /// This method should be called on a formula t.
    ///
    /// If t { vars -> subs } rewrites to true, this method returns true,
    /// vars[i_1], ..., vars[i_n] are added to reqVars, and
    /// vars[i_{n+1}], ..., vars[i_{n+m}] are added to impliedVars such that
    /// i_1...i_{n+m} are distinct, i_{n+1} < ... < i_{n+m}, and:
    ///
    /// (1) t { vars[i_1]->subs[i_1], ..., vars[i_{n+k}]->subs[i_{n+k}] }
    /// implies vars[i_{n+k+1}] = subs[i_{n+k+1}] for k = 0, ..., m-1.
    ///
    /// (2) t { vars[i_1] -> subs[i_1], ..., vars[i_{n+m}] -> subs[i_{n+m}] }
    /// rewrites to true.
    ///
    /// For example, given (x>0 ^ x = y ^ y = z){ x -> 1, y -> 1, z -> 1, w ->
    /// 0 }, this method may add { x } to reqVars, and { y, z } to impliedVars.
    ///
    /// Notice that the order of variables in vars matters. By the semantics
    /// above, variables that appear earlier in the variable list vars are
    /// more likely to appear in reqVars, whereas those later in the vars are
    /// more likely to appear in impliedVars.
    pub fn findWithImplied(
        &self,
        t: &Node,
        vars: &[Node],
        subs: &[Node],
        reqVars: &mut Vec<Node>,
        impliedVars: &mut Vec<Node>,
    ) -> bool {
        let nm = self.base.nodeManager();
        let truen = nm.mkConst(&true);
        if !self.findInternal(t, &truen, vars, subs, reqVars) {
            return false;
        }
        if reqVars.is_empty() {
            return true;
        }

        // map from conjuncts of t to whether they may be used to show an
        // implied var
        let mut tconj: Vec<Node> = Vec::new();
        getConjuncts(t, &mut tconj);
        // map from conjuncts to their free symbols
        let mut tcFv: BTreeMap<Node, HashSet<Node>> = BTreeMap::new();

        let mut reqSubs: Vec<Node> = Vec::new();
        let mut reqVarToIndex: BTreeMap<Node, usize> = BTreeMap::new();
        for v in reqVars.iter() {
            reqVarToIndex.insert(v.clone(), reqSubs.len());
            let pos = vars.iter().position(|x| x == v);
            Assert!(pos.is_some());
            reqSubs.push(subs[pos.unwrap_or_default()].clone());
        }
        let mut finalReqVars: Vec<Node> = Vec::new();
        for v in vars {
            let Some(&vindex) = reqVarToIndex.get(v) else {
                // not a required variable, nothing to do
                continue;
            };
            let prev = reqSubs[vindex].clone();
            // make identity substitution
            reqSubs[vindex] = v.clone();
            let mut madeImplied = false;
            // it is a required variable, can we make an implied variable?
            for tc in &tconj {
                // ensure we've computed its free symbols
                let fv = tcFv.entry(tc.clone()).or_insert_with(|| {
                    let mut syms = HashSet::default();
                    expr::getSymbols(&TNode::from(tc), &mut syms);
                    syms
                });
                // only have a chance if contains v
                if !fv.contains(v) {
                    continue;
                }
                // try the current substitution
                let tcs = tc.substitute_iter(&reqVars[..], &reqSubs, None);
                let tcsr = self.base.rewrite(&TNode::from(&tcs));
                let mut tcsrConj: Vec<Node> = Vec::new();
                getConjuncts(&tcsr, &mut tcsrConj);
                for tcc in &tcsrConj {
                    if tcc.getKind() == Kind::EQUAL {
                        for r in 0..2 {
                            if tcc[r] == *v {
                                let res = Node::from(&tcc[1 - r]);
                                if res.isConst() {
                                    Assert!(res == prev);
                                    madeImplied = true;
                                    break;
                                }
                            }
                        }
                    }
                    if madeImplied {
                        break;
                    }
                }
                if madeImplied {
                    break;
                }
            }
            if !madeImplied {
                // revert the substitution
                reqSubs[vindex] = prev;
                finalReqVars.push(v.clone());
            } else {
                impliedVars.push(v.clone());
            }
        }
        reqVars.clear();
        reqVars.extend(finalReqVars);

        true
    }

    /// Common helper function for the above functions.
    fn findInternal(
        &self,
        n: &Node,
        target: &Node,
        vars: &[Node],
        subs: &[Node],
        reqVars: &mut Vec<Node>,
    ) -> bool {
        let nm = self.base.nodeManager();
        // the value of each subterm in n under the substitution
        let mut value: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            match value.get(&cur) {
                None => {
                    if cur.isVar() {
                        match vars.iter().position(|v| *v == cur) {
                            None => {
                                value.insert(cur.clone(), Node::from(&cur));
                            }
                            Some(pos) => {
                                value.insert(cur.clone(), subs[pos].clone());
                            }
                        }
                    } else {
                        value.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        if cur.getKind() == Kind::APPLY_UF {
                            visit.push(TNode::from(&cur.getOperator()));
                        }
                        visit.extend(cur.begin().cloned());
                    }
                }
                Some(v) if v.isNull() => {
                    let mut ret = Node::from(&cur);
                    if cur.getNumChildren() > 0 {
                        let mut nb: Vec<Node> = Vec::new();
                        let mut children: Vec<Node> = Vec::new();
                        if cur.getMetaKind() == metakind::PARAMETERIZED {
                            if cur.getKind() == Kind::APPLY_UF {
                                children.push(cur.getOperator());
                            } else {
                                nb.push(cur.getOperator());
                            }
                        }
                        children.extend(cur.begin().map(Node::from));
                        for cn in &children {
                            let it = value.get(&TNode::from(cn));
                            Assert!(it.is_some());
                            let cv = it.cloned().unwrap_or_default();
                            Assert!(!cv.isNull());
                            nb.push(cv);
                        }
                        ret = nm.mkNode(cur.getKind(), &nb);
                        ret = self.base.rewrite(&TNode::from(&ret));
                    }
                    value.insert(cur.clone(), ret);
                }
                Some(_) => {}
            }
        }
        let nt = TNode::from(n);
        Assert!(value.get(&nt).is_some_and(|v| !v.isNull()));

        if value[&nt] != *target {
            // depends on all variables
            for v in value.keys() {
                if v.isVar() {
                    reqVars.push(Node::from(v));
                }
            }
            return false;
        }

        // only variables that occur in assertions are relevant
        let mut rlvFv: HashSet<Node> = HashSet::default();

        visit.push(nt.clone());
        let mut visited: HashSet<TNode> = HashSet::default();
        while let Some(cur) = visit.pop() {
            if visited.contains(&cur) {
                continue;
            }
            visited.insert(cur.clone());
            let cval = value.get(&cur).cloned().unwrap_or_default();
            if cval == cur {
                // if its value is the same as current, there is nothing to do
            } else if cur.isVar() {
                // must include
                rlvFv.insert(Node::from(&cur));
            } else if cur.getKind() == Kind::ITE {
                // only recurse on relevant branch
                let bval = value.get(&cur[0]).cloned().unwrap_or_default();
                if !bval.isNull() && bval.isConst() {
                    let cindex = if *bval.getConst::<bool>() { 1 } else { 2 };
                    visit.push(cur[0].clone());
                    visit.push(cur[cindex].clone());
                    continue;
                }
                // otherwise, we handle it normally below
            }
            if cur.getNumChildren() > 0 {
                let ck = cur.getKind();
                let mut alreadyJustified = false;

                // if the operator is an apply uf, check its value
                if cur.getKind() == Kind::APPLY_UF {
                    let op = cur.getOperator();
                    let it = value.get(&TNode::from(&op));
                    Assert!(it.is_some());
                    let vop = it.cloned().unwrap_or_default();
                    if vop.getKind() == Kind::LAMBDA {
                        visit.push(TNode::from(&op));
                        // do iterative partial evaluation on the body of the
                        // lambda
                        let mut curr = Node::from(&vop[1]);
                        for i in 0..cur.getNumChildren() {
                            let it = value.get(&cur[i]);
                            Assert!(it.is_some());
                            let ival = it.cloned().unwrap_or_default();
                            let scurr = curr.substitute(&vop[0][i], &TNode::from(&ival), None);
                            // if the valuation of the i^th argument changes the
                            // interpretation of the body of the lambda, then
                            // the i^th argument is relevant to the
                            // substitution. Hence, we add i to visit, and
                            // update curr below.
                            if scurr != curr {
                                curr = self.base.rewrite(&TNode::from(&scurr));
                                visit.push(cur[i].clone());
                            }
                        }
                        alreadyJustified = true;
                    }
                }
                if !alreadyJustified {
                    // a subset of the arguments of cur that fully justify the
                    // evaluation
                    let mut justifyArgs: Vec<usize> = Vec::new();
                    if cur.getNumChildren() > 1 {
                        for i in 0..cur.getNumChildren() {
                            let cn = &cur[i];
                            let it = value.get(cn);
                            Assert!(it.is_some_and(|v| !v.isNull()));
                            let cv = it.cloned().unwrap_or_default();
                            if self.isSingularArg(&cv, ck, i) {
                                // have we seen this argument already? if so,
                                // we are done
                                if visited.contains(cn) {
                                    alreadyJustified = true;
                                    break;
                                }
                                justifyArgs.push(i);
                            }
                        }
                    }
                    // we need to recurse on at most one child
                    if !alreadyJustified && !justifyArgs.is_empty() {
                        let sindex = justifyArgs[0];
                        // could choose a best index, for now, we just take
                        // the first
                        visit.push(cur[sindex].clone());
                        alreadyJustified = true;
                    }
                }
                if !alreadyJustified {
                    // must recurse on all arguments, including operator
                    if cur.getKind() == Kind::APPLY_UF {
                        visit.push(TNode::from(&cur.getOperator()));
                    }
                    for cn in cur.begin() {
                        visit.push(cn.clone());
                    }
                }
            }
        }

        for v in &rlvFv {
            Assert!(vars.contains(v));
            reqVars.push(v.clone());
        }

        true
    }

    /// is singular arg
    ///
    /// Returns true if
    ///   <k>( ... t_{arg-1}, n, t_{arg+1}...) = c
    /// always holds for some constant c.
    fn isSingularArg(&self, n: &Node, k: Kind, arg: usize) -> bool {
        // Notice that this function is hardcoded. We could compute this
        // function in a theory-independent way using partial evaluation.
        // However, we prefer performance to generality here.

        // TODO: a variant of this code is implemented in quantifiers::TermUtil.
        // These implementations should be merged (see #1216).
        if !n.isConst() {
            return false;
        }
        if k == Kind::AND {
            return !*n.getConst::<bool>();
        } else if k == Kind::OR {
            return *n.getConst::<bool>();
        } else if k == Kind::IMPLIES {
            return arg == if *n.getConst::<bool>() { 1 } else { 0 };
        }
        if (k == Kind::MULT
            || (arg == 0
                && (k == Kind::DIVISION_TOTAL
                    || k == Kind::INTS_DIVISION_TOTAL
                    || k == Kind::INTS_MODULUS_TOTAL))
            || (arg == 2 && k == Kind::STRING_SUBSTR))
            // zero
            && n.getConst::<Rational>().sgn() == 0
        {
            return true;
        }
        if (k == Kind::BITVECTOR_AND
            || k == Kind::BITVECTOR_MULT
            || k == Kind::BITVECTOR_UDIV
            || k == Kind::BITVECTOR_UREM
            || (arg == 0
                && (k == Kind::BITVECTOR_SHL
                    || k == Kind::BITVECTOR_LSHR
                    || k == Kind::BITVECTOR_ASHR)))
            && bv_utils::isZero(&TNode::from(n))
        {
            return true;
        }
        // bit-vector ones
        if k == Kind::BITVECTOR_OR && bv_utils::isOnes(&TNode::from(n)) {
            return true;
        }

        // empty string
        if ((arg == 1 && k == Kind::STRING_CONTAINS) || (arg == 0 && k == Kind::STRING_SUBSTR))
            && Word::getLength(&TNode::from(n)) == 0
        {
            return true;
        }
        // negative integer
        if ((arg != 0 && k == Kind::STRING_SUBSTR) || (arg == 2 && k == Kind::STRING_INDEXOF))
            && n.getConst::<Rational>().sgn() < 0
        {
            return true;
        }
        false
    }
}
