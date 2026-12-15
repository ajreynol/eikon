//! Port of src/theory/quantifiers/ematching/pattern_term_selector.{h,cpp}.
//!
//! Utilities for selecting pattern terms
//!
//! Simplified, as safe mode fixes the options: `--purify-triggers` and
//! `--relational-triggers` are expert and false (cvc5 sets the first only
//! for `--int-wf-ind`, also expert), so the selector has no members for
//! them (`d_purifyTriggers`, `d_relTriggers`), `isUsable` does not accept
//! terms with an inversion variable, `getIsUsableEq` takes only equalities,
//! `isUsableEqTerms` only `f(x) ~ c`, and `getIsUsableTrigger` never solves a
//! relation for a variable. Left out: the custom constructor, which nothing
//! calls (docs/cvc5-changes.md, "Code that nothing reaches"), and
//! `getInversionVariable` and `getInversion`, which only purified triggers
//! use. Trace output is omitted.

use std::collections::BTreeMap;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::options::options::Options;
use crate::options::quantifiers_options::TriggerSelMode;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::quantifiers::ematching::trigger_term_info::TriggerTermInfo;
use crate::theory::quantifiers::quant_util::QuantPhaseReq;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::util::hash::HashSet;

/// Pattern term selector, which is responsible for constructing a pool of terms,
/// generally based on the body of a quantified formula, which is then used for
/// selecting triggers.
pub struct PatternTermSelector {
    /// The quantified formula this trigger is for.
    d_quant: Node,
    /// The trigger selection strategy
    d_tstrt: TriggerSelMode,
    /// The set of terms to exclude
    d_excluded: Vec<Node>,
    /// Whether we are filtering instances
    d_filterInst: bool,
}

impl PatternTermSelector {
    /// @param opts Reference to the options, which impacts pattern term selection
    /// @param q The quantified formula we are selecting pattern terms for
    /// @param tstrt the selection strategy (see options/quantifiers_mode.h),
    /// @param exc The set of terms we are excluding as pattern terms.
    /// @param filterInst when true, we discard terms that have instances
    /// in the pattern terms we are return, e.g. we do not return f(x) if we are
    /// also returning f(f(x)). This is default true since it helps in practice
    /// to filter trigger instances.
    pub fn new(
        _opts: &Options,
        q: &Node,
        tstrt: TriggerSelMode,
        exc: Option<&[Node]>,
        filterInst: Option<bool>,
    ) -> Self {
        Self {
            d_quant: q.clone(),
            d_tstrt: tstrt,
            d_excluded: exc.map(|e| e.to_vec()).unwrap_or_default(),
            d_filterInst: filterInst.unwrap_or(true),
        }
    }

    /// is subterm of trigger usable (helper function for isUsableTrigger)
    fn isUsable(&self, n: &Node, q: &Node) -> bool {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        loop {
            let cur = visit.pop().expect("a node to visit");
            if visited.insert(cur.clone()) && TermUtil::getInstConstAttr(&Node::from(&cur)) == *q {
                if TriggerTermInfo::isAtomicTrigger(&Node::from(&cur)) {
                    visit.extend(cur.begin().cloned());
                } else if cur.getKind() != Kind::INST_CONSTANT {
                    // eikon: --purify-triggers is false (see the header).
                    return false;
                }
            }
            if visit.is_empty() {
                break;
            }
        }
        true
    }

    /// returns an equality that is equivalent to the equality eq and
    /// is a usable trigger for q if one exists, otherwise returns Node::null().
    fn getIsUsableEq(&self, q: &Node, n: &Node) -> Node {
        Assert!(TriggerTermInfo::isRelationalTrigger(n));
        // if not relational triggers, we should only consider this if we are of the
        // form f(x) = c.
        //
        // eikon: --relational-triggers is false (see the header).
        if n.getKind() != Kind::EQUAL {
            return Node::null();
        }
        for i in 0..2 {
            if self.isUsableEqTerms(q, &Node::from(&n[i]), &Node::from(&n[1 - i])) {
                if i == 1
                    && n.getKind() == Kind::EQUAL
                    && !TermUtil::hasInstConstAttr(&Node::from(&n[0]))
                {
                    return n.getNodeManager().mkNode(Kind::EQUAL, (&n[1], &n[0]));
                } else {
                    return n.clone();
                }
            }
        }
        Node::null()
    }

    /// returns whether n1 == n2 is a usable (relational) trigger for q.
    fn isUsableEqTerms(&self, q: &Node, n1: &Node, n2: &Node) -> bool {
        if n1.getKind() == Kind::INST_CONSTANT {
            // eikon: only relational triggers, which --relational-triggers
            // enables, take x = c and x = y (see the header).
        } else if self.isUsableAtomicTrigger(n1, q) {
            // eikon: f(x) ~ y is only for relational triggers (see the header).
            if !TermUtil::hasInstConstAttr(n2) {
                // f(x) ~ c
                return true;
            }
        }
        false
    }

    /// get is usable trigger
    ///
    /// Return the associated node of n that is a usable trigger in quantified
    /// formula q. This may be different than n in several cases :
    /// (1) Polarity information is explicitly converted to equalities, e.g.
    ///      getIsUsableTrigger( (not (P x )), q ) may return (= (P x) false)
    /// (2) Relational triggers are put into solved form, e.g.
    ///      getIsUsableTrigger( (= (+ x a) 5), q ) may return (= x (- 5 a)).
    pub fn getIsUsableTrigger(&self, n: &Node, q: &Node) -> Node {
        let mut pol = true;
        let mut n = n.clone();
        if n.getKind() == Kind::NOT {
            pol = !pol;
            n = Node::from(&n[0]);
        }
        let nm = n.getNodeManager();
        if n.getKind() == Kind::INST_CONSTANT {
            return if pol {
                n
            } else {
                nm.mkNode(Kind::EQUAL, (&n, nm.mkConst(&true))).notNode()
            };
        } else if TriggerTermInfo::isRelationalTrigger(&n) {
            let mut rtr = self.getIsUsableEq(q, &n);
            if rtr.isNull() && n[0].getType(None).isRealOrInt() {
                // try to solve relation
                let mut m: BTreeMap<Node, Node> = BTreeMap::new();
                if ArithMSum::getMonomialSumLit(&n, &mut m) {
                    for first in m.keys() {
                        let mut trySolve = false;
                        if !first.isNull() {
                            if first.getKind() == Kind::INST_CONSTANT {
                                // eikon: --relational-triggers is false (see
                                // the header).
                                trySolve = false;
                            } else if self.isUsableTrigger(first, q) {
                                trySolve = true;
                            }
                        }
                        if trySolve {
                            let mut veq = Node::null();
                            if ArithMSum::isolate_literal(first, &m, &mut veq, n.getKind(), None)
                                != 0
                            {
                                rtr = self.getIsUsableEq(q, &veq);
                            }
                            // either all solves will succeed or all solves will fail
                            break;
                        }
                    }
                }
            }
            if !rtr.isNull() {
                let rtr2 = if pol { rtr } else { rtr.negate() };
                return rtr2;
            }
            return Node::null();
        }
        if self.isUsableAtomicTrigger(&n, q) {
            return if pol {
                n
            } else {
                nm.mkNode(Kind::EQUAL, (&n, nm.mkConst(&true))).notNode()
            };
        }
        Node::null()
    }

    /// Is n a usable atomic trigger?
    ///
    /// A usable atomic trigger is a term that is both a useable trigger and an
    /// atomic trigger.
    fn isUsableAtomicTrigger(&self, n: &Node, q: &Node) -> bool {
        TermUtil::getInstConstAttr(n) == *q
            && TriggerTermInfo::isAtomicTrigger(n)
            && self.isUsable(n, q)
    }

    /// Is n a usable trigger in quantified formula q?
    ///
    /// A usable trigger is one that is matchable and contains free variables only
    /// from q.
    fn isUsableTrigger(&self, n: &Node, q: &Node) -> bool {
        let nu = self.getIsUsableTrigger(n, q);
        !nu.isNull()
    }

    /// recursive helper function for collectPatTerms
    ///
    /// This collects the usable trigger terms in the subterm n of the body of
    /// quantified formula of this class.
    /// @param visited cache of the trigger terms collected for each visited node,
    /// @param tinfo cache of trigger term info for each visited node,
    /// @param tstrat the selection strategy (see options/quantifiers_mode.h)
    /// @param pol/hasPol the polarity of node n in q (see QuantPhaseReq
    /// theory/quantifiers/quant_util.h)
    /// @param epol/hasEPol the entailed polarity of node n in q (see
    /// QuantPhaseReq theory/quantifiers/quant_util.h)
    /// @param knowIsUsable whether we know that n is a usable trigger.
    ///
    /// We add the triggers we collected recursively in n into added.
    // store triggers in reqPol, indicating their polarity (if any) they must appear
    // to falsify the quantified formula
    #[allow(clippy::too_many_arguments)]
    fn collectTermsInternal(
        &self,
        n: &Node,
        visited: &mut BTreeMap<Node, Vec<Node>>,
        tinfo: &mut BTreeMap<Node, TriggerTermInfo>,
        tstrt: TriggerSelMode,
        added: &mut Vec<Node>,
        pol: bool,
        hasPol: bool,
        epol: bool,
        hasEPol: bool,
        knowIsUsable: Option<bool>,
    ) {
        let knowIsUsable = knowIsUsable.unwrap_or(false);
        if let Some(itv) = visited.get(n) {
            // already visited
            for t in itv {
                if !added.contains(t) {
                    added.push(t.clone());
                }
            }
            return;
        }
        visited.insert(n.clone(), Vec::new());
        let nk = n.getKind();
        if n.isClosure() || nk == Kind::INST_CONSTANT {
            // do not traverse beneath quantified formulas
            return;
        }
        let mut nu = Node::null();
        let mut nu_single = false;
        if knowIsUsable {
            nu = n.clone();
        } else if nk != Kind::NOT && !self.d_excluded.contains(n) {
            nu = self.getIsUsableTrigger(n, &self.d_quant);
            if !nu.isNull() && nu != *n {
                self.collectTermsInternal(
                    &nu,
                    visited,
                    tinfo,
                    tstrt,
                    added,
                    pol,
                    hasPol,
                    epol,
                    hasEPol,
                    Some(true),
                );
                // copy to n
                visited
                    .entry(n.clone())
                    .or_default()
                    .extend(added.iter().cloned());
                return;
            }
        }
        if !nu.isNull() {
            Assert!(nu == *n);
            Assert!(nu.getKind() != Kind::NOT);
            let mut reqEq = Node::null();
            if nu.getKind() == Kind::EQUAL
                && TriggerTermInfo::isAtomicTrigger(&Node::from(&nu[0]))
                && !TermUtil::hasInstConstAttr(&Node::from(&nu[1]))
            {
                if hasPol {
                    reqEq = Node::from(&nu[1]);
                }
                nu = Node::from(&nu[0]);
            }
            Assert!(reqEq.isNull() || !TermUtil::hasInstConstAttr(&reqEq));
            Assert!(self.isUsableTrigger(&nu, &self.d_quant));
            let ti = tinfo.entry(nu.clone()).or_default();
            ti.init(
                &self.d_quant,
                &nu,
                Some(if hasEPol {
                    if epol { 1 } else { -1 }
                } else {
                    0
                }),
                Some(&reqEq),
            );
            nu_single = ti.d_fv.len() == self.d_quant[0].getNumChildren();
        }
        let nrec = if nu.isNull() { n.clone() } else { nu.clone() };
        let mut added2: Vec<Node> = Vec::new();
        for i in 0..nrec.getNumChildren() {
            let mut newHasPol = false;
            let mut newPol = false;
            let mut newHasEPol = false;
            let mut newEPol = false;
            QuantPhaseReq::getPolarity(&nrec, i, hasPol, pol, &mut newHasPol, &mut newPol);
            QuantPhaseReq::getEntailPolarity(
                &nrec,
                i,
                hasEPol,
                epol,
                &mut newHasEPol,
                &mut newEPol,
            );
            self.collectTermsInternal(
                &Node::from(&nrec[i]),
                visited,
                tinfo,
                tstrt,
                &mut added2,
                newPol,
                newHasPol,
                newEPol,
                newHasEPol,
                None,
            );
        }
        // if this is not a usable trigger, don't worry about caching the results,
        // since triggers do not contain non-usable subterms
        if nu.isNull() {
            return;
        }
        let mut rm_nu = false;
        for a2 in &added2 {
            Assert!(*a2 != nu);
            // if child was not already removed
            if tinfo.contains_key(a2) {
                let nuWeight = tinfo[&nu].d_weight;
                let a2Weight = tinfo[a2].d_weight;
                if tstrt == TriggerSelMode::MAX
                    || (tstrt == TriggerSelMode::MIN_SINGLE_MAX && !nu_single)
                {
                    // discard all subterms
                    // do not remove if it has smaller weight
                    if nuWeight <= a2Weight {
                        visited.insert(a2.clone(), Vec::new());
                        tinfo.remove(a2);
                    }
                } else {
                    if tinfo[&nu].d_fv.len() == tinfo[a2].d_fv.len() && nuWeight >= a2Weight {
                        // discard if we added a subterm as a trigger with all
                        // variables that nu has
                        rm_nu = true;
                    }
                    if !added.contains(a2) {
                        added.push(a2.clone());
                    }
                }
            }
        }
        if rm_nu
            && (tstrt == TriggerSelMode::MIN
                || (tstrt == TriggerSelMode::MIN_SINGLE_ALL && nu_single))
        {
            tinfo.remove(&nu);
        } else if !added.contains(&nu) {
            added.push(nu.clone());
        }
        visited
            .entry(n.clone())
            .or_default()
            .extend(added.iter().cloned());
    }

    /// collect pattern terms
    ///
    /// This collects all terms that are eligible for triggers for the quantified
    /// formula of this class in term n and adds them to patTerms.
    ///
    /// @param n The node to collect pattern terms from
    /// @param patTerm The vector to add pattern terms to
    /// @param tinfo stores the result of the collection, mapping terms to the
    /// information they are associated with.
    pub fn collect(
        &self,
        n: &Node,
        patTerms: &mut Vec<Node>,
        tinfo: &mut BTreeMap<Node, TriggerTermInfo>,
    ) {
        self.collectInternal(n, patTerms, tinfo, self.d_tstrt, self.d_filterInst);
    }

    /// Helper for collect, with a fixed strategy for selection and filtering
    fn collectInternal(
        &self,
        n: &Node,
        patTerms: &mut Vec<Node>,
        tinfo: &mut BTreeMap<Node, TriggerTermInfo>,
        tstrt: TriggerSelMode,
        filterInst: bool,
    ) {
        let mut visited: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        if filterInst {
            // immediately do not consider any term t for which another term is an
            // instance of t
            let mut patTerms2: Vec<Node> = Vec::new();
            let mut tinfo2: BTreeMap<Node, TriggerTermInfo> = BTreeMap::new();
            self.collectInternal(n, &mut patTerms2, &mut tinfo2, TriggerSelMode::ALL, false);
            let mut temp: Vec<Node> = patTerms2.clone();
            self.filterInstances(&mut temp);
            if tstrt == TriggerSelMode::ALL {
                for t in &temp {
                    // copy information
                    let t2 = tinfo2.entry(t.clone()).or_default().clone();
                    let ti = tinfo.entry(t.clone()).or_default();
                    ti.d_fv.extend(t2.d_fv.iter().cloned());
                    ti.d_reqPol = t2.d_reqPol;
                    ti.d_reqPolEq = t2.d_reqPolEq.clone();
                    patTerms.push(t.clone());
                }
                return;
            }
            // do not consider terms that have instances
            for t in &patTerms2 {
                if !temp.contains(t) {
                    visited.insert(t.clone(), Vec::new());
                }
            }
        }
        let mut added: Vec<Node> = Vec::new();
        self.collectTermsInternal(
            n,
            &mut visited,
            tinfo,
            tstrt,
            &mut added,
            true,
            true,
            false,
            true,
            None,
        );
        for t in tinfo.keys() {
            patTerms.push(t.clone());
        }
    }

    /// is instance of
    ///
    /// We say a term t is an trigger instance of term s if
    /// (1) t = s * { x1 -> t1 ... xn -> tn }
    /// (2) { x1, ..., xn } are a subset of FV( t ).
    /// For example, f( g( h( x, x ) ) ) and f( g( x ) ) are instances of f( x ),
    /// but f( g( y ) ) and g( x ) are not instances of f( x ).
    ///
    /// When this method returns -1, n1 is an instance of n2,
    /// When this method returns 1, n1 is an instance of n2.
    ///
    /// The motivation for this method is to discard triggers s that are less
    /// restrictive (criteria (1)) and serve to bind the same variables (criteria
    /// (2)) as another trigger t. This often helps avoiding matching loops.
    ///
    /// Notice that n1 and n2 are in instantiation constant form.
    fn isInstanceOf(&self, n1: &Node, n2: &Node, fv1: &HashSet<Node>, fv2: &HashSet<Node>) -> i32 {
        Assert!(n1 != n2);
        let mut status: i32 = 0;
        let mut subs_vars: HashSet<TNode> = HashSet::default();
        let mut visited: HashSet<(TNode, TNode)> = HashSet::default();
        let mut visit: Vec<(TNode, TNode)> = vec![(TNode::from(n1), TNode::from(n2))];
        loop {
            let cur = visit.pop().expect("a pair to visit");
            if visited.insert(cur.clone()) {
                let (cur1, cur2) = cur.clone();
                Assert!(cur1 != cur2);
                // recurse if they have the same operator
                if cur1.hasOperator()
                    && cur2.hasOperator()
                    && cur1.getNumChildren() == cur2.getNumChildren()
                    && cur1.getOperator() == cur2.getOperator()
                    && cur1.getOperator().getKind() != Kind::INST_CONSTANT
                {
                    visit.push(cur.clone());
                    for i in 0..cur1.getNumChildren() {
                        if cur1[i] != cur2[i] {
                            visit.push((cur1[i].clone(), cur2[i].clone()));
                        } else if cur1[i].getKind() == Kind::INST_CONSTANT {
                            if subs_vars.contains(&cur1[i]) {
                                return 0;
                            }
                            // the variable must map to itself in the substitution
                            subs_vars.insert(cur1[i].clone());
                        }
                    }
                } else {
                    let mut success = false;
                    // check if we are in a unifiable instance case
                    // must be only this case
                    for r in 0..2 {
                        if status == 0 || ((status == 1) == (r == 0)) {
                            let curi = if r == 0 { &cur1 } else { &cur2 };
                            if curi.getKind() == Kind::INST_CONSTANT && !subs_vars.contains(curi) {
                                let curj = if r == 0 { &cur2 } else { &cur1 };
                                // RHS must be a simple trigger
                                if TriggerTermInfo::getTriggerWeight(&Node::from(curj)) == 0 {
                                    // must occur in the free variables in the other
                                    let free_vars = if r == 0 { fv2 } else { fv1 };
                                    if free_vars.contains(&Node::from(curi)) {
                                        status = if r == 0 { 1 } else { -1 };
                                        subs_vars.insert(curi.clone());
                                        success = true;
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    if !success {
                        return 0;
                    }
                }
            }
            if visit.is_empty() {
                break;
            }
        }
        status
    }

    /// filter all nodes that have instances
    ///
    /// This is used during collectModelInfo to filter certain trigger terms,
    /// stored in nodes. This updates nodes so that no pairs of distinct nodes
    /// (i,j) is such that i is a trigger instance of j or vice versa (see below).
    fn filterInstances(&self, nodes: &mut Vec<Node>) {
        let mut fvs: Vec<HashSet<Node>> = Vec::new();
        for n in nodes.iter() {
            let mut fv: HashSet<Node> = HashSet::default();
            expr::getSubtermsKind(Kind::INST_CONSTANT, &TNode::from(n), &mut fv, None);
            fvs.push(fv);
        }
        let mut active: Vec<bool> = vec![true; nodes.len()];
        for i in 0..nodes.len() {
            if !active[i] {
                continue;
            }
            for j in (i + 1)..nodes.len() {
                if !active[j] {
                    continue;
                }
                let result = self.isInstanceOf(&nodes[i], &nodes[j], &fvs[i], &fvs[j]);
                if result == 1 {
                    active[i] = false;
                    break;
                } else if result == -1 {
                    active[j] = false;
                }
            }
        }
        let temp: Vec<Node> = nodes
            .iter()
            .zip(active.iter())
            .filter(|(_, a)| **a)
            .map(|(n, _)| n.clone())
            .collect();
        *nodes = temp;
    }

    /// get all variables that E-matching can instantiate from a subterm n in
    /// quantified formula q.
    ///
    /// This returns the union of all free variables in usable triggers that are
    /// subterms of n.
    pub fn getTriggerVariables(opts: &Options, n: &Node, q: &Node, tvars: &mut Vec<Node>) {
        let pts = PatternTermSelector::new(opts, q, TriggerSelMode::ALL, None, None);
        let mut patTerms: Vec<Node> = Vec::new();
        let mut tinfo: BTreeMap<Node, TriggerTermInfo> = BTreeMap::new();
        // collect all patterns from n
        pts.collect(n, &mut patTerms, &mut tinfo);
        // collect all variables from all patterns in patTerms, add to tvars
        for pat in &patTerms {
            TermUtil::computeInstConstContainsForQuant(q, pat, tvars);
        }
    }
}
