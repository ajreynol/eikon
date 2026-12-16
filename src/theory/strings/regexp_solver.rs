//! Port of src/theory/strings/regexp_solver.{h,cpp}.
//!
//! Regular expression solver for the theory of strings.
//!
//! The solver state, inference manager, core solver and extended function
//! solver, which cvc5 holds by reference, are `Weak`s; the statistics are
//! shared. The asserted memberships are behind a `RefCell`, which is read
//! from a copy while inferences are sent.
//!
//! What safe mode cannot reach is left out (docs/porting.md, "Safe mode
//! decides the scope"). The options below are expert and nothing sets them,
//! so they keep their defaults:
//! - `--re-inter-mode` is `none`, so `checkEqcIntersect` returns at once, and
//!   it is left out with its call in `checkInclusions`, along with
//!   `RegExpOpr::intersect`.
//! - `--strings-re-posc-eager` is off, so `checkMembershipsEager` returns at
//!   once: it is left out, with its strategy step `CHECK_MEMBERSHIP_EAGER`.
//! - `--strings-re-derive-conf` is off, so `deriveRegExp` always answers
//!   false: it is left out, with `getHeadConst`, which only it calls, and
//!   `checkPDerivative` does nothing when the string is not equal to the empty
//!   string.
//!
//! `d_emptyRegexp`, which only the intersection read, and `d_true`, which
//! nothing reads, are left out, and so is the tracing.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::smt::logic_exception::LogicException;
use crate::theory::ext_theory::ExtReducedId;
use crate::theory::incomplete_id::IncompleteId;
use crate::theory::inference_id::InferenceId;
use crate::theory::strings::core_solver::CoreSolver;
use crate::theory::strings::extf_solver::ExtfSolver;
use crate::theory::strings::inference_manager::InferenceManager;
use crate::theory::strings::regexp_operation::RegExpOpr;
use crate::theory::strings::sequences_stats::SequencesStatistics;
use crate::theory::strings::solver_state::SolverState;
use crate::theory::strings::term_registry::TermRegistry;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory::Effort;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::theory::theory_state::TheoryState;
use crate::{Assert, Kind, throw};

pub struct RegExpSolver {
    base: EnvObj,
    // Constants
    d_emptyString: Node,
    d_false: Node,
    /// The solver state of the parent theory solver
    d_state: Weak<SolverState>,
    /// the output channel of the parent of this object
    d_im: Weak<InferenceManager>,
    /// reference to the core solver, used for certain queries
    d_csolver: Weak<CoreSolver>,
    /// reference to the extended function solver of the parent
    d_esolver: Weak<ExtfSolver>,
    /// Reference to the statistics for the theory of strings/sequences
    d_statistics: Rc<SequencesStatistics>,
    /// regular expression operation module
    d_regexp_opr: RegExpOpr,
    /// Asserted memberships, cached during a full effort check
    d_assertedMems: RefCell<BTreeMap<Node, Vec<Node>>>,
}

impl RegExpSolver {
    pub fn new(
        env: &Rc<Env>,
        s: &Weak<SolverState>,
        im: &Weak<InferenceManager>,
        tr: &TermRegistry,
        cs: &Weak<CoreSolver>,
        es: &Weak<ExtfSolver>,
        stats: &Rc<SequencesStatistics>,
    ) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let d_emptyString = Word::mkEmptyWord(&nm.stringType());
        let d_false = nm.mkConst(&false);
        Self {
            d_regexp_opr: RegExpOpr::new(env, tr.getSkolemCache()),
            base,
            d_emptyString,
            d_false,
            d_state: s.clone(),
            d_im: im.clone(),
            d_csolver: cs.clone(),
            d_esolver: es.clone(),
            d_statistics: stats.clone(),
            d_assertedMems: RefCell::new(BTreeMap::new()),
        }
    }

    /// Compute asserted terms of kind k, store in map from representatives
    /// to the asserted terms in its equivalence class.
    fn computeAssertions(&self, k: Kind) -> BTreeMap<Node, Vec<Node>> {
        let state = self.d_state.get();
        let mut assertions: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        // add the memberships
        let xts = self.d_esolver.get().getActive(k);
        // maps representatives to regular expression memberships in that class
        for n in &xts {
            Assert!(n.getKind() == k);
            let mut r = Node::from(&state.getRepresentative(n));
            if r.isConst() {
                let pol = *r.getConst::<bool>();
                r = Node::from(&state.getRepresentative(&n[0]));
                assertions
                    .entry(r)
                    .or_default()
                    .push(if pol { n.clone() } else { n.negate() });
            }
        }
        assertions
    }

    /// Compute asserted memberships, store in d_assertedMems
    fn computeAssertedMemberships(&self) {
        let mems = self.computeAssertions(Kind::STRING_IN_REGEXP);
        *self.d_assertedMems.borrow_mut() = mems;
    }

    /// Check memberships, which is an inference schema for regular
    /// expressions.
    ///
    /// This checks the satisfiability of all regular expression memberships
    /// at the current effort e. It may send lemmas or facts on the output
    /// channel, or set the state to conflict.
    pub fn checkMemberships(&self, e: Effort) {
        // compute the memberships
        self.computeAssertedMemberships();
        // check for regular expression inclusion
        self.checkInclusions(e);
        if self.d_state.get().isInConflict() {
            return;
        }
        if e == Effort::EFFORT_FULL {
            // check for evaluations and inferences based on derivatives
            self.checkEvaluations();
            if self.d_state.get().isInConflict() {
                return;
            }
        }
        self.checkUnfold(e);
    }

    /// Check regular expression memberships that require inclusion or
    /// intersection.
    fn checkInclusions(&self, e: Effort) {
        // Check for conflict and chances to mark memberships inactive based on
        // regular expression and intersection.
        let assertedMems = self.d_assertedMems.borrow().clone();
        for mems in assertedMems.values() {
            // copy the vector because it is modified in the call below
            let mut mems2 = mems.clone();
            if self.base.options().borrow().strings().stringRegexpInclusion
                && !self.checkEqcInclusion(e, &mut mems2)
            {
                // conflict discovered, return
                return;
            }
            // eikon: cvc5 checks checkEqcIntersect here at full effort, which
            // does nothing, as --re-inter-mode is none (see the header).
        }
    }

    /// Return true if we should process regular expression unfoldings with
    /// the given polarity at the given effort.
    fn shouldUnfold(&self, e: Effort, pol: bool) -> bool {
        // Check positive, then negative memberships. If we are doing
        // model-based reductions, we process positive ones at FULL effort, and
        // negative ones at LAST_CALL effort.
        if self
            .base
            .options()
            .borrow()
            .strings()
            .stringModelBasedReduction
        {
            if pol {
                return e == Effort::EFFORT_FULL;
            }
            return e == Effort::EFFORT_LAST_CALL;
        }
        // Otherwise we don't make the distinction
        true
    }

    /// Check unfold, which unfolds regular expression memberships based on
    /// the effort level.
    fn checkUnfold(&self, e: Effort) {
        let esolver = self.d_esolver.get();
        // get all memberships
        let mut allMems: BTreeMap<Node, Node> = BTreeMap::new();
        for (rep, mems) in self.d_assertedMems.borrow().iter() {
            for m in mems {
                allMems.insert(m.clone(), rep.clone());
            }
        }
        // representatives of strings that are the LHS of positive memberships
        // that we unfolded
        let mut repUnfold: HashSet<Node> = HashSet::new();
        for eval in 0..2 {
            // skip if we should not unfold
            let checkPol = eval == 0;
            if !self.shouldUnfold(e, checkPol) {
                continue;
            }
            for (assertion, rep) in &allMems {
                let polarity = assertion.getKind() != Kind::NOT;
                if polarity != checkPol {
                    continue;
                }
                // check regular expression membership
                if esolver.isReduced(assertion) {
                    continue;
                }
                let atom = if polarity {
                    assertion.clone()
                } else {
                    Node::from(&assertion[0])
                };
                Assert!(atom == self.base.rewrite(&atom));
                if e == Effort::EFFORT_LAST_CALL && !esolver.isActiveInModel(&atom) {
                    continue;
                }
                if !checkPol && repUnfold.contains(rep) {
                    // do not unfold negative memberships of strings that have
                    // new positive unfoldings. For example:
                    //   x in ("A")* ^ NOT x in ("B")*
                    // We unfold x = "A" ++ x' only. The intution here is that
                    // positive unfoldings lead to stronger constraints
                    // (equalities are stronger than disequalities), and are
                    // easier to check.
                    continue;
                }
                if !polarity && !self.base.options().borrow().strings().stringExp {
                    throw!(LogicException::new(
                        "Strings Incomplete (due to Negative Membership) by default, \
                         try --strings-exp option."
                    ));
                }
                // check if the term is atomic
                // if so, do simple unrolling
                if self.doUnfold(assertion) && checkPol {
                    // Remember that we have unfolded a membership for x
                    // notice that we only do this here, after we have
                    // definitely added a lemma.
                    repUnfold.insert(rep.clone());
                }
            }
            if self.d_state.get().isInConflict() {
                break;
            }
        }
    }

    /// Unfold the regular expression membership assertion. Return true if
    /// we sent a lemma.
    fn doUnfold(&self, assertion: &Node) -> bool {
        let im = self.d_im.get();
        let mut ret = false;
        let polarity = assertion.getKind() != Kind::NOT;
        let atom = if polarity {
            assertion.clone()
        } else {
            Node::from(&assertion[0])
        };
        Assert!(atom.getKind() == Kind::STRING_IN_REGEXP);
        let conc = self.d_regexp_opr.simplify(&atom, polarity);
        // if simplifying successfully generated a lemma
        if !conc.isNull() {
            let iexp = vec![assertion.clone()];
            let noExplain = vec![assertion.clone()];
            Assert!(atom.getKind() == Kind::STRING_IN_REGEXP);
            if polarity {
                self.d_statistics
                    .d_regexpUnfoldingsPos
                    .add(atom[1].getKind());
            } else {
                self.d_statistics
                    .d_regexpUnfoldingsNeg
                    .add(atom[1].getKind());
            }
            let inf = if polarity {
                InferenceId::STRINGS_RE_UNFOLD_POS
            } else {
                InferenceId::STRINGS_RE_UNFOLD_NEG
            };
            // in very rare cases, we may find out that the unfolding lemma
            // for a membership is equivalent to true, in spite of the RE
            // not being rewritten to true.
            ret = im.sendInference_noExplain(&iexp, &noExplain, &conc, inf, None, None);
            self.d_esolver.get().markReduced(assertion);
        } else {
            // otherwise we are incomplete
            im.setModelUnsound(IncompleteId::STRINGS_REGEXP_NO_SIMPLIFY);
        }
        ret
    }

    /// Check memberships in equivalence class for regular expression
    /// inclusion.
    ///
    /// This method returns false if it discovered a conflict for this set of
    /// assertions, and true otherwise. It discovers a conflict e.g. if mems
    /// contains str.in.re(xi, Ri) and ~str.in.re(xj, Rj) and Rj includes Ri.
    ///
    /// @param e The effort we are checking
    /// @param mems Vector of memberships of the form: (~)str.in.re(x1, R1)
    ///             ... (~)str.in.re(xn, Rn) where x1 = ... = xn in the
    ///             current context. The function removes elements from this
    ///             vector that were marked as reduced.
    /// @return False if a conflict was detected, true otherwise
    fn checkEqcInclusion(&self, e: Effort, mems: &mut Vec<Node>) -> bool {
        let im = self.d_im.get();
        let mut remove: HashSet<Node> = HashSet::new();

        for m1 in mems.iter() {
            let m1Neg = m1.getKind() == Kind::NOT;
            let m1Lit = if m1Neg {
                Node::from(&m1[0])
            } else {
                m1.clone()
            };

            if remove.contains(m1) {
                // Skip memberships marked for removal
                continue;
            }

            for m2 in mems.iter() {
                if m1 == m2 {
                    continue;
                }

                let m2Neg = m2.getKind() == Kind::NOT;
                let m2Lit = if m2Neg {
                    Node::from(&m2[0])
                } else {
                    m2.clone()
                };

                if m1Neg == m2Neg {
                    // Check whether the RE in membership m1 contains the one
                    // in m2, if so then m1 can be marked reduced if positive
                    // polarity, m2 if negative polarity.
                    // Notice that we do not do this if the non-reduced
                    // membership has already been unfolded, since memberships
                    // may reduce to other memberships that are included in
                    // the original, thus making the justification for the
                    // reduction cyclic.  For example, to reduce:
                    //  (not (str.in_re x (re.++ (re.* R1) R2)))
                    // We may rely on justifying this by the fact that
                    // (writing x[i:j] for substring) either:
                    //  (not (str.in_re x[:0] (re.* R1)))
                    //  (not (str.in_re x[0:] R2))
                    // The first is trivially satisfied, the second is
                    // equivalent to
                    //  (not (str.in_re x R2))
                    // where R2 is included in (re.++ (re.* R1) R2)). However,
                    // we cannot mark the latter as reduced.
                    // For the same reason, we only do this at efforts where
                    // memberships of this polarity are unfolded. Otherwise,
                    // the basis may be unfolded at a *later* effort, at which
                    // point the membership we marked inactive here is no
                    // longer considered, and the cyclic justification above
                    // would go unnoticed. Note that marking inactive at the
                    // effort where we unfold is safe, since d_assertedMems
                    // was computed prior to this method and hence the
                    // membership is still unfolded in this call.
                    let pol = !m1Neg;
                    let basisUnfolded = self.d_esolver.get().isReduced(if m1Neg { m1 } else { m2 });
                    if !basisUnfolded
                        && self.shouldUnfold(e, pol)
                        // Both regular expression memberships have positive
                        // polarity
                        && self.d_regexp_opr.regExpIncludes(
                            &Node::from(&m1Lit[1]),
                            &Node::from(&m2Lit[1]),
                        )
                    {
                        if m1Neg {
                            // ~str.in.re(x, R1) includes ~str.in.re(x, R2) --->
                            //   mark ~str.in.re(x, R2) as inactive
                            im.markInactive(&m2Lit, ExtReducedId::STRINGS_REGEXP_INCLUDE_NEG, None);
                            remove.insert(m2.clone());
                        } else {
                            // str.in.re(x, R1) includes str.in.re(x, R2) --->
                            //   mark str.in.re(x, R1) as inactive
                            im.markInactive(&m1Lit, ExtReducedId::STRINGS_REGEXP_INCLUDE, None);
                            remove.insert(m1.clone());

                            // We don't need to process m1 anymore
                            break;
                        }
                    }
                } else {
                    let pos = if m1Neg { &m2Lit } else { &m1Lit };
                    let neg = if m1Neg { &m1Lit } else { &m2Lit };
                    if self
                        .d_regexp_opr
                        .regExpIncludes(&Node::from(&neg[1]), &Node::from(&pos[1]))
                    {
                        // We have a conflict because we have a case where
                        // str.in.re(x, R1) and ~str.in.re(x, R2) but R2
                        // includes R1, so there is no possible value for x
                        // that satisfies both memberships.
                        let mut vec_nodes: Vec<Node> = vec![pos.clone(), neg.negate()];

                        if pos[0] != neg[0] {
                            vec_nodes.push(Node::from(&pos[0]).eqNode(&neg[0]));
                        }

                        let conc = Node::null();
                        im.sendInference(
                            &vec_nodes,
                            &conc,
                            InferenceId::STRINGS_RE_INTER_INCLUDE,
                            Some(false),
                            Some(true),
                        );
                        return false;
                    }
                }
            }
        }

        mems.retain(|n| !remove.contains(n));

        true
    }

    /// Check partial derivative
    ///
    /// Returns false if a lemma pertaining to checking the partial
    /// derivative of x in r was added. In this case, addedLemma is updated to
    /// true.
    ///
    /// The argument atom is the assertion that explains x in r, which is the
    /// normalized form of atom that may be modified using a substitution
    /// whose explanation is nf_exp.
    fn checkPDerivative(&self, x: &Node, r: &Node, atom: &Node, nf_exp: &[Node]) -> bool {
        let im = self.d_im.get();
        if self.d_state.get().areEqual(x, &self.d_emptyString) {
            let mut exp = Node::null();
            match self.d_regexp_opr.delta(&TNode::from(r), &mut exp) {
                0 => {
                    let noExplain = vec![atom.clone(), x.eqNode(&self.d_emptyString)];
                    let mut iexp = nf_exp.to_vec();
                    iexp.extend(noExplain.iter().cloned());
                    im.sendInference_noExplain(
                        &iexp,
                        &noExplain,
                        &exp,
                        InferenceId::STRINGS_RE_DELTA,
                        None,
                        None,
                    );
                    im.markInactive(atom, ExtReducedId::STRINGS_REGEXP_PDERIVATIVE, None);
                    return false;
                }
                1 => {
                    im.markInactive(atom, ExtReducedId::STRINGS_REGEXP_PDERIVATIVE, None);
                }
                2 => {
                    let mut noExplain = vec![atom.clone()];
                    if *x != self.d_emptyString {
                        noExplain.push(x.eqNode(&self.d_emptyString));
                    }
                    let mut iexp = nf_exp.to_vec();
                    iexp.extend(noExplain.iter().cloned());
                    im.sendInference_noExplain(
                        &iexp,
                        &noExplain,
                        &self.d_false,
                        InferenceId::STRINGS_RE_DELTA_CONF,
                        None,
                        None,
                    );
                    return false;
                }
                _ => {
                    // Impossible
                }
            }
        }
        // eikon: otherwise cvc5 calls deriveRegExp, which does nothing, as
        // --strings-re-derive-conf is off (see the header).
        true
    }

    /// Get normal symbolic regular expression: substitutes the normal forms
    /// of the strings in r, adding their explanations to nf_exp.
    fn getNormalSymRegExp(&self, r: &Node, nf_exp: &mut Vec<Node>) -> Node {
        let mut ret = r.clone();
        match r.getKind() {
            Kind::REGEXP_NONE | Kind::REGEXP_ALLCHAR | Kind::REGEXP_RANGE => {}
            Kind::STRING_TO_REGEXP => {
                if !r[0].isConst() {
                    let r0 = Node::from(&r[0]);
                    let tmp = self.d_csolver.get().getNormalString(&r0, nf_exp);
                    if tmp != r0 {
                        ret = self.base.nodeManager().mkNode(Kind::STRING_TO_REGEXP, &tmp);
                    }
                }
            }
            Kind::REGEXP_CONCAT
            | Kind::REGEXP_UNION
            | Kind::REGEXP_INTER
            | Kind::REGEXP_STAR
            | Kind::REGEXP_COMPLEMENT => {
                let mut vec_nodes: Vec<Node> = Vec::new();
                for cr in r.begin() {
                    vec_nodes.push(self.getNormalSymRegExp(&Node::from(cr), nf_exp));
                }
                ret = self
                    .base
                    .rewrite(&self.base.nodeManager().mkNode(r.getKind(), &vec_nodes));
            }
            _ => {
                Assert!(!utils::isRegExpKind(r.getKind()));
            }
        }
        ret
    }

    /// Check evaluations: uses the normal forms of the strings in the
    /// memberships to evaluate them, or to check partial derivatives.
    fn checkEvaluations(&self) {
        let nm = self.base.nodeManager();
        let assertedMems = self.d_assertedMems.borrow().clone();
        for (rep, mems) in &assertedMems {
            for assertion in mems {
                let polarity = assertion.getKind() != Kind::NOT;
                let atom = if polarity {
                    assertion.clone()
                } else {
                    Node::from(&assertion[0])
                };
                Assert!(atom == self.base.rewrite(&atom));
                let x = Node::from(&atom[0]);
                let mut r = Node::from(&atom[1]);
                Assert!(*rep == Node::from(&self.d_state.get().getRepresentative(&x)));
                // The following code takes normal forms into account for the
                // purposes of simplifying a regular expression membership x
                // in R. For example, if x = "A" in the current context, then
                // we may be interested in reasoning about ( x in R ) * { x ->
                // "A" }. Say we update the membership to nx in R', then:
                // - nfexp => ( x in R ) <=> nx in R'
                // - rnfexp => R = R'
                // We use these explanations below as assumptions on
                // inferences when appropriate. Notice that for inferring
                // conflicts and tautologies, we use the normal form of x
                // always. This is because we always want to discover
                // conflicts/tautologies whenever possible.
                // For inferences based on regular expression unfolding, we do
                // not use the normal form of x. The reason is that it is
                // better to unfold regular expression memberships in a
                // context-indepedent manner, that is, not taking into account
                // the current normal form of x, since this ensures these
                // lemmas are still relevant after backtracking.
                let mut nfexp: Vec<Node> = Vec::new();
                let mut rnfexp: Vec<Node> = Vec::new();
                // The normal form of x is stored in nx, while x is left
                // unchanged.
                let mut nx = x.clone();
                if !x.isConst() {
                    nx = self.d_csolver.get().getNormalString(&x, &mut nfexp);
                }
                // If r is not a constant regular expression, we update it
                // based on normal forms, which may concretize its variables.
                if !self.d_regexp_opr.checkConstRegExp(&r) {
                    r = self.getNormalSymRegExp(&r, &mut rnfexp);
                    nfexp.extend(rnfexp.iter().cloned());

                    // We rewrite the membership nx IN r.
                    let tmp = self
                        .base
                        .rewrite(&nm.mkNode(Kind::STRING_IN_REGEXP, (&nx, &r)));
                    if tmp.isConst() {
                        if *tmp.getConst::<bool>() == polarity {
                            // it is satisfied in this SAT context
                            self.d_im.get().markInactive(
                                &atom,
                                ExtReducedId::STRINGS_REGEXP_RE_SYM_NF,
                                None,
                            );
                            continue;
                        } else {
                            // we have a conflict
                            let mut iexp = nfexp.clone();
                            let noExplain = vec![assertion.clone()];
                            iexp.push(assertion.clone());
                            let conc = Node::null();
                            self.d_im.get().sendInference_noExplain(
                                &iexp,
                                &noExplain,
                                &conc,
                                InferenceId::STRINGS_RE_NF_CONFLICT,
                                None,
                                None,
                            );
                            break;
                        }
                    }
                    // if we are still not a constant regex, do not compute
                    // partial derivative below.
                    if !self.d_regexp_opr.checkConstRegExp(&r) {
                        continue;
                    }
                }
                // check partial derivate if it became constant
                if polarity {
                    self.checkPDerivative(&x, &r, &atom, &rnfexp);
                }
            }
        }
    }
}
