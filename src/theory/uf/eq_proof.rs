//! Port of src/theory/uf/eq_proof.{h,cpp}.
//!
//! debug_print, which only traces use, is left out, as are the traces.

use std::rc::Rc;

use super::equality_engine_types::MergeReasonType::{self, *};
use crate::expr::metakind::metakind;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite::ASSUME_ONLY;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_id::TrustId;
use crate::util::hash::{HashMap, HashSet};
use crate::{AlwaysAssert, Assert, Kind, Node, NodeManager, ProofRule, Unreachable};

/// An equality engine proof. Its steps are over curried terms, and
/// intermediate steps may have null conclusions.
#[derive(Clone, Debug)]
pub struct EqProof {
    /// The proof rule for concluding d_node
    pub d_id: MergeReasonType,
    /// The conclusion of this EqProof
    pub d_node: Node,
    /// The proofs of the premises for deriving d_node with d_id
    pub d_children: Vec<Rc<EqProof>>,
}

impl EqProof {
    /// Removes the reflexive equalities from premises.
    fn cleanReflPremises(&self, premises: &mut Vec<Node>) {
        let mut newPremises = Vec::new();
        let size = premises.len();
        for premise in premises.iter() {
            if premise[0] == premise[1] {
                continue;
            }
            newPremises.push(premise.clone());
        }
        if newPremises.len() != size {
            premises.clear();
            premises.extend(newPremises);
        }
    }

    /// Expands a transitivity step one of whose premises is a disequality
    /// (= (= t1 t2) false), and finishes the proof of conclusion. Returns
    /// whether it did.
    fn expandTransitivityForDisequalities(
        &self,
        mut conclusion: Node,
        premises: &mut Vec<Node>,
        p: &CDProof,
        assumptions: &mut HashSet<Node>,
    ) -> bool {
        // Check premises to see if any of the form (= (= t1 t2) false), modulo
        // symmetry
        let size = premises.len();
        // termPos is, in (= (= t1 t2) false) or (= false (= t1 t2)), the
        // position of the equality. When the i-th premise has that form,
        // offending = i
        let mut termPos = 2;
        let mut offending = size;
        for (i, premise) in premises.iter().enumerate() {
            Assert!(premise.getKind() == Kind::EQUAL);
            for j in 0..2 {
                if premise[j].getKind() == Kind::CONST_BOOLEAN
                    && !*premise[j].getConst::<bool>()
                    && premise[1 - j].getKind() == Kind::EQUAL
                {
                    // there is only one offending equality
                    Assert!(offending == size);
                    offending = i;
                    termPos = 1 - j;
                    break;
                }
            }
        }
        // if no equality of the searched form, nothing to do
        if offending == size {
            return false;
        }
        let nm = conclusion.getNodeManager();
        Assert!(termPos == 0 || termPos == 1);
        // collect the premises to be used in the expansion, which are all but
        // the offending one
        let mut expansionPremises = Vec::new();
        for (i, premise) in premises.iter().enumerate() {
            if i != offending {
                expansionPremises.push(premise.clone());
            }
        }
        // Eliminate spurious premises. Reasoning below assumes no refl steps.
        self.cleanReflPremises(&mut expansionPremises);
        Assert!(!expansionPremises.is_empty());
        // Check if we are in the substitution case
        let mut expansionConclusion = Node::null();
        let mut substPremises = Vec::new();
        // cvc5 also tracks here whether the substitution builds the conclusion
        // in reverse order, to decide its last step; eikon compares instead
        // (below).
        let mut inSubstCase = false;
        if (conclusion[0].getKind() == Kind::CONST_BOOLEAN)
            != (conclusion[1].getKind() == Kind::CONST_BOOLEAN)
        {
            inSubstCase = true;
            // reorder offending premise if constant is the first argument
            if termPos == 1 {
                premises[offending] = premises[offending][1].eqNode(&premises[offending][0]);
            }
            // reorder conclusion if constant is the first argument
            if conclusion[1].getKind() != Kind::CONST_BOOLEAN {
                conclusion = conclusion[1].eqNode(&conclusion[0]);
            }
            // equality term in premise disequality
            let premiseTermEq = Node::from(&premises[offending][0]);
            // equality term in conclusion disequality
            let conclusionTermEq = Node::from(&conclusion[0]);
            // If only one argument in the premise is substituted, premiseTermEq
            // and conclusionTermEq will share one argument and the other
            // argument change defines the single substitution. Otherwise both
            // arguments are replaced, so there are two substitutions.
            let mut subs: [Vec<Node>; 2] = [
                vec![Node::from(&premiseTermEq[0])],
                vec![Node::from(&premiseTermEq[1])],
            ];
            // which of the arguments of premiseTermEq, if any, is equal to one
            // argument of conclusionTermEq
            let mut equalArg = None;
            for i in 0..2 {
                for j in 0..2 {
                    if premiseTermEq[i] == conclusionTermEq[j] {
                        equalArg = Some(i);
                        // identity sub
                        subs[i].push(Node::from(&conclusionTermEq[j]));
                        // sub that changes argument
                        subs[1 - i].push(Node::from(&conclusionTermEq[1 - j]));
                        break;
                    }
                }
            }
            // simple case of single substitution
            if let Some(equalArg) = equalArg {
                // case of
                //   (= (= t1 t2) false) (= t1 x1) ... (= xn t3)
                //  -------------------------------------------- EQP::TR
                //          (= (= t3 t2) false)
                // where
                //
                //   (= t1 x1) ... (= xn t3)           - expansion premises
                //  ------------------------ TRANS
                //          (= t1 t3)                  - expansion conclusion
                //
                // will be the expansion made to justify the substitution for
                // t1->t3.
                expansionConclusion = subs[1 - equalArg][0].eqNode(&subs[1 - equalArg][1]);
                // add refl step for the substitition t2->t2
                p.addStep(
                    &subs[equalArg][0].eqNode(&subs[equalArg][1]),
                    ProofRule::REFL,
                    &[],
                    &[subs[equalArg][0].clone()],
                    false,
                    ASSUME_ONLY,
                );
            } else {
                // Hard case. We determine, and justify, the substitutions
                // t1->t3/t4 and t2->t3/t4 based on the expansion premises.
                Assert!(expansionPremises.len() >= 2);
                // Easier case where we can determine the substitutions by
                // directly looking at the premises, i.e. the two expansion
                // premises are for example (= t1 t3) and (= t2 t4)
                if expansionPremises.len() == 2 {
                    // iterate over args to be substituted
                    for i in 0..2 {
                        // iterate over premises
                        for premise in &expansionPremises {
                            // iterate over args in premise
                            for k in 0..2 {
                                if premiseTermEq[i] == premise[k] {
                                    subs[i].push(Node::from(&premise[1 - k]));
                                    break;
                                }
                            }
                        }
                        Assert!(subs[i].len() == 2);
                    }
                } else {
                    // Hardest case. Try building a transitivity chain for
                    // (= t1 t3). If it can be built, use the remaining
                    // expansion premises to build a chain for (= t2 t4).
                    // Otherwise build it for (= t1 t4) and then build it for
                    // (= t2 t3). It should always succeed.
                    subs[0].push(Node::from(&conclusionTermEq[0]));
                    subs[1].push(Node::from(&conclusionTermEq[1]));
                    for i in 0..2 {
                        // copy premises, since buildTransitivityChain is
                        // destructive
                        let mut copy1ofExpPremises = expansionPremises.clone();
                        let transConclusion1 = subs[0][0].eqNode(&subs[0][1]);
                        if !self.buildTransitivityChain(&transConclusion1, &mut copy1ofExpPremises)
                        {
                            AlwaysAssert!(
                                i == 0,
                                "Couldn't find sub at all for substituting BOTH terms in disequality.\nDisequality: {}\nExpansion premises: {:?}\nConclusion: {}",
                                premises[offending].toString(),
                                expansionPremises,
                                conclusion.toString(),
                            );
                            // Failed. So flip sub and try again
                            subs[0][1] = Node::from(&conclusionTermEq[1]);
                            subs[1][1] = Node::from(&conclusionTermEq[0]);
                            continue;
                        }
                        // build next chain
                        let mut copy2ofExpPremises = expansionPremises.clone();
                        let transConclusion2 = subs[1][0].eqNode(&subs[1][1]);
                        if !self.buildTransitivityChain(&transConclusion2, &mut copy2ofExpPremises)
                        {
                            Unreachable!(
                                "Found sub {} but not other sub {}.\nDisequality: {}\nExpansion premises: {:?}\nConclusion: {}",
                                transConclusion1.toString(),
                                transConclusion2.toString(),
                                premises[offending].toString(),
                                expansionPremises,
                                conclusion.toString(),
                            );
                        }
                        // do transitivity steps if need be to justify each
                        // substitution
                        if copy1ofExpPremises.len() > 1 && !assumptions.contains(&transConclusion1)
                        {
                            p.addStep(
                                &transConclusion1,
                                ProofRule::TRANS,
                                &copy1ofExpPremises,
                                &[],
                                true,
                                ASSUME_ONLY,
                            );
                        }
                        if copy2ofExpPremises.len() > 1 && !assumptions.contains(&transConclusion2)
                        {
                            p.addStep(
                                &transConclusion2,
                                ProofRule::TRANS,
                                &copy2ofExpPremises,
                                &[],
                                true,
                                ASSUME_ONLY,
                            );
                        }
                    }
                }
            }
            Assert!(subs[0][1] == conclusion[0][0] || subs[0][1] == conclusion[0][1]);
            Assert!(subs[1][1] == conclusion[0][0] || subs[1][1] == conclusion[0][1]);
            // In the premises for the original conclusion, the substitution of
            // premiseTermEq (= t1 t2) into conclusionTermEq (= t3 t4) is stored
            // reversed, i.e. as (= (= t3 t4) (= t1 t2)), since the transitivity
            // with the disequality is built as as
            //   (= (= t3 t4) (= t1 t2))                 (= (= t1 t2) false)
            //  ------------------------------------------------------------- TR
            //                      (= (= t3 t4) false)
            substPremises.push(subs[0][1].eqNode(&subs[0][0]));
            substPremises.push(subs[1][1].eqNode(&subs[1][0]));
        } else {
            // In simple case the conclusion is always, modulo symmetry, false =
            // true
            Assert!(
                conclusion[0].getKind() == Kind::CONST_BOOLEAN
                    && conclusion[1].getKind() == Kind::CONST_BOOLEAN
            );
            // The expansion conclusion is the same as the equality term in the
            // disequality, which is going to be justified by a transitivity
            // step from the expansion premises
            expansionConclusion = Node::from(&premises[offending][termPos]);
        }
        // Unless we are in the double-substitution case, the proof has the
        // shape
        //
        //                           ... ... ... ...         - expansionPremises
        //                          ------------------ TRANS
        //     (= (= (t t') false)    (= t'' t''')           - expansionConclusion
        //  ---------------------------------------------- TRANS or PRED_TRANSFORM
        //             conclusion
        //
        // although note that if it's a TRANS step, (= t'' t''') will be turned
        // into a predicate equality and the premises are ordered.
        //
        // We build the transitivity step for the expansionConclusion here. It
        // being non-null marks that we are not in the double-substitution
        // case.
        if !expansionConclusion.isNull() {
            Assert!(
                expansionPremises.len() > 1
                    || expansionConclusion == *expansionPremises.last().unwrap()
                    || (expansionConclusion[0] == expansionPremises.last().unwrap()[1]
                        && expansionConclusion[1] == expansionPremises.last().unwrap()[0])
            );
            // We track assumptions to avoid cyclic proofs, which can happen in
            // EqProofs such as:
            //
            //              (= l1 "")     (= "" t)
            //            ----------------------- EQP::TR
            //  (= l1 "")           (= l1 t)                  (= (= "" t) false)
            // ----------------------------------------------------------------- EQP::TR
            //                        (= false true)
            //
            // which would lead to the cyclic expansion proof:
            //
            //       (= l1 "")             (= l1 "")   (= "" t)
            //       --------- SYMM      ----------------------- TRANS
            //       (= "" l1)                     (= l1 t)
            //      ------------------------------------------ TRANS
            //                       (= "" t)
            if expansionPremises.len() > 1 && !assumptions.contains(&expansionConclusion) {
                // create transitivity step to derive expected premise
                self.buildTransitivityChain(&expansionConclusion, &mut expansionPremises);
                // create expansion step
                p.addStep(
                    &expansionConclusion,
                    ProofRule::TRANS,
                    &expansionPremises,
                    &[],
                    true,
                    ASSUME_ONLY,
                );
            }
        }
        let offendingNode = premises[offending].clone();
        premises.clear();
        premises.push(offendingNode);
        if inSubstCase {
            //  By this point, for premise disequality (= (= t1 t2) false), we
            //  have potentially already built
            //
            //     (= t1 x1) ... (= xn t3)      (= t2 y1) ... (= ym t4)
            //    ------------------------ TR  ------------------------ TR
            //     (= t1 t3)                    (= t2 t4)
            //
            // to justify the substitutions t1->t3 and t2->t4 (where note that
            // if t1=t3 or t2=4, the step will actually be a REFL one). Not do
            //
            //  ----------- SYMM             ----------- SYMM
            //   (= t3 t1)                    (= t4 t2)
            //  ---------------------------------------- CONG
            //   (= (= t3 t4) (= t1 t2))                 (= (= t1 t2) false)
            //  ------------------------------------------------------------- TR
            //                   (= (= t3 t4) false)
            //
            // where note that the SYMM steps are implicitly added by CDProof.
            let congConclusion = nm.mkNode(
                Kind::EQUAL,
                vec![
                    nm.mkNode(
                        Kind::EQUAL,
                        vec![
                            Node::from(&substPremises[0][0]),
                            Node::from(&substPremises[1][0]),
                        ],
                    ),
                    Node::from(&premises[0][0]),
                ],
            );
            let mut cargs = Vec::new();
            let rule = getCongRule(&Node::from(&congConclusion[0]), &mut cargs);
            p.addStep(
                &congConclusion,
                rule,
                &substPremises,
                &cargs,
                true,
                ASSUME_ONLY,
            );
            // transitivity step between that and the original premise
            premises.insert(0, congConclusion.clone());
            // cvc5 concludes conclusion unless it decided that the
            // substitution reverses it, which a retried substitution can get
            // wrong. See "Reversed disequality substitution builds a mismatched
            // TRANS step".
            let transConclusion = nm.mkNode(
                Kind::EQUAL,
                vec![Node::from(&congConclusion[0]), Node::from(&conclusion[1])],
            );
            // check to avoid cyclic proofs
            if !assumptions.contains(&transConclusion) {
                p.addStep(
                    &transConclusion,
                    ProofRule::TRANS,
                    premises,
                    &[],
                    true,
                    ASSUME_ONLY,
                );
            }
            // if order is reversed, finish the proof of conclusion with
            //           (= (= t3 t4) false)
            //          --------------------- MACRO_SR_PRED_TRANSFORM
            //           (= (= t4 t3) false)
            if transConclusion != conclusion {
                p.addStep(
                    &conclusion,
                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                    &[transConclusion],
                    std::slice::from_ref(&conclusion),
                    true,
                    ASSUME_ONLY,
                );
            }
        } else {
            // create TRUE_INTRO step for expansionConclusion and add it to the
            // premises
            let newExpansionConclusion = expansionConclusion.eqNode(&nm.mkConst(&true));
            p.addStep(
                &newExpansionConclusion,
                ProofRule::TRUE_INTRO,
                &[expansionConclusion],
                &[],
                false,
                ASSUME_ONLY,
            );
            premises.push(newExpansionConclusion);
            self.buildTransitivityChain(&conclusion, premises);
            // create final transitivity step
            p.addStep(
                &conclusion,
                ProofRule::TRANS,
                premises,
                &[],
                true,
                ASSUME_ONLY,
            );
        }
        true
    }

    // TEMPORARY NOTE: This may not be enough. Worst case scenario I need to
    // reproduce here a search for arbitrary chains between each of the
    // variables in the conclusion and a constant
    /// Expands a transitivity step concluding a disequality between terms
    /// equal to distinct constants. Returns whether it did.
    fn expandTransitivityForTheoryDisequalities(
        &self,
        conclusion: &Node,
        premises: &[Node],
        p: &CDProof,
    ) -> bool {
        // whether conclusion is a disequality (= (= t1 t2) false), modulo
        // symmetry
        let mut termPos = None;
        for i in 0..2 {
            if conclusion[i].getKind() == Kind::CONST_BOOLEAN
                && !*conclusion[i].getConst::<bool>()
                && conclusion[1 - i].getKind() == Kind::EQUAL
            {
                // cvc5 computes i - 1, which misses false on the left. See
                // "Theory disequality expansion misses false on the left".
                termPos = Some(1 - i);
                break;
            }
        }
        // no disequality
        let Some(termPos) = termPos else {
            return false;
        };
        // Check if the premises are (= t1 c1) and (= t2 c2), modulo symmetry
        let mut subChildren = Vec::new();
        let mut constChildren = Vec::new();
        for i in 0..2 {
            let term = &conclusion[termPos][i];
            for premise in premises {
                for j in 0..2 {
                    if premise[j] == *term && premise[1 - j].isConst() {
                        subChildren.push(premise[j].eqNode(&premise[1 - j]));
                        constChildren.push(Node::from(&premise[1 - j]));
                        break;
                    }
                }
            }
        }
        if subChildren.len() < 2 {
            return false;
        }
        // Now build
        //   (= t1 c1)    (= t2 c2)
        //  ------------------------- CONG   ------------------- MACRO_SR_PRED_INTRO
        //   (= (= t1 t2) (= c1 c2))         (= (= c1 c2) false)
        //  --------------------------------------------------------------------- TR
        //                   (= (= t1 t2) false)
        let constApp = conclusion
            .getNodeManager()
            .mkNode(Kind::EQUAL, constChildren);
        let constEquality = constApp.eqNode(&conclusion[1 - termPos]);
        p.addStep(
            &constEquality,
            ProofRule::MACRO_SR_PRED_INTRO,
            &[],
            std::slice::from_ref(&constEquality),
            false,
            ASSUME_ONLY,
        );
        // build congruence conclusion (= (= t1 t2) (t c1 c2))
        let congConclusion = conclusion[termPos].eqNode(&constApp);
        let mut cargs = Vec::new();
        let rule = getCongRule(&Node::from(&conclusion[termPos]), &mut cargs);
        p.addStep(
            &congConclusion,
            rule,
            &subChildren,
            &cargs,
            true,
            ASSUME_ONLY,
        );
        let transitivityChildren = [congConclusion, constEquality];
        // With false on the left, the chain concludes the symmetric of
        // conclusion.
        p.addStep(
            &conclusion[termPos].eqNode(&conclusion[1 - termPos]),
            ProofRule::TRANS,
            &transitivityChildren,
            &[],
            false,
            ASSUME_ONLY,
        );
        true
    }

    /// Orders premises into a chain from conclusion[0] to conclusion[1],
    /// keeping only those it uses. Returns whether there is one.
    fn buildTransitivityChain(&self, conclusion: &Node, premises: &mut Vec<Node>) -> bool {
        let size = premises.len();
        for i in 0..size {
            let mut occurs = false;
            let mut correctlyOrdered = false;
            if conclusion[0] == premises[i][0] {
                occurs = true;
                correctlyOrdered = true;
            } else if conclusion[0] == premises[i][1] {
                occurs = true;
            }
            if occurs {
                let next = if correctlyOrdered { 1 } else { 0 };
                if conclusion[1] == premises[i][next] {
                    premises.clear();
                    premises.push(conclusion.clone());
                    return true;
                }
                // Build chain with remaining equalities
                let mut recursivePremises = Vec::new();
                for (j, premise) in premises.iter().enumerate() {
                    if j != i {
                        recursivePremises.push(premise.clone());
                    }
                }
                let newTarget = premises[i][next].eqNode(&conclusion[1]);
                if self.buildTransitivityChain(&newTarget, &mut recursivePremises) {
                    let premiseNode = if correctlyOrdered {
                        premises[i].clone()
                    } else {
                        premises[i][1].eqNode(&premises[i][0])
                    };
                    premises.clear();
                    premises.push(premiseNode);
                    premises.extend(recursivePremises);
                    return true;
                }
            }
        }
        false
    }

    /// Collects in row i of transitivityMatrix, and the rows before it, the
    /// premises equating the i-th arguments of a curried congruence.
    /// conclusion is only passed along, as in cvc5.
    #[allow(clippy::too_many_arguments, clippy::only_used_in_recursion)]
    fn reduceNestedCongruence(
        &self,
        i: usize,
        conclusion: &Node,
        transitivityMatrix: &mut Vec<Vec<Node>>,
        p: &CDProof,
        visited: &mut HashMap<Node, Node>,
        assumptions: &mut HashSet<Node>,
        isNary: bool,
    ) {
        if self.d_id == MERGED_THROUGH_CONGRUENCE {
            Assert!(self.d_children.len() == 2);
            let child =
                self.d_children[1].addToProof(p, Some(&mut *visited), Some(&mut *assumptions));
            transitivityMatrix[i].push(child);
            // if i == 0, first child must be REFL step, standing for (= f f),
            // which can be ignored in a first-order calculus
            // Notice if higher-order is disabled, the following holds:
            //   i > 0 || d_children[0]->d_id == MERGED_THROUGH_REFLEXIVITY
            // We don't have access to whether we are higher-order in this
            // context, so the above cannot be an assertion.
            // recurse
            if i > 1 {
                self.d_children[0].reduceNestedCongruence(
                    i - 1,
                    conclusion,
                    transitivityMatrix,
                    p,
                    visited,
                    assumptions,
                    isNary,
                );
            }
            // higher-order case
            else if self.d_children[0].d_id != MERGED_THROUGH_REFLEXIVITY {
                // we only handle these cases
                Assert!(
                    self.d_children[0].d_id == MERGED_THROUGH_EQUALITY
                        || self.d_children[0].d_id == MERGED_THROUGH_TRANS
                );
                let child =
                    self.d_children[0].addToProof(p, Some(&mut *visited), Some(&mut *assumptions));
                transitivityMatrix[0].push(child);
            }
            return;
        }
        Assert!(self.d_id == MERGED_THROUGH_TRANS, "id is {:?}", self.d_id);
        Assert!(
            self.d_node.isNull()
                || self.d_node[0].getNumChildren() == self.d_node[1].getNumChildren()
                || isNary,
            "Non-null (internal cong) transitivity conclusion of different arity but not marked by isNary flag"
        );
        // If handling n-ary kinds and got a transitivity conclusion, we process
        // it with addToProof, store the result into row i, and stop. This
        // marks an "adjustment" of the arity, with empty rows 0..i-1 in the
        // matrix determining the adjustment in addToProof processing the
        // congruence of the original conclusion. See details there.
        if isNary && !self.d_node.isNull() {
            let child = self.addToProof(p, Some(&mut *visited), Some(&mut *assumptions));
            transitivityMatrix[i].push(child);
            return;
        }
        // Regular recursive processing of each transitivity premise
        for child in &self.d_children {
            if child.d_id == MERGED_THROUGH_CONGRUENCE {
                child.reduceNestedCongruence(
                    i,
                    conclusion,
                    transitivityMatrix,
                    p,
                    visited,
                    assumptions,
                    isNary,
                );
            } else {
                let child = child.addToProof(p, Some(&mut *visited), Some(&mut *assumptions));
                transitivityMatrix[i].push(child);
            }
        }
    }

    /// Adds steps concluding this proof's conclusion to p, and returns that
    /// conclusion. Called without visited and assumptions, as callers do, it
    /// also turns a root (= t true/false) into t or (not t). cvc5 overloads
    /// the two.
    pub fn addToProof(
        &self,
        p: &CDProof,
        visited: Option<&mut HashMap<Node, Node>>,
        assumptions: Option<&mut HashSet<Node>>,
    ) -> Node {
        let (Some(visited), Some(assumptions)) = (visited, assumptions) else {
            let mut cache = HashMap::default();
            let mut assumptions = HashSet::default();
            let conclusion = self.addToProof(p, Some(&mut cache), Some(&mut assumptions));
            // If conclusion t1 = tn is, modulo symmetry, of the form
            // (= t true/false), in which t is not true/false, it must be turned
            // into t or (not t) with TRUE/FALSE_ELIM.
            let mut newConclusion = conclusion.clone();
            Assert!(conclusion.getKind() == Kind::EQUAL);
            if (conclusion[0].getKind() == Kind::CONST_BOOLEAN)
                != (conclusion[1].getKind() == Kind::CONST_BOOLEAN)
            {
                // Index of constant in equality
                let constIndex = if conclusion[0].getKind() == Kind::CONST_BOOLEAN {
                    0
                } else {
                    1
                };
                // The premise for the elimination rule must have the constant
                // as the second argument of the equality. If that's not the
                // case, build it as such, relying on an implicit SYMM step to
                // be added to the proof when justifying t / (not t).
                let elimPremise = if constIndex == 1 {
                    conclusion.clone()
                } else {
                    conclusion[1].eqNode(&conclusion[0])
                };
                // Determine whether TRUE_ELIM or FALSE_ELIM, depending on the
                // constant value. The new conclusion, whether t or (not t), is
                // also determined accordingly.
                let elimRule;
                if *conclusion[constIndex].getConst::<bool>() {
                    elimRule = ProofRule::TRUE_ELIM;
                    newConclusion = Node::from(&conclusion[1 - constIndex]);
                } else {
                    elimRule = ProofRule::FALSE_ELIM;
                    newConclusion = conclusion[1 - constIndex].notNode();
                }
                // We also check if the final conclusion t / (not t) has already
                // been justified, so that we can avoid a cyclic proof, which
                // can be due to either t / (not t) being assumption in the
                // original EqProof or it having a non-assumption proof step in
                // the proof of (= t true/false).
                if !assumptions.contains(&newConclusion) && !p.hasStep(&newConclusion) {
                    p.addStep(
                        &newConclusion,
                        elimRule,
                        &[elimPremise],
                        &[],
                        false,
                        ASSUME_ONLY,
                    );
                }
            }
            return newConclusion;
        };
        if let Some(it) = visited.get(&self.d_node) {
            return it.clone();
        }
        // Assumption
        if self.d_id == MERGED_THROUGH_EQUALITY {
            // If conclusion is (= t true/false), we add a proof step
            //          t
            //  ---------------- TRUE/FALSE_INTRO
            //  (= t true/false)
            // according to the value of the Boolean constant
            if self.d_node.getKind() == Kind::EQUAL
                && ((self.d_node[0].getKind() == Kind::CONST_BOOLEAN)
                    != (self.d_node[1].getKind() == Kind::CONST_BOOLEAN))
            {
                // Index of constant in equality
                let constIndex = if self.d_node[0].getKind() == Kind::CONST_BOOLEAN {
                    0
                } else {
                    1
                };
                // The premise for the intro rule is either t or (not t),
                // according to the Boolean constant.
                let introPremise;
                let introRule;
                if *self.d_node[constIndex].getConst::<bool>() {
                    introRule = ProofRule::TRUE_INTRO;
                    introPremise = Node::from(&self.d_node[1 - constIndex]);
                    // Track the new assumption. If it's an equality, also its
                    // symmetric
                    assumptions.insert(introPremise.clone());
                    if introPremise.getKind() == Kind::EQUAL {
                        assumptions.insert(introPremise[1].eqNode(&introPremise[0]));
                    }
                } else {
                    introRule = ProofRule::FALSE_INTRO;
                    introPremise = self.d_node[1 - constIndex].notNode();
                    // Track the new assumption. If it's a disequality, also its
                    // symmetric
                    assumptions.insert(introPremise.clone());
                    if introPremise[0].getKind() == Kind::EQUAL {
                        assumptions
                            .insert(introPremise[0][1].eqNode(&introPremise[0][0]).notNode());
                    }
                }
                // The original assumption can be e.g. (= false (= t1 t2)) in
                // which case the necessary proof to be built is
                //     (not (= t1 t2))
                //  -------------------- FALSE_INTRO
                //  (= (= t1 t2) false)
                //  -------------------- SYMM
                //  (= false (= t1 t2))
                //
                // with the SYMM step happening automatically whenever the
                // assumption is used in the proof p
                let introConclusion = if constIndex == 1 {
                    self.d_node.clone()
                } else {
                    self.d_node[1].eqNode(&self.d_node[0])
                };
                p.addStep(
                    &introConclusion,
                    introRule,
                    &[introPremise],
                    &[],
                    false,
                    ASSUME_ONLY,
                );
            } else {
                p.addStep(
                    &self.d_node,
                    ProofRule::ASSUME,
                    &[],
                    std::slice::from_ref(&self.d_node),
                    false,
                    ASSUME_ONLY,
                );
            }
            // If non-equality predicate, turn into one via TRUE/FALSE intro
            let mut conclusion = self.d_node.clone();
            if self.d_node.getKind() != Kind::EQUAL {
                // Track original assumption
                assumptions.insert(self.d_node.clone());
                let intro;
                if self.d_node.getKind() == Kind::NOT {
                    intro = ProofRule::FALSE_INTRO;
                    conclusion =
                        self.d_node[0].eqNode(&self.d_node.getNodeManager().mkConst(&false));
                } else {
                    intro = ProofRule::TRUE_INTRO;
                    conclusion = self
                        .d_node
                        .eqNode(&self.d_node.getNodeManager().mkConst(&true));
                }
                p.addStep(
                    &conclusion,
                    intro,
                    std::slice::from_ref(&self.d_node),
                    &[],
                    false,
                    ASSUME_ONLY,
                );
            }
            // Keep track of assumptions to avoid cyclic proofs. Both the
            // assumption and its symmetric are added
            assumptions.insert(conclusion.clone());
            assumptions.insert(conclusion[1].eqNode(&conclusion[0]));
            visited.insert(self.d_node.clone(), conclusion.clone());
            return conclusion;
        }
        // Refl and laborious congruence steps for (= (f t1 ... tn) (f t1 ...
        // tn)), which can be safely turned into reflexivity steps. These
        // laborious congruence steps are currently generated in the equality
        // engine because of the suboptimal handling of n-ary operators.
        if self.d_id == MERGED_THROUGH_REFLEXIVITY
            || (self.d_node.getKind() == Kind::EQUAL && self.d_node[0] == self.d_node[1])
        {
            let conclusion = if self.d_node.getKind() == Kind::EQUAL {
                self.d_node.clone()
            } else {
                self.d_node.eqNode(&self.d_node)
            };
            p.addStep(
                &conclusion,
                ProofRule::REFL,
                &[],
                &[Node::from(&conclusion[0])],
                false,
                ASSUME_ONLY,
            );
            visited.insert(self.d_node.clone(), conclusion.clone());
            return conclusion;
        }
        // Equalities due to theory reasoning
        if self.d_id == MERGED_THROUGH_CONSTANTS {
            Assert!(
                !self.d_node.isNull()
                    && ((self.d_node.getKind() == Kind::EQUAL && self.d_node[1].isConst())
                        || (self.d_node.getKind() == Kind::NOT
                            && self.d_node[0].getKind() == Kind::EQUAL
                            && self.d_node[0][0].isConst()
                            && self.d_node[0][1].isConst())),
                ". Conclusion {} from {:?} was expected to be (= (f t1 ... tn) c) or (not (= c1 c2))",
                self.d_node.toString(),
                self.d_id
            );
            Assert!(!assumptions.contains(&self.d_node));
            // The step has the form (not (= c1 c2)). We conclude it via
            // MACRO_SR_PRED_INTRO and turn it into an equality with false, so
            // that the rest of the reconstruction works
            if self.d_children.is_empty() {
                let conclusion =
                    self.d_node[0].eqNode(&self.d_node.getNodeManager().mkConst(&false));
                p.addStep(
                    &self.d_node,
                    ProofRule::MACRO_SR_PRED_INTRO,
                    &[],
                    std::slice::from_ref(&self.d_node),
                    false,
                    ASSUME_ONLY,
                );
                p.addStep(
                    &conclusion,
                    ProofRule::FALSE_INTRO,
                    std::slice::from_ref(&self.d_node),
                    &[],
                    false,
                    ASSUME_ONLY,
                );
                visited.insert(self.d_node.clone(), conclusion.clone());
                return conclusion;
            }
            // The step has the form
            //  [(= t1 c1)] ... [(= tn cn)]
            //  ------------------------
            //    (= (f t1 ... tn) c)
            // where premises equating ti to constants are present when they
            // are not already constants. Note that the premises may be in any
            // order, e.g. with the equality for the second term being
            // justified in the first premise. Moreover, they may be of the
            // form (= ci ti).
            //
            // First recursively process premises, if any
            let mut premises = Vec::new();
            for child in &self.d_children {
                premises.push(child.addToProof(p, Some(&mut *visited), Some(&mut *assumptions)));
            }
            // After building the proper premises we could build a step like
            //  [(= t1 c1)] ...  [(= tn cn)]
            //  ---------------------------- MACRO_SR_PRED_INTRO
            //    (= (f t1 ... tn) c)
            // but note that since the substitution applied by
            // MACRO_SR_PRED_INTRO is *not* simultenous this could lead to
            // issues if t_{i+1} occurred in some t_{i}. So we build proofs as
            //
            //    [(= t1 c1)] ...  [(= tn cn)]
            //  ------------------------------- CONG  -------------- MACRO_SR_PRED_INTRO
            //  (= (f t1 ... tn) (f c1 ... cn))       (= (f c1 ... cn) c)
            // ---------------------------------------------------------- TRANS
            //                     (= (f t1 ... tn) c)
            let mut subChildren = Vec::new();
            let mut constChildren = Vec::new();
            for i in 0..self.d_node[0].getNumChildren() {
                let term = Node::from(&self.d_node[0][i]);
                // term already is a constant, add a REFL step
                if term.isConst() {
                    subChildren.push(term.eqNode(&term));
                    p.addStep(
                        subChildren.last().unwrap(),
                        ProofRule::REFL,
                        &[],
                        std::slice::from_ref(&term),
                        false,
                        ASSUME_ONLY,
                    );
                    constChildren.push(term);
                    continue;
                }
                // Build the equality (= ti ci) as a premise, finding the
                // respective ci is the original premises
                let mut constant = Node::null();
                for premise in &premises {
                    Assert!(premise.getKind() == Kind::EQUAL);
                    if premise[0] == term {
                        Assert!(premise[1].isConst());
                        constant = Node::from(&premise[1]);
                        break;
                    }
                    if premise[1] == term {
                        Assert!(premise[0].isConst());
                        constant = Node::from(&premise[0]);
                        break;
                    }
                }
                Assert!(!constant.isNull());
                subChildren.push(term.eqNode(&constant));
                constChildren.push(constant);
            }
            // build constant application (f c1 ... cn) and equality
            // (= (f c1 ... cn) c)
            let k = self.d_node[0].getKind();
            let mut cargs = Vec::new();
            let rule = getCongRule(&Node::from(&self.d_node[0]), &mut cargs);
            if self.d_node[0].getMetaKind() == metakind::PARAMETERIZED {
                constChildren.insert(0, self.d_node[0].getOperator());
            }
            let constApp = self.d_node.getNodeManager().mkNode(k, constChildren);
            let constEquality = constApp.eqNode(&self.d_node[1]);
            p.addStep(
                &constEquality,
                ProofRule::MACRO_SR_PRED_INTRO,
                &[],
                std::slice::from_ref(&constEquality),
                false,
                ASSUME_ONLY,
            );
            // build congruence conclusion (= (f t1 ... tn) (f c1 ... cn))
            let congConclusion = self.d_node[0].eqNode(&constApp);
            p.addStep(
                &congConclusion,
                rule,
                &subChildren,
                &cargs,
                true,
                ASSUME_ONLY,
            );
            let transitivityChildren = [congConclusion, constEquality];
            p.addStep(
                &self.d_node,
                ProofRule::TRANS,
                &transitivityChildren,
                &[],
                false,
                ASSUME_ONLY,
            );
            visited.insert(self.d_node.clone(), self.d_node.clone());
            return self.d_node.clone();
        }
        // Transtivity and disequality reasoning steps
        if self.d_id == MERGED_THROUGH_TRANS {
            Assert!(
                self.d_node.getKind() == Kind::EQUAL
                    || (self.d_node.getKind() == Kind::NOT
                        && self.d_node[0].getKind() == Kind::EQUAL),
                "EqProof::addToProof: transitivity step conclusion {} is not equality or negated equality",
                self.d_node.toString(),
            );
            // If conclusion is (not (= t1 t2)) change it to (= (= t1 t2)
            // false), which is the correct conclusion of the equality
            // reasoning step. A FALSE_ELIM step to revert this is only
            // necessary when this is the root. That step is done in the
            // non-recursive caller of this function.
            let conclusion = if self.d_node.getKind() != Kind::NOT {
                self.d_node.clone()
            } else {
                self.d_node[0].eqNode(&self.d_node.getNodeManager().mkConst(&false))
            };
            // If the conclusion is an assumption, its derivation was spurious,
            // so it can be discarded. Moreover, reconstructing the step may
            // lead to cyclic proofs, so we *must* cut here.
            if assumptions.contains(&conclusion) {
                visited.insert(self.d_node.clone(), conclusion.clone());
                return conclusion;
            }
            // Process premises recursively
            let mut children = Vec::new();
            for childProof in &self.d_children {
                // If one of the steps is a "fake congruence" one, marked by a
                // null conclusion, it must deleted. Its premises are moved down
                // to premises of the transitivity step.
                if childProof.d_id == MERGED_THROUGH_CONGRUENCE && childProof.d_node.isNull() {
                    Assert!(childProof.d_children.len() == 2);
                    for grandchild in &childProof.d_children {
                        children.push(grandchild.addToProof(
                            p,
                            Some(&mut *visited),
                            Some(&mut *assumptions),
                        ));
                    }
                    continue;
                }
                children.push(childProof.addToProof(
                    p,
                    Some(&mut *visited),
                    Some(&mut *assumptions),
                ));
            }
            // Eliminate spurious premises. Reasoning below assumes no refl
            // steps.
            self.cleanReflPremises(&mut children);
            // A recursive premise may have introduced the conclusion as an
            // assumption while reconstructing a nested congruence. In that
            // case, deriving it here would overwrite the assumption with a
            // proof that depends on itself.
            if assumptions.contains(&conclusion) {
                visited.insert(self.d_node.clone(), conclusion.clone());
                return conclusion;
            }
            // If any premise is of the form (= (t1 t2) false), then the
            // transitivity step may be coarse-grained and needs to be
            // expanded. If the expansion happens it also finalizes the proof
            // of conclusion.
            if !self.expandTransitivityForDisequalities(
                conclusion.clone(),
                &mut children,
                p,
                assumptions,
            ) {
                Assert!(!children.is_empty());
                // similarly, if a disequality is concluded because of theory
                // reasoning, the step is coarse-grained and needs to be
                // expanded, in which case the proof is finalized in the call
                if !self.expandTransitivityForTheoryDisequalities(&conclusion, &children, p) {
                    // Build ordered transitivity chain from children to derive
                    // the conclusion
                    self.buildTransitivityChain(&conclusion, &mut children);
                    Assert!(
                        children.len() > 1
                            || (!children.is_empty()
                                && (children[0] == conclusion
                                    || children[0][1].eqNode(&children[0][0]) == conclusion))
                    );
                    // Only add transitivity step if there is more than one
                    // premise in the chain. Otherwise the premise will be the
                    // conclusion itself and it'll already have had a step
                    // added to it when the premises were recursively
                    // processed.
                    if children.len() > 1 {
                        p.addStep(
                            &conclusion,
                            ProofRule::TRANS,
                            &children,
                            &[],
                            true,
                            ASSUME_ONLY,
                        );
                    }
                }
            }
            Assert!(
                p.hasStep(&conclusion) || assumptions.contains(&conclusion),
                "Conclusion {} does not have a step in the proof neither it's an assumption.",
                conclusion.toString(),
            );
            visited.insert(self.d_node.clone(), conclusion.clone());
            return conclusion;
        }
        Assert!(self.d_id == MERGED_THROUGH_CONGRUENCE);
        // The processing below is mainly dedicated to flattening congruence
        // steps (since EqProof assumes currying) and to prossibly
        // reconstructing the conclusion in case it involves n-ary steps.
        Assert!(
            self.d_node.getKind() == Kind::EQUAL,
            "EqProof::addToProof: conclusion {} is not equality",
            self.d_node.toString(),
        );
        // The given conclusion is taken as ground truth. If the premises do
        // not align, for example with (= (f t1) (f t2)) but a premise being
        // (= t2 t1), we use (= t1 t2) as a premise and rely on a symmetry step
        // to justify it.
        let mut arity = self.d_node[0].getNumChildren();
        let k = self.d_node[0].getKind();
        let isNary = NodeManager::isNAryKind(k);

        // N-ary operators are fun. The following proof is a valid EqProof
        //
        //   (= (f t1 t2 t3) (f t6 t5)) (= (f t6 t5) (f t5 t6))
        //   -------------------------------------------------- TRANS
        //             (= (f t1 t2 t3) (f t5 t6))                      (= t4 t7)
        //          ------------------------------------------------------------ CONG
        //          (= (f t1 t2 t3 t4) (f t5 t6 t7))
        //
        // We modify the above proof to conclude
        //
        //   (= (f (f t1 t2 t3) t4) (f (f t5 t6) t7))
        //
        // which is a valid congruence conclusion (applications of f with the
        // same arity). For the processing below to be//  performed correctly
        // we update arity to be maximal one among the two applications (4 in
        // the above example).
        if self.d_node[0].getNumChildren() != self.d_node[1].getNumChildren() {
            Assert!(
                isNary,
                "We only handle congruences of apps with different number of children for theory n-ary operators"
            );
            arity = if self.d_node[1].getNumChildren() < arity {
                arity
            } else {
                self.d_node[1].getNumChildren()
            };
        }
        // For a congruence proof of (= (f a0 ... an-1) (g b0 ... bn-1)), build
        // a transitivity matrix of n rows where the first row contains a
        // transitivity chain justifying (= f g) and the next rows (= ai bi)
        let mut transitivityChildren: Vec<Vec<Node>> = Vec::new();
        for _ in 0..arity + 1 {
            transitivityChildren.push(Vec::new());
        }
        self.reduceNestedCongruence(
            arity,
            &self.d_node,
            &mut transitivityChildren,
            p,
            visited,
            assumptions,
            isNary,
        );
        // The process above may inadvertently make d_node be found to be an
        // assumption of the proof. In which case the construction of the
        // proof below would add a cyclic proof. So we test for short-circuit
        // here.
        if assumptions.contains(&self.d_node) {
            visited.insert(self.d_node.clone(), self.d_node.clone());
            return self.d_node.clone();
        }
        // Congruences over n-ary operators may require changing the
        // conclusion (as in the above example). This is handled in a general
        // manner below according to whether the transitivity matrix computed
        // by reduceNestedCongruence contains empty rows
        let mut conclusion = self.d_node.clone();
        let nm = conclusion.getNodeManager();
        if isNary {
            let mut emptyRows = 0;
            for row in &transitivityChildren[1..=arity] {
                if row.is_empty() {
                    emptyRows += 1;
                }
            }
            // Given two n-ary applications f1:(f a0 ... an-1), f2:(f b0 ...
            // bm-1), of arities n and m, arity = max(n,m), the number
            // emptyRows establishes the sizes of the prefixes of f1 of f2 that
            // have been equated via a transitivity step. The prefixes
            // necessarily have different sizes. The suffixes have the same
            // sizes. The new conclusion will be of the form
            //     (= (f (f a0 ... ak1) ... an-1) (f (f b0 ... bk2) ... bm-1))
            // where
            //  k1 = emptyRows + 1 - (arity - n)
            //  k2 = emptyRows + 1 - (arity - m)
            //  k1 != k2
            //  n - k1 == m - k2
            // Note that by construction the equality between the first
            // emptyRows + 1 arguments of each application is justified by the
            // transitivity step in the row emptyRows + 1 in the matrix.
            //
            // All of the above is with the very first row in the matrix,
            // reserved for justifying the equality between the functions,
            // which is not necessary in the n-ary case, notwithstanding.
            if emptyRows > 0 {
                // New transitivity matrix is as before except that the empty
                // rows in the beginning are eliminated, as the new arity is the
                // maximal arity among the applications minus the number of
                // empty rows.
                let newTransitivityChildren = transitivityChildren.split_off(1 + emptyRows);
                transitivityChildren.clear();
                transitivityChildren.push(Vec::new());
                transitivityChildren.extend(newTransitivityChildren);
                let arityPrefix1 = emptyRows + 1 - (arity - self.d_node[0].getNumChildren());
                Assert!(
                    arityPrefix1 < self.d_node[0].getNumChildren(),
                    "arityPrefix1 {} not smaller than {}'s arity {}",
                    arityPrefix1,
                    self.d_node[0].toString(),
                    self.d_node[0].getNumChildren()
                );
                let arityPrefix2 = emptyRows + 1 - (arity - self.d_node[1].getNumChildren());
                Assert!(
                    arityPrefix2 < self.d_node[1].getNumChildren(),
                    "arityPrefix2 {} not smaller than {}'s arity {}",
                    arityPrefix2,
                    self.d_node[1].toString(),
                    self.d_node[1].getNumChildren()
                );
                let childrenPrefix1: Vec<Node> = self.d_node[0]
                    .begin()
                    .take(arityPrefix1)
                    .map(Node::from)
                    .collect();
                let childrenPrefix2: Vec<Node> = self.d_node[1]
                    .begin()
                    .take(arityPrefix2)
                    .map(Node::from)
                    .collect();
                let newFirstChild1 = nm.mkNode(k, childrenPrefix1);
                let newFirstChild2 = nm.mkNode(k, childrenPrefix2);
                let mut newChildren1 = vec![newFirstChild1];
                newChildren1.extend(self.d_node[0].begin().skip(arityPrefix1).map(Node::from));
                let mut newChildren2 = vec![newFirstChild2];
                newChildren2.extend(self.d_node[1].begin().skip(arityPrefix2).map(Node::from));
                conclusion = nm.mkNode(
                    Kind::EQUAL,
                    vec![nm.mkNode(k, newChildren1), nm.mkNode(k, newChildren2)],
                );
                // update arity
                Assert!((arity - emptyRows) == conclusion[0].getNumChildren());
                arity -= emptyRows;
            }
        }
        let mut children = vec![Node::null(); arity + 1];
        // Process transitivity matrix to (possibly) generate transitivity
        // steps for congruence premises (= ai bi)
        for i in 0..=arity {
            // We special case the operator case because there is only ever the
            // need to do something when in some HO case
            let transConclusion = if i == 0 {
                // no justification for equality between functions, skip
                if transitivityChildren[0].is_empty() {
                    continue;
                }
                // HO case
                Assert!(
                    k == Kind::APPLY_UF,
                    "Congruence with different functions only allowed for uninterpreted functions."
                );
                conclusion[0]
                    .getOperator()
                    .eqNode(&conclusion[1].getOperator())
            } else {
                conclusion[0][i - 1].eqNode(&conclusion[1][i - 1])
            };
            children[i] = transConclusion.clone();
            Assert!(
                !transitivityChildren[i].is_empty(),
                "EqProof::addToProof: did not add any justification for {}-th arg of congruence {}",
                i,
                conclusion.toString(),
            );
            // If the transitivity conclusion is a reflexivity step, just add
            // it. Note that this can happen even with the respective
            // transitivityChildren row containing several equalities in the
            // case of (= ai bi) being the same n-ary application that was
            // justified by a congruence step, which can happen in the current
            // equality engine.
            if transConclusion[0] == transConclusion[1] {
                p.addStep(
                    &transConclusion,
                    ProofRule::REFL,
                    &[],
                    &[Node::from(&transConclusion[0])],
                    false,
                    ASSUME_ONLY,
                );
                continue;
            }
            // Remove spurious refl steps from the premises for (= ai bi)
            self.cleanReflPremises(&mut transitivityChildren[i]);
            Assert!(
                transitivityChildren[i].len() > 1
                    || transitivityChildren[i].is_empty()
                    || CDProof::isSame(&transitivityChildren[i][0], &transConclusion)
            );
            let sizeTrans = transitivityChildren[i].len();
            // If no transitivity premise left or if (= ai bi) is already
            // present in the local proof, nothing else to do. Re-deriving it
            // can create a cyclic proof when a congruence premise reuses the
            // same fact through symmetry/rewriting.
            if sizeTrans == 0
                || assumptions.contains(&transConclusion)
                || p.hasFact(&transConclusion)
            {
                continue;
            }
            // If the transitivity conclusion, or its symmetric, occurs in the
            // transitivity premises, nothing to do, as it is already justified
            // and doing so again would lead to a cycle.
            let mut occurs = false;
            let mut j = 0;
            while j < sizeTrans && !occurs {
                if CDProof::isSame(&transitivityChildren[i][j], &transConclusion) {
                    occurs = true;
                }
                j += 1;
            }
            if !occurs {
                // Build transitivity step
                self.buildTransitivityChain(&transConclusion, &mut transitivityChildren[i]);
                p.addStep(
                    &transConclusion,
                    ProofRule::TRANS,
                    &transitivityChildren[i],
                    &[],
                    true,
                    ASSUME_ONLY,
                );
            }
        }
        // first-order case
        if children[0].isNull() {
            // remove placehold for function equality case
            children.remove(0);
            // Get node of the function operator over which congruence is being
            // applied.
            let mut args = Vec::new();
            let r = getCongRule(&Node::from(&conclusion[0]), &mut args);
            // Add congruence step
            p.addStep(&conclusion, r, &children, &args, true, ASSUME_ONLY);
        }
        // higher-order case
        else {
            // Add congruence step
            p.addStep(
                &conclusion,
                ProofRule::HO_CONG,
                &children,
                &[<dyn ProofRuleChecker>::mkKindNode(&nm, Kind::APPLY_UF)],
                true,
                ASSUME_ONLY,
            );
        }
        // If the conclusion of the congruence step changed due to the n-ary
        // handling, we obtained for example (= (f (f t1 t2 t3) t4) (f (f t5
        // t6) t7)), which is flattened into the original conclusion (= (f t1
        // t2 t3 t4) (f t5 t6 t7)) via rewriting
        if !CDProof::isSame(&conclusion, &self.d_node) {
            let res = p.getManager().getChecker().checkDebug(
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                std::slice::from_ref(&conclusion),
                std::slice::from_ref(&self.d_node),
                &Node::null(),
            );
            // If rewriting was not able to flatten the rebuilt conclusion into
            // the original one, we give up and use a TRUST_FLATTENING_REWRITE
            // step, generating a proof for the original conclusion d_node such
            // as
            //
            //     Converted EqProof
            //  ----------------------      ------------------- TRUST_FLATTENING_REWRITE
            //     conclusion               conclusion = d_node
            // ------------------------------------------------------- EQ_RESOLVE
            //                       d_node
            //
            //
            //  If rewriting was able to do it, however, we just add the macro
            //  step.
            if res.isNull() {
                let bridgeEq = conclusion.eqNode(&self.d_node);
                p.addTrustedStep(
                    &bridgeEq,
                    TrustId::FLATTENING_REWRITE,
                    &[],
                    &[],
                    false,
                    ASSUME_ONLY,
                );
                p.addStep(
                    &self.d_node,
                    ProofRule::EQ_RESOLVE,
                    &[conclusion, bridgeEq],
                    &[],
                    false,
                    ASSUME_ONLY,
                );
            } else {
                p.addStep(
                    &self.d_node,
                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                    std::slice::from_ref(&conclusion),
                    std::slice::from_ref(&self.d_node),
                    true,
                    ASSUME_ONLY,
                );
            }
        }
        visited.insert(self.d_node.clone(), self.d_node.clone());
        self.d_node.clone()
    }
}
