//! Port of src/theory/arith/nl/ext/factoring_check.{h,cpp}: the check for
//! factoring lemmas.
//!
//! The check holds ExtState by `Weak` (cvc5's `ExtState*`) and its skolems
//! in a cell (docs/porting.md, "Ownership"). Trace output is omitted, as in
//! the safe build. Left out: `d_zero`, which nothing sets or reads
//! (docs/cvc5-changes.md, "Code that nothing reaches").

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node_algorithm::getCongRule;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_proof_utilities::addArithPolyNormRel;
use crate::theory::arith::nl::ext::ext_state::ExtState;
use crate::theory::inference_id::InferenceId;
use crate::{Assert, Kind, Node, ProofRule, Rational};

pub struct FactoringCheck {
    base: EnvObj,
    /// Basic data that is shared with other checks
    d_data: Weak<ExtState>,
    /// maps nodes to their factor skolems
    d_factor_skolem: RefCell<BTreeMap<Node, Node>>,
    d_one: Node,
}

impl FactoringCheck {
    pub fn new(env: &Rc<Env>, data: &Weak<ExtState>) -> Self {
        let base = EnvObj::new(env);
        let d_one = base.nodeManager().mkConstReal(&Rational::from(1));
        Self {
            base,
            d_data: data.clone(),
            d_factor_skolem: RefCell::new(BTreeMap::new()),
            d_one,
        }
    }

    /// check factoring
    ///
    /// Returns a set of valid theory lemmas, based on a
    /// lemma schema that states a relationship between monomials
    /// with common factors that occur in the same constraint.
    ///
    /// Examples:
    ///
    /// x*z+y*z > t => ( k = x + y ^ k*z > t )
    ///
    ///   ...where k is fresh and x*z + y*z > t is a
    ///      constraint that occurs in the current context.
    pub fn check(&self, asserts: &[Node], false_asserts: &[Node]) {
        let nm = self.base.nodeManager();
        let data = self.d_data.get();
        for lit in asserts {
            let polarity = lit.getKind() != Kind::NOT;
            let atom = if lit.getKind() == Kind::NOT {
                Node::from(&lit[0])
            } else {
                lit.clone()
            };
            data.d_model.get().computeConcreteModelValue(lit);
            // Only consider literals that are in false_asserts.
            let considerLit = false_asserts.contains(lit);

            if considerLit {
                let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
                if ArithMSum::getMonomialSumLit(&atom, &mut msum) {
                    let mut factor_to_mono: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
                    let mut factor_to_mono_orig: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
                    for (m, c) in &msum {
                        if !m.isNull() && m.getKind() == Kind::NONLINEAR_MULT {
                            let mut children: Vec<Node> = Vec::new();
                            for i in 0..m.getNumChildren() {
                                children.push(Node::from(&m[i]));
                            }
                            let mut processed: BTreeMap<Node, bool> = BTreeMap::new();
                            for i in 0..m.getNumChildren() {
                                if !processed.contains_key(&m[i]) {
                                    processed.insert(Node::from(&m[i]), true);
                                    children[i] = self.d_one.clone();
                                    if !c.isNull() {
                                        children.push(c.clone());
                                    }
                                    let mut val = nm.mkNode(Kind::MULT, &children);
                                    if !c.isNull() {
                                        children.pop();
                                    }
                                    children[i] = Node::from(&m[i]);
                                    val = self.base.rewrite(&val);
                                    factor_to_mono
                                        .entry(Node::from(&m[i]))
                                        .or_default()
                                        .push(val);
                                    factor_to_mono_orig
                                        .entry(Node::from(&m[i]))
                                        .or_default()
                                        .push(m.clone());
                                }
                            }
                        }
                    }
                    for (x, monos) in factor_to_mono.iter_mut() {
                        if monos.len() == 1
                            && let Some(c) = msum.get(x)
                        {
                            monos.push(if c.isNull() {
                                self.d_one.clone()
                            } else {
                                c.clone()
                            });
                            factor_to_mono_orig
                                .entry(x.clone())
                                .or_default()
                                .push(x.clone());
                        }
                        if monos.len() <= 1 {
                            continue;
                        }
                        let mut sum = nm.mkNode(Kind::ADD, &*monos);
                        sum = self.base.rewrite(&sum);
                        // remove TO_REAL if necessary here
                        if sum.getKind() == Kind::TO_REAL {
                            sum = Node::from(&sum[0]);
                        }
                        let proof: Option<Rc<CDProof>> = if data.isProofEnabled() {
                            Some(data.getProof())
                        } else {
                            None
                        };
                        let kf = self.getFactorSkolem(&sum, proof.as_ref());
                        let mut poly: Vec<Node> = Vec::new();
                        poly.push(nm.mkNode(Kind::MULT, (x, &kf)));
                        let itfo = factor_to_mono_orig.get(x);
                        Assert!(itfo.is_some());
                        let itfo = itfo.expect("factor_to_mono_orig has x");
                        for (m, c) in &msum {
                            if !itfo.contains(m) {
                                poly.push(ArithMSum::mkCoeffTerm(
                                    c,
                                    if m.isNull() { &self.d_one } else { m },
                                ));
                            }
                        }
                        let polyn = if poly.len() == 1 {
                            poly[0].clone()
                        } else {
                            nm.mkNode(Kind::ADD, &poly)
                        };
                        let zero = NodeManager::mkConstRealOrInt_type(
                            &polyn.getType(None),
                            &Rational::from(0),
                        );
                        let mut conc_lit = nm.mkNode(atom.getKind(), (&polyn, &zero));
                        conc_lit = self.base.rewrite(&conc_lit);
                        if !polarity {
                            conc_lit = conc_lit.negate();
                        }

                        let lemma_disj = vec![conc_lit, lit.negate()];
                        let flem = nm.mkNode(Kind::OR, &lemma_disj);
                        if let Some(proof) = &proof {
                            let k_eq = kf.eqNode(&sum);
                            let split = nm.mkNode(Kind::OR, (lit, &lit.notNode()));
                            proof.addStep(
                                &split,
                                ProofRule::SPLIT,
                                &[],
                                std::slice::from_ref(lit),
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            // The atom of the given literal and the atom of
                            // the conclusion where the factor skolem is
                            // replaced by its definition may be equivalent up
                            // to polynomial normalization only, and not under
                            // rewriting alone. We prove the equivalence via
                            // ARITH_POLY_NORM_REL in that case.
                            let polyns = polyn.substitute(&kf, &sum, None);
                            let katoms = nm.mkNode(atom.getKind(), (&polyns, &zero));
                            // Note that the literals are negated when polarity
                            // is false, in which case the equivalence is lifted
                            // to the negations.
                            let cl = if polarity { katoms } else { katoms.notNode() };
                            if addArithPolyNormRel(proof, lit, &cl) {
                                let equiv = lit.eqNode(&cl);
                                let nlit = lit.notNode();
                                let rrefl = nlit.eqNode(&nlit);
                                proof.addStep(
                                    &rrefl,
                                    ProofRule::REFL,
                                    &[],
                                    std::slice::from_ref(&nlit),
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                // flems is flem where the factor skolem is
                                // expanded and the literals are in the order of
                                // split
                                let flems = nm.mkNode(Kind::OR, (&cl, &nlit));
                                let mut cargs2: Vec<Node> = Vec::new();
                                let cr2 = getCongRule(&split, &mut cargs2);
                                let dequiv = split.eqNode(&flems);
                                proof.addStep(
                                    &dequiv,
                                    cr2,
                                    &[equiv, rrefl],
                                    &cargs2,
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                proof.addStep(
                                    &flems,
                                    ProofRule::EQ_RESOLVE,
                                    &[split, dequiv],
                                    &[],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                // The final step accounts for the definition of
                                // the factor skolem, double negation and the
                                // order of the disjunction.
                                proof.addStep(
                                    &flem,
                                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                                    &[flems, k_eq],
                                    std::slice::from_ref(&flem),
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                            } else {
                                proof.addStep(
                                    &flem,
                                    ProofRule::MACRO_SR_PRED_TRANSFORM,
                                    &[split, k_eq],
                                    std::slice::from_ref(&flem),
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                            }
                        }
                        let pg = proof.map(|p| p as Rc<dyn ProofGenerator>);
                        data.d_im.get().addPendingLemma_node(
                            &flem,
                            InferenceId::ARITH_NL_FACTOR,
                            pg.as_ref(),
                            None,
                            None,
                        );
                    }
                }
            }
        }
    }

    /// Introduces a new purification skolem k for n and adds k=n as lemma.
    /// If proof is not nullptr, it proves this lemma via MACRO_SR_PRED_INTRO.
    fn getFactorSkolem(&self, n: &Node, proof: Option<&Rc<CDProof>>) -> Node {
        let found = self.d_factor_skolem.borrow().get(n).cloned();
        let k = match found {
            None => {
                let k = SkolemManager::mkPurifySkolem(n);
                let k_eq = k.eqNode(n);
                let pg = proof.map(|p| p.clone() as Rc<dyn ProofGenerator>);
                self.d_data.get().d_im.get().addPendingLemma_node(
                    &k_eq,
                    InferenceId::ARITH_NL_FACTOR,
                    pg.as_ref(),
                    None,
                    None,
                );
                self.d_factor_skolem
                    .borrow_mut()
                    .insert(n.clone(), k.clone());
                k
            }
            Some(k) => k,
        };
        if let Some(proof) = proof {
            let k_eq = k.eqNode(n);
            proof.addStep(
                &k_eq,
                ProofRule::MACRO_SR_PRED_INTRO,
                &[],
                std::slice::from_ref(&k_eq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        k
    }
}
