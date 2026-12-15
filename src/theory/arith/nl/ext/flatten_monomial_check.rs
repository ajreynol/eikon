//! Port of src/theory/arith/nl/ext/flatten_monomial_check.{h,cpp}: the
//! check for flattening monomials.
//!
//! The check holds the arithmetic state and inference manager by `Weak`
//! (cvc5's references; docs/porting.md, "Ownership"). Trace output is
//! omitted, as in the safe build. `mvs`, `baseTerms` and `ff` are eikon's
//! hash sets: `baseTerms` is iterated only to map each of its terms to the
//! same representative, which does not depend on the order, and the others
//! only answer membership.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::configuration::Configuration;
use crate::base::pointer::Pointer;
use crate::base::std_random::shuffle;
use crate::expr::term_context::TermContext;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::arith_subs::{ArithSubs, ArithSubsTermContext};
use crate::theory::arith::inference_manager::InferenceManager;
use crate::theory::arith::nl::nl_lemma_utils::NlLemma;
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory_state::TheoryState;
use crate::theory::uf::equality_engine_iterator::{EqClassIterator, EqClassesIterator};
use crate::util::hash::HashSet;
use crate::util::random::Random;
use crate::{Assert, Kind, Node, ProofRule, Rational};

/// A proof generator for lemmas added by the flatten monomial class.
struct FlattenMonProofGenerator {
    base: EnvObj,
}

impl FlattenMonProofGenerator {
    fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }
}

impl ProofGenerator for FlattenMonProofGenerator {
    /// getProofFor, which expects a lemma for the form
    ///   x1 = t1 ^ ... xn = tn => s1 = s2
    /// where s1 and s2 are multiplication terms.
    /// We add the proof:
    /// ...                                           ...
    /// -------- convert  --------- ARITH_POLY_NORM   --------- convert, SYMM
    /// s1 = s1r          s1r = s2r                   s2r = s2
    /// ------------------------------------------------------ TRANS
    /// s1 = s2
    /// -------------------------------- SCOPE
    /// x1 = t1 ^ ... xn = tn => s1 = s2
    ///
    /// where the convert steps use the equalities as rewrite steps.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Assert!(fact.getKind() == Kind::IMPLIES);
        let env = self.base.env();
        let pnm = env.getProofNodeManager()?;
        // Since we use the applyArith routine, we must use a term context
        // object that defines in which contexts to apply the rewrite
        // (ArithSubsTermContext).
        let astc: Rc<dyn TermContext> = Rc::new(ArithSubsTermContext::default());
        let tcnv = TConvProofGenerator::new(
            &env,
            None,
            Some(TConvPolicy::FIXPOINT),
            Some(TConvCachePolicy::NEVER),
            Some("FlattenMonTConv"),
            Some(&astc),
            None,
        );
        let cdp = Rc::new(CDProof::new(&pnm, None, "CDProof", true));
        let mut antec: Vec<Node> = Vec::new();
        if fact[0].getKind() == Kind::AND {
            antec.extend(fact[0].begin().map(Node::from));
        } else {
            antec.push(Node::from(&fact[0]));
        }
        let cdpg = cdp.clone() as Rc<dyn ProofGenerator>;
        for a in &antec {
            Assert!(a.getKind() == Kind::EQUAL);
            tcnv.addRewriteStep(
                &Node::from(&a[0]),
                &Node::from(&a[1]),
                Some(&cdpg),
                None,
                None,
                None,
                None,
            );
        }
        let conc = Node::from(&fact[1]);
        let pfn1 = tcnv.getProofForRewriting(&Node::from(&conc[0]));
        let pfn2 = tcnv.getProofForRewriting(&Node::from(&conc[1]));
        let res1 = pfn1.getResult();
        let res2 = pfn2.getResult();
        if PolyNorm::isArithPolyNorm(&res1[1], &res2[1]) {
            cdp.addProof(&pfn1, CDPOverwrite::ASSUME_ONLY, false);
            cdp.addProof(&pfn2, CDPOverwrite::ASSUME_ONLY, false);
            let res2s = res2[1].eqNode(&res2[0]);
            cdp.addStep(
                &res2s,
                ProofRule::SYMM,
                std::slice::from_ref(&res2),
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let concr = res1[1].eqNode(&res2[1]);
            cdp.addStep(
                &concr,
                ProofRule::ARITH_POLY_NORM,
                &[],
                std::slice::from_ref(&concr),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                &conc,
                ProofRule::TRANS,
                &[res1, concr, res2s],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            cdp.addStep(
                fact,
                ProofRule::SCOPE,
                std::slice::from_ref(&conc),
                &antec,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        } else {
            cdp.addTrustedStep(
                fact,
                TrustId::ARITH_NL_FLATTEN_MON_LEMMA,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        "FlattenMonProofGenerator".to_owned()
    }
}

/// The flatten monomial check routine, which reasons about the
/// associativity of multiplication.
///
/// As a summary, this routine scans equivalence classes to build a
/// substitution, applies this substitution to non-linear multiplication
/// terms and derives equalities. For example, given equivalence classes:
/// { x, u*w, x*t }
/// { v, z*w }
/// { v*u }
/// { x*z }
/// { j, i }
/// We may infer the substitution { x -> u*w, v -> z*w, j -> i }. Applying
/// this substitution to v*u and rewriting gives z*w*u, similarly to x*z we
/// gives z*w*u. Hence we infer the lemma:
///   x = u*w ^ v = z*w => v*u = x*z
///
/// Note that equivalence classes with no variables are normalized such that
/// all variables in that class map to a representative variable. In the
/// above example, this would allow us to infer the lemma e.g.
/// i=j => i*j*j = j*j*j.
///
/// Note that we ignore cyclic substitutions. For instance we could have
/// inferred x -> x*t in the example above, but do not since this is cyclic.
///
/// Furthermore note that 1 is treated as the empty monomial; all other
/// constants are ignored.
pub struct FlattenMonomialCheck {
    base: EnvObj,
    /// A reference to the arithmetic state object
    d_astate: Weak<dyn TheoryState>,
    /// The inference manager that we push conflicts and lemmas to.
    d_im: Weak<InferenceManager>,
    /// Proof generator
    d_pfgen: Option<Rc<dyn ProofGenerator>>,
}

impl FlattenMonomialCheck {
    pub fn new(env: &Rc<Env>, astate: &Weak<dyn TheoryState>, im: &Weak<InferenceManager>) -> Self {
        let d_pfgen: Option<Rc<dyn ProofGenerator>> = if env.isTheoryProofProducing() {
            Some(Rc::new(FlattenMonProofGenerator::new(env)))
        } else {
            None
        };
        Self {
            base: EnvObj::new(env),
            d_astate: astate.clone(),
            d_im: im.clone(),
            d_pfgen,
        }
    }

    /// Check flattening of monomials, as described above, which may add a
    /// pending lemma to the inference manager.
    /// @param mvec The list of variables appearing in monomials.
    pub fn check(&self, mvec: &[Node]) {
        let mvs: HashSet<Node> = mvec.iter().cloned().collect();
        let r#as = ArithSubs::default();
        let mut repsProcessed: BTreeMap<Node, Node> = BTreeMap::new();
        // Mapping normalized terms t to the term s such that applying the
        // substitution as to s gives t.
        let mut ffMap: BTreeMap<Node, Node> = BTreeMap::new();
        let astate = self.d_astate.get();
        let ee = astate
            .getEqualityEngine()
            .expect("arithmetic has an equality engine");
        let rone = Rational::from(1);
        for vr in EqClassesIterator::new(&ee) {
            if !vr.getType(None).isRealOrInt() {
                continue;
            }
            // find a legal non-linear mult term in its equivalence class
            let mut baseTerms: HashSet<Node> = HashSet::default();
            let mut nlTerms: Vec<Node> = Vec::new();
            let mut one = Node::null();
            let mut firstBaseTerm = Node::null();
            for n in EqClassIterator::new(&vr, &ee) {
                if n.getKind() == Kind::NONLINEAR_MULT {
                    nlTerms.push(n);
                } else if n.isConst() {
                    if *n.getConst::<Rational>() == rone {
                        one = n;
                    }
                    // ignore other constants
                } else if mvs.contains(&n) {
                    // note we only care about variables that appear in
                    // monomials (in mvs)
                    baseTerms.insert(n.clone());
                    if firstBaseTerm.isNull() {
                        firstBaseTerm = n;
                    }
                }
            }
            let mut rep = Node::null();
            // one is always used as the representative, which is intuitively
            // the empty multiplication
            if !one.isNull() {
                rep = one;
                nlTerms.clear();
            }
            // First, we normalize all non-linear terms in this equivalence
            // class. We also track a representative in case it is necessary
            // below.
            // Note there are multiple choices for which non-linear term to
            // consider. We choose only one of them here, and randomize the
            // choice, since we want to increase the diversity of substitutions
            // we consider.
            shuffle(&mut nlTerms, &*Random::getRandom());
            // try to find an NL term that does not induce a cycle with any
            // baseTerm
            for n in &nlTerms {
                let ns = self.base.rewrite(&r#as.applyArith(n, None));
                let mut ff: HashSet<Node> = HashSet::default();
                Assert!(ns.getKind() != Kind::MULT);
                if ns.getKind() == Kind::NONLINEAR_MULT {
                    ff.extend(ns.begin().map(Node::from));
                } else {
                    ff.insert(ns.clone());
                }
                let mut cyclic = false;
                for f in &ff {
                    if baseTerms.contains(f) {
                        cyclic = true;
                        break;
                    }
                }
                if !cyclic {
                    rep = ns.clone();
                }
                // add to flatten map, which may recognize an inference
                self.addToFlattenMonMap(&ns, n, &mut ffMap, &repsProcessed);
            }
            // Now check to see if we need to update the substitution.
            if baseTerms.is_empty() {
                // don't care
                continue;
            }
            if rep.isNull() {
                if baseTerms.len() == 1 {
                    // don't care
                    continue;
                }
                rep = firstBaseTerm;
            }
            Assert!(!rep.isNull());
            // map all base terms to representative
            let asTmp = ArithSubs::default();
            for b in &baseTerms {
                if *b != rep {
                    asTmp.add(b, Some(&rep));
                }
            }
            // apply to range
            let range: Vec<Node> = r#as.d_subs.borrow().clone();
            let range: Vec<Node> = range.iter().map(|s| asTmp.applyArith(s, None)).collect();
            *r#as.d_subs.borrow_mut() = range;
            r#as.append(&asTmp);
            repsProcessed.insert(vr.clone(), rep);
            let mut ffMapNew: BTreeMap<Node, Node> = BTreeMap::new();
            let mut ffMapOld: Vec<Node> = Vec::new();
            for (f, orig) in &ffMap {
                let mut fnew = asTmp.applyArith(f, None);
                if fnew != *f {
                    fnew = self.base.rewrite(&fnew);
                    ffMapNew.insert(fnew, orig.clone());
                    ffMapOld.push(f.clone());
                }
            }
            for f in &ffMapOld {
                ffMap.remove(f);
            }
            for (f, orig) in &ffMapNew {
                self.addToFlattenMonMap(f, orig, &mut ffMap, &repsProcessed);
            }
        }
    }

    /// Add to the flattened map. May add a lemma if ns already exists in the
    /// mapping ffMap.
    /// @param ns The normalized form of a term.
    /// @param n The original form of ns, prior to substitution + rewriting.
    /// @param ffMap A map from normalized terms to their original forms.
    /// @param repEq Mapping from representatives of the equality engine to
    /// the term chosen for the substitution.
    fn addToFlattenMonMap(
        &self,
        ns: &Node,
        n: &Node,
        ffMap: &mut BTreeMap<Node, Node>,
        repEq: &BTreeMap<Node, Node>,
    ) {
        let Some(on) = ffMap.get(ns).cloned() else {
            ffMap.insert(ns.clone(), n.clone());
            return;
        };
        let astate = self.d_astate.get();
        // if not already equal
        if astate.areEqual(n, &on) {
            return;
        }
        // otherwise infer they are equal
        let mut toProcess: Vec<Node> = vec![n.clone(), on.clone()];
        let mut processed: HashSet<Node> = HashSet::default();
        let mut exp: Vec<Node> = Vec::new();
        let mut i = 0;
        // expand
        while i < toProcess.len() {
            let v = toProcess[i].clone();
            i += 1;
            if !processed.insert(v.clone()) {
                continue;
            }
            if v.getKind() == Kind::NONLINEAR_MULT {
                toProcess.extend(v.begin().map(Node::from));
                continue;
            }
            // get the representative via arithmetic state, which note may be
            // a no-op if v is not in the equality engine.
            let vr = Node::from(&astate.getRepresentative(&v));
            if let Some(r) = repEq.get(&vr)
                && *r != v
            {
                exp.push(v.eqNode(r));
                toProcess.push(r.clone());
            }
        }
        let nm = self.base.nodeManager();
        let conc = on.eqNode(n);
        // double check that the substitution implies the conclusion is equal
        if Configuration::isAssertionBuild() {
            let r#as = ArithSubs::default();
            for e in &exp {
                let asTmp = ArithSubs::default();
                let es = r#as.applyArith(&Node::from(&e[1]), None);
                asTmp.add(&Node::from(&e[0]), Some(&es));
                Assert!(!ArithSubs::hasArithSubterm(&es, &e[0], None));
                let range: Vec<Node> = r#as.d_subs.borrow().clone();
                let range: Vec<Node> = range.iter().map(|s| asTmp.applyArith(s, None)).collect();
                *r#as.d_subs.borrow_mut() = range;
                r#as.append(&asTmp);
            }
            let concs1 = self
                .base
                .rewrite(&r#as.applyArith(&Node::from(&conc[0]), None));
            let concs2 = self
                .base
                .rewrite(&r#as.applyArith(&Node::from(&conc[1]), None));
            Assert!(concs1 == concs2);
        }
        let lemf = nm.mkNode(Kind::IMPLIES, (&nm.mkAnd(&exp), &conc));
        let lem = NlLemma::new(
            InferenceId::ARITH_NL_FLATTEN_MON,
            &lemf,
            LemmaProperty::NONE,
            self.d_pfgen.as_ref(),
        );
        self.d_im.get().addPendingLemma(Rc::new(lem), None);
    }
}
