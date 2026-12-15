//! Port of src/theory/arith/nl/ext/monomial_check.{h,cpp}: the checks for
//! monomial signs and magnitudes.
//!
//! The check holds ExtState by `Weak` (cvc5's `ExtState*`) and its maps in
//! cells (docs/porting.md, "Ownership"). The overload of `compareMonomial`
//! that takes the indices of the factors is `compareMonomial_index`. Trace
//! output, and the `toString` functions only tracing calls, are omitted, as
//! in the safe build.
//!
//! `setMonomialFactor` fills ExtState's `d_mono_diff`, which only the
//! unreached `checkResBounds` reads; it stays, as the monomials it makes
//! take node ids, which order cvc5's maps.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashset::CDHashSet;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_utilities::{castToReal, mkEquality, mkOne, mkZero};
use crate::theory::arith::nl::ext::arith_nl_compare_proof_gen::ArithNlCompareProofGenerator;
use crate::theory::arith::nl::ext::ext_state::ExtState;
use crate::theory::arith::nl::ext::monomial::NodeMultiset;
use crate::theory::arith::nl::nl_lemma_utils::{SortNlModel, orderingOf};
use crate::theory::inference_id::InferenceId;
use crate::theory::lemma_property::LemmaProperty;
use crate::theory::theory_inference::SimpleTheoryLemma;
use crate::{Assert, Kind, Node, ProofRule, Rational};

/// The kind of magnitude comparison performed by
/// MonomialCheck::checkMagnitude.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum MagnitudeCompareMode {
    /// Compare monomials against one.
    ONE,
    /// Compare monomials against variables.
    VARIABLE,
    /// Compare monomials against other monomials.
    MONOMIAL,
}

/// The sign of a monomial with respect to zero.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum MonomialSign {
    NEGATIVE,
    ZERO,
    POSITIVE,
}

fn getMonomialSign(sign: i32) -> MonomialSign {
    Assert!((-1..=1).contains(&sign));
    if sign < 0 {
        return MonomialSign::NEGATIVE;
    }
    if sign > 0 {
        return MonomialSign::POSITIVE;
    }
    MonomialSign::ZERO
}

fn multiplySigns(lhs: MonomialSign, rhs: MonomialSign) -> MonomialSign {
    Assert!(lhs != MonomialSign::ZERO);
    Assert!(rhs != MonomialSign::ZERO);
    if lhs == rhs {
        MonomialSign::POSITIVE
    } else {
        MonomialSign::NEGATIVE
    }
}

fn kindForSign(sign: MonomialSign) -> Kind {
    Assert!(sign != MonomialSign::ZERO);
    if sign == MonomialSign::POSITIVE {
        Kind::GT
    } else {
        Kind::LT
    }
}

type CompareInferenceMap = BTreeMap<Kind, BTreeMap<Node, BTreeMap<Node, Node>>>;

type NodeSet = CDHashSet<Node>;

pub struct MonomialCheck {
    base: EnvObj,
    /// Basic data that is shared with other checks
    d_data: Weak<ExtState>,
    /// Monomials for which we have emitted initial zero-sign lemmas.
    d_initRefine: NodeSet,
    d_ms_proc: RefCell<BTreeMap<Node, bool>>,
    // ordering, stores variables and 0,1,-1
    d_order_vars: RefCell<NodeMultiset>,
    d_order_points: Vec<Node>,
    // list of monomials with factors whose model value is non-constant in
    // model
    //  e.g. y*cos( x )
    d_m_nconst_factor: RefCell<BTreeMap<Node, bool>>,
    /// A proof generator for MACRO_ARITH_NL_COMPARISON steps
    d_ancPfGen: Option<Rc<ArithNlCompareProofGenerator>>,
}

impl MonomialCheck {
    pub fn new(env: &Rc<Env>, data: &Rc<ExtState>) -> Self {
        let base = EnvObj::new(env);
        let d_initRefine = CDHashSet::new(&base.userContext());
        let d_ancPfGen = if env.isTheoryProofProducing() {
            Some(Rc::new(ArithNlCompareProofGenerator::new(env)))
        } else {
            None
        };
        let d_order_points = vec![
            data.d_neg_one.clone(),
            data.d_zero.clone(),
            data.d_one.clone(),
        ];
        Self {
            base,
            d_data: Rc::downgrade(data),
            d_initRefine,
            d_ms_proc: RefCell::new(BTreeMap::new()),
            d_order_vars: RefCell::new(BTreeMap::new()),
            d_order_points,
            d_m_nconst_factor: RefCell::new(BTreeMap::new()),
            d_ancPfGen,
        }
    }

    pub fn init(&self, xts: &[Node]) {
        self.d_ms_proc.borrow_mut().clear();
        self.d_m_nconst_factor.borrow_mut().clear();
        let data = self.d_data.get();
        let model = data.d_model.get();

        for a in xts {
            if a.getKind() == Kind::NONLINEAR_MULT {
                let varList = data.d_mdb.getVariableList(a);
                for v in &varList {
                    let mvk = model.computeAbstractModelValue(v);
                    if !mvk.isConst() {
                        self.d_m_nconst_factor.borrow_mut().insert(a.clone(), true);
                    }
                }
            }
        }

        for c in &self.d_order_points {
            model.computeConcreteModelValue(c);
            model.computeAbstractModelValue(c);
        }
    }

    /// check initial monomial sign lemmas
    ///
    /// Eagerly adds the zero-sign lemma
    ///     v = 0 => a = 0
    /// for every monomial in the given list and every factor v of it, once
    /// per monomial per user context. Each monomial must already be
    /// registered with d_data->d_mdb. Independent of the current linear
    /// model, this is intended to reduce instability caused by reactive
    /// sign-lemma generation.
    pub fn checkInitialRefine(&self, monomials: &[Node]) {
        let nm = self.base.nodeManager();
        let data = self.d_data.get();
        for a in monomials {
            if self.d_initRefine.contains(a) {
                continue;
            }
            self.d_initRefine.insert(a);
            let zeroA = mkZero(&a.getType(None));
            let vla = data.d_mdb.getVariableList(a);
            for v in &vla {
                let prem = v.eqNode(&mkZero(&v.getType(None)));
                let conc = a.eqNode(&zeroA);
                let lemma = nm.mkNode(Kind::IMPLIES, (&prem, &conc));
                let mut proof: Option<Rc<dyn ProofGenerator>> = None;
                if data.isProofEnabled() {
                    let pf = data.getProof();
                    pf.addStep(
                        &conc,
                        ProofRule::MACRO_SR_PRED_INTRO,
                        std::slice::from_ref(&prem),
                        std::slice::from_ref(&conc),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    pf.addStep(
                        &lemma,
                        ProofRule::SCOPE,
                        std::slice::from_ref(&conc),
                        std::slice::from_ref(&prem),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    proof = Some(pf);
                }
                data.d_im.get().addPendingLemma_node(
                    &lemma,
                    InferenceId::ARITH_NL_SIGN,
                    proof.as_ref(),
                    None,
                    None,
                );
            }
        }
    }

    /// check monomial sign
    ///
    /// Returns a set of valid theory lemmas, based on a
    /// lemma schema which ensures that non-linear monomials
    /// respect sign information based on their facts.
    /// For more details, see Section 5 of "Design Theory
    /// Solvers with Extensions" by Reynolds et al., FroCoS 2017,
    /// Figure 5, this is the schema "Sign".
    ///
    /// Examples:
    ///
    /// x > 0 ^ y > 0 => x*y > 0
    /// x < 0 => x*y*y < 0
    /// x = 0 => x*y*z = 0
    pub fn checkSign(&self) {
        let data = self.d_data.get();
        let ms = data.d_ms.borrow().clone();
        for a in &ms {
            if !self.d_ms_proc.borrow().contains_key(a) {
                let mut exp: Vec<Node> = Vec::new();
                if !self.d_m_nconst_factor.borrow().contains_key(a) {
                    let sign = self.compareSign(a, a, 0, MonomialSign::POSITIVE, &mut exp);
                    if sign == MonomialSign::ZERO {
                        self.d_ms_proc.borrow_mut().insert(a.clone(), true);
                    }
                }
            }
        }
    }

    /// check monomial magnitude
    ///
    /// Returns a set of valid theory lemmas, based on a
    /// lemma schema which ensures that comparisons between
    /// non-linear monomials respect the magnitude of their
    /// factors.
    /// For more details, see Section 5 of "Design Theory
    /// Solvers with Extensions" by Reynolds et al., FroCoS 2017,
    /// Figure 5, this is the schema "Magnitude".
    ///
    /// Examples:
    ///
    /// |x|>|y| => |x*z|>|y*z|
    /// |x|>|y| ^ |z|>|w| ^ |x|>=1 => |x*x*z*u|>|y*w|
    ///
    /// Argument mode indicates the class of inferences to perform for the
    /// (non-linear) monomials in the vector d_ms:
    /// - ONE: compare non-linear monomials against 1
    /// - VARIABLE: compare non-linear monomials against variables
    /// - MONOMIAL: compare non-linear monomials against other non-linear
    ///   monomials
    pub fn checkMagnitude(&self, mode: MagnitudeCompareMode) {
        let data = self.d_data.get();
        // ensure information is setup
        if mode == MagnitudeCompareMode::ONE {
            // sort by absolute values of abstract model values
            let mut vars = data.d_ms_vars.borrow().clone();
            let mut order = NodeMultiset::new();
            self.assignOrderIds(&mut vars, &mut order, false, true);
            *data.d_ms_vars.borrow_mut() = vars;
            *self.d_order_vars.borrow_mut() = order;

            // sort individual variable lists
            let ms = data.d_ms.borrow().clone();
            data.d_mdb.sortVariablesByModel(&ms, &data.d_model.get());
        }

        let mut lemmas: Vec<SimpleTheoryLemma> = Vec::new();
        // if (x,y,L) in cmp_infers, then x > y inferred as conclusion of L
        // in lemmas
        let mut cmp_infers: CompareInferenceMap = BTreeMap::new();
        let ms = data.d_ms.borrow().clone();
        for (j, a) in ms.iter().enumerate() {
            if !self.d_ms_proc.borrow().contains_key(a)
                && !self.d_m_nconst_factor.borrow().contains_key(a)
            {
                if mode == MagnitudeCompareMode::ONE {
                    // compare magnitude against 1
                    let mut exp: Vec<Node> = Vec::new();
                    let mut a_exp_proc = NodeMultiset::new();
                    let mut b_exp_proc = NodeMultiset::new();
                    self.compareMonomial(
                        a,
                        a,
                        &mut a_exp_proc,
                        &data.d_one,
                        &data.d_one,
                        &mut b_exp_proc,
                        &mut exp,
                        &mut lemmas,
                        &mut cmp_infers,
                    );
                } else {
                    let mea = data.d_mdb.getMonomialExponentMap(a);
                    if mode == MagnitudeCompareMode::VARIABLE {
                        // could compare not just against containing variables?
                        // compare magnitude against variables
                        let ms_vars = data.d_ms_vars.borrow().clone();
                        for v in &ms_vars {
                            let mvcv = data.d_model.get().computeConcreteModelValue(v);
                            if mvcv.isConst() {
                                let mut exp: Vec<Node> = Vec::new();
                                let mut a_exp_proc = NodeMultiset::new();
                                let mut b_exp_proc = NodeMultiset::new();
                                if mea.contains_key(v) {
                                    a_exp_proc.insert(v.clone(), 1);
                                    b_exp_proc.insert(v.clone(), 1);
                                    self.setMonomialFactor(a, v, &a_exp_proc);
                                    self.setMonomialFactor(v, a, &b_exp_proc);
                                    self.compareMonomial(
                                        a,
                                        a,
                                        &mut a_exp_proc,
                                        v,
                                        v,
                                        &mut b_exp_proc,
                                        &mut exp,
                                        &mut lemmas,
                                        &mut cmp_infers,
                                    );
                                }
                            }
                        }
                    } else {
                        // compare magnitude against other non-linear monomials
                        for b in ms.iter().skip(j + 1) {
                            //(signs[a]==signs[b])==(r==0)
                            if !self.d_ms_proc.borrow().contains_key(b)
                                && !self.d_m_nconst_factor.borrow().contains_key(b)
                            {
                                let meb = data.d_mdb.getMonomialExponentMap(b);

                                let mut exp: Vec<Node> = Vec::new();
                                // take common factors of monomials, set minimum
                                // of common exponents as processed
                                let mut a_exp_proc = NodeMultiset::new();
                                let mut b_exp_proc = NodeMultiset::new();
                                for (f, ea) in &mea {
                                    if let Some(eb) = meb.get(f) {
                                        let min_exp = if ea > eb { *eb } else { *ea };
                                        a_exp_proc.insert(f.clone(), min_exp);
                                        b_exp_proc.insert(f.clone(), min_exp);
                                    }
                                }
                                if !a_exp_proc.is_empty() {
                                    self.setMonomialFactor(a, b, &a_exp_proc);
                                    self.setMonomialFactor(b, a, &b_exp_proc);
                                }
                                self.compareMonomial(
                                    a,
                                    a,
                                    &mut a_exp_proc,
                                    b,
                                    b,
                                    &mut b_exp_proc,
                                    &mut exp,
                                    &mut lemmas,
                                    &mut cmp_infers,
                                );
                            }
                        }
                    }
                }
            }
        }
        // remove redundant lemmas, e.g. if a > b, b > c, a > c were
        // inferred, discard lemma with conclusion a > c
        // naive
        let mut r_lemmas: crate::util::hash::HashSet<Node> = Default::default();
        for itb in cmp_infers.values() {
            for itc in itb.values() {
                for (c2, l2) in itc {
                    let mut visited: BTreeMap<Node, bool> = BTreeMap::new();
                    for c3 in itc.keys() {
                        if c3 != c2 {
                            let mut exp: Vec<Node> = Vec::new();
                            if Self::cmp_holds(c3, c2, itb, &mut exp, &mut visited) {
                                r_lemmas.insert(l2.clone());
                                break;
                            }
                        }
                    }
                }
            }
        }
        for lem in &lemmas {
            if !r_lemmas.contains(&lem.d_node) {
                data.d_im.get().addPendingLemma_ref(lem, None);
            }
        }
        // could only take maximal lower/minimial lower bounds?
    }

    /// compute the sign of a.
    ///
    /// Calls to this function are such that :
    ///    exp => ( oa = a ^ a <status> 0 )
    ///
    /// This function iterates over the factors of a,
    /// where a_index is the index of the factor in a
    /// we are currently looking at.
    ///
    /// This function returns a status, which indicates
    /// a's relationship to 0.
    /// We add lemmas to lem of the form given by the
    /// lemma schema checkSign(...).
    fn compareSign(
        &self,
        oa: &Node,
        a: &Node,
        a_index: usize,
        status: MonomialSign,
        exp: &mut Vec<Node>,
    ) -> MonomialSign {
        let nm = self.base.nodeManager();
        let data = self.d_data.get();
        let model = data.d_model.get();
        let mvaoa = model.computeAbstractModelValue(oa);
        let vla = data.d_mdb.getVariableList(a);
        if a_index == vla.len() {
            let modelSign = getMonomialSign(mvaoa.getConst::<Rational>().sgn());
            if modelSign != status {
                let zero = mkZero(&oa.getType(None));
                // order the explanation based on the order the variables
                // appear
                let mut varToExp: BTreeMap<Node, Node> = BTreeMap::new();
                for e in exp.iter() {
                    let v = if e.getKind() == Kind::NOT {
                        Node::from(&e[0][0])
                    } else {
                        Node::from(&e[0])
                    };
                    varToExp.insert(v, e.clone());
                }
                let mut expo: Vec<Node> = Vec::new();
                let mut vc = Node::null();
                for v in oa.begin().map(Node::from) {
                    if v != vc {
                        Assert!(varToExp.contains_key(&v));
                        expo.push(varToExp.entry(v.clone()).or_insert_with(Node::null).clone());
                        vc = v;
                    }
                }
                let antec = nm.mkAnd(&expo);
                let conc = nm.mkNode(kindForSign(status), (oa, &zero));
                let lemma = antec.impNode(&conc);
                let mut proof: Option<Rc<dyn ProofGenerator>> = None;
                if data.isProofEnabled() {
                    let pf = data.getProof();
                    let args = vec![antec.clone(), oa.clone()];
                    pf.addStep(
                        &lemma,
                        ProofRule::ARITH_MULT_SIGN,
                        &[],
                        &args,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    proof = Some(pf);
                }
                data.d_im.get().addPendingLemma_node(
                    &lemma,
                    InferenceId::ARITH_NL_SIGN,
                    proof.as_ref(),
                    None,
                    None,
                );
            }
            return status;
        }
        Assert!(a_index < vla.len());
        let av = &vla[a_index];
        let zero = mkZero(&av.getType(None));
        let aexp = data.d_mdb.getExponent(a, av);
        // take current sign in model
        let mvaav = model.computeAbstractModelValue(av);
        let sgn = getMonomialSign(mvaav.getConst::<Rational>().sgn());
        if sgn == MonomialSign::ZERO {
            if getMonomialSign(mvaoa.getConst::<Rational>().sgn()) != MonomialSign::ZERO {
                let prem = av.eqNode(&zero);
                let conc = oa.eqNode(&mkZero(&oa.getType(None)));
                let lemma = prem.impNode(&conc);
                let proof = self.signZeroProof(&data, &prem, &conc, &lemma);
                data.d_im.get().addPendingLemma_node(
                    &lemma,
                    InferenceId::ARITH_NL_SIGN,
                    proof.as_ref(),
                    None,
                    None,
                );
            }
            return MonomialSign::ZERO;
        }
        if aexp % 2 == 0 {
            exp.push(av.eqNode(&zero).negate());
            return self.compareSign(oa, a, a_index + 1, status, exp);
        }
        exp.push(nm.mkNode(kindForSign(sgn), (av, &zero)));
        self.compareSign(oa, a, a_index + 1, multiplySigns(status, sgn), exp)
    }

    /// eikon: the proof of `prem => conc` by MACRO_SR_PRED_INTRO and SCOPE,
    /// which cvc5 writes in place.
    fn signZeroProof(
        &self,
        data: &ExtState,
        prem: &Node,
        conc: &Node,
        lemma: &Node,
    ) -> Option<Rc<dyn ProofGenerator>> {
        if !data.isProofEnabled() {
            return None;
        }
        let pf: Rc<CDProof> = data.getProof();
        pf.addStep(
            conc,
            ProofRule::MACRO_SR_PRED_INTRO,
            std::slice::from_ref(prem),
            std::slice::from_ref(conc),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        pf.addStep(
            lemma,
            ProofRule::SCOPE,
            std::slice::from_ref(conc),
            std::slice::from_ref(prem),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(pf)
    }

    /// compare monomials a and b
    ///
    /// Initially, a call to this function is such that :
    ///    exp => ( oa = a ^ ob = b )
    ///
    /// This function returns true if we can infer a valid
    /// arithmetic lemma of the form :
    ///    P => abs( a ) >= abs( b )
    /// where P is true and abs( a ) >= abs( b ) is false in the
    /// current model.
    ///
    /// This function is implemented by "processing" factors
    /// of monomials a and b until an inference of the above
    /// form can be made. For example, if :
    ///   a = x*x*y and b = z*w
    /// Assuming we are trying to show abs( a ) >= abs( c ),
    /// then if abs( M( x ) ) >= abs( M( z ) ) where M is the current model,
    /// then we can add abs( x ) >= abs( z ) to our explanation, and
    /// mark one factor of x as processed in a, and
    /// one factor of z as processed in b. The number of processed factors of
    /// a and b are stored in a_exp_proc and b_exp_proc respectively.
    ///
    /// cmp_infers stores information that is helpful
    /// in discarding redundant inferences.  For example,
    /// we do not want to infer abs( x ) >= abs( z ) if
    /// we have already inferred abs( x ) >= abs( y ) and
    /// abs( y ) >= abs( z ).
    /// It stores entries of the form (status,t1,t2)->F,
    /// which indicates that we constructed a lemma F that
    /// showed t1 <status> t2.
    ///
    /// We add lemmas to lem of the form given by the
    /// lemma schema checkMagnitude(...).
    #[allow(clippy::too_many_arguments)]
    fn compareMonomial(
        &self,
        oa: &Node,
        a: &Node,
        a_exp_proc: &mut NodeMultiset,
        ob: &Node,
        b: &Node,
        b_exp_proc: &mut NodeMultiset,
        exp: &mut Vec<Node>,
        lem: &mut Vec<SimpleTheoryLemma>,
        cmp_infers: &mut CompareInferenceMap,
    ) -> bool {
        let pexp_size = exp.len();
        if self.compareMonomial_index(
            oa,
            a,
            0,
            a_exp_proc,
            ob,
            b,
            0,
            b_exp_proc,
            Kind::EQUAL,
            exp,
            lem,
            cmp_infers,
        ) {
            return true;
        }
        exp.truncate(pexp_size);
        self.compareMonomial_index(
            ob,
            b,
            0,
            b_exp_proc,
            oa,
            a,
            0,
            a_exp_proc,
            Kind::EQUAL,
            exp,
            lem,
            cmp_infers,
        )
    }

    /// helper function for above
    ///
    /// The difference is the inputs a_index and b_index, which are the
    /// indices of children (factors) in monomials a and b which we are
    /// currently looking at.
    #[allow(clippy::too_many_arguments)]
    fn compareMonomial_index(
        &self,
        oa: &Node,
        a: &Node,
        a_index: usize,
        a_exp_proc: &mut NodeMultiset,
        ob: &Node,
        b: &Node,
        b_index: usize,
        b_exp_proc: &mut NodeMultiset,
        status: Kind,
        exp: &mut Vec<Node>,
        lem: &mut Vec<SimpleTheoryLemma>,
        cmp_infers: &mut CompareInferenceMap,
    ) -> bool {
        Assert!(status == Kind::EQUAL || status == Kind::GT);
        let nm = self.base.nodeManager();
        let data = self.d_data.get();
        let vla = data.d_mdb.getVariableList(a);
        let vlb = data.d_mdb.getVariableList(b);
        if a_index == vla.len() && b_index == vlb.len() {
            // finished, compare absolute value of abstract model values
            let modelCmp = data.d_model.get().compare(oa, ob, false, true);
            let modelStatus = if modelCmp < 0 {
                Kind::LT
            } else if modelCmp == 0 {
                Kind::EQUAL
            } else {
                Kind::GT
            };
            if status != modelStatus {
                if status == Kind::GT {
                    for v in &vla {
                        exp.push(v.eqNode(&mkZero(&v.getType(None))).negate());
                    }
                }
                let conc = self.mkAndNotifyAbsLit(status, oa, ob);
                let clem = nm.mkNode(Kind::IMPLIES, (&nm.mkAnd(exp), &conc));
                // use dedicated proof generator d_ancPfGen
                let pg = self
                    .d_ancPfGen
                    .as_ref()
                    .map(|p| p.clone() as Rc<dyn ProofGenerator>);
                lem.push(SimpleTheoryLemma::new(
                    InferenceId::ARITH_NL_COMPARISON,
                    &clem,
                    LemmaProperty::NONE,
                    pg.as_ref(),
                ));
                cmp_infers
                    .entry(status)
                    .or_default()
                    .entry(oa.clone())
                    .or_default()
                    .insert(ob.clone(), clem);
            }
            return true;
        }
        // get a/b variable information
        let mut av = Node::null();
        let mut aexp = 0;
        let mut avo = 0;
        if a_index < vla.len() {
            av = vla[a_index].clone();
            let aexpTotal = data.d_mdb.getExponent(a, &av);
            let proc = *a_exp_proc.entry(av.clone()).or_insert(0);
            Assert!(proc <= aexpTotal);
            aexp = aexpTotal.wrapping_sub(proc);
            if aexp == 0 {
                return self.compareMonomial_index(
                    oa,
                    a,
                    a_index + 1,
                    a_exp_proc,
                    ob,
                    b,
                    b_index,
                    b_exp_proc,
                    status,
                    exp,
                    lem,
                    cmp_infers,
                );
            }
            Assert!(self.d_order_vars.borrow().contains_key(&av));
            avo = self.orderVar(&av);
        }
        let mut bv = Node::null();
        let mut bexp = 0;
        let mut bvo = 0;
        if b_index < vlb.len() {
            bv = vlb[b_index].clone();
            let bexpTotal = data.d_mdb.getExponent(b, &bv);
            let proc = *b_exp_proc.entry(bv.clone()).or_insert(0);
            Assert!(proc <= bexpTotal);
            bexp = bexpTotal.wrapping_sub(proc);
            if bexp == 0 {
                return self.compareMonomial_index(
                    oa,
                    a,
                    a_index,
                    a_exp_proc,
                    ob,
                    b,
                    b_index + 1,
                    b_exp_proc,
                    status,
                    exp,
                    lem,
                    cmp_infers,
                );
            }
            Assert!(self.d_order_vars.borrow().contains_key(&bv));
            bvo = self.orderVar(&bv);
        }
        // get "one" information
        Assert!(self.d_order_vars.borrow().contains_key(&data.d_one));
        let ovo = self.orderVar(&data.d_one);

        //--- cases
        if av.isNull() {
            if bvo <= ovo {
                // can multiply b by <=1
                let one = mkOne(&bv.getType(None), None);
                let k = if bvo == ovo { Kind::EQUAL } else { Kind::GT };
                exp.push(self.mkAndNotifyAbsLit(k, &one, &bv));
                return self.compareMonomial_index(
                    oa,
                    a,
                    a_index,
                    a_exp_proc,
                    ob,
                    b,
                    b_index + 1,
                    b_exp_proc,
                    if bvo == ovo { status } else { Kind::GT },
                    exp,
                    lem,
                    cmp_infers,
                );
            }
            return false;
        } else if bv.isNull() {
            if avo >= ovo {
                // can multiply a by >=1
                let one = mkOne(&av.getType(None), None);
                let k = if avo == ovo { Kind::EQUAL } else { Kind::GT };
                exp.push(self.mkAndNotifyAbsLit(k, &av, &one));
                return self.compareMonomial_index(
                    oa,
                    a,
                    a_index + 1,
                    a_exp_proc,
                    ob,
                    b,
                    b_index,
                    b_exp_proc,
                    if avo == ovo { status } else { Kind::GT },
                    exp,
                    lem,
                    cmp_infers,
                );
            }
            return false;
        }
        Assert!(!av.isNull() && !bv.isNull());
        if avo >= bvo {
            if bvo < ovo && avo >= ovo {
                // do avo>=1 instead
                let one = mkOne(&av.getType(None), None);
                let k = if avo == ovo { Kind::EQUAL } else { Kind::GT };
                exp.push(self.mkAndNotifyAbsLit(k, &av, &one));
                return self.compareMonomial_index(
                    oa,
                    a,
                    a_index + 1,
                    a_exp_proc,
                    ob,
                    b,
                    b_index,
                    b_exp_proc,
                    if avo == ovo { status } else { Kind::GT },
                    exp,
                    lem,
                    cmp_infers,
                );
            }
            let min_exp = if aexp > bexp { bexp } else { aexp };
            {
                let p = a_exp_proc.entry(av.clone()).or_insert(0);
                *p = p.wrapping_add(min_exp);
            }
            {
                let p = b_exp_proc.entry(bv.clone()).or_insert(0);
                *p = p.wrapping_add(min_exp);
            }
            let k = if avo == bvo { Kind::EQUAL } else { Kind::GT };
            exp.push(self.mkAndNotifyAbsLit(k, &av, &bv));
            let ret = self.compareMonomial_index(
                oa,
                a,
                a_index,
                a_exp_proc,
                ob,
                b,
                b_index,
                b_exp_proc,
                if avo == bvo { status } else { Kind::GT },
                exp,
                lem,
                cmp_infers,
            );
            {
                let p = a_exp_proc.entry(av.clone()).or_insert(0);
                *p = p.wrapping_sub(min_exp);
            }
            {
                let p = b_exp_proc.entry(bv.clone()).or_insert(0);
                *p = p.wrapping_sub(min_exp);
            }
            return ret;
        }
        if bvo <= ovo {
            // try multiply b <= 1
            let one = mkOne(&bv.getType(None), None);
            let k = if bvo == ovo { Kind::EQUAL } else { Kind::GT };
            exp.push(self.mkAndNotifyAbsLit(k, &one, &bv));
            return self.compareMonomial_index(
                oa,
                a,
                a_index,
                a_exp_proc,
                ob,
                b,
                b_index + 1,
                b_exp_proc,
                if bvo == ovo { status } else { Kind::GT },
                exp,
                lem,
                cmp_infers,
            );
        }
        false
    }

    /// eikon: `d_order_vars[v]` (inserting 0, as cvc5's `operator[]` does).
    fn orderVar(&self, v: &Node) -> u32 {
        *self.d_order_vars.borrow_mut().entry(v.clone()).or_insert(0)
    }

    /// Check whether we have already inferred a relationship between
    /// monomials x and y based on the information in cmp_infers. This
    /// computes the transitive closure of the relation stored in cmp_infers.
    fn cmp_holds(
        x: &Node,
        y: &Node,
        cmp_infers: &BTreeMap<Node, BTreeMap<Node, Node>>,
        exp: &mut Vec<Node>,
        visited: &mut BTreeMap<Node, bool>,
    ) -> bool {
        if x == y {
            return true;
        } else if visited.contains_key(x) {
            return false;
        }
        visited.insert(x.clone(), true);
        if let Some(it) = cmp_infers.get(x) {
            for (c, l) in it {
                exp.push(l.clone());
                if Self::cmp_holds(c, y, cmp_infers, exp, visited) {
                    return true;
                }
                exp.pop();
            }
        }
        false
    }

    /// assign order ids
    fn assignOrderIds(
        &self,
        vars: &mut [Node],
        order: &mut NodeMultiset,
        isConcrete: bool,
        isAbsolute: bool,
    ) {
        let data = self.d_data.get();
        let model = data.d_model.get();
        {
            let mut smv = SortNlModel::new(&model);
            smv.d_isConcrete = isConcrete;
            smv.d_isAbsolute = isAbsolute;
            smv.d_reverse_order = false;
            vars.sort_by(|i, j| orderingOf(|a, b| smv.call(a, b), i, j));
        }

        order.clear();
        // assign ordering id's
        let mut counter: u32 = 0;
        let mut order_index: usize = if isConcrete { 0 } else { 1 };
        let mut prev = Node::null();
        for x in vars.iter() {
            let v = model.computeModelValue(x, isConcrete);
            if !v.isConst() {
                // don't assign for non-constant values (transcendental
                // function apps)
                continue;
            }
            if v != prev {
                // builtin points
                loop {
                    let mut success = false;
                    if order_index < self.d_order_points.len() {
                        let vv =
                            model.computeModelValue(&self.d_order_points[order_index], isConcrete);
                        if model.compareValue(&v, &vv, isAbsolute) >= 0 {
                            counter += 1;
                            order.insert(self.d_order_points[order_index].clone(), counter);
                            prev = vv;
                            order_index += 1;
                            success = true;
                        }
                    }
                    if !success {
                        break;
                    }
                }
            }
            if prev.isNull() || model.compareValue(&v, &prev, isAbsolute) != 0 {
                counter += 1;
            }
            order.insert(x.clone(), counter);
            prev = v;
        }
        while order_index < self.d_order_points.len() {
            counter += 1;
            order.insert(self.d_order_points[order_index].clone(), counter);
            order_index += 1;
        }
    }

    /// Make and notify absolute value literal. If proofs are enabled, this
    /// notifies the nl compare proof generator (d_ancPfGen) that the returned
    /// literal corresponds to the given associate comparison literal between
    /// a and b.
    fn mkAndNotifyAbsLit(&self, k: Kind, a: &Node, b: &Node) -> Node {
        let nm = self.base.nodeManager();
        let mut a = a.clone();
        let mut b = b.clone();
        // must ensure types match now
        let at = a.getType(None);
        let bt = b.getType(None);
        if at != bt {
            if at.isInteger() {
                a = castToReal(&nm, &a);
            } else {
                Assert!(bt.isInteger());
                b = castToReal(&nm, &b);
            }
        }
        let ret = self.mkLit(&a, &b, k, Some(true));
        // if proofs are enabled, we ensure we remember what the literal
        // represents
        if self.d_ancPfGen.is_some() {
            ArithNlCompareProofGenerator::setCompareLit(&nm, &ret, k, &a, &b);
        }
        ret
    }

    /// Make literal that compares (the absolute value of) a and b based on
    /// status.
    fn mkLit(&self, a: &Node, b: &Node, status: Kind, isAbsolute: Option<bool>) -> Node {
        let isAbsolute = isAbsolute.unwrap_or(false);
        let nm = self.base.nodeManager();
        Assert!(a.getType(None).isRealOrInt() && b.getType(None).isRealOrInt());
        if status == Kind::EQUAL {
            let a_eq_b = mkEquality(a, b);
            if !isAbsolute {
                a_eq_b
            } else {
                let negate_b = nm.mkNode(Kind::NEG, b);
                a_eq_b.orNode(&mkEquality(a, &negate_b))
            }
        } else {
            Assert!(status == Kind::GEQ || status == Kind::GT);
            if !isAbsolute {
                nm.mkNode(status, (a, b))
            } else {
                let zero = mkZero(&a.getType(None));
                let a_is_nonnegative = nm.mkNode(Kind::GEQ, (a, &zero));
                let b_is_nonnegative = nm.mkNode(Kind::GEQ, (b, &zero));
                let negate_a = nm.mkNode(Kind::NEG, a);
                let negate_b = nm.mkNode(Kind::NEG, b);
                // cvc5 builds these in braced lists, which C++ evaluates
                // from left to right.
                let t1 = nm.mkNode(status, (a, b));
                let t2 = nm.mkNode(status, (a, &negate_b));
                let ite1 = b_is_nonnegative.iteNode(&t1, &t2);
                let t3 = nm.mkNode(status, (&negate_a, b));
                let t4 = nm.mkNode(status, (&negate_a, &negate_b));
                let ite2 = b_is_nonnegative.iteNode(&t3, &t4);
                a_is_nonnegative.iteNode(&ite1, &ite2)
            }
        }
    }

    /// register monomial
    fn setMonomialFactor(&self, a: &Node, b: &Node, common: &NodeMultiset) {
        let data = self.d_data.get();
        // Could not tell if this was being inserted intentionally or not.
        let present = data
            .d_mono_diff
            .borrow()
            .get(a)
            .is_some_and(|m| m.contains_key(b));
        data.d_mono_diff.borrow_mut().entry(a.clone()).or_default();
        if !present {
            let f = data.d_mdb.mkMonomialRemFactor(a, common);
            data.d_mono_diff
                .borrow_mut()
                .entry(a.clone())
                .or_default()
                .insert(b.clone(), f);
        }
    }
}
