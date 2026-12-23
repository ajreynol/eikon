//! Port of src/theory/arith/arith_proof_rcons.{h,cpp}.
//!
//! The proof under construction is shared (`Rc<CDProof>`), as the term
//! conversion generator keeps it as the generator of its rewrite steps.

use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_proof_utilities::{addArithPolyNormRel, mkArithPolyNormRel};
use crate::theory::arith::arith_subs::{ArithSubs, ArithSubsTermContext};
use crate::theory::arith::rewriter::rewrite_atom;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::{Assert, Kind, Node, ProofRule, TNode};

/// Returns true if lit iff (>= lhs rhs) for constant rhs.
fn getGeqBound(lit: &Node, lhs: &mut Node, rhs: &mut Rational) -> bool {
    if lit.getKind() != Kind::GEQ || lit[1].getKind() != Kind::CONST_INTEGER {
        return false;
    }
    *lhs = Node::from(&lit[0]);
    *rhs = lit[1].getConst::<Rational>().clone();
    true
}

/// The equality sum_v first[v]*v = 0, where the null node stands for the
/// constant one, together with the multipliers of the input equalities whose
/// sum it is.
type DioRow = (BTreeMap<Node, Integer>, Vec<Rational>);

/// Adds c times the row r to the row s.
fn addRow(s: &mut DioRow, c: &Integer, r: &DioRow) {
    for (k, v) in &r.0 {
        let b = s.0.get(k).cloned().unwrap_or_default() + c * v;
        if b.isZero() {
            s.0.remove(k);
        } else {
            s.0.insert(k.clone(), b);
        }
    }
    for (m, rm) in s.1.iter_mut().zip(&r.1) {
        *m = &*m + &(Rational::from(c) * rm);
    }
}

/// Returns true if the equalities of rows have no integer solution. If so, sets
/// mult to integer multipliers of the input equalities such that the gcd of the
/// coefficients of the variables of their sum does not divide its constant.
///
/// This is the procedure of linear/dio_solver.h, keeping track of the
/// multipliers only: we eliminate a variable with a unit coefficient, and
/// otherwise reduce the other coefficients of an equality modulo its smallest
/// coefficient by a change of variables, which does not change the multipliers.
fn findGcdConflict(rows: &mut Vec<DioRow>, mult: &mut Vec<Integer>) -> bool {
    while !rows.is_empty() {
        // divide each row by the gcd of its coefficients, or find a conflict
        let mut i = 0;
        while i < rows.len() {
            let mut g = Integer::default();
            let mut c = Integer::default();
            for (k, v) in &rows[i].0 {
                if k.isNull() {
                    c = v.clone();
                } else {
                    g = g.gcd(v);
                }
            }
            if g.isZero() && c.isZero() {
                rows.remove(i);
                continue;
            }
            if g.isZero() || !g.divides(&c) {
                let mut den = Integer::from(1);
                for m in &rows[i].1 {
                    den = den.lcm(&m.getDenominator());
                }
                for m in &rows[i].1 {
                    mult.push((m * &Rational::from(&den)).getNumerator());
                }
                return true;
            }
            for v in rows[i].0.values_mut() {
                *v = v.exactQuotient(&g);
            }
            for m in rows[i].1.iter_mut() {
                *m = &*m / &Rational::from(&g);
            }
            i += 1;
        }
        // find the variable x of row ri with the smallest coefficient a
        let mut ri = 0;
        let mut x = Node::null();
        let mut a = Integer::default();
        for (i, row) in rows.iter().enumerate() {
            for (k, v) in &row.0 {
                if !k.isNull() && (x.isNull() || v.abs() < a.abs()) {
                    ri = i;
                    x = k.clone();
                    a = v.clone();
                }
            }
        }
        if x.isNull() {
            break;
        }
        if a.abs().isOne() {
            // eliminate x from the other rows
            let r = rows.remove(ri);
            for s in rows.iter_mut() {
                if let Some(v) = s.0.get(&x) {
                    let c = -(v * &a);
                    addRow(s, &c, &r);
                }
            }
            continue;
        }
        // Replace x by x - sum_v q_v*v in all rows, where q_v is the floor of
        // the coefficient of v in row ri divided by a. This reduces the
        // coefficients of row ri other than a modulo a.
        let mut sub: DioRow = (BTreeMap::new(), vec![Rational::default(); rows[ri].1.len()]);
        for (k, v) in &rows[ri].0 {
            if *k != x {
                sub.0.insert(k.clone(), -v.floorDivideQuotient(&a));
            }
        }
        for s in rows.iter_mut() {
            if let Some(v) = s.0.get(&x) {
                let b = v.clone();
                addRow(s, &b, &sub);
            }
        }
    }
    false
}

/// Proof generator that is used for reconstructing lemmas coming from
/// arithmetic that do not have proof tracking. This includes:
/// - ARITH_DIO_LEMMA, lemmas coming from the dio solver.
pub struct ArithProofRCons {
    base: EnvObj,
    /// The trust id to use if the proof reconstruction fails.
    d_id: TrustId,
    /// False node
    d_false: Node,
}

/// `cdp.addStep(expected, id, children, args)` with cvc5's defaults.
fn addStep(cdp: &CDProof, expected: &Node, id: ProofRule, children: &[Node], args: &[Node]) {
    cdp.addStep(
        expected,
        id,
        children,
        args,
        false,
        CDPOverwrite::ASSUME_ONLY,
    );
}

impl ArithProofRCons {
    /// @param env Reference to the environment
    /// @param id The trust id to use if the proof reconstruction fails.
    pub fn new(env: &Rc<Env>, id: TrustId) -> Self {
        let base = EnvObj::new(env);
        let d_false = base.nodeManager().mkConst(&false);
        Self {
            base,
            d_id: id,
            d_false,
        }
    }

    /// If returns true, then as is equivalent to an equality (= x t). We do
    /// the following:
    /// (1) Add a proof of (= x t) with free assumption as to cdp.
    /// (2) Add a rewrite step x --> t to tconv referencing cdp.
    /// (3) Apply the substitution x --> t to the range of asubs and add
    /// x --> t to it.
    fn solveEquality(
        &self,
        cdp: &Rc<CDProof>,
        tcnv: &TConvProofGenerator,
        asubs: &ArithSubs,
        as_: &Node,
    ) -> bool {
        Assert!(as_.getKind() == Kind::EQUAL);
        let mut asr = self.base.rewrite(as_);
        if asr.getKind() == Kind::EQUAL {
            // Equalities are not normalized by the rewriter, see
            // rewriter::normalizeEquality. We normalize here, since otherwise
            // the monomial we are solving for may have an explicit coefficient
            // of one below, e.g. the monomial (str.len a) has coefficient one
            // in the normal form (= (str.len a) (* 2 x)) but has an explicit
            // coefficient in (= 0 (+ (* 2 x) (* (- 1) (str.len a)))), in
            // which case we would fail to solve for it.
            asr =
                rewrite_atom::normalizeEquality(&self.base.nodeManager(), &TNode::from(&asr), None);
        }
        // see if there is a variable to solve for
        let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
        // Use rewritten form to get the monomial, we will prove a = as by
        // tcnv and as = (v = val) by MACRO_SR_PRED_TRANSFORM below.
        if !ArithMSum::getMonomialSumLit(&asr, &mut msum) {
            return false;
        }
        for (mfirst, msecond) in &msum {
            if mfirst.isNull() || !msecond.isNull() {
                continue;
            }
            // Do not solve for terms whose arguments are traversed when
            // applying the substitution, e.g. (to_real (* 2 u)). Otherwise, a
            // later substitution for u would not apply to this term, and the
            // equality would be lost.
            if mfirst.getKind() == Kind::TO_REAL
                && mfirst[0].getNumChildren() > 0
                && ArithSubs::shouldTraverse(&mfirst[0], Some(false))
            {
                continue;
            }
            let mut veq_c = Node::null();
            let mut val = Node::null();
            let ires = ArithMSum::isolate(mfirst, &msum, &mut veq_c, &mut val, Kind::EQUAL);
            if ires == 0 || !veq_c.isNull() {
                continue;
            }
            let eq = mfirst.eqNode(&val);
            if !CDProof::isSame(&TNode::from(as_), &TNode::from(&eq)) {
                // Note the solved equality is typically equivalent to as up
                // to polynomial normalization only, and not under rewriting
                // alone, since equalities are not normalized by the rewriter,
                // see rewriter::normalizeEquality.
                if addArithPolyNormRel(cdp, as_, &eq) {
                    addStep(
                        cdp,
                        &eq,
                        ProofRule::EQ_RESOLVE,
                        &[as_.clone(), as_.eqNode(&eq)],
                        &[],
                    );
                } else {
                    addStep(
                        cdp,
                        &eq,
                        ProofRule::MACRO_SR_PRED_TRANSFORM,
                        std::slice::from_ref(as_),
                        std::slice::from_ref(&eq),
                    );
                }
            }
            // to ensure a fixed point substitution, we apply the current
            // substitution to the range of previous substitutions
            if !asubs.empty() {
                let stmp = ArithSubs::default();
                stmp.add(mfirst, Some(&val));
                let ns = asubs.d_subs.borrow().len();
                for i in 0..ns {
                    let si = asubs.d_subs.borrow()[i].clone();
                    asubs.d_subs.borrow_mut()[i] = stmp.applyArith(&si, Some(false));
                }
            }
            asubs.add(mfirst, Some(&val));
            let pg: Rc<dyn ProofGenerator> = cdp.clone();
            tcnv.addRewriteStep(mfirst, &val, Some(&pg), None, None, None, None);
            return true;
        }
        false
    }

    /// Returns the result of applying asubs to a and then rewriting.
    fn applySR(&self, asubs: &ArithSubs, a: &Node) -> Node {
        let as_ = asubs.applyArith(a, Some(false));
        self.base.rewrite(&as_)
    }

    /// Returns the result of applying asubs to a and then rewriting, where a
    /// is a predicate. Furthermore ensures that a proof of the returned
    /// predicate is added to cdp with free assumption a. Note that if we
    /// return a unchanged, then no proof is added to cdp.
    fn applySR_proof(
        &self,
        cdp: &CDProof,
        tcnv: &TConvProofGenerator,
        asubs: &ArithSubs,
        a: &Node,
    ) -> Node {
        let as_ = asubs.applyArith(a, Some(false));
        let asr = self.base.rewrite(&as_);
        if *a != as_ {
            let pfn = tcnv.getProofForRewriting(a);
            Assert!(pfn.getResult()[1] == as_);
            cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            addStep(
                cdp,
                &as_,
                ProofRule::EQ_RESOLVE,
                &[a.clone(), a.eqNode(&as_)],
                &[],
            );
        }
        if !CDProof::isSame(&TNode::from(&as_), &TNode::from(&asr)) {
            addStep(
                cdp,
                &asr,
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                std::slice::from_ref(&as_),
                std::slice::from_ref(&asr),
            );
        }
        asr
    }

    /// Tighten an integer bound using a disequality. If bound is (>= t c)
    /// (resp. (<= t c)) and a disequality in diseqs is equivalent to
    /// (not (= t c)) after applying asubs and polynomial normalization, then
    /// we update bound to (>= t c+1) (resp. (<= t c-1)), add its proof to
    /// cdp and return true. Otherwise, we return false.
    fn tightenBound(
        &self,
        cdp: &CDProof,
        tcnv: &TConvProofGenerator,
        asubs: &ArithSubs,
        diseqs: &[Node],
        bound: &mut Node,
    ) -> bool {
        Assert!(bound.getKind() == Kind::GEQ || bound.getKind() == Kind::LEQ);
        let isLower = bound.getKind() == Kind::GEQ;
        let deq = bound[0].eqNode(&bound[1]).notNode();
        for d in diseqs {
            // Use the form after substitution but before rewriting, which is
            // the form that applySR below proves.
            let ds = asubs.applyArith(d, Some(false));
            let Some(pfe) = mkArithPolyNormRel(&cdp.getManager(), &ds, &deq) else {
                continue;
            };
            self.applySR_proof(cdp, tcnv, asubs, d);
            if ds != deq {
                cdp.addProof(&pfe, CDPOverwrite::ASSUME_ONLY, false);
                addStep(
                    cdp,
                    &deq,
                    ProofRule::EQ_RESOLVE,
                    &[ds.clone(), ds.eqNode(&deq)],
                    &[],
                );
            }
            // e.g. (>= t c) and (not (= t c)) imply (> t c), which implies
            // (>= t c+1)
            let nm = self.base.nodeManager();
            let strict = nm.mkNode(
                if isLower { Kind::GT } else { Kind::LT },
                (&bound[0], &bound[1]),
            );
            addStep(
                cdp,
                &strict,
                ProofRule::ARITH_TRICHOTOMY,
                &[bound.clone(), deq.clone()],
                &[],
            );
            let c =
                &*bound[1].getConst::<Rational>() + &Rational::from(if isLower { 1 } else { -1 });
            *bound = nm.mkNode(bound.getKind(), (&bound[0], &nm.mkConstInt(&c)));
            addStep(
                cdp,
                bound,
                if isLower {
                    ProofRule::INT_TIGHT_LB
                } else {
                    ProofRule::INT_TIGHT_UB
                },
                std::slice::from_ref(&strict),
                &[],
            );
            return true;
        }
        false
    }

    /// If the literals of lits that are equalities after applying asubs have no
    /// integer solution, adds a proof of false to cdp and returns true. The proof
    /// sums them with multipliers such that the gcd of the coefficients of the
    /// sum does not divide its constant. Each literal of lits is an assumption
    /// or has a proof in cdp.
    fn proveGcdConflict(
        &self,
        cdp: &CDProof,
        tcnv: &TConvProofGenerator,
        asubs: &ArithSubs,
        lits: &[Node],
    ) -> bool {
        // the literals that are integer equalities after substitution+rewriting
        let mut eqs: Vec<Node> = Vec::new();
        let mut rows: Vec<DioRow> = Vec::new();
        for a in lits {
            let ar = self.applySR(asubs, a);
            let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
            if ar.getKind() != Kind::EQUAL
                || !ar[0].getType(None).isInteger()
                || !ar[1].getType(None).isInteger()
                || !ArithMSum::getMonomialSumLit(&ar, &mut msum)
            {
                continue;
            }
            let mut r: DioRow = (BTreeMap::new(), Vec::new());
            for (k, v) in &msum {
                let c = if v.isNull() {
                    Integer::from(1)
                } else {
                    v.getConst::<Rational>().getNumerator()
                };
                if !c.isZero() {
                    r.0.insert(k.clone(), c);
                }
            }
            rows.push(r);
            eqs.push(a.clone());
        }
        let neqs = eqs.len();
        for (i, row) in rows.iter_mut().enumerate() {
            row.1.resize(neqs, Rational::default());
            row.1[i] = Rational::from(1);
        }
        let mut mult: Vec<Integer> = Vec::new();
        if !findGcdConflict(&mut rows, &mut mult) {
            return false;
        }
        // Summing the equalities scaled by mult and by its negation gives (<= L C)
        // and (<= (- L) (- C)), where the gcd of the coefficients of L does not
        // divide C. Since the rewriter tightens integer inequalities, they rewrite
        // to an atom and its negation, or one of them rewrites to false.
        let nm = self.base.nodeManager();
        let mut children: Vec<Node> = Vec::new();
        let mut args: [Vec<Node>; 2] = [Vec::new(), Vec::new()];
        for (eq, m) in eqs.iter().zip(&mult) {
            if !m.isZero() {
                children.push(self.applySR_proof(cdp, tcnv, asubs, eq));
                args[0].push(nm.mkConstInt(&Rational::from(m)));
                args[1].push(nm.mkConstInt(&Rational::from(-m)));
            }
        }
        if children.len() < 2 {
            return false;
        }
        let pc = cdp.getManager().getChecker();
        let mut bounds: [Node; 2] = [Node::null(), Node::null()];
        for (argsj, boundj) in args.iter().zip(bounds.iter_mut()) {
            let sum = pc.checkDebug(
                ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                &children,
                argsj,
                &Node::null(),
            );
            *boundj = self.base.rewrite(&sum);
            addStep(
                cdp,
                &sum,
                ProofRule::MACRO_ARITH_SCALE_SUM_UB,
                &children,
                argsj,
            );
            addStep(
                cdp,
                boundj,
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                std::slice::from_ref(&sum),
                std::slice::from_ref(boundj),
            );
            if *boundj == self.d_false {
                return true;
            }
        }
        if bounds[0] != bounds[1].negate() {
            return false;
        }
        let ipos = if bounds[0].getKind() == Kind::NOT {
            1
        } else {
            0
        };
        addStep(
            cdp,
            &self.d_false,
            ProofRule::CONTRA,
            &[bounds[ipos].clone(), bounds[1 - ipos].clone()],
            &[],
        );
        true
    }
}

impl ProofGenerator for ArithProofRCons {
    /// Get proof for an arithmetic lemma. Based on the trust id of this
    /// class, we infer the proof for fact.
    ///
    /// For example, if d_id is ARITH_DIO_LEMMA, then we use a procedure which
    /// infers entailed equalities from the disjuncts of the lemma and applies
    /// substitution+rewriting to prove the remainder of the lemma. For
    /// example, given:
    /// (not (and (>= x 2)) (<= x 2) (< x 0))
    /// We skeleton of the proof looks like:
    ///              -------- --------
    ///              (>= x 2) (<= x 2)
    /// -------      ----------------- via trichotomy
    /// (< x 0)      (= x 2)
    /// --------------------- MACRO_SR_PRED_TRANSFORM
    /// false
    /// ------------------------------------- SCOPE
    /// (not (and (>= x 2)) (<= x 2) (< x 0))
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let env = self.base.env();
        let pnm = env
            .getProofNodeManager()
            .expect("proof reconstruction without proofs");
        let cdp = Rc::new(CDProof::new(&pnm, None, "CDProof", true));
        let mut success = false;
        // ARITH_DIO_LEMMA can typically be reconstructed via
        // substitution+rewriting.
        let mut assumps: Vec<Node> = Vec::new();
        if self.d_id == TrustId::ARITH_DIO_LEMMA {
            Assert!(fact.getKind() == Kind::NOT);
            if fact[0].getKind() == Kind::AND {
                assumps.extend((&fact[0]).into_iter().map(Node::from));
            } else {
                assumps.push(Node::from(&fact[0]));
            }
            let asubs = ArithSubs::default();
            // Do not traverse non-linear terms
            let astc: Rc<dyn crate::expr::term_context::TermContext> =
                Rc::new(ArithSubsTermContext::new(Some(false)));
            // This proof generator is intended to provide proofs for
            // asubs.applyArith. In particular, we maintain the invariant that
            // if asubs.applyArith(a) = as, then tcnv.getProofForRewriting(a)
            // returns a proof of (= a as).
            let tcnv = TConvProofGenerator::new(
                &env,
                None,
                Some(TConvPolicy::FIXPOINT),
                Some(TConvCachePolicy::NEVER),
                Some("ArithRConsTConv"),
                Some(&astc),
                None,
            );
            // if we have not yet found a contradiction, we look for
            // contradictions, or further entailed equalities.
            let mut addedSubs = true;
            let mut solved: HashSet<Node> = HashSet::new();
            // the assumptions and the equalities inferred by trichotomy
            let mut eqs: Vec<Node> = assumps.clone();
            while !success && addedSubs {
                addedSubs = false;
                // check if two unsolved literals rewrite to the negation of
                // one another
                let mut pols: BTreeMap<Node, bool> = BTreeMap::new();
                let mut psrc: BTreeMap<Node, Node> = BTreeMap::new();
                let mut boundingLits: [BTreeMap<Node, Node>; 2] =
                    [BTreeMap::new(), BTreeMap::new()];
                let mut diseqLits: Vec<Node> = Vec::new();
                for a in &assumps {
                    if solved.contains(a) {
                        // already solved
                        continue;
                    }
                    let as_ = asubs.applyArith(a, Some(false));
                    let asr = self.base.rewrite(&as_);
                    if asr == self.d_false {
                        // apply substitution + rewriting again, with proofs
                        self.applySR_proof(&cdp, &tcnv, &asubs, a);
                        success = true;
                        break;
                    }
                    // if its an equality, try to turn it into a substitution
                    if asr.getKind() == Kind::EQUAL {
                        // must remember the proof prior to changing the
                        // substitution
                        let pfn = if *a != as_ {
                            Some(tcnv.getProofForRewriting(a))
                        } else {
                            None
                        };
                        if self.solveEquality(&cdp, &tcnv, &asubs, &as_) {
                            addedSubs = true;
                            solved.insert(a.clone());
                            if let Some(pfn) = pfn {
                                cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
                                addStep(
                                    &cdp,
                                    &as_,
                                    ProofRule::EQ_RESOLVE,
                                    &[a.clone(), a.eqNode(&as_)],
                                    &[],
                                );
                            }
                        }
                        continue;
                    }
                    let pol = asr.getKind() != Kind::NOT;
                    let aslit = if pol {
                        asr.clone()
                    } else {
                        Node::from(&asr[0])
                    };
                    // remember disequalities, which may be used to tighten
                    // bounds below
                    if !pol && aslit.getKind() == Kind::EQUAL {
                        diseqLits.push(a.clone());
                    }
                    // look for conflicting atoms
                    if let Some(&itp) = pols.get(&aslit) {
                        if itp != pol {
                            // apply substitution + rewriting again, with
                            // proofs
                            let a1 = self.applySR_proof(&cdp, &tcnv, &asubs, a);
                            Assert!(a1 == asr);
                            let src = psrc.entry(aslit.clone()).or_insert_with(Node::null).clone();
                            let a2 = self.applySR_proof(&cdp, &tcnv, &asubs, &src);
                            Assert!(a2 == asr.negate());
                            let asn = aslit.notNode();
                            addStep(
                                &cdp,
                                &self.d_false,
                                ProofRule::CONTRA,
                                &[aslit.clone(), asn],
                                &[],
                            );
                            success = true;
                            break;
                        }
                    } else {
                        pols.insert(aslit.clone(), pol);
                        psrc.insert(aslit.clone(), a.clone());
                    }
                    // otherwise remember bounds
                    if aslit.getKind() == Kind::GEQ {
                        boundingLits[if pol { 0 } else { 1 }]
                            .insert(Node::from(&aslit[0]), a.clone());
                    }
                }
                // if not successful, see if we can use trichotomy to infer
                // that upper, lower bounds entail an equality.
                if !success {
                    let [bl0, bl1] = &boundingLits;
                    let negone = Rational::from(-1);
                    let nm = self.base.nodeManager();
                    for (blfirst, blsecond) in bl0 {
                        let Some(itb) = bl1.get(blfirst) else {
                            continue;
                        };
                        // reconstruct the literals of the form
                        // (>= t c1) and (not (>= t c2)).
                        let mut l1 = self.applySR(&asubs, blsecond);
                        if l1.getKind() == Kind::NOT {
                            l1 = Node::from(&l1[0]);
                        }
                        let mut l2 = self.applySR(&asubs, itb);
                        if l2.getKind() == Kind::NOT {
                            l2 = Node::from(&l2[0]);
                        }
                        let mut lhs1 = Node::null();
                        let mut lhs2 = Node::null();
                        let mut c1 = Rational::default();
                        let mut c2 = Rational::default();
                        if !getGeqBound(&l1, &mut lhs1, &mut c1)
                            || !getGeqBound(&l2, &mut lhs2, &mut c2)
                            || lhs1 != lhs2
                        {
                            continue;
                        }
                        // t is in the range [c1, c2-1]. We use disequalities
                        // to narrow this range; if it becomes a single value
                        // c, this implies t = c.
                        let mut lo = c1.clone();
                        let mut hi = &c2 + &negone;
                        if lo > hi
                            || !lhs1.getType(None).isInteger()
                            || (lo < hi && diseqLits.is_empty())
                        {
                            continue;
                        }
                        // apply substitution + rewriting with proofs now
                        self.applySR_proof(&cdp, &tcnv, &asubs, blsecond);
                        self.applySR_proof(&cdp, &tcnv, &asubs, itb);
                        // (not (>= t c2)) implies (<= t c2-1), since t is
                        // integer
                        let mut lb = l1.clone();
                        let mut ub = nm.mkNode(Kind::LEQ, (&lhs1, &nm.mkConstInt(&hi)));
                        addStep(
                            &cdp,
                            &ub,
                            ProofRule::MACRO_SR_PRED_TRANSFORM,
                            &[l2.notNode()],
                            std::slice::from_ref(&ub),
                        );
                        while lo < hi {
                            if self.tightenBound(&cdp, &tcnv, &asubs, &diseqLits, &mut lb) {
                                lo = &lo + &Rational::from(1);
                            } else if self.tightenBound(&cdp, &tcnv, &asubs, &diseqLits, &mut ub) {
                                hi = &hi + &negone;
                            } else {
                                break;
                            }
                        }
                        if lo != hi {
                            continue;
                        }
                        let eq = lhs1.eqNode(&lb[1]);
                        addStep(
                            &cdp,
                            &eq,
                            ProofRule::ARITH_TRICHOTOMY,
                            &[lb.clone(), ub.clone()],
                            &[],
                        );
                        if self.solveEquality(&cdp, &tcnv, &asubs, &eq) {
                            addedSubs = true;
                            solved.insert(blsecond.clone());
                            solved.insert(itb.clone());
                            break;
                        }
                        eqs.push(eq);
                        // NOTE: otherwise if c1 > c2-1, this implies a
                        // contradiction, although it appears that this case
                        // does not happen in DIO lemmas. If it did, we would
                        // fail with a proof hole here.
                    }
                }
            }
            // The remaining equalities may have no integer solution although none of
            // their variables has a unit coefficient.
            if !success {
                success = self.proveGcdConflict(&cdp, &tcnv, &asubs, &eqs);
            }
            if success {
                addStep(
                    &cdp,
                    fact,
                    ProofRule::SCOPE,
                    std::slice::from_ref(&self.d_false),
                    &assumps,
                );
            }
        }
        if !success {
            cdp.addTrustedStep(fact, self.d_id, &[], &[], false, CDPOverwrite::ASSUME_ONLY);
        }
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        "ArithProofRCons".to_string()
    }
}
