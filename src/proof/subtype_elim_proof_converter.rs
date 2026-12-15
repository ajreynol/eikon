//! Port of src/proof/subtype_elim_proof_converter.{h,cpp}.
//!
//! The proof checker, which the proof manager owns, is held through a `Weak`
//! (docs/porting.md, "Mutual references"). Tracing is omitted, and so is the
//! local `tn` of `convert`, which nothing uses.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node_algorithm::getConversionConditions;
use crate::expr::node_converter::NodeConverter;
use crate::expr::subtype_elim_node_converter::SubtypeElimNodeConverter;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::proof_node_converter::ProofNodeConverterCallback;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::arith::arith_utilities::castToReal;
use crate::{Assert, Kind, Node, ProofRule, Rational};

/// A callback class for converting proofs to those that do not involve
/// mixed arithmetic. We update all proofs proving F to those proving
/// d_nconv.convert(F), where d_nconv is the utility that eliminates mixed
/// arithmetic from F. Moreover all arguments t in proof nodes are
/// d_nconv.convert(t).
pub struct SubtypeElimConverterCallback {
    base: EnvObj,
    /// The node converter
    d_nconv: SubtypeElimNodeConverter,
    /// The proof checker we are using
    d_pc: Weak<ProofChecker>,
}

impl SubtypeElimConverterCallback {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_nconv = SubtypeElimNodeConverter::new(&base.nodeManager());
        let d_pc = Rc::downgrade(
            &env.getProofNodeManager()
                .expect("subtype elimination converts proofs")
                .getChecker(),
        );
        Self {
            base,
            d_nconv,
            d_pc,
        }
    }

    /// Try to prove expected via the given rule, children, and arguments. Return
    /// true if this proves expected, otherwise we return false and set newRes
    /// to what was proven by (id, children, args).
    ///
    /// If we return true, we add the step (id, children, args) to cdp.
    fn tryWith(
        &self,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        expected: &Node,
        newRes: &mut Node,
        cdp: &CDProof,
    ) -> bool {
        *newRes = self
            .d_pc
            .get()
            .checkDebug(id, children, args, &Node::null());
        if !newRes.isNull() {
            // check if the new result matches the result
            if *expected == *newRes {
                cdp.addStep(newRes, id, children, args, false, CDPOverwrite::ASSUME_ONLY);
                return true;
            }
        }
        false
    }

    /// Prove, which attempts to prove tgt from src, where:
    /// - src is an arithmetic predicate of the form (~ t s),
    /// - tgt is an arithmetic predicate of the form (~ t' s') where t' (resp. s)
    ///   is semantically equal to (to_real t) (resp. (to_real s)).
    ///
    /// Returns true if we succeed to prove tgt, where we add a proof of tgt to
    /// cdp whose free assumption is src.
    fn prove(&self, src: &Node, tgt: &Node, cdp: &CDProof) -> bool {
        Assert!(src.getKind() == tgt.getKind());
        Assert!(src.getNumChildren() == 2);
        Assert!(tgt.getNumChildren() == 2);
        if *tgt == *src {
            return true;
        }
        if tgt.getKind() == Kind::EQUAL && tgt[0] == tgt[1] {
            cdp.addStep(
                tgt,
                ProofRule::REFL,
                &[],
                &[Node::from(&tgt[0])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return true;
        }
        // t=s becomes (to_real t)=(to_real s), or t=0 becomes (to_real t)=0.0
        let mut conv: [Node; 2] = [Node::null(), Node::null()];
        let mut convEq: [Node; 2] = [Node::null(), Node::null()];
        let nm = self.base.nodeManager();
        let pc = self.d_pc.get();
        for j in 0..2 {
            // note that TO_REAL is strictly Int -> Real, so we only cast the sides
            // that are integer. Note that src may be a mixed arithmetic relation here,
            // in which case one of its sides is already Real.
            conv[j] = if src[j].getType(None).isInteger() {
                nm.mkNode(Kind::TO_REAL, &[Node::from(&src[j])])
            } else {
                Node::from(&src[j])
            };
            convEq[j] = conv[j].eqNode(&tgt[j]);
            if conv[j] != tgt[j] {
                // if e.g. (to_real 0) = 0.0, prove by evaluate
                let mut peq = pc.checkDebug(
                    ProofRule::EVALUATE,
                    &[],
                    std::slice::from_ref(&conv[j]),
                    &Node::null(),
                );
                if peq == convEq[j] {
                    cdp.addStep(
                        &peq,
                        ProofRule::EVALUATE,
                        &[],
                        std::slice::from_ref(&conv[j]),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                } else {
                    // otherwise, e.g. (* (to_real u) (to_real k)) = (to_real (* u k)),
                    // prove by polynomial normalization
                    peq = pc.checkDebug(
                        ProofRule::ARITH_POLY_NORM,
                        &[],
                        std::slice::from_ref(&convEq[j]),
                        &Node::null(),
                    );
                    if peq != convEq[j] {
                        return false;
                    }
                    cdp.addStep(
                        &peq,
                        ProofRule::ARITH_POLY_NORM,
                        &[],
                        std::slice::from_ref(&convEq[j]),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
            } else {
                cdp.addStep(
                    &convEq[j],
                    ProofRule::REFL,
                    &[],
                    std::slice::from_ref(&conv[j]),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
        }
        let csrc = nm.mkNode(src.getKind(), &[conv[0].clone(), conv[1].clone()]);
        if tgt.getKind() == Kind::EQUAL {
            let mut cargs = Vec::new();
            let cr = getCongRule(&Node::from(&csrc[0]), &mut cargs);
            cdp.addStep(
                &csrc,
                cr,
                std::slice::from_ref(src),
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            if csrc != *tgt {
                let mut tchildren = Vec::new();
                if convEq[0][0] != convEq[0][1] {
                    // flip, proven by auto-sym.
                    tchildren.push(convEq[0][1].eqNode(&convEq[0][0]));
                }
                tchildren.push(csrc.clone());
                if convEq[1][0] != convEq[1][1] {
                    tchildren.push(convEq[1].clone());
                }
                cdp.addStep(
                    tgt,
                    ProofRule::TRANS,
                    &tchildren,
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                //                       ...
                // -------------- EVAL   ---
                // conv[0]=tgt[0]        src
                // -------------- SYMM   ----CONG{TO_REAL} -------------- EVAL
                // tgt[0]=conv[0]        conv              conv[1]=tgt[1]
                // ------------------------------------------------------ TRANS
                // tgt
                //
                // where conv is (to_real src[0]) = (to_real src[1]).
            }
        } else {
            let rewriteEq = src.eqNode(&csrc);
            let fullEq = src.eqNode(tgt);
            // we use a trust id here.
            cdp.addTrustedStep(
                &rewriteEq,
                TrustId::ARITH_PRED_CAST_TYPE,
                &[],
                std::slice::from_ref(&rewriteEq),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            if csrc != *tgt {
                let congEq = csrc.eqNode(tgt);
                let mut cargs = Vec::new();
                let cr = getCongRule(&csrc, &mut cargs);
                cdp.addStep(
                    &congEq,
                    cr,
                    &[convEq[0].clone(), convEq[1].clone()],
                    &cargs,
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                cdp.addStep(
                    &fullEq,
                    ProofRule::TRANS,
                    &[rewriteEq.clone(), congEq],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            }
            cdp.addStep(
                tgt,
                ProofRule::EQ_RESOLVE,
                &[src.clone(), fullEq],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            //                                  -------------- -------------- EVAL(x2)
            //                                  conv[0]=tgt[0] conv[1]=tgt[1]
            //       ---------- AP_CAST_TYPE    ----------------------------- CONG{~}
            // ...   src = conv                 conv = tgt
            // ---   ------------------------------------------------ TRANS
            // src   src = tgt
            // ------------------------------------------------------ EQ_RESOLVE
            // tgt
            //
            // where conv is (to_real src[0]) = (to_real src[1]).
            // Note that we assume a theory rewrite step for proving e.g.
            // (< t s) = (< (to_real t) (to_real s)).
        }
        true
    }
}

impl ProofNodeConverterCallback for SubtypeElimConverterCallback {
    /// Should we convert the given proof node? True if pn has mixed arithmetic.
    fn shouldConvert(&mut self, pn: &Pf) -> bool {
        // needs to convert if an argument or the result has mixed arithmetic, which
        // is true if the node converter modifies the term.
        let args = pn.getArguments();
        for a in &args {
            if self.d_nconv.convert(a, None) != *a {
                return true;
            }
        }
        let res = pn.getResult();
        self.d_nconv.convert(&res, None) != res
    }

    /// This converts all proofs of formulas F to proofs of d_nconv.convert(F),
    /// where d_nconv is the utility that eliminates mixed arithmetic from F.
    ///
    /// To do this, we typically just apply the original proof rule to the
    /// converted children, which should always succeed in proving a new formula
    /// F'. If F' is not syntactically equal to d_nconv.convert(F), then we
    /// correct it, which is necessary in several cases:
    /// (1) congruence,
    /// (2) arithmetic mul pos/neg,
    /// (3) arithmetic summation,
    /// (4) instantiation,
    /// (5) MACRO_SR_EQ_INTRO.
    /// For these cases, we typically use the prove submethod below to prove a
    /// lifting of proofs from integer predicates to real predicates and retry
    /// the original proof rule.
    fn convert(
        &mut self,
        res: &Node,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        cdp: &CDProof,
    ) -> Node {
        let mut cargs: Vec<Node> = Vec::new();
        for a in args {
            cargs.push(self.d_nconv.convert(a, None));
        }
        // get the converted form of the conclusion, which we must prove.
        let resc = self.d_nconv.convert(res, None);
        // trivial case: use refl. This handles all cases where e.g. rewriting
        // introduced mixed arithmetic. This happens commonly so we shortcut as
        // an optimization here.
        if resc.getKind() == Kind::EQUAL && resc[0] == resc[1] {
            cdp.addStep(
                &resc,
                ProofRule::REFL,
                &[],
                &[Node::from(&resc[0])],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            return resc;
        }
        // in very rare cases a direct child may already be the proof we want
        if children.contains(&resc) {
            return resc;
        }
        let mut childrenc: Vec<Node> = children.to_vec();
        let nm = self.base.nodeManager();
        // cases where arguments may need additional fixing before trying
        // proof rule
        match id {
            ProofRule::ARITH_MULT_SIGN => {
                // For example, if x:Real, y:Int, this rule with the arguments
                // (and (> x 0.0) (> y 0)), (* x y) proves
                // (=> (and (> x 0.0) (> y 0)) (> (* x y) 0.0)). Subtype elimination
                // converts this initially to (and (> x 0.0) (> y 0)), (* x (to_real y)),
                // which is not a valid proof step since y does not match (to_real y).
                // This further converts the arguments to
                // (and (> x 0.0) (> (to_real y) 0.0)), (* x (to_real y)).
                Assert!(cargs.len() == 2 && cargs[1].getKind() == Kind::NONLINEAR_MULT);
                let mut premise: Vec<Node> = Vec::new();
                if cargs[0].getKind() == Kind::AND {
                    premise.extend(cargs[0].begin().map(Node::from));
                } else {
                    premise.push(cargs[0].clone());
                }
                // map premises to their index
                let mut premiseIndex: BTreeMap<Node, usize> = BTreeMap::new();
                for (i, p) in premise.iter().enumerate() {
                    let neg = p.getKind() == Kind::NOT;
                    let atom = if neg { Node::from(&p[0]) } else { p.clone() };
                    Assert!(atom.getNumChildren() == 2);
                    premiseIndex.insert(Node::from(&atom[0]), i);
                }
                let mut childChanged = false;
                // for each to_real(x) in the monomial, go back and modify the premise
                // x ~ 0 to to_real(x) ~ 0.0
                for i in 0..cargs[1].getNumChildren() {
                    if cargs[1][i].getKind() == Kind::TO_REAL {
                        let itp = premiseIndex.get(&Node::from(&cargs[1][i][0])).copied();
                        Assert!(itp.is_some());
                        let itp = itp.expect("a premise for the factor");
                        let p = premise[itp].clone();
                        let neg = p.getKind() == Kind::NOT;
                        let atom = if neg { Node::from(&p[0]) } else { p.clone() };
                        Assert!(atom[1].isConst() && atom[1].getConst::<Rational>().sgn() == 0);
                        childChanged = true;
                        let mut newAtom = nm.mkNode(
                            atom.getKind(),
                            &[Node::from(&cargs[1][i]), nm.mkConstReal(&Rational::from(0))],
                        );
                        newAtom = if neg { newAtom.notNode() } else { newAtom };
                        premise[itp] = newAtom;
                    }
                }
                if childChanged {
                    cargs[0] = nm.mkAnd(&premise);
                }
            }
            ProofRule::ARITH_MULT_TANGENT => {
                Assert!(cargs.len() == 5);
                let mut needsReal = false;
                for carg in cargs.iter().take(4) {
                    if carg.getType(None).isReal() {
                        needsReal = true;
                        break;
                    }
                }
                if needsReal {
                    // The CPC rule for tangent planes is monomorphic in the arithmetic
                    // type of x, y, a, b. Ensure this proof step is replayed fully over
                    // Real when subtype elimination exposed mixed Int/Real arguments.
                    for carg in cargs.iter_mut().take(4) {
                        if carg.getType(None).isInteger() {
                            *carg = castToReal(&nm, carg);
                        }
                    }
                }
            }
            ProofRule::ARITH_MULT_POS | ProofRule::ARITH_MULT_NEG => {
                if cargs[0].getType(None).isInteger() {
                    // real relation multiplied by integer, cast the multiplicand to real
                    Assert!(cargs.len() == 2 && cargs[1].getNumChildren() == 2);
                    if cargs[1][0].getType(None).isReal() {
                        cargs[0] = castToReal(&nm, &cargs[0]);
                    }
                } else if cargs[1][0].getType(None).isInteger() {
                    // integer relation multiplied by real, cast to a real relation
                    cargs[1] = nm.mkNode(
                        cargs[1].getKind(),
                        &[
                            castToReal(&nm, &Node::from(&cargs[1][0])),
                            castToReal(&nm, &Node::from(&cargs[1][1])),
                        ],
                    );
                }
            }
            ProofRule::ARITH_MULT_ABS_COMPARISON => {
                // if the conclusion is a predicate over reals, we ensure that all
                // premises are reals.
                if resc[0].getType(None).isReal() {
                    for i in 0..children.len() {
                        // the following proves either
                        // (and (= (abs (to_real a)) (abs (to_real b))) (not (= (abs (to_real
                        // a)) 0.0))) from (and (= (abs a) (abs b)) (not (= (abs a) 0))) or
                        // (<> (abs (to_real a)) (abs (to_real b)))
                        // from
                        // (<> (abs a) (abs b))
                        // We first find the literals we need to convert.
                        let p = children[i].clone();
                        let mut toConvert: Vec<Node> = Vec::new();
                        if p.getKind() == Kind::AND {
                            Assert!(
                                p.getNumChildren() == 2
                                    && p[0].getKind() == Kind::EQUAL
                                    && p[0][0].getKind() == Kind::ABS
                                    && p[0][1].getKind() == Kind::ABS
                                    && p[1].getKind() == Kind::NOT
                                    && p[1][0].getKind() == Kind::EQUAL
                            );
                            if p[0][0].getType(None).isInteger() {
                                Assert!(p[0][1].getType(None).isInteger());
                                // if the former case, we decompose using AND_ELIM and recombine
                                // using AND_INTRO below.
                                toConvert.push(Node::from(&p[0]));
                                toConvert.push(Node::from(&p[1]));
                                cdp.addStep(
                                    &Node::from(&p[0]),
                                    ProofRule::AND_ELIM,
                                    std::slice::from_ref(&p),
                                    &[nm.mkConstInt(&Rational::from(0))],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                cdp.addStep(
                                    &Node::from(&p[1]),
                                    ProofRule::AND_ELIM,
                                    std::slice::from_ref(&p),
                                    &[nm.mkConstInt(&Rational::from(1))],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                            }
                        } else {
                            Assert!(p.getNumChildren() == 2);
                            if p[0].getType(None).isInteger() {
                                toConvert.push(p.clone());
                            }
                        }
                        if !toConvert.is_empty() {
                            let mut converted: Vec<Node> = Vec::new();
                            for c in &toConvert {
                                let catom = if c.getKind() == Kind::NOT {
                                    Node::from(&c[0])
                                } else {
                                    c.clone()
                                };
                                Assert!(catom.getNumChildren() == 2);
                                let mut cc: Vec<Node> = Vec::new();
                                for j in 0..2 {
                                    if catom[j].getKind() == Kind::ABS {
                                        let ar = castToReal(&nm, &Node::from(&catom[j][0]));
                                        cc.push(nm.mkNode(Kind::ABS, &[ar]));
                                    } else {
                                        cc.push(castToReal(&nm, &Node::from(&catom[j])));
                                    }
                                }
                                let mut cn = nm.mkNode(catom.getKind(), &cc);
                                if cc[0] == cc[1] {
                                    // optimization: use REFL
                                    Assert!(c.getKind() != Kind::NOT);
                                    cdp.addStep(
                                        &cn,
                                        ProofRule::REFL,
                                        &[],
                                        &[cc[0].clone()],
                                        false,
                                        CDPOverwrite::ASSUME_ONLY,
                                    );
                                    converted.push(cn);
                                    continue;
                                }
                                let mut equiv = catom.eqNode(&cn);
                                // assume we can prove (<> (abs a) (abs b)) == (<> (abs (to_real
                                // a)) (abs (to_real b)))
                                cdp.addTrustedStep(
                                    &equiv,
                                    TrustId::SUBTYPE_ELIMINATION,
                                    &[],
                                    &[],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                if c.getKind() == Kind::NOT {
                                    // do congruence over NOT if necessary
                                    Assert!(cn.getKind() == Kind::EQUAL);
                                    let mut congArgs = Vec::new();
                                    let cr = getCongRule(c, &mut congArgs);
                                    cdp.addStep(
                                        &c.eqNode(&cn.notNode()),
                                        cr,
                                        std::slice::from_ref(&equiv),
                                        &congArgs,
                                        false,
                                        CDPOverwrite::ASSUME_ONLY,
                                    );
                                    cn = cn.notNode();
                                    equiv = c.eqNode(&cn);
                                }
                                cdp.addStep(
                                    &cn,
                                    ProofRule::EQ_RESOLVE,
                                    &[c.clone(), equiv],
                                    &[],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                converted.push(cn);
                            }
                            let newChild = if toConvert.len() == 2 {
                                // recombine if we are handling an AND premise
                                let newChild = nm.mkNode(Kind::AND, &converted);
                                cdp.addStep(
                                    &newChild,
                                    ProofRule::AND_INTRO,
                                    &converted,
                                    &[],
                                    false,
                                    CDPOverwrite::ASSUME_ONLY,
                                );
                                newChild
                            } else {
                                converted[0].clone()
                            };
                            // update the premise with the appropriate formula
                            childrenc[i] = newChild;
                        }
                    }
                }
            }
            _ => {}
        }

        let mut newRes = Node::null();
        // check if succeeds with no changes
        if self.tryWith(id, &childrenc, &cargs, &resc, &mut newRes, cdp) {
            Assert!(newRes == resc);
            return resc;
        } else if newRes.isNull() {
            // This case means we have nothing to work with. This should likely never
            // happen.
            return newRes;
        }
        // otherwise, newRes is what is proven from the rule without changes,
        // and resc is what we need to prove.
        let mut success = false;
        match id {
            ProofRule::CONG | ProofRule::NARY_CONG => {
                success = true;
                let lhs = Node::from(&resc[0]);
                let rhs = Node::from(&resc[1]);
                let mut newChildren: Vec<Node> = Vec::new();
                for i in 0..lhs.getNumChildren() {
                    // eqOld is what was proven with the converted i-th child
                    let eqOld = newRes[0][i].eqNode(&newRes[1][i]);
                    // eqNew is what is necessary to prove
                    let eqNew = lhs[i].eqNode(&rhs[i]);
                    // eqOld and eqNew should essentially vary only in their types, e.g.
                    // (= t s) vs. (= (to_real t) (to_real s)),
                    // (= t 0) vs. (= (to_real t) 0.0), etc. We call prove to prove the
                    // updated equality.
                    if !self.prove(&eqOld, &eqNew, cdp) {
                        success = false;
                        break;
                    }
                    newChildren.push(eqNew);
                }
                // proof with the original rule and updated children should now work
                if success {
                    success = self.tryWith(id, &newChildren, &cargs, &resc, &mut newRes, cdp);
                }
            }
            ProofRule::ARITH_SUM_UB => {
                success = true;
                Assert!(resc.getNumChildren() == 2);
                Assert!(resc[0].getNumChildren() == children.len());
                Assert!(resc[1].getNumChildren() == children.len());
                let mut newChildren: Vec<Node> = Vec::new();
                // reprove what is necessary for the sum for each child
                for (i, childc) in childrenc.iter().enumerate() {
                    let newRel = nm.mkNode(
                        childc.getKind(),
                        &[Node::from(&resc[0][i]), Node::from(&resc[1][i])],
                    );
                    if !self.prove(childc, &newRel, cdp) {
                        success = false;
                        break;
                    }
                    newChildren.push(newRel);
                }
                // proof with the original rule and updated children should now work
                if success {
                    success = self.tryWith(
                        ProofRule::ARITH_SUM_UB,
                        &newChildren,
                        &[],
                        &resc,
                        &mut newRes,
                        cdp,
                    );
                }
            }
            ProofRule::ARITH_MULT_POS | ProofRule::ARITH_MULT_NEG => {
                // This handles the case where we multiply an integer relation by
                // a rational, or multiply a real relation by an integer.
                // Note that we modify the arguments to the proof rule above
                // to ensure that the initial rule attempt does not use mixed arithmetic.
                // We transform the proof for the former as follows:
                //
                //            ----- ASSUME
                //            t~s
                // --- ASSUME ----- prove, using method below
                // c>0.0      t'~s'
                // --------------- AND_INTRO ------------------------------ ARITH_MULT_X
                // (and c>0.0 t'~s')           (=> (and c>0 t'~s') (c*t'~c*s'))
                // ----------------------------------------------------- MODUS_PONENS
                // (c*t'~c*s')
                // ------------------------------- SCOPE {c>0.0, t~s}
                // (=> (and c>0.0 t~s) (c*t'~c*s'))
                //
                // there t~s is the original predicate over the integers we had as input
                // and t'~s' is an equivalent predicate over reals. The latter case
                // (multiplying a real relation by an integer) is handled similarly.
                let mut csuccess = true;
                // transform the inputs to AND_INTRO
                for i in 0..2 {
                    let relOld = Node::from(&resc[0][i]);
                    let relNew = Node::from(&newRes[0][i]);
                    if !self.prove(&relOld, &relNew, cdp) {
                        csuccess = false;
                        break;
                    }
                }
                // construct the rest of the proof
                if csuccess {
                    cdp.addStep(
                        &newRes,
                        id,
                        &[],
                        &[cargs[0].clone(), Node::from(&newRes[0][1])],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    cdp.addStep(
                        &Node::from(&newRes[0]),
                        ProofRule::AND_INTRO,
                        &[Node::from(&newRes[0][0]), Node::from(&newRes[0][1])],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    cdp.addStep(
                        &Node::from(&newRes[1]),
                        ProofRule::MODUS_PONENS,
                        &[Node::from(&newRes[0]), newRes.clone()],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    if self.prove(&Node::from(&newRes[1]), &Node::from(&resc[1]), cdp) {
                        cdp.addStep(
                            &resc,
                            ProofRule::SCOPE,
                            &[Node::from(&resc[1])],
                            &[Node::from(&resc[0][0]), Node::from(&resc[0][1])],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        success = true;
                    }
                }
            }
            ProofRule::MACRO_REWRITE | ProofRule::MACRO_SR_EQ_INTRO => {
                // Just use the more general rule MACRO_SR_PRED_INTRO, where the converted
                // result can be used.
                cargs[0] = resc.clone();
                success = self.tryWith(
                    ProofRule::MACRO_SR_PRED_INTRO,
                    children,
                    &cargs,
                    &resc,
                    &mut newRes,
                    cdp,
                );
            }
            _ => {
                let mut matchConds: Vec<Node> = Vec::new();
                getConversionConditions(&newRes, &resc, &mut matchConds, false);
                // Otherwise find a set of equalities that suffice to show the difference,
                // and use conversion proof generator. For example if we have
                // (= x (to_real 0)) but need (= x 0.0), then matchConds contains
                // { (= (to_real 0) 0.0) }.
                let tcpg = TConvProofGenerator::new(
                    &self.base.env(),
                    None,
                    Some(TConvPolicy::ONCE),
                    Some(TConvCachePolicy::NEVER),
                    Some("SubtypeElimConvert"),
                    None,
                    Some(true),
                );
                for mc in &matchConds {
                    // These conditions may themselves be subtype-elimination rewrites,
                    // e.g. a proof rule may rebuild (* 12 r) where the target has
                    // (* 12.0 r). The trusted rewrite below is sufficient to justify the
                    // local conversion from the rule result to the converted conclusion.
                    tcpg.addRewriteStep(
                        &Node::from(&mc[0]),
                        &Node::from(&mc[1]),
                        None,
                        Some(true),
                        Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                        None,
                        None,
                    );
                }
                let pfn = tcpg.getProofForRewriting(&newRes);
                let mut resr = pfn.getResult();
                Assert!(resr.getKind() == Kind::EQUAL);
                // A matching subterm may also occur at positions that do not change,
                // e.g. (f (to_real 0) (to_real 0)) becomes (f (to_real 0) 0.0).
                // The conversion rewrites all occurrences, so convert both sides and
                // connect them through their common result.
                let mut pfc: Option<Pf> = None;
                if resr[1] != resc {
                    pfc = Some(tcpg.getProofForRewriting(&resc));
                }
                if pfc.as_ref().is_none_or(|pfc| resr[1] == pfc.getResult()[1]) {
                    // if successful we have
                    // P
                    // --  ------ by term conversion + rewrite steps
                    // Q   Q = R
                    // ---------- EQ_RESOLVE
                    // R
                    // where P is the premises of this step after subtype elimination,
                    // Q is what is proven by the original rule and P, and R is the original
                    // conclusion after subtype elimination.
                    cdp.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
                    if let Some(pfc) = &pfc {
                        cdp.addProof(pfc, CDPOverwrite::ASSUME_ONLY, false);
                        let rescr = pfc.getResult();
                        let rescrs = rescr[1].eqNode(&resc);
                        cdp.addStep(
                            &rescrs,
                            ProofRule::SYMM,
                            std::slice::from_ref(&rescr),
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        let equiv = newRes.eqNode(&resc);
                        cdp.addStep(
                            &equiv,
                            ProofRule::TRANS,
                            &[resr.clone(), rescrs],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        resr = equiv;
                    }
                    cdp.addStep(
                        &resc,
                        ProofRule::EQ_RESOLVE,
                        &[newRes.clone(), resr],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    cdp.addStep(
                        &newRes,
                        id,
                        children,
                        &cargs,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    success = true;
                }
            }
        }
        if !success {
            // if we did not succeed, just add a trust step
            cdp.addTrustedStep(
                &resc,
                TrustId::SUBTYPE_ELIMINATION,
                &childrenc,
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        resc
    }
}
