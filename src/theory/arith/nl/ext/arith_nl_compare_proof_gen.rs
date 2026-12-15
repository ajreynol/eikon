//! Port of src/theory/arith/nl/ext/arith_nl_compare_proof_gen.{h,cpp}: the
//! proof generator for lemmas that use ProofRule::ARITH_MULT_ABS_COMPARISON.
//!
//! The static methods take the node manager by reference (cvc5's
//! `NodeManager*`). The counts of factors are `usize` with cvc5's unsigned
//! (wrapping) arithmetic. Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::{
    AlwaysAssert, Assert, AssertEqual, DebugUnhandled, Kind, Node, NodeManager, ProofRule,
    Rational, attribute,
};

/// A proof generator that takes lemmas InferenceId::ARITH_NL_COMPARISON and
/// gives them a proof in terms of ProofRule::ARITH_MULT_ABS_COMPARISON.
/// This involves several things:
/// (1) It makes the proof involve literals of the form (abs x) ~ (abs y)
/// instead of their rewritten form (MonomialCheck::mkLit).
/// (2) Reorders the explanation to match the conclusion.
/// (3) Groups the disequalities with the proper explanation.
/// (4) Uses repetition of the explanation to match exponents > 1.
///
/// For example, after santizing the literals in (1), the lemma:
/// (=> (and (= (abs x) (abs z)) (> (abs w) (abs y)) (> (abs w) (abs 1)) (not (=
/// x 0)))
///     (> (abs (* x x w w)) (abs (* z z y))))
/// is based on the proof step:
/// (=> (and
///        (and (= (abs x) (abs z)) (not (= x 0)))
///        (and (= (abs x) (abs z)) (not (= x 0)))
///        (> (abs w) (abs y))
///        (> (abs w) (abs 1))
///     )
///     (> (abs (* x x w w)) (abs (* z z y 1)))
/// )
pub struct ArithNlCompareProofGenerator {
    base: EnvObj,
}

impl ArithNlCompareProofGenerator {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }

    /// Make the product of terms in c.
    pub fn mkProduct(nm: &NodeManager, c: &[Node]) -> Node {
        Assert!(!c.is_empty());
        if c.len() == 1 {
            c[0].clone()
        } else {
            nm.mkNode(Kind::NONLINEAR_MULT, c)
        }
    }

    /// Make literal that compares the absolute value of a and b with kind k.
    pub fn mkLit(nm: &NodeManager, k: Kind, a: &Node, b: &Node) -> Node {
        AssertEqual!(a.getType(None), b.getType(None));
        // add absolute value
        let au = nm.mkNode(Kind::ABS, a);
        let bu = nm.mkNode(Kind::ABS, b);
        nm.mkNode(k, (&au, &bu))
    }

    /// Mark that the formula olit corresponds to the literal that compares
    /// the absolute values of a and b with kind k.
    pub fn setCompareLit(nm: &NodeManager, olit: &Node, k: Kind, a: &Node, b: &Node) {
        let lit = Self::mkLit(nm, k, a, b);
        olit.setAttribute(ArithNlCompareLitAttribute, lit);
    }

    /// Get the literal that was marked by the above method for olit, if the
    /// null node is not applicable.
    pub fn getCompareLit(olit: &Node) -> Node {
        olit.getAttribute(ArithNlCompareLitAttribute)
    }

    /// Given a literal lit constructed by mkLit above, this decomposes lit
    /// into the arguments passed to mkLit above and adds the left hand side
    /// to a and right hand side to b.
    pub fn decomposeCompareLit(lit: &Node, a: &mut Vec<Node>, b: &mut Vec<Node>) -> Kind {
        let k = lit.getKind();
        if k != Kind::EQUAL && k != Kind::GT {
            return Kind::UNDEFINED_KIND;
        }
        if lit[0].getKind() != Kind::ABS || lit[1].getKind() != Kind::ABS {
            return Kind::UNDEFINED_KIND;
        }
        Self::addProduct(&Node::from(&lit[0][0]), a);
        Self::addProduct(&Node::from(&lit[1][0]), b);
        k
    }

    /// Adds the product terms of n to vec.
    pub fn addProduct(n: &Node, vec: &mut Vec<Node>) {
        if n.getKind() == Kind::TO_REAL {
            Self::addProduct(&Node::from(&n[0]), vec);
            return;
        }
        if n.getKind() == Kind::NONLINEAR_MULT {
            vec.extend(n.begin().map(Node::from));
        } else if n.isConst() && n.getConst::<Rational>().isOne() {
            // do nothing
        } else {
            vec.push(n.clone());
        }
    }

    /// Is lit a disequality with zero? If lit is of the form (not (= t 0)),
    /// this method returns t, otherwise it returns the null node.
    pub fn isDisequalZero(g: &Node) -> Node {
        if g.getKind() == Kind::NOT
            && g[0].getKind() == Kind::EQUAL
            && g[0][1].isConst()
            && g[0][1].getConst::<Rational>().isZero()
        {
            return Node::from(&g[0][0]);
        }
        Node::null()
    }
}

/// `TO_REAL(a)`'s argument, or a.
fn stripToReal(a: &Node) -> Node {
    if a.getKind() == Kind::TO_REAL {
        Node::from(&a[0])
    } else {
        a.clone()
    }
}

/// `m[k]`, inserting 0 as cvc5's `operator[]` does.
fn at<'a>(m: &'a mut BTreeMap<Node, usize>, k: &Node) -> &'a mut usize {
    m.entry(k.clone()).or_insert(0)
}

impl ProofGenerator for ArithNlCompareProofGenerator {
    /// Get the proof for fact, which is a lemma with id
    /// InferenceId::ARITH_NL_COMPARISON.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Assert!(fact.getKind() == Kind::IMPLIES);
        let env = self.base.env();
        let pnm = env.getProofNodeManager()?;
        let step = |cdp: &CDProof, n: &Node, r: ProofRule, children: &[Node], args: &[Node]| {
            cdp.addStep(n, r, children, args, false, CDPOverwrite::ASSUME_ONLY);
        };
        let trusted = |cdp: &CDProof, n: &Node, id: TrustId| {
            cdp.addTrustedStep(n, id, &[], &[], false, CDPOverwrite::ASSUME_ONLY);
        };
        let mut exp: Vec<Node> = Vec::new();
        if fact[0].getKind() == Kind::AND {
            exp.extend(fact[0].begin().map(Node::from));
        } else {
            exp.push(Node::from(&fact[0]));
        }
        let conc = Node::from(&fact[1]);
        // get the expected form of the literals
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let mut expc: Vec<Node> = Vec::new();
        let mut deq: BTreeMap<Node, Node> = BTreeMap::new();
        for e in &exp {
            let ec = Self::getCompareLit(e);
            if ec.isNull() {
                // not a comparison literal, likely a disequality to zero
                let v = Self::isDisequalZero(e);
                Assert!(!v.isNull());
                deq.insert(v, e.clone());
                continue;
            }
            expc.push(ec.clone());
            // a comparsion literal
            if *e != ec {
                let eeq = e.eqNode(&ec);
                let eeqSym = ec.eqNode(e);
                trusted(&cdp, &eeqSym, TrustId::ARITH_NL_COMPARE_LIT_TRANSFORM);
                step(&cdp, &ec, ProofRule::EQ_RESOLVE, &[e.clone(), eeq], &[]);
            }
            // add to product
            Assert!(ec.getNumChildren() == 2);
        }
        // reorder the explanation based on the order it appears in the
        // conclusion
        let concc = Self::getCompareLit(&conc);
        Assert!(!concc.isNull());
        Assert!(concc.getNumChildren() == 2);
        Assert!(concc[0].getKind() == Kind::ABS);
        let mut cprod: [Vec<Node>; 2] = [Vec::new(), Vec::new()];
        let ck = {
            let [c0, c1] = &mut cprod;
            Self::decomposeCompareLit(&concc, c0, c1)
        };
        // convert to exponent counts
        let mut mexp: [BTreeMap<Node, usize>; 2] = [BTreeMap::new(), BTreeMap::new()];
        for i in 0..2 {
            for p in &cprod[i] {
                *at(&mut mexp[i], p) += 1;
            }
        }
        // immediately cancel common factors
        let mut mcancel: BTreeMap<Node, usize> = BTreeMap::new();
        let m0: Vec<(Node, usize)> = mexp[0].iter().map(|(k, v)| (k.clone(), *v)).collect();
        for (m, c) in &m0 {
            if let Some(&c1) = mexp[1].get(m) {
                let n = if *c > c1 { c1 } else { *c };
                mcancel.insert(m.clone(), n);
                let v = at(&mut mexp[0], m);
                *v = v.wrapping_sub(n);
                let v = at(&mut mexp[1], m);
                *v = v.wrapping_sub(n);
            }
        }
        let mut eexp: Vec<usize> = Vec::new();
        // reorder the conclusion based on the explanation
        let nm = self.base.nodeManager();
        for e in &expc {
            let mut eprod: [Vec<Node>; 2] = [Vec::new(), Vec::new()];
            {
                let [e0, e1] = &mut eprod;
                Self::decomposeCompareLit(e, e0, e1);
            }
            Assert!(eprod[0].len() <= 1 && eprod[1].len() <= 1);
            for i in 0..2 {
                if eprod[i].is_empty() {
                    let ii = 1 - i;
                    let a = stripToReal(&eprod[ii][0]);
                    let na = *at(&mut mexp[ii], &a);
                    let nb = *at(&mut mexp[i], &a);
                    // Don't take more than this side has. This handles cases
                    // like (> (abs x) (abs 1)) => (> (abs (* x x)) (abs x)),
                    // where we should only consume one copy of x.
                    let n = na.wrapping_sub(nb);
                    let v = at(&mut mexp[ii], &a);
                    *v = v.wrapping_sub(n);
                    eexp.push(n);
                    break;
                } else if i == 1 {
                    // both non-empty, take min
                    // Note that in theory it is possible to construct a lemma
                    // where this would be incorrect, e.g. x>a ^ x>b ^ y>a =>
                    // xxy > aab, although lemmas of this form are not
                    // generated. In particular, we consider premises where
                    // monomials on RHS/LHS occur in consecutive premises, as
                    // they are ordered by model value in the MonomialCheck
                    // solver.
                    let a = stripToReal(&eprod[0][0]);
                    let b = stripToReal(&eprod[1][0]);
                    let na = *at(&mut mexp[0], &a);
                    let nb = *at(&mut mexp[1], &b);
                    let n = if na > nb { nb } else { na };
                    for j in 0..2 {
                        let c = eprod[j][0].clone();
                        let v = at(&mut mexp[j], &c);
                        *v = v.wrapping_sub(n);
                    }
                    eexp.push(n);
                }
            }
        }
        // add back cancelled
        for (m, c) in &mcancel {
            let v = at(&mut mexp[0], m);
            *v = v.wrapping_add(*c);
        }
        // now get the leftover factors, one by one
        for (m, c) in &mexp[0] {
            if *c > 0 {
                let v = nm.mkNode(Kind::ABS, m);
                let veq = v.eqNode(&v);
                step(&cdp, &veq, ProofRule::REFL, &[], std::slice::from_ref(&v));
                expc.push(veq);
                eexp.push(*c);
            }
        }
        // if strict version, we go back and guard zeroes
        if ck == Kind::GT {
            // if GT conclusion, ensure the first explanation is GT, which
            // makes checking simpler
            for i in 0..expc.len() {
                if expc[i].getKind() == Kind::GT && eexp[i] > 0 {
                    if i > 0 {
                        expc.swap(i, 0);
                        eexp.swap(i, 0);
                    }
                    break;
                }
            }
            AlwaysAssert!(expc[0].getKind() == Kind::GT);
            let mut expSuccess = true;
            #[allow(clippy::needless_range_loop)]
            for i in 0..expc.len() {
                let e = expc[i].clone();
                if e.getKind() != ck {
                    // needs to have a disequal to zero explanation
                    Assert!(e.getKind() == Kind::EQUAL && e[0].getKind() == Kind::ABS);
                    let etgt = Node::from(&e[0][0]);
                    let mut deqAssump;
                    let zero =
                        NodeManager::mkConstRealOrInt_type(&etgt.getType(None), &Rational::from(0));
                    let ceq = etgt.eqNode(&zero);
                    if etgt.isConst() {
                        // case where we require showing 1 != 0
                        let ceqf = ceq.eqNode(&nm.mkConst(&false));
                        step(
                            &cdp,
                            &ceqf,
                            ProofRule::EVALUATE,
                            &[],
                            std::slice::from_ref(&ceq),
                        );
                        deqAssump = ceq.notNode();
                        step(
                            &cdp,
                            &deqAssump,
                            ProofRule::FALSE_ELIM,
                            std::slice::from_ref(&ceqf),
                            &[],
                        );
                    } else {
                        let mut itd = deq.get(&etgt);
                        if itd.is_none() {
                            // maybe it was v != 0 when we are looking for
                            // to_real(v) != 0.0
                            if etgt.getKind() == Kind::TO_REAL {
                                // look for v, will fix below
                                itd = deq.get(&etgt[0]);
                            }
                            if itd.is_none() {
                                DebugUnhandled!(
                                    "ArithNlCompareProofGenerator could not find explanation for {}",
                                    etgt.toString()
                                );
                                expSuccess = false;
                                break;
                            }
                        }
                        deqAssump = itd.expect("found above").clone();
                        let vv = Self::isDisequalZero(&deqAssump);
                        if vv != etgt {
                            // We may have to change (not (= v 0)) to (not (=
                            // (to_real v) 0.0)). We add a trust step which
                            // should be provable by arith poly norm.
                            let deqTgt = ceq.notNode();
                            Assert!(deqTgt != deqAssump);
                            let equiv = deqAssump.eqNode(&deqTgt);
                            trusted(&cdp, &equiv, TrustId::ARITH_NL_COMPARE_LEMMA);
                            step(
                                &cdp,
                                &deqTgt,
                                ProofRule::EQ_RESOLVE,
                                &[deqAssump.clone(), equiv],
                                &[],
                            );
                            deqAssump = deqTgt;
                        }
                    }
                    let guardEq = nm.mkNode(Kind::AND, (&e, &deqAssump));
                    step(&cdp, &guardEq, ProofRule::AND_INTRO, &[e, deqAssump], &[]);
                    expc[i] = guardEq;
                }
            }
            // if we failed, add a trust step
            if !expSuccess {
                trusted(&cdp, fact, TrustId::ARITH_NL_COMPARE_LEMMA);
                return Some(cdp.getProofFor(fact));
            }
        }
        Assert!(eexp.len() == expc.len());
        // use repetition of explanation to match the exponents
        let mut expcFinal: Vec<Node> = Vec::new();
        for i in 0..expc.len() {
            let n = eexp[i];
            for _ in 0..n {
                expcFinal.push(expc[i].clone());
            }
        }
        let pc = pnm.getChecker();
        let newConc = pc.checkDebug(
            ProofRule::ARITH_MULT_ABS_COMPARISON,
            &expcFinal,
            &[],
            &Node::null(),
        );
        Assert!(!newConc.isNull());
        step(
            &cdp,
            &newConc,
            ProofRule::ARITH_MULT_ABS_COMPARISON,
            &expcFinal,
            &[],
        );
        // the grouped literal should be equivalent by rewriting
        if newConc != concc {
            step(
                &cdp,
                &concc,
                ProofRule::MACRO_SR_PRED_TRANSFORM,
                std::slice::from_ref(&newConc),
                std::slice::from_ref(&concc),
            );
        }
        if conc != concc {
            let ceq = concc.eqNode(&conc);
            trusted(&cdp, &ceq, TrustId::ARITH_NL_COMPARE_LIT_TRANSFORM);
            step(&cdp, &conc, ProofRule::EQ_RESOLVE, &[concc, ceq], &[]);
        }
        step(
            &cdp,
            fact,
            ProofRule::SCOPE,
            std::slice::from_ref(&conc),
            &exp,
        );
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        "ArithNlCompareProofGenerator".to_owned()
    }
}

struct ArithNlCompareLitAttributeId;
attribute!(ArithNlCompareLitAttribute = Attribute<ArithNlCompareLitAttributeId,Node>);
