//! Port of src/theory/strings/arith_entail.{h,cpp}.
//!
//! Integer arithmetic entailment for string/sequence terms. Tracing is
//! omitted in the safe build.

use super::theory_strings_utils::utils;
use super::word::Word;
use crate::expr::aci_norm::getACINormalForm;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::proof::conv_proof_generator::TConvProofGenerator;
use crate::proof::trust_id::TrustId;
use crate::theory::ArithMSum;
use crate::theory::arith::arith_poly_norm::PolyNorm;
use crate::theory::arith::arith_subs::ArithSubs;
use crate::theory::rewriter::Rewriter;
use crate::theory::theory::Theory;
use crate::theory::theory_id::THEORY_ARITH;
use crate::util::hash::{HashMap, HashSet};
use crate::{AlwaysAssert, Assert, Kind, Rational, attribute};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Weak;

pub struct ArithEntail {
    d_rr: Option<Weak<Rewriter>>,
    d_recApprox: bool,
    d_zero: Node,
    d_one: Node,
    d_approxCache: RefCell<BTreeMap<Node, Node>>,
    d_approxCacheSimple: RefCell<BTreeMap<Node, Node>>,
}

impl ArithEntail {
    pub fn new(nm: &NodeManager, r: Option<&Rewriter>, recApprox: Option<bool>) -> Self {
        let one = nm.mkConstInt(&Rational::from(1));
        let zero = nm.mkConstInt(&Rational::from(0));
        Self {
            d_rr: r.map(Rewriter::this),
            d_recApprox: recApprox.unwrap_or(false),
            d_zero: zero,
            d_one: one,
            d_approxCache: RefCell::default(),
            d_approxCacheSimple: RefCell::default(),
        }
    }

    pub fn rewritePredViaEntailment(&self, n: &Node, isSimple: Option<bool>) -> Node {
        self.rewritePredViaEntailment_exp(n, &mut Node::null(), isSimple)
    }

    pub fn rewritePredViaEntailment_exp(
        &self,
        n: &Node,
        exp: &mut Node,
        isSimple: Option<bool>,
    ) -> Node {
        let nm = n.getNodeManager();
        if n.getKind() == Kind::EQUAL && n[0].getType(None).isInteger() {
            *exp = nm.mkNode(
                Kind::SUB,
                (nm.mkNode(Kind::SUB, (&n[0], &n[1])), &self.d_one),
            );
            if !self
                .findApprox(&self.rewriteArith(&mut exp.clone()), isSimple)
                .isNull()
            {
                return nm.mkConst(&false);
            }
            *exp = nm.mkNode(
                Kind::SUB,
                (nm.mkNode(Kind::SUB, (&n[1], &n[0])), &self.d_one),
            );
            if !self
                .findApprox(&self.rewriteArith(&mut exp.clone()), isSimple)
                .isNull()
            {
                return nm.mkConst(&false);
            }
            *exp = Node::null();
            if self.checkEq(&Node::from(&n[0]), &Node::from(&n[1])) {
                return nm.mkConst(&true);
            }
        } else if n.getKind() == Kind::GEQ {
            *exp = nm.mkNode(Kind::SUB, (&n[0], &n[1]));
            if !self
                .findApprox(&self.rewriteArith(&mut exp.clone()), isSimple)
                .isNull()
            {
                return nm.mkConst(&true);
            }
            *exp = nm.mkNode(
                Kind::SUB,
                (nm.mkNode(Kind::SUB, (&n[1], &n[0])), &self.d_one),
            );
            if !self
                .findApprox(&self.rewriteArith(&mut exp.clone()), isSimple)
                .isNull()
            {
                return nm.mkConst(&false);
            }
            *exp = Node::null();
        }
        Node::null()
    }

    /// cvc5 takes `a` by value and assigns to it. C++ destroys that parameter at
    /// the end of the caller's statement, so here the caller passes a temporary
    /// copy, which Rust keeps as long. `ar = rewriteArith(ar)` is the statement
    /// that frees the most nodes, and ids depend on the order.
    pub fn rewriteArith(&self, a: &mut Node) -> Node {
        AlwaysAssert!(
            a.getType(None).isInteger(),
            "Bad arithmetic entailment term: {:?}",
            a
        );
        if let Some(rr) = Rewriter::upgrade(&self.d_rr) {
            return rr.rewrite(a);
        }
        *a = self.rewriteLengthIntro(a, None);
        PolyNorm::getPolyNorm(a)
    }

    pub fn normalizeGeq(&self, n: &Node) -> Node {
        let nm = n.getNodeManager();
        if n.getNumChildren() != 2
            || !n[0].getType(None).isInteger()
            || !n[1].getType(None).isInteger()
        {
            return Node::null();
        }
        match n.getKind() {
            Kind::GEQ => n.clone(),
            Kind::LEQ => nm.mkNode(Kind::GEQ, (&n[1], &n[0])),
            Kind::LT => nm.mkNode(
                Kind::GEQ,
                (
                    &n[1],
                    nm.mkNode(Kind::ADD, (&n[0], nm.mkConstInt(&Rational::from(1)))),
                ),
            ),
            Kind::GT => nm.mkNode(
                Kind::GEQ,
                (
                    &n[0],
                    nm.mkNode(Kind::ADD, (&n[1], nm.mkConstInt(&Rational::from(1)))),
                ),
            ),
            _ => Node::null(),
        }
    }

    pub fn rewriteLengthIntro(&self, n: &Node, pg: Option<&TConvProofGenerator>) -> Node {
        let nm = n.getNodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit = vec![TNode::from(n)];
        while let Some(cur) = visit.last().cloned() {
            if !visited.contains_key(&cur) {
                if cur.getNumChildren() == 0 {
                    visit.pop();
                    visited.insert(cur.clone(), Node::from(&cur));
                    continue;
                }
                visited.insert(cur.clone(), Node::null());
                visit.extend(cur.begin().cloned());
                continue;
            }
            visit.pop();
            if visited[&cur].isNull() {
                let k = cur.getKind();
                let mut childChanged = false;
                let mut children = Vec::new();
                if cur.getMetaKind() == metakind::PARAMETERIZED {
                    children.push(cur.getOperator());
                }
                for cn in &cur {
                    let c = visited.get(cn).expect("visited child");
                    Assert!(!c.isNull());
                    children.push(c.clone());
                    childChanged = childChanged || **c != *cn;
                }
                let mut ret = Node::from(&cur);
                if childChanged {
                    ret = nm.mkNode(k, &children);
                }
                if k == Kind::STRING_LENGTH
                    && (ret[0].getKind() == Kind::STRING_CONCAT || ret[0].isConst())
                {
                    let mut arg = Node::from(&ret[0]);
                    // First ensure ACI norm, which ensures that we fully flatten
                    // e.g. (len (str.++ (str.++ a b) c)) ---> (len (str.++ a b c)) --->
                    // (+ (len a) (len b) (len c)) below.
                    if arg.getKind() == Kind::STRING_CONCAT {
                        arg = getACINormalForm(&arg);
                        if arg != ret[0] {
                            let ret2 = nm.mkNode(k, &arg);
                            if let Some(pg) = pg {
                                pg.addRewriteStep(
                                    &ret,
                                    &ret2,
                                    None,
                                    Some(false),
                                    Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                                    None,
                                    None,
                                );
                            }
                            ret = ret2;
                        }
                    }
                    let mut cc = Vec::new();
                    utils::getConcat(&arg, &mut cc);
                    let mut sum = Vec::new();
                    for c in &cc {
                        sum.push(if c.isConst() {
                            nm.mkConstInt(&Rational::from(Word::getLength(c) as u64))
                        } else {
                            nm.mkNode(Kind::STRING_LENGTH, c)
                        });
                    }
                    Assert!(!sum.is_empty());
                    let rret = if sum.len() == 1 {
                        sum[0].clone()
                    } else {
                        nm.mkNode(Kind::ADD, &sum)
                    };
                    if let Some(pg) = pg {
                        pg.addRewriteStep(
                            &ret,
                            &rret,
                            None,
                            Some(false),
                            Some(TrustId::MACRO_THEORY_REWRITE_RCONS_SIMPLE),
                            None,
                            None,
                        );
                    }
                    // Keep the intermediate flattened length alive until the
                    // source's final assignment, including without proofs.
                    drop(ret);
                    ret = rret;
                }
                visited.insert(cur, ret);
            }
        }
        let ret = visited.get(&TNode::from(n)).expect("visited root");
        Assert!(!ret.isNull());
        ret.clone()
    }

    pub fn checkEq(&self, a: &TNode, b: &TNode) -> bool {
        if a == b {
            return true;
        }
        let ar = self.rewriteArith(&mut Node::from(a));
        let br = self.rewriteArith(&mut Node::from(b));
        ar == br
    }

    pub fn check(
        &self,
        a: &TNode,
        b: &TNode,
        strict: Option<bool>,
        isSimple: Option<bool>,
    ) -> bool {
        if a == b {
            return !strict.unwrap_or(false);
        }
        let diff = a.getNodeManager().mkNode(Kind::SUB, (a, b));
        self.check_zero(&diff, strict, isSimple)
    }

    pub fn check_zero(&self, a: &TNode, strict: Option<bool>, isSimple: Option<bool>) -> bool {
        let strict = strict.unwrap_or(false);
        let isSimple = isSimple.unwrap_or(false);
        if a.isConst() {
            return a.getConst::<Rational>().sgn() >= i32::from(strict);
        }
        let mut ar = if strict {
            a.getNodeManager().mkNode(Kind::SUB, (a, &*self.d_one))
        } else {
            Node::from(a)
        };
        if isSimple {
            ar = PolyNorm::getPolyNorm(&ar);
            return Self::checkSimple(&ar);
        }
        ar = self.rewriteArith(&mut ar.clone());
        !self.findApprox(&ar, Some(isSimple)).isNull()
    }

    pub fn findApprox(&self, ar: &Node, isSimple: Option<bool>) -> Node {
        let isSimple = isSimple.unwrap_or(false);
        let cache = if isSimple {
            &self.d_approxCacheSimple
        } else {
            &self.d_approxCache
        };
        if let Some(ret) = cache.borrow().get(ar).cloned() {
            return ret;
        }
        let ret = if Self::checkSimple(ar) {
            ar.clone()
        } else {
            self.findApproxInternal(ar, isSimple)
        };
        let old = cache.borrow_mut().insert(ar.clone(), ret.clone());
        drop(old);
        ret
    }

    fn findApproxInternal(&self, ar: &Node, mut isSimple: bool) -> Node {
        if !self.d_recApprox {
            isSimple = true;
        }
        let nm = ar.getNodeManager();
        let mut msum = BTreeMap::new();
        if !ArithMSum::getMonomialSum(ar, &mut msum) {
            return Node::null();
        }
        let mut changed = false;
        let mut mApprox: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut approxMsums: BTreeMap<Node, BTreeMap<Node, Node>> = BTreeMap::new();
        let mut aarSum = Vec::new();
        let approxMap = ArithSubs::default();
        for (v, c) in &msum {
            if v.isNull() {
                aarSum.push(if c.isNull() {
                    nm.mkConstInt(&Rational::from(1))
                } else {
                    c.clone()
                });
            } else {
                let isOverApprox = !c.isNull() && c.getConst::<Rational>().sgn() == -1;
                let mut approx = Vec::new();
                let mut visited = HashSet::default();
                let mut toProcess = vec![v.clone()];
                while let Some(curr) = toProcess.pop() {
                    let curr = PolyNorm::getPolyNorm(&curr);
                    if visited.insert(curr.clone()) {
                        let mut currApprox = Vec::new();
                        self.getArithApproximations(
                            &curr,
                            &mut currApprox,
                            Some(isOverApprox),
                            Some(isSimple),
                        );
                        if currApprox.is_empty() {
                            approx.push(curr);
                        } else if isSimple {
                            approx = currApprox;
                        } else {
                            toProcess.extend(currApprox);
                        }
                    }
                }
                Assert!(!approx.is_empty());
                if approx.len() == 1 {
                    if *v != approx[0] {
                        changed = true;
                        approxMap.add(v, Some(&approx[0]));
                    }
                    aarSum.push(ArithMSum::mkCoeffTerm(c, &approx[0]));
                } else {
                    for aa in &approx {
                        if !approxMsums.contains_key(aa) {
                            let aar = PolyNorm::getPolyNorm(aa);
                            let mut ms = BTreeMap::new();
                            let _ret = ArithMSum::getMonomialSum(&aar, &mut ms);
                            Assert!(_ret, "Could not find monomial sum");
                            approxMsums.insert(aa.clone(), ms);
                        }
                    }
                    changed = true;
                    mApprox.insert(v.clone(), approx);
                }
            }
        }
        if !changed {
            return Node::null();
        }
        let mut aar = match aarSum.len() {
            0 => self.d_zero.clone(),
            1 => aarSum[0].clone(),
            _ => nm.mkNode(Kind::ADD, &aarSum),
        };
        aar = PolyNorm::getPolyNorm(&aar);
        if !mApprox.is_empty() {
            let mut msumAar = BTreeMap::new();
            if !ArithMSum::getMonomialSum(&aar, &mut msumAar) {
                return Node::null();
            }
            let one = Rational::from(1);
            while !mApprox.is_empty() {
                let mut v = Node::null();
                let mut vapprox = Node::null();
                let mut maxScore = -1;
                for (nam, possibilities) in &mApprox {
                    let cr = &msum[nam];
                    for aa in possibilities {
                        let mut helpsCancelCount = 0;
                        let mut addsObligationCount = 0;
                        for (ti, ci) in &approxMsums[aa] {
                            let mut ci = ci.clone();
                            if !cr.isNull() {
                                ci = if ci.isNull() {
                                    cr.clone()
                                } else {
                                    nm.mkConstInt(
                                        &(&*cr.getConst::<Rational>()
                                            * &*ci.getConst::<Rational>()),
                                    )
                                };
                            }
                            let ciSgn = if ci.isNull() {
                                1
                            } else {
                                ci.getConst::<Rational>().sgn()
                            };
                            if let Some(c) = msumAar.get(ti) {
                                let cSgn = if c.isNull() {
                                    1
                                } else {
                                    c.getConst::<Rational>().sgn()
                                };
                                if cSgn == 0 {
                                    addsObligationCount += i32::from(ciSgn == -1);
                                } else if cSgn != ciSgn {
                                    helpsCancelCount += 1;
                                    let r1 = if c.isNull() {
                                        one.clone()
                                    } else {
                                        c.getConst::<Rational>().clone()
                                    };
                                    let r2 = if ci.isNull() {
                                        one.clone()
                                    } else {
                                        ci.getConst::<Rational>().clone()
                                    };
                                    if (r1 + r2).sgn() == -1 {
                                        addsObligationCount += 1;
                                    }
                                }
                            } else {
                                addsObligationCount += i32::from(ciSgn == -1);
                            }
                        }
                        let score = if addsObligationCount > 0 { 0 } else { 2 }
                            + i32::from(helpsCancelCount > 0);
                        if v.isNull() || score > maxScore {
                            v = nam.clone();
                            vapprox = aa.clone();
                            maxScore = score;
                        }
                    }
                    // Preserve the source's greedy choice: after selecting an
                    // approximation for the first monomial, stop this scan.
                    if !v.isNull() {
                        break;
                    }
                }
                Assert!(!v.isNull() && !vapprox.isNull());
                let mn = ArithMSum::mkCoeffTerm(&msum[&v], &vapprox);
                aar = nm.mkNode(Kind::ADD, (&aar, &mn));
                approxMap.add(&v, Some(&vapprox));
                aar = PolyNorm::getPolyNorm(&aar);
                msumAar.clear();
                if !ArithMSum::getMonomialSum(&aar, &mut msumAar) {
                    return Node::null();
                }
                mApprox.remove(&v);
            }
        }
        if aar == *ar {
            return Node::null();
        }
        if !isSimple && self.d_rr.is_some() {
            // cvc5 can alternate MULT and NONLINEAR_MULT and recurse on ar
            // again before caching it. See "Recursive arithmetic entailment
            // loops between nonlinear product forms" in cvc5-changes.md.
            // This is check_zero, with the test after its rewriteArith: what
            // is rewritten twice costs more steps, and can differ.
            if !aar.isConst() {
                let rewritten = self.rewriteArith(&mut aar.clone());
                if rewritten == *ar || self.findApprox(&rewritten, Some(false)).isNull() {
                    return Node::null();
                }
                return approxMap.applyArith(ar, None);
            }
        }
        if self.check_zero(&aar, Some(false), Some(isSimple)) {
            return approxMap.applyArith(ar, None);
        }
        Node::null()
    }

    fn getArithApproximations(
        &self,
        a: &Node,
        approx: &mut Vec<Node>,
        isOverApprox: Option<bool>,
        isSimple: Option<bool>,
    ) {
        let isOverApprox = isOverApprox.unwrap_or(false);
        let isSimple = isSimple.unwrap_or(false);
        let nm = a.getNodeManager();
        match a.getKind() {
            Kind::MULT => {
                let (mut c, mut v) = (Node::null(), Node::null());
                if ArithMSum::getMonomial(a, &mut c, &mut v) {
                    let isNeg = c.getConst::<Rational>().sgn() == -1;
                    self.getArithApproximations(
                        &v,
                        approx,
                        Some(if isNeg { !isOverApprox } else { isOverApprox }),
                        Some(isSimple),
                    );
                    for p in approx.iter_mut() {
                        *p = nm.mkNode(Kind::MULT, (&c, &*p));
                    }
                }
            }
            Kind::STRING_LENGTH => match a[0].getKind() {
                Kind::STRING_SUBSTR => {
                    let lenx = nm.mkNode(Kind::STRING_LENGTH, &a[0][0]);
                    if isOverApprox {
                        if self.check_zero(&Node::from(&a[0][2]), Some(false), Some(isSimple)) {
                            approx.push(Node::from(&a[0][2]));
                        }
                        if self.check(&lenx, &Node::from(&a[0][1]), Some(false), Some(isSimple)) {
                            approx.push(nm.mkNode(Kind::SUB, (&lenx, &a[0][1])));
                        } else {
                            approx.push(lenx);
                        }
                    } else {
                        let npm = nm.mkNode(Kind::ADD, (&a[0][1], &a[0][2]));
                        if self.check_zero(&Node::from(&a[0][1]), Some(false), Some(isSimple))
                            && self.check(&lenx, &npm, Some(false), Some(isSimple))
                        {
                            approx.push(Node::from(&a[0][2]));
                        }
                        if self.check_zero(&Node::from(&a[0][1]), Some(false), Some(isSimple))
                            && self.check(&npm, &lenx, Some(false), Some(isSimple))
                        {
                            approx.push(nm.mkNode(Kind::SUB, (&lenx, &a[0][1])));
                        }
                    }
                }
                Kind::STRING_REPLACE => {
                    let lenx = nm.mkNode(Kind::STRING_LENGTH, &a[0][0]);
                    let leny = nm.mkNode(Kind::STRING_LENGTH, &a[0][1]);
                    let lenz = nm.mkNode(Kind::STRING_LENGTH, &a[0][2]);
                    if isOverApprox {
                        if self.check(&leny, &lenz, Some(false), Some(isSimple)) {
                            approx.push(lenx);
                        } else {
                            approx.push(nm.mkNode(Kind::ADD, (&lenx, &lenz)));
                        }
                    } else if self.check(&lenz, &leny, Some(false), Some(isSimple))
                        || self.check(&lenz, &lenx, Some(false), Some(isSimple))
                    {
                        approx.push(lenx);
                    } else {
                        approx.push(nm.mkNode(Kind::SUB, (&lenx, &leny)));
                    }
                }
                Kind::STRING_ITOS => {
                    if isOverApprox {
                        if self.check_zero(&Node::from(&a[0][0]), Some(false), Some(isSimple)) {
                            if self.check_zero(&Node::from(&a[0][0]), Some(true), Some(isSimple)) {
                                approx.push(Node::from(&a[0][0]));
                            } else {
                                approx.push(nm.mkNode(
                                    Kind::ADD,
                                    (nm.mkConstInt(&Rational::from(1)), &a[0][0]),
                                ));
                            }
                        }
                    } else if self.check_zero(&Node::from(&a[0][0]), Some(false), Some(isSimple)) {
                        approx.push(nm.mkConstInt(&Rational::from(1)));
                    }
                }
                _ => (),
            },
            Kind::STRING_INDEXOF => {
                if isOverApprox {
                    let lenx = nm.mkNode(Kind::STRING_LENGTH, &a[0]);
                    let leny = nm.mkNode(Kind::STRING_LENGTH, &a[1]);
                    if self.check(&lenx, &leny, Some(false), Some(isSimple)) {
                        approx.push(nm.mkNode(Kind::SUB, (&lenx, &leny)));
                    } else {
                        approx.push(lenx);
                    }
                } else {
                    approx.push(nm.mkConstInt(&Rational::from(-1)));
                }
            }
            Kind::STRING_STOI if !isOverApprox => approx.push(nm.mkConstInt(&Rational::from(-1))),
            _ => (),
        }
    }

    pub fn checkWithEqAssumption(&self, assumption: &Node, a: &Node, strict: Option<bool>) -> bool {
        Assert!(assumption.getKind() == Kind::EQUAL);
        let mut candVars = HashSet::default();
        let mut toVisit = vec![assumption.clone()];
        while let Some(curr) = toVisit.pop() {
            if matches!(
                curr.getKind(),
                Kind::ADD | Kind::MULT | Kind::SUB | Kind::EQUAL
            ) {
                toVisit.extend(curr.begin().map(Node::from));
            } else if (curr.isVar()
                && <dyn Theory>::theoryOf(&curr.getType(None), None) == THEORY_ARITH)
                || curr.getKind() == Kind::STRING_LENGTH
            {
                candVars.insert(curr);
            }
        }
        let mut v = Node::null();
        toVisit.push(a.clone());
        while let Some(curr) = toVisit.pop() {
            toVisit.extend(curr.begin().map(Node::from));
            if candVars.contains(&curr) {
                v = curr;
                break;
            }
        }
        if v.isNull() {
            return false;
        }
        let solution = ArithMSum::solveEqualityFor(assumption, &v);
        if solution.isNull() {
            return false;
        }
        let a = a.substitute(&v, &solution, None);
        self.check_zero(&a, strict, None)
    }

    pub fn checkWithAssumption(
        &self,
        assumption: &Node,
        a: &Node,
        b: &Node,
        strict: Option<bool>,
    ) -> bool {
        let nm = assumption.getNodeManager();
        let mut assumption = assumption.clone();
        if !assumption.isConst() && assumption.getKind() != Kind::EQUAL {
            let (x, y) = if assumption.getKind() == Kind::GEQ {
                (Node::from(&assumption[0]), Node::from(&assumption[1]))
            } else {
                Assert!(assumption.getKind() == Kind::NOT && assumption[0].getKind() == Kind::GEQ);
                (
                    nm.mkNode(
                        Kind::SUB,
                        (&assumption[0][1], nm.mkConstInt(&Rational::from(1))),
                    ),
                    Node::from(&assumption[0][0]),
                )
            };
            let s = NodeManager::mkBoundVar("slackVal", &nm.stringType());
            let slen = nm.mkNode(Kind::STRING_LENGTH, &s);
            let sleny = nm.mkNode(Kind::ADD, (&y, &slen));
            let rr = self.rewriteArith(&mut nm.mkNode(Kind::SUB, (&x, &sleny)));
            assumption = if rr.isConst() {
                nm.mkConst(&(rr.getConst::<Rational>().sgn() == 0))
            } else {
                nm.mkNode(Kind::EQUAL, (&x, &sleny))
            };
        }
        let diff = nm.mkNode(Kind::SUB, (a, b));
        if assumption.isConst() {
            if *assumption.getConst::<bool>() {
                self.check_zero(&diff, strict, None)
            } else {
                true
            }
        } else {
            self.checkWithEqAssumption(&assumption, &diff, strict)
        }
    }

    pub fn checkWithAssumptions(
        &self,
        assumptions: &[Node],
        a: &Node,
        b: &Node,
        strict: Option<bool>,
    ) -> bool {
        for assumption in assumptions {
            if self.checkWithAssumption(assumption, a, b, strict) {
                return true;
            }
        }
        false
    }

    fn setConstantBoundCache(n: &TNode, ret: Node, isLower: bool) {
        if isLower {
            n.setAttribute(ArithEntailConstantBoundLower, ret);
        } else {
            n.setAttribute(ArithEntailConstantBoundUpper, ret);
        }
    }

    fn getConstantBoundCache(n: &TNode, isLower: bool, c: &mut Node) -> bool {
        if isLower {
            if n.hasAttribute(ArithEntailConstantBoundLower) {
                *c = n.getAttribute(ArithEntailConstantBoundLower);
                return true;
            }
        } else if n.hasAttribute(ArithEntailConstantBoundUpper) {
            *c = n.getAttribute(ArithEntailConstantBoundUpper);
            return true;
        }
        false
    }

    pub fn getConstantBound(&self, a: &Node, isLower: Option<bool>) -> Node {
        let isLower = isLower.unwrap_or(true);
        Assert!(self.rewriteArith(&mut a.clone()) == *a);
        let mut ret = Node::null();
        if Self::getConstantBoundCache(a, isLower, &mut ret) {
            return ret;
        }
        if a.isConst() {
            ret = a.clone();
        } else if a.getKind() == Kind::STRING_LENGTH {
            if isLower {
                ret = self.d_zero.clone();
            }
        } else if matches!(a.getKind(), Kind::ADD | Kind::MULT) {
            let mut children = Vec::new();
            let mut success = true;
            for c in a.begin() {
                let ac = self.getConstantBound(&Node::from(c), Some(isLower));
                if ac.isNull() {
                    success = false;
                    break;
                }
                if ac.getConst::<Rational>().sgn() == 0 {
                    if a.getKind() == Kind::MULT {
                        success = false;
                        break;
                    }
                } else {
                    if a.getKind() == Kind::MULT && (ac.getConst::<Rational>().sgn() > 0) != isLower
                    {
                        success = false;
                        break;
                    }
                    children.push(ac);
                }
            }
            if success {
                ret = match children.len() {
                    0 => self.d_zero.clone(),
                    1 => children[0].clone(),
                    _ => {
                        ret = a.getNodeManager().mkNode(a.getKind(), &children);
                        self.rewriteArith(&mut ret.clone())
                    }
                };
            }
        }
        Assert!(ret.isNull() || ret.isConst());
        Assert!(
            !isLower
                || ret.isNull()
                || ret.getConst::<Rational>().sgn() < 0
                || self.check_zero(a, Some(false), None)
        );
        Assert!(
            !isLower
                || ret.isNull()
                || ret.getConst::<Rational>().sgn() <= 0
                || self.check_zero(a, Some(true), None)
        );
        Self::setConstantBoundCache(a, ret.clone(), isLower);
        ret
    }

    pub fn getConstantBoundLength(&self, s: &Node, isLower: Option<bool>) -> Node {
        let isLower = isLower.unwrap_or(true);
        Assert!(s.getType(None).isStringLike());
        let mut ret = Node::null();
        if Self::getConstantBoundCache(s, isLower, &mut ret) {
            return ret;
        }
        let nm = s.getNodeManager();
        if s.isConst() {
            ret = nm.mkConstInt(&Rational::from(Word::getLength(s) as u64));
        } else if matches!(s.getKind(), Kind::SEQ_UNIT | Kind::STRING_UNIT) {
            ret = nm.mkConstInt(&Rational::from(1));
        } else if s.getKind() == Kind::STRING_CONCAT {
            let mut sum = Rational::from(0);
            let mut success = true;
            for sc in s.begin() {
                let b = self.getConstantBoundLength(&Node::from(sc), Some(isLower));
                if b.isNull() {
                    if isLower {
                        continue;
                    }
                    success = false;
                    break;
                }
                Assert!(b.isConst());
                sum += &*b.getConst::<Rational>();
            }
            if success && (!isLower || sum.sgn() != 0) {
                ret = nm.mkConstInt(&sum);
            }
        }
        if ret.isNull() && isLower {
            ret = self.d_zero.clone();
        }
        Self::setConstantBoundCache(s, ret.clone(), isLower);
        ret
    }

    pub fn checkSimple(a: &Node) -> bool {
        if a.isConst() {
            return a.getConst::<Rational>().sgn() >= 0;
        }
        if a.getKind() == Kind::STRING_LENGTH {
            return true;
        }
        if matches!(a.getKind(), Kind::ADD | Kind::MULT) {
            return a.begin().all(|c| Self::checkSimple(&Node::from(c)));
        }
        false
    }

    pub fn inferZerosInSumGeq(&self, x: &Node, ys: &mut Vec<Node>, zeroYs: &mut Vec<Node>) -> bool {
        Assert!(zeroYs.is_empty());
        let nm = x.getNodeManager();
        // reassigned below, so that each sum is freed when the next is made
        let mut sum = if ys.len() > 1 {
            nm.mkNode(Kind::ADD, &*ys)
        } else {
            ys[0].clone()
        };
        if !self.check(&sum, x, None, None) {
            return false;
        }
        let mut i = 0;
        while i < ys.len() {
            let yi = ys.remove(i);
            sum = match ys.len() {
                0 => self.d_zero.clone(),
                1 => ys[0].clone(),
                _ => nm.mkNode(Kind::ADD, &*ys),
            };
            if self.check(&sum, x, None, None) {
                zeroYs.push(yi);
            } else {
                ys.insert(i, yi);
                i += 1;
            }
        }
        true
    }
}

struct ArithEntailConstantBoundLowerId;
attribute!(ArithEntailConstantBoundLower = Attribute<ArithEntailConstantBoundLowerId,Node>);
struct ArithEntailConstantBoundUpperId;
attribute!(ArithEntailConstantBoundUpper = Attribute<ArithEntailConstantBoundUpperId,Node>);

impl Drop for ArithEntail {
    fn drop(&mut self) {
        // Member order is reversed in C++; each map entry releases its value
        // before its key. The standard map convention supplies key ordering.
        for cache in [&mut self.d_approxCacheSimple, &mut self.d_approxCache] {
            while let Some((k, v)) = cache.get_mut().pop_first() {
                drop(v);
                drop(k);
            }
        }
        self.d_one = Node::null();
        self.d_zero = Node::null();
    }
}
