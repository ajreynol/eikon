//! Port of src/theory/evaluator.{h,cpp}.
//!
//! Evaluation under a substitution, with an optional rewriter for terms that
//! cannot be evaluated. The overloads of eval take one optional visited map.
//!
//! eikon: EvalResult's tagged union is an enum with the same tags. Accessors
//! named for its fields borrow the active payload, which safe Rust requires.
//! Its copy constructor, assignment and destructor are Clone, moves and drop.
//! Omitted: the SEQ_NTH arm, which only handles strings although SEQ_NTH
//! rejects string operands (docs/cvc5-changes.md, "Code that nothing reaches").
//! Trace output is omitted, as in the safe build.

use std::rc::Weak;

use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::theory::builtin::theory_builtin_rewriter::TheoryBuiltinRewriter;
use crate::theory::bv::utils;
use crate::theory::rewriter::Rewriter;
use crate::theory::uf::function_const::FunctionConst;
use crate::util::bitvector::*;
use crate::util::hash::HashMap;
use crate::util::integer::Integer;
use crate::util::rational::Rational;
use crate::util::string::String;
use crate::util::uninterpreted_sort_value::UninterpretedSortValue;
use crate::{Assert, Kind};

/// The tag and payload of an evaluation result.
#[derive(Clone, PartialEq, Eq, Default)]
pub enum EvalResult {
    BOOL(bool),
    BITVECTOR(BitVector),
    RATIONAL(Rational),
    STRING(String),
    UVALUE(UninterpretedSortValue),
    #[default]
    INVALID,
}

impl EvalResult {
    /// Convert to a node, using tn to distinguish integers from reals.
    pub fn toNode(&self, tn: &TypeNode) -> Node {
        let nm = tn.getNodeManager();
        match self {
            Self::BOOL(b) => nm.mkConst(b),
            Self::BITVECTOR(bv) => nm.mkConst(bv),
            Self::RATIONAL(r) => {
                Assert!(!tn.isNull());
                crate::NodeManager::mkConstRealOrInt_type(tn, r)
            }
            Self::STRING(s) => nm.mkConst(s),
            Self::UVALUE(av) => nm.mkConst(av),
            Self::INVALID => Node::null(),
        }
    }

    fn d_bool(&self) -> bool {
        let Self::BOOL(b) = self else {
            unreachable!("EvalResult is not BOOL")
        };
        *b
    }
    fn d_bv(&self) -> &BitVector {
        let Self::BITVECTOR(bv) = self else {
            unreachable!("EvalResult is not BITVECTOR")
        };
        bv
    }
    fn d_rat(&self) -> &Rational {
        let Self::RATIONAL(r) = self else {
            unreachable!("EvalResult is not RATIONAL")
        };
        r
    }
    fn d_str(&self) -> &String {
        let Self::STRING(s) = self else {
            unreachable!("EvalResult is not STRING")
        };
        s
    }
}

/// Evaluate a term under a substitution, returning null if it cannot evaluate.
pub struct Evaluator {
    d_rr: Option<Weak<Rewriter>>,
    d_alphaCard: u32,
}

impl Evaluator {
    pub fn new(rr: Option<&Rewriter>, alphaCard: Option<u32>) -> Self {
        Self {
            d_rr: rr.map(Rewriter::this),
            d_alphaCard: alphaCard.unwrap_or(196608),
        }
    }

    pub fn eval(
        &self,
        n: &TNode,
        args: &[Node],
        vals: &[Node],
        visited: Option<&HashMap<Node, Node>>,
    ) -> Node {
        let mut evalAsNode = HashMap::default();
        let mut results = HashMap::default();
        // Add visited to results, evaluating its values under the substitution.
        if let Some(visited) = visited {
            for (key, value) in visited {
                let r = self.evalInternal(value, args, vals, &mut evalAsNode, &mut results);
                let invalid = r == EvalResult::INVALID;
                results.insert(TNode::from(key), r);
                if invalid {
                    let mut val = evalAsNode[&**value].clone();
                    if let Some(rr) = Rewriter::upgrade(&self.d_rr) {
                        val = rr.rewrite(&val);
                    }
                    evalAsNode.insert(TNode::from(key), val);
                }
            }
        }
        let mut ret = self
            .evalInternal(n, args, vals, &mut evalAsNode, &mut results)
            .toNode(&n.getType(None));
        if let Some(rr) = Rewriter::upgrade(&self.d_rr) {
            if ret.isNull() {
                ret = evalAsNode[n].clone();
            }
            ret = rr.rewrite(&ret);
        }
        // cvc5 compares the two normal forms structurally, but evaluation
        // and pre-order rewriting can return different equivalent forms.
        // See docs/cvc5-changes.md, "The evaluator asserts equality of
        // different equivalent rewrite results". Compare canonical constants
        // of the same type; a nonconstant result need not have the same shape.
        #[cfg(feature = "assertions")]
        if !ret.isNull()
            && ret.isConst()
            && let Some(rr) = Rewriter::upgrade(&self.d_rr)
        {
            let expected = rr.rewrite(&n.substitute_iter(args, vals, None));
            Assert!(
                !expected.isConst()
                    || expected.getType(None) != ret.getType(None)
                    || ret == expected
            );
        }
        ret
    }

    fn evalInternal(
        &self,
        n: &TNode,
        args: &[Node],
        vals: &[Node],
        evalAsNode: &mut HashMap<TNode, Node>,
        results: &mut HashMap<TNode, EvalResult>,
    ) -> EvalResult {
        let mut queue = vec![n.clone()];
        while let Some(currNode) = queue.last().cloned() {
            if results.contains_key(&currNode) {
                queue.pop();
                continue;
            }
            let mut doProcess = true;
            let mut isVar = false;
            let mut doEval = true;
            if currNode.isVar() {
                isVar = true;
                doEval = false;
            } else if currNode.getMetaKind() == metakind::PARAMETERIZED {
                let op = TNode::from(&currNode.getOperator());
                if !op.isConst() {
                    match results.get(&op) {
                        None => {
                            queue.push(op);
                            doProcess = false;
                        }
                        Some(EvalResult::INVALID) => doEval = false,
                        _ => {}
                    }
                } else if currNode.getKind() == Kind::APPLY_INDEXED_SYMBOLIC {
                    doEval = false;
                }
            }
            for child in &currNode {
                match results.get(child) {
                    None => {
                        queue.push(child.clone());
                        doProcess = false;
                    }
                    Some(EvalResult::INVALID) => doEval = false,
                    _ => {}
                }
            }
            if !doProcess {
                continue;
            }
            queue.pop();
            let mut currNodeVal = Node::from(&currNode);
            let mut needsReconstruct = true;
            if !doEval {
                if isVar {
                    let Some(pos) = args.iter().position(|a| **a == currNode) else {
                        evalAsNode.insert(currNode.clone(), Node::from(&currNode));
                        results.insert(currNode, EvalResult::INVALID);
                        continue;
                    };
                    currNodeVal = vals[pos].clone();
                } else {
                    currNodeVal = self.reconstruct(&currNodeVal, results, evalAsNode);
                    if let Some(rr) = Rewriter::upgrade(&self.d_rr) {
                        currNodeVal = rr.rewrite(&currNodeVal);
                    } else if currNodeVal.getKind() == Kind::APPLY_INDEXED_SYMBOLIC {
                        let rr = TheoryBuiltinRewriter::rewriteApplyIndexedSymbolic(&currNodeVal);
                        if rr != currNodeVal {
                            let rre = self.eval(&rr, args, vals, None);
                            if !rre.isNull() {
                                currNodeVal = rre;
                            }
                        }
                    }
                }
                needsReconstruct = false;
                // bvsize does not depend on the value of its argument.
                if currNodeVal.getNumChildren() > 0 && currNodeVal.getKind() != Kind::BITVECTOR_SIZE
                {
                    results.insert(currNode.clone(), EvalResult::INVALID);
                    evalAsNode.insert(currNode, currNodeVal);
                    continue;
                }
            }

            let result = match currNodeVal.getKind() {
                Kind::APPLY_UF => {
                    let mut op = TNode::from(&currNode.getOperator());
                    if op.getKind() == Kind::FUNCTION_ARRAY_CONST {
                        op = TNode::from(&FunctionConst::toLambda(&op));
                    } else {
                        Assert!(evalAsNode.contains_key(&op));
                        op = TNode::from(&evalAsNode[&op]);
                    }
                    if op.getKind() != Kind::LAMBDA {
                        results.insert(currNode.clone(), EvalResult::INVALID);
                        let nv = self.reconstruct(&currNode, results, evalAsNode);
                        evalAsNode.insert(currNode, nv);
                        continue;
                    }
                    // Prefix the lambda arguments so they shadow the outer scope.
                    let mut lambdaArgs = args.to_vec();
                    let mut lambdaVals = vals.to_vec();
                    for arg in &op[0] {
                        lambdaArgs.insert(0, Node::from(arg));
                    }
                    for val in &currNode {
                        lambdaVals.insert(0, results[val].toNode(&val.getType(None)));
                    }
                    let mut evalAsNodeC = HashMap::default();
                    let mut resultsC = HashMap::default();
                    let r = self.evalInternal(
                        &op[1],
                        &lambdaArgs,
                        &lambdaVals,
                        &mut evalAsNodeC,
                        &mut resultsC,
                    );
                    if r == EvalResult::INVALID {
                        evalAsNode.insert(currNode.clone(), evalAsNodeC[&op[1]].clone());
                    }
                    r
                }
                Kind::CONST_BOOLEAN => EvalResult::BOOL(*currNodeVal.getConst::<bool>()),
                Kind::NOT => EvalResult::BOOL(!results[&currNode[0]].d_bool()),
                Kind::AND => {
                    let mut res = results[&currNode[0]].d_bool();
                    for i in 1..currNode.getNumChildren() {
                        res = res && results[&currNode[i]].d_bool();
                    }
                    EvalResult::BOOL(res)
                }
                Kind::OR => {
                    let mut res = results[&currNode[0]].d_bool();
                    for i in 1..currNode.getNumChildren() {
                        res = res || results[&currNode[i]].d_bool();
                    }
                    EvalResult::BOOL(res)
                }
                Kind::IMPLIES => EvalResult::BOOL(
                    !results[&currNode[0]].d_bool() || results[&currNode[1]].d_bool(),
                ),
                Kind::XOR => {
                    let mut res = results[&currNode[0]].d_bool();
                    for i in 1..currNode.getNumChildren() {
                        res = res != results[&currNode[i]].d_bool();
                    }
                    EvalResult::BOOL(res)
                }
                Kind::CONST_RATIONAL | Kind::CONST_INTEGER => {
                    EvalResult::RATIONAL(currNodeVal.getConst::<Rational>().clone())
                }
                Kind::UNINTERPRETED_SORT_VALUE => {
                    EvalResult::UVALUE(currNodeVal.getConst::<UninterpretedSortValue>().clone())
                }
                Kind::ADD => {
                    let mut res = results[&currNode[0]].d_rat().clone();
                    for i in 1..currNode.getNumChildren() {
                        res += results[&currNode[i]].d_rat();
                    }
                    EvalResult::RATIONAL(res)
                }
                Kind::SUB => EvalResult::RATIONAL(
                    results[&currNode[0]].d_rat() - results[&currNode[1]].d_rat(),
                ),
                Kind::NEG => EvalResult::RATIONAL(-results[&currNode[0]].d_rat()),
                Kind::MULT | Kind::NONLINEAR_MULT => {
                    let mut res = results[&currNode[0]].d_rat().clone();
                    for i in 1..currNode.getNumChildren() {
                        res *= results[&currNode[i]].d_rat();
                    }
                    EvalResult::RATIONAL(res)
                }
                Kind::DIVISION
                | Kind::DIVISION_TOTAL
                | Kind::INTS_DIVISION
                | Kind::INTS_DIVISION_TOTAL
                | Kind::INTS_MODULUS
                | Kind::INTS_MODULUS_TOTAL => {
                    let mut res = results[&currNode[0]].d_rat().clone();
                    let mut divbyzero = false;
                    let k = currNodeVal.getKind();
                    let isReal = k == Kind::DIVISION || k == Kind::DIVISION_TOTAL;
                    let isMod = k == Kind::INTS_MODULUS || k == Kind::INTS_MODULUS_TOTAL;
                    for i in 1..currNode.getNumChildren() {
                        if results[&currNode[i]].d_rat().isZero() {
                            if k == Kind::DIVISION_TOTAL || k == Kind::INTS_DIVISION_TOTAL {
                                res = Rational::from(0);
                                continue;
                            } else if k == Kind::INTS_MODULUS_TOTAL {
                                continue;
                            } else {
                                divbyzero = true;
                                break;
                            }
                        }
                        if isReal {
                            res /= results[&currNode[i]].d_rat();
                        } else {
                            let a = res.getNumerator();
                            let b = results[&currNode[i]].d_rat().getNumerator();
                            res = Rational::from(if isMod {
                                a.euclidianDivideRemainder(&b)
                            } else {
                                a.euclidianDivideQuotient(&b)
                            });
                        }
                    }
                    if divbyzero {
                        self.processUnhandled(
                            &currNode,
                            &currNodeVal,
                            evalAsNode,
                            results,
                            needsReconstruct,
                        );
                        continue;
                    }
                    EvalResult::RATIONAL(res)
                }
                Kind::GEQ => {
                    EvalResult::BOOL(results[&currNode[0]].d_rat() >= results[&currNode[1]].d_rat())
                }
                Kind::LEQ => {
                    EvalResult::BOOL(results[&currNode[0]].d_rat() <= results[&currNode[1]].d_rat())
                }
                Kind::GT => {
                    EvalResult::BOOL(results[&currNode[0]].d_rat() > results[&currNode[1]].d_rat())
                }
                Kind::LT => {
                    EvalResult::BOOL(results[&currNode[0]].d_rat() < results[&currNode[1]].d_rat())
                }
                Kind::ABS => EvalResult::RATIONAL(results[&currNode[0]].d_rat().abs()),
                Kind::TO_REAL => EvalResult::RATIONAL(results[&currNode[0]].d_rat().clone()),
                Kind::TO_INTEGER => {
                    EvalResult::RATIONAL(Rational::from(results[&currNode[0]].d_rat().floor()))
                }
                Kind::IS_INTEGER => EvalResult::BOOL(results[&currNode[0]].d_rat().isIntegral()),
                Kind::POW2 => {
                    let x = results[&currNode[0]].d_rat();
                    if x.sgn() < 0 {
                        EvalResult::RATIONAL(Rational::from(0))
                    } else if x.getNumerator().fitsUnsignedInt()
                        && x.getNumerator().toUnsignedInt() <= 256
                    {
                        EvalResult::RATIONAL(Rational::from(
                            Integer::from(2).pow(x.getNumerator().toUnsignedInt()),
                        ))
                    } else {
                        self.processUnhandled(
                            &currNode,
                            &currNodeVal,
                            evalAsNode,
                            results,
                            needsReconstruct,
                        );
                        continue;
                    }
                }
                Kind::INTS_ISPOW2 => {
                    EvalResult::BOOL(results[&currNode[0]].d_rat().getNumerator().isPow2() != 0)
                }
                Kind::INTS_LOG2 => {
                    let x = results[&currNode[0]].d_rat();
                    EvalResult::RATIONAL(if x.sgn() < 0 {
                        Rational::from(0)
                    } else {
                        Rational::from((x.getNumerator().length() - 1) as u64)
                    })
                }
                Kind::CONST_STRING => EvalResult::STRING(currNodeVal.getConst::<String>().clone()),
                Kind::STRING_CONCAT => {
                    let mut res = results[&currNode[0]].d_str().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res.concat(results[&currNode[i]].d_str());
                    }
                    EvalResult::STRING(res)
                }
                Kind::STRING_LENGTH => EvalResult::RATIONAL(Rational::from(
                    results[&currNode[0]].d_str().size() as u64,
                )),
                Kind::STRING_SUBSTR => {
                    let s = results[&currNode[0]].d_str();
                    let s_len = Integer::from(s.size() as u64);
                    let i = results[&currNode[1]].d_rat().getNumerator();
                    let j = results[&currNode[2]].d_rat().getNumerator();
                    EvalResult::STRING(
                        if i.strictlyNegative() || j.strictlyNegative() || i >= s_len {
                            String::new_str("", None)
                        } else if &i + &j > s_len {
                            s.suffix((s_len - i).toUnsignedInt() as usize)
                        } else {
                            s.substr(i.toUnsignedInt() as usize, Some(j.toUnsignedInt() as usize))
                        },
                    )
                }
                Kind::STRING_UPDATE => {
                    let s = results[&currNode[0]].d_str();
                    let i = results[&currNode[1]].d_rat().getNumerator();
                    let t = results[&currNode[2]].d_str();
                    EvalResult::STRING(if i.strictlyNegative() || i >= s.size() as u64 {
                        s.clone()
                    } else {
                        s.update(i.toUnsignedInt() as usize, t)
                    })
                }
                Kind::STRING_CHARAT => {
                    let s = results[&currNode[0]].d_str();
                    let i = results[&currNode[1]].d_rat().getNumerator();
                    EvalResult::STRING(if i.strictlyNegative() || i >= s.size() as u64 {
                        String::new_str("", None)
                    } else {
                        s.substr(i.toUnsignedInt() as usize, Some(1))
                    })
                }
                Kind::STRING_CONTAINS => EvalResult::BOOL(
                    results[&currNode[0]]
                        .d_str()
                        .find(results[&currNode[1]].d_str(), None)
                        != usize::MAX,
                ),
                Kind::STRING_INDEXOF => {
                    let s = results[&currNode[0]].d_str();
                    let x = results[&currNode[1]].d_str();
                    let i = results[&currNode[2]].d_rat().getNumerator();
                    // cvc5 does not compare i with the length of s, and takes it
                    // modulo 2^32. See "The evaluator takes the start of
                    // str.indexof modulo 2^32" in docs/cvc5-changes.md.
                    let r = if i.strictlyNegative() || i > s.size() as u64 {
                        usize::MAX
                    } else {
                        s.find(x, Some(i.toUnsignedInt() as usize))
                    };
                    EvalResult::RATIONAL(if r == usize::MAX {
                        Rational::from(-1)
                    } else {
                        Rational::from(r as u64)
                    })
                }
                Kind::STRING_REPLACE => EvalResult::STRING(
                    results[&currNode[0]]
                        .d_str()
                        .replace(results[&currNode[1]].d_str(), results[&currNode[2]].d_str()),
                ),
                Kind::STRING_REPLACE_ALL => {
                    let s = results[&currNode[0]].d_str();
                    let x = results[&currNode[1]].d_str();
                    let y = results[&currNode[2]].d_str();
                    if s.empty() || x.empty() {
                        EvalResult::STRING(s.clone())
                    } else {
                        let svec = s.getVec();
                        let yvec = y.getVec();
                        let mut index = 0;
                        let mut chars = Vec::new();
                        loop {
                            let curr = s.find(x, Some(index));
                            if curr != usize::MAX {
                                if curr > index {
                                    chars.extend_from_slice(&svec[index..curr]);
                                }
                                chars.extend_from_slice(yvec);
                                index = curr + x.size();
                            } else {
                                chars.extend_from_slice(&svec[index..]);
                            }
                            if curr == usize::MAX || curr >= s.size() {
                                break;
                            }
                        }
                        EvalResult::STRING(String::new(chars))
                    }
                }
                Kind::STRING_PREFIX => {
                    let t = results[&currNode[0]].d_str();
                    let s = results[&currNode[1]].d_str();
                    EvalResult::BOOL(s.size() >= t.size() && s.prefix(t.size()) == *t)
                }
                Kind::STRING_SUFFIX => {
                    let t = results[&currNode[0]].d_str();
                    let s = results[&currNode[1]].d_str();
                    EvalResult::BOOL(s.size() >= t.size() && s.suffix(t.size()) == *t)
                }
                Kind::STRING_ITOS => {
                    let i = results[&currNode[0]].d_rat().getNumerator();
                    EvalResult::STRING(if i.strictlyNegative() {
                        String::new_str("", None)
                    } else {
                        String::new_str(&i.toString(None), None)
                    })
                }
                Kind::STRING_STOI => {
                    let s = results[&currNode[0]].d_str();
                    EvalResult::RATIONAL(if s.isNumber() {
                        s.toNumber()
                    } else {
                        Rational::from(-1)
                    })
                }
                Kind::STRING_FROM_CODE => {
                    let i = results[&currNode[0]].d_rat().getNumerator();
                    EvalResult::STRING(if i >= 0 && i < self.d_alphaCard {
                        String::new(vec![i.toUnsignedInt()])
                    } else {
                        String::new_str("", None)
                    })
                }
                Kind::STRING_TO_CODE => {
                    let s = results[&currNode[0]].d_str();
                    EvalResult::RATIONAL(if s.size() == 1 {
                        Rational::from(s.getVec()[0])
                    } else {
                        Rational::from(-1)
                    })
                }
                Kind::STRING_REV => {
                    let mut nvec = results[&currNode[0]].d_str().getVec().clone();
                    nvec.reverse();
                    EvalResult::STRING(String::new(nvec))
                }
                Kind::STRING_TO_LOWER | Kind::STRING_TO_UPPER => {
                    let mut nvec = results[&currNode[0]].d_str().getVec().clone();
                    let k = currNodeVal.getKind();
                    for newChar in &mut nvec {
                        if k == Kind::STRING_TO_UPPER && (97..=122).contains(newChar) {
                            *newChar -= 32;
                        } else if k == Kind::STRING_TO_LOWER && (65..=90).contains(newChar) {
                            *newChar += 32;
                        }
                    }
                    EvalResult::STRING(String::new(nvec))
                }
                Kind::STRING_LEQ => EvalResult::BOOL(
                    results[&currNode[0]]
                        .d_str()
                        .isLeq(results[&currNode[1]].d_str()),
                ),
                Kind::CONST_BITVECTOR => {
                    EvalResult::BITVECTOR(currNodeVal.getConst::<BitVector>().clone())
                }
                Kind::BITVECTOR_NOT => EvalResult::BITVECTOR(!results[&currNode[0]].d_bv()),
                Kind::BITVECTOR_NEG => EvalResult::BITVECTOR(-results[&currNode[0]].d_bv()),
                Kind::BITVECTOR_EXTRACT => {
                    EvalResult::BITVECTOR(results[&currNode[0]].d_bv().extract(
                        utils::getExtractHigh(&currNodeVal),
                        utils::getExtractLow(&currNodeVal),
                    ))
                }
                Kind::BITVECTOR_CONCAT => {
                    let mut res = results[&currNode[0]].d_bv().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res.concat(results[&currNode[i]].d_bv());
                    }
                    EvalResult::BITVECTOR(res)
                }
                Kind::BITVECTOR_ADD => {
                    let mut res = results[&currNode[0]].d_bv().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res + results[&currNode[i]].d_bv();
                    }
                    EvalResult::BITVECTOR(res)
                }
                Kind::BITVECTOR_MULT => {
                    let mut res = results[&currNode[0]].d_bv().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res * results[&currNode[i]].d_bv();
                    }
                    EvalResult::BITVECTOR(res)
                }
                Kind::BITVECTOR_AND => {
                    let mut res = results[&currNode[0]].d_bv().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res & results[&currNode[i]].d_bv();
                    }
                    EvalResult::BITVECTOR(res)
                }
                Kind::BITVECTOR_OR => {
                    let mut res = results[&currNode[0]].d_bv().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res | results[&currNode[i]].d_bv();
                    }
                    EvalResult::BITVECTOR(res)
                }
                Kind::BITVECTOR_XOR => {
                    let mut res = results[&currNode[0]].d_bv().clone();
                    for i in 1..currNode.getNumChildren() {
                        res = res ^ results[&currNode[i]].d_bv();
                    }
                    EvalResult::BITVECTOR(res)
                }
                Kind::BITVECTOR_UDIV => EvalResult::BITVECTOR(
                    results[&currNode[0]]
                        .d_bv()
                        .unsignedDivTotal(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_UREM => EvalResult::BITVECTOR(
                    results[&currNode[0]]
                        .d_bv()
                        .unsignedRemTotal(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_SHL => EvalResult::BITVECTOR(
                    results[&currNode[0]]
                        .d_bv()
                        .leftShift(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_ASHR => EvalResult::BITVECTOR(
                    results[&currNode[0]]
                        .d_bv()
                        .arithRightShift(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_ULT => EvalResult::BOOL(
                    results[&currNode[0]]
                        .d_bv()
                        .unsignedLessThan(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_SLT => EvalResult::BOOL(
                    results[&currNode[0]]
                        .d_bv()
                        .signedLessThan(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_SLE => EvalResult::BOOL(
                    results[&currNode[0]]
                        .d_bv()
                        .signedLessThanEq(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_ULE => EvalResult::BOOL(
                    results[&currNode[0]]
                        .d_bv()
                        .unsignedLessThanEq(results[&currNode[1]].d_bv()),
                ),
                Kind::BITVECTOR_UGT => EvalResult::BOOL(
                    results[&currNode[1]]
                        .d_bv()
                        .unsignedLessThan(results[&currNode[0]].d_bv()),
                ),
                Kind::BITVECTOR_SGT => EvalResult::BOOL(
                    results[&currNode[1]]
                        .d_bv()
                        .signedLessThan(results[&currNode[0]].d_bv()),
                ),
                Kind::BITVECTOR_SGE => EvalResult::BOOL(
                    results[&currNode[1]]
                        .d_bv()
                        .signedLessThanEq(results[&currNode[0]].d_bv()),
                ),
                Kind::BITVECTOR_UGE => EvalResult::BOOL(
                    results[&currNode[1]]
                        .d_bv()
                        .unsignedLessThanEq(results[&currNode[0]].d_bv()),
                ),
                Kind::BITVECTOR_REPEAT => {
                    let res = results[&currNode[0]].d_bv();
                    let amount = currNode
                        .getOperator()
                        .getConst::<BitVectorRepeat>()
                        .d_repeatAmount;
                    let mut ret = res.clone();
                    for _ in 1..amount {
                        ret = ret.concat(res);
                    }
                    EvalResult::BITVECTOR(ret)
                }
                Kind::BITVECTOR_SIGN_EXTEND => EvalResult::BITVECTOR(
                    results[&currNode[0]].d_bv().signExtend(
                        currNode
                            .getOperator()
                            .getConst::<BitVectorSignExtend>()
                            .d_signExtendAmount,
                    ),
                ),
                Kind::BITVECTOR_ZERO_EXTEND => EvalResult::BITVECTOR(
                    results[&currNode[0]].d_bv().zeroExtend(
                        currNode
                            .getOperator()
                            .getConst::<BitVectorZeroExtend>()
                            .d_zeroExtendAmount,
                    ),
                ),
                Kind::EQUAL => EvalResult::BOOL(results[&currNode[0]] == results[&currNode[1]]),
                Kind::ITE => {
                    results[&currNode[if results[&currNode[0]].d_bool() { 1 } else { 2 }]].clone()
                }
                Kind::BITVECTOR_UBV_TO_INT => {
                    EvalResult::RATIONAL(Rational::from(results[&currNode[0]].d_bv().toInteger()))
                }
                Kind::BITVECTOR_SBV_TO_INT => {
                    let res = results[&currNode[0]].d_bv();
                    let size = currNode[0].getType(None).getBitVectorSize();
                    Assert!(size != 0);
                    let r = Rational::from(res.toInteger());
                    EvalResult::RATIONAL(if res.isBitSet(size - 1) {
                        r - Rational::from(Integer::from(2).pow(size))
                    } else {
                        r
                    })
                }
                Kind::INT_TO_BITVECTOR => {
                    let i = results[&currNode[0]].d_rat().getNumerator();
                    let size = currNodeVal
                        .getOperator()
                        .getConst::<IntToBitVector>()
                        .d_size;
                    EvalResult::BITVECTOR(BitVector::new(size, i))
                }
                Kind::CONST_BITVECTOR_SYMBOLIC => {
                    let i = results[&currNode[0]].d_rat().getNumerator();
                    let w = results[&currNode[1]].d_rat().getNumerator();
                    if w.fitsUnsignedInt() {
                        Assert!(w.sgn() >= 0);
                        EvalResult::BITVECTOR(BitVector::new(w.toUnsignedInt(), i))
                    } else {
                        self.processUnhandled(
                            &currNode,
                            &currNodeVal,
                            evalAsNode,
                            results,
                            needsReconstruct,
                        );
                        continue;
                    }
                }
                Kind::BITVECTOR_SIZE => {
                    let tn = currNode[0].getType(None);
                    if tn.isBitVector() {
                        EvalResult::RATIONAL(Rational::from(tn.getBitVectorSize()))
                    } else {
                        self.processUnhandled(
                            &currNode,
                            &currNodeVal,
                            evalAsNode,
                            results,
                            needsReconstruct,
                        );
                        continue;
                    }
                }
                _ => {
                    self.processUnhandled(
                        &currNode,
                        &currNodeVal,
                        evalAsNode,
                        results,
                        needsReconstruct,
                    );
                    continue;
                }
            };
            results.insert(currNode, result);
        }
        results[n].clone()
    }

    fn reconstruct(
        &self,
        n: &TNode,
        eresults: &HashMap<TNode, EvalResult>,
        evalAsNode: &HashMap<TNode, Node>,
    ) -> Node {
        if n.getNumChildren() == 0 {
            return Node::from(n);
        }
        let nm = n.getNodeManager();
        let mut echildren = Vec::new();
        if n.getMetaKind() == metakind::PARAMETERIZED {
            let op = TNode::from(&n.getOperator());
            if op.isConst() {
                echildren.push(Node::from(&op));
            } else {
                let r = &eresults[&op];
                echildren.push(if *r == EvalResult::INVALID {
                    evalAsNode[&op].clone()
                } else {
                    r.toNode(&op.getType(None))
                });
            }
        }
        for child in n {
            let r = &eresults[child];
            if *r == EvalResult::INVALID {
                let val = &evalAsNode[child];
                Assert!(!val.isNull());
                echildren.push(val.clone());
            } else {
                echildren.push(r.toNode(&child.getType(None)));
            }
        }
        nm.mkNode(n.getKind(), echildren)
    }

    fn processUnhandled(
        &self,
        n: &TNode,
        nv: &TNode,
        evalAsNode: &mut HashMap<TNode, Node>,
        results: &mut HashMap<TNode, EvalResult>,
        needsReconstruct: bool,
    ) {
        results.insert(n.clone(), EvalResult::INVALID);
        let val = if needsReconstruct {
            self.reconstruct(n, results, evalAsNode)
        } else {
            Node::from(nv)
        };
        evalAsNode.insert(n.clone(), val);
    }
}
