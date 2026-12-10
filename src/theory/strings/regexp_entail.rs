//! Port of src/theory/strings/regexp_entail.{h,cpp}.
//!
//! Entailment tests involving regular expressions.
//!
//! The `REGEXP_LOOP` case of `testConstStringInRegExpInternal` is not ported:
//! every caller checks `isConstRegExp` first, which rejects loops
//! (docs/cvc5-changes.md, "Code that nothing reaches"). Tracing is omitted in
//! the safe build.

use std::collections::BTreeMap;

use super::arith_entail::ArithEntail;
use super::regexp_eval::RegExpEval;
use super::theory_strings_utils::utils;
use super::word::Word;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::theory::rewriter::Rewriter;
use crate::util::hash::HashSet;
use crate::util::string::String;
use crate::{Assert, DebugUnhandled, Kind, Rational, attribute};

pub struct RegExpEntail<'a, 'b> {
    /// Arithmetic entailment module
    d_aent: ArithEntail<'a, 'b>,
    /// Common constants
    d_zero: Node,
    d_one: Node,
}

impl<'a, 'b> RegExpEntail<'a, 'b> {
    pub fn new(nm: &NodeManager, r: Option<&'a Rewriter<'b>>) -> Self {
        let d_aent = ArithEntail::new(nm, r, None);
        Self {
            d_aent,
            d_zero: nm.mkConstInt(&Rational::from(0)),
            d_one: nm.mkConstInt(&Rational::from(1)),
        }
    }

    /// simple regular expression consume
    ///
    /// This method is called when we are rewriting a membership of the form
    ///   s1 ++ ... ++ sn in r1 ++ ... ++ rm
    /// We have that mchildren consists of the strings s1...sn, and children
    /// consists of the regular expressions r1...rm.
    ///
    /// This method tries to strip off parts of the concatenation terms. It updates
    /// the vectors such that the resulting vectors are such that the membership
    /// `mchildren[n'...n'']` in `children[m'...m'']` is equivalent to the input
    /// membership. The argument dir indicates the direction to consider, where
    /// 1 means strip off the front, 0 off the back, and < 0 off of both.
    ///
    /// If this method returns the false node, then we have inferred that no
    /// string in the language of r1 ++ ... ++ rm is a prefix (when dir!=0) or
    /// suffix (when dir!=1) of s1 ++ ... ++ sn. Otherwise, it returns the null
    /// node.
    ///
    /// For example, given input
    ///   mchildren = { "ab", x }, children = { [["a"]], ([["cd"]])* } and dir = 1,
    /// this method updates:
    ///   mchildren = { "b", x }, children = { }
    /// and returns null.
    ///
    /// For example, given input
    ///   { x, "abb", x }, { [[x]], ["a"..."b"], allchar, [[y]], [[x]]} and dir=-1,
    /// this method updates:
    ///   { "b" }, { [[y]] }
    /// where [[.]] denotes str.to_re, and returns null.
    ///
    /// Notice that the above requirement for returning false is stronger than
    /// determining that s1 ++ ... ++ sn in r1 ++ ... ++ rm is equivalent to false.
    /// For example, for input "bb" in "b" ++ ( "a" )*, we do not return false
    /// since "b" is in the language of "b" ++ ( "a" )* and is a prefix of "bb".
    /// We do not return false even though the above membership is equivalent
    /// to false. We do this because the function is used e.g. to test whether a
    /// possible unrolling leads to a conflict. This is demonstrated by the
    /// following examples:
    ///
    /// For example, given input
    ///   { "bb", x }, { "b", ("a")* } and dir=-1,
    /// this method updates:
    ///   { "b", x }, { }
    /// and returns null.
    ///
    /// For example, given input
    ///   { "cb", x }, { "b", ("a")* } and dir=-1,
    /// this method returns false.
    ///
    /// Notice that based on this, we can determine that:
    ///   "cb" ++ x  in ( "b" ++ ("a")* )*
    /// is equivalent to false, whereas we cannot determine that:
    ///   "bb" ++ x  in ( "b" ++ ("a")* )*
    /// is equivalent to false.
    pub fn simpleRegexpConsume(
        nm: &NodeManager,
        mchildren: &mut Vec<Node>,
        children: &mut Vec<Node>,
        dir: Option<i32>,
    ) -> Node {
        let dir = dir.unwrap_or(-1);
        let tmin = if dir < 0 { 0 } else { dir };
        let tmax = if dir < 0 { 1 } else { dir };
        // try to remove off front and back
        for t in 0..2 {
            if tmin <= t && t <= tmax {
                let mut do_next = true;
                while !children.is_empty() && !mchildren.is_empty() && do_next {
                    do_next = false;
                    let xc = mchildren[mchildren.len() - 1].clone();
                    let rc = children[children.len() - 1].clone();
                    Assert!(rc.getKind() != Kind::REGEXP_CONCAT);
                    Assert!(xc.getKind() != Kind::STRING_CONCAT);
                    if rc.getKind() == Kind::STRING_TO_REGEXP {
                        let mut childrenc: Vec<Node> = Vec::new();
                        utils::getConcat(&Node::from(&rc[0]), &mut childrenc);
                        let cindex = if t == 1 { 0 } else { childrenc.len() - 1 };
                        let rcc = childrenc[cindex].clone();
                        let mut remStr = Node::null();
                        if xc == rcc {
                            mchildren.pop();
                            do_next = true;
                        } else if rcc.isConst() && Word::isEmpty(&rcc) {
                            // ignore and continue
                            do_next = true;
                        } else if xc.isConst() && rcc.isConst() {
                            // split the constant
                            let mut index = 0;
                            remStr = Word::splitConstant(&xc, &rcc, &mut index, t == 0);
                            if remStr.isNull() {
                                return nm.mkConst(&false);
                            }
                            mchildren.pop();
                            if index == 0 {
                                mchildren.push(remStr);
                                // we've processed the remainder as leftover for the LHS
                                // string, clear it now
                                remStr = Node::null();
                            }
                            // otherwise remStr is processed below
                            do_next = true;
                        }
                        if do_next {
                            if remStr.isNull() {
                                // we have fully processed the component
                                childrenc.remove(cindex);
                            } else {
                                // we have a remainder
                                childrenc[cindex] = remStr;
                            }
                            if childrenc.is_empty() {
                                // if childrenc is empty, we are done with the current str.to_re
                                children.pop();
                            } else {
                                // otherwise we reconstruct it
                                let stype = nm.stringType();
                                let last = children.len() - 1;
                                children[last] = nm.mkNode(
                                    Kind::STRING_TO_REGEXP,
                                    utils::mkConcat(&childrenc, &stype),
                                );
                            }
                        }
                    } else if xc.isConst() {
                        // check for constants
                        let s = xc.getConst::<String>().clone();
                        if Word::isEmpty(&xc) {
                            // ignore and continue
                            mchildren.pop();
                            do_next = true;
                        } else if matches!(rc.getKind(), Kind::REGEXP_RANGE | Kind::REGEXP_ALLCHAR)
                        {
                            if !Self::isConstRegExp(&rc) {
                                // if a non-standard re.range term, abort
                                break;
                            }
                            let ssVec = vec![if t == 0 { s.back() } else { s.front() }];
                            let ss = String::new(ssVec);
                            if Self::testConstStringInRegExp(&ss, &rc) {
                                // strip off one character
                                mchildren.pop();
                                if s.size() > 1 {
                                    if t == 0 {
                                        mchildren
                                            .push(nm.mkConst(&s.substr(0, Some(s.size() - 1))));
                                    } else {
                                        mchildren.push(nm.mkConst(&s.substr(1, None)));
                                    }
                                }
                                children.pop();
                                do_next = true;
                            } else {
                                return nm.mkConst(&false);
                            }
                        } else if matches!(rc.getKind(), Kind::REGEXP_INTER | Kind::REGEXP_UNION) {
                            // see if any/each child does not work
                            let mut result_valid = true;
                            let mut result = Node::null();
                            let emp_s = nm.mkConst(&String::new(Vec::new()));
                            for rcc in &rc {
                                let mut mchildren_s = vec![xc.clone()];
                                let mut children_s: Vec<Node> = Vec::new();
                                utils::getConcat(&Node::from(rcc), &mut children_s);
                                let ret = Self::simpleRegexpConsume(
                                    nm,
                                    &mut mchildren_s,
                                    &mut children_s,
                                    Some(t),
                                );
                                if !ret.isNull() {
                                    // one conjunct cannot be satisfied, return false
                                    if rc.getKind() == Kind::REGEXP_INTER {
                                        return ret;
                                    }
                                } else if children_s.is_empty() {
                                    // if we were able to fully consume, store the result
                                    Assert!(mchildren_s.len() <= 1);
                                    if mchildren_s.is_empty() {
                                        mchildren_s.push(emp_s.clone());
                                    }
                                    if result.isNull() {
                                        result = mchildren_s[0].clone();
                                    } else if result != mchildren_s[0] {
                                        result_valid = false;
                                    }
                                } else {
                                    result_valid = false;
                                }
                            }
                            if result_valid {
                                if result.isNull() {
                                    // all disjuncts cannot be satisfied, return false
                                    Assert!(rc.getKind() == Kind::REGEXP_UNION);
                                    return nm.mkConst(&false);
                                }
                                // all branches led to the same result
                                children.pop();
                                mchildren.pop();
                                if result != emp_s {
                                    mchildren.push(result);
                                }
                                do_next = true;
                            }
                        } else if rc.getKind() == Kind::REGEXP_STAR {
                            // check if there is no way that this star can be unrolled even once
                            let mut mchildren_s = mchildren.clone();
                            if t == 1 {
                                mchildren_s.reverse();
                            }
                            let mut children_s: Vec<Node> = Vec::new();
                            utils::getConcat(&Node::from(&rc[0]), &mut children_s);
                            let ret = Self::simpleRegexpConsume(
                                nm,
                                &mut mchildren_s,
                                &mut children_s,
                                Some(t),
                            );
                            if !ret.isNull() {
                                children.pop();
                                if !children.is_empty() {
                                    do_next = true;
                                }
                            } else if children_s.is_empty() {
                                // Check if beyond this, we hit a conflict. In this case, we
                                // must repeat.  Notice that we do not treat the case where
                                // there are no more strings to consume as a failure, since
                                // we may be within a recursive call, see issue #5510.
                                let mut can_skip = true;
                                if children.len() > 1 {
                                    let mut mchildren_ss = mchildren.clone();
                                    let mut children_ss = children[..children.len() - 1].to_vec();
                                    if t == 1 {
                                        mchildren_ss.reverse();
                                        children_ss.reverse();
                                    }
                                    let rets = Self::simpleRegexpConsume(
                                        nm,
                                        &mut mchildren_ss,
                                        &mut children_ss,
                                        Some(t),
                                    );
                                    if !rets.isNull() {
                                        can_skip = false;
                                    }
                                }
                                if !can_skip {
                                    let stype = nm.stringType();
                                    let prev = utils::mkConcat(mchildren, &stype);
                                    // take the result of fully consuming once
                                    if t == 1 {
                                        mchildren_s.reverse();
                                    }
                                    mchildren.clone_from(&mchildren_s);
                                    let curr = utils::mkConcat(mchildren, &stype);
                                    do_next = prev != curr;
                                }
                            }
                        }
                    }
                }
            }
            if dir != 0 {
                children.reverse();
                mchildren.reverse();
            }
        }
        Node::null()
    }

    /// Is t a constant regular expression? A constant regular expression
    /// is one with no non-constant (RE or string subterms) and does not contain
    /// any non-standard RE terms like re.range applied to non-character
    /// arguments. Moreover, it does not contain any of the operators that are
    /// eliminated by the rewriter (re.all, re.diff, re.+, re.opt, re.loop,
    /// re.^). Constant regular expressions are those that can be given to
    /// testConstStringInRegExp.
    pub fn isConstRegExp(t: &TNode) -> bool {
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![t.clone()];
        while let Some(cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                let ck = cur.getKind();
                if ck == Kind::STRING_TO_REGEXP {
                    if !cur[0].isConst() {
                        return false;
                    }
                } else if matches!(
                    ck,
                    Kind::REGEXP_RV
                        | Kind::REGEXP_ALL
                        | Kind::REGEXP_DIFF
                        | Kind::REGEXP_PLUS
                        | Kind::REGEXP_OPT
                        | Kind::REGEXP_LOOP
                        | Kind::REGEXP_REPEAT
                ) {
                    // Regular expression operators that are eliminated by the rewriter
                    // are not handled by testConstStringInRegExp, nor by the proof checker
                    // for evaluating memberships.
                    return false;
                } else if ck == Kind::REGEXP_RANGE {
                    if !utils::isCharacterRange(&cur) {
                        return false;
                    }
                } else if !utils::isRegExpKind(ck) {
                    return false;
                } else {
                    visit.extend(cur.begin().cloned());
                }
            }
        }
        true
    }

    /// Is the regular expression r nullable, i.e. does it contain the empty
    /// string? Note that r is *not* required to be a constant regular expression.
    ///
    /// If this method returns true, then res is updated to whether r contains the
    /// empty string. If this method returns false, then whether r is nullable
    /// could not be determined.
    ///
    /// The cases handled by this method are intentionally kept in sync with the
    /// $re_nullable program of the cpc signature, which is used to check
    /// applications of ProofRewriteRule::STR_IN_RE_EVAL. In particular, we fail
    /// for (str.to_re s) for non-constant s, as well as for regular expression
    /// kinds not covered by that program, e.g. re.loop.
    pub fn isNullable(r: &TNode, res: &mut bool) -> bool {
        // Note the cases below are intentionally in sync with the $re_nullable
        // program of the cpc signature.
        let k = r.getKind();
        match k {
            Kind::REGEXP_ALL | Kind::REGEXP_STAR => *res = true,
            Kind::REGEXP_NONE | Kind::REGEXP_ALLCHAR | Kind::REGEXP_RANGE => {
                // note a range never contains the empty string, regardless of whether
                // its arguments are characters
                *res = false;
            }
            Kind::STRING_TO_REGEXP => {
                if !r[0].isConst() {
                    // cannot determine whether the argument is the empty string
                    return false;
                }
                *res = Word::isEmpty(&r[0]);
            }
            Kind::REGEXP_COMPLEMENT => {
                if !Self::isNullable(&r[0], res) {
                    return false;
                }
                *res = !*res;
            }
            Kind::REGEXP_UNION | Kind::REGEXP_INTER | Kind::REGEXP_CONCAT => {
                // (re.union r1 ... rn) is nullable if some ri is nullable,
                // (re.inter r1 ... rn) and (re.++ r1 ... rn) if all ri are nullable.
                let isUnion = k == Kind::REGEXP_UNION;
                *res = !isUnion;
                for rc in r {
                    let mut cres = false;
                    if !Self::isNullable(rc, &mut cres) {
                        // note we require determining this for all children, even if the
                        // result is already known, to remain in sync with the signature
                        return false;
                    }
                    if cres == isUnion {
                        *res = isUnion;
                    }
                }
            }
            // e.g. re.loop, or a variable of regular expression type
            _ => return false,
        }
        true
    }

    /// Does the substring of s occur in constant regular expression r?
    pub fn testConstStringInRegExp(s: &String, r: &TNode) -> bool {
        if matches!(
            r.getKind(),
            Kind::REGEXP_CONCAT | Kind::REGEXP_STAR | Kind::REGEXP_UNION
        ) {
            // If we can evaluate it via NFA construction, do so. We only do this
            // for compound regular expressions (re.++, re.*, re.union) which may
            // have non-trivial NFA constructions, otherwise the check below will
            // be simpler.
            if RegExpEval::canEvaluate(r) {
                return RegExpEval::evaluate(s, r);
            }
        }
        Self::testConstStringInRegExpInternal(s, 0, r)
    }

    /// Does the substring of s starting at index_start occur in constant regular
    /// expression r?
    fn testConstStringInRegExpInternal(s: &String, index_start: usize, r: &TNode) -> bool {
        Assert!(index_start <= s.size());
        Assert!(!r.isVar());
        let k = r.getKind();
        match k {
            Kind::STRING_TO_REGEXP => {
                let s2 = s.substr(index_start, Some(s.size() - index_start));
                if r[0].isConst() {
                    return s2 == *r[0].getConst::<String>();
                }
                DebugUnhandled!("RegExp contains variables");
                false
            }
            Kind::REGEXP_CONCAT => {
                if s.size() == index_start {
                    return r
                        .begin()
                        .all(|rc| Self::testConstStringInRegExpInternal(s, index_start, rc));
                }
                // eikon: vec_k[i] is the length that component i matches, where
                // cvc5 starts from -1; here None is "none tried yet".
                let n = r.getNumChildren();
                let mut vec_k: Vec<Option<usize>> = vec![None; n];
                let mut start = 0;
                let mut left = s.size() - index_start;
                let mut i = 0;
                loop {
                    let mut flag = true;
                    if i == n - 1 {
                        if Self::testConstStringInRegExpInternal(s, index_start + start, &r[i]) {
                            return true;
                        }
                    } else {
                        let mut len = vec_k[i].map_or(0, |l| l + 1);
                        while len <= left {
                            let t = s.substr(index_start + start, Some(len));
                            if Self::testConstStringInRegExpInternal(&t, 0, &r[i]) {
                                vec_k[i] = Some(len);
                                start += len;
                                left -= len;
                                flag = false;
                                i += 1;
                                vec_k[i] = None;
                                break;
                            }
                            len += 1;
                        }
                    }

                    if flag {
                        if i == 0 {
                            return false;
                        }
                        i -= 1;
                        let len = vec_k[i].expect("a component before i has matched");
                        start -= len;
                        left += len;
                    }
                }
            }
            Kind::REGEXP_UNION => r
                .begin()
                .any(|rc| Self::testConstStringInRegExpInternal(s, index_start, rc)),
            Kind::REGEXP_INTER => r
                .begin()
                .all(|rc| Self::testConstStringInRegExpInternal(s, index_start, rc)),
            Kind::REGEXP_STAR => {
                if s.size() == index_start {
                    return true;
                }
                for i in (1..=s.size() - index_start).rev() {
                    let t = s.substr(index_start, Some(i));
                    if Self::testConstStringInRegExpInternal(&t, 0, &r[0])
                        && (index_start + i == s.size()
                            || Self::testConstStringInRegExpInternal(s, index_start + i, r))
                    {
                        return true;
                    }
                }
                false
            }
            Kind::REGEXP_NONE => false,
            Kind::REGEXP_ALLCHAR => s.size() == index_start + 1,
            Kind::REGEXP_RANGE => {
                if s.size() == index_start + 1 {
                    let a = r[0].getConst::<String>().front();
                    let b = r[1].getConst::<String>().front();
                    let c = s.back();
                    a <= c && c <= b
                } else {
                    false
                }
            }
            Kind::REGEXP_COMPLEMENT => {
                !Self::testConstStringInRegExpInternal(s, index_start, &r[0])
            }
            _ => {
                Assert!(!utils::isRegExpKind(k));
                false
            }
        }
    }

    /// Does regular expression node have (str.to.re "") as a child?
    pub fn hasEpsilonNode(node: &TNode) -> bool {
        node.begin()
            .any(|nc| nc.getKind() == Kind::STRING_TO_REGEXP && Word::isEmpty(&nc[0]))
    }

    /// get length for regular expression
    ///
    /// Given regular expression n, if this method returns a non-null value c, then
    /// x in n entails len( x ) = c.
    pub fn getFixedLengthForRegexp(n: &TNode) -> Node {
        let nm = n.getNodeManager();
        match n.getKind() {
            Kind::STRING_TO_REGEXP => {
                if n[0].isConst() {
                    return nm.mkConstInt(&Rational::from(Word::getLength(&n[0]) as u64));
                }
            }
            Kind::REGEXP_ALLCHAR | Kind::REGEXP_RANGE => {
                return nm.mkConstInt(&Rational::from(1));
            }
            Kind::REGEXP_UNION | Kind::REGEXP_INTER => {
                let mut ret = Node::null();
                for nc in n {
                    let flc = Self::getFixedLengthForRegexp(nc);
                    if flc.isNull() || (!ret.isNull() && ret != flc) {
                        return Node::null();
                    } else if ret.isNull() {
                        // first time
                        ret = flc;
                    }
                }
                return ret;
            }
            Kind::REGEXP_CONCAT => {
                let mut sum = Rational::from(0);
                for nc in n {
                    let flc = Self::getFixedLengthForRegexp(nc);
                    if flc.isNull() {
                        return flc;
                    }
                    Assert!(flc.isConst() && flc.getType(None).isInteger());
                    sum += &*flc.getConst::<Rational>();
                }
                return nm.mkConstInt(&sum);
            }
            _ => (),
        }
        Node::null()
    }

    /// Get constant lower or upper bound on the lengths of strings that occur in
    /// regular expression n. Return null if a constant bound cannot be determined.
    /// This method will always worst case return 0 as a lower bound.
    pub fn getConstantBoundLengthForRegexp(&self, n: &TNode, isLower: bool) -> Node {
        Assert!(n.getType(None).isRegExp());
        let mut ret = Node::null();
        if Self::getConstantBoundCache(n, isLower, &mut ret) {
            return ret;
        }
        let k = n.getKind();
        let nm = n.getNodeManager();
        match k {
            Kind::STRING_TO_REGEXP => {
                ret = self
                    .d_aent
                    .getConstantBoundLength(&Node::from(&n[0]), Some(isLower));
            }
            Kind::REGEXP_ALLCHAR | Kind::REGEXP_RANGE => ret = self.d_one.clone(),
            Kind::REGEXP_UNION | Kind::REGEXP_INTER | Kind::REGEXP_CONCAT => {
                let mut success = true;
                let mut firstTime = true;
                let mut rr = Rational::from(0);
                for nc in n {
                    let bc = self.getConstantBoundLengthForRegexp(nc, isLower);
                    if bc.isNull() {
                        if k == Kind::REGEXP_UNION || (k == Kind::REGEXP_CONCAT && !isLower) {
                            // since the bound could not be determined on the component, the
                            // overall bound is undetermined.
                            success = false;
                            break;
                        }
                        // if intersection, or we are computing lower bound for concat
                        // and the component cannot be determined, ignore it
                        continue;
                    }
                    Assert!(bc.isConst() && bc.getType(None).isInteger());
                    let r = bc.getConst::<Rational>().clone();
                    if k == Kind::REGEXP_CONCAT {
                        rr += &r;
                    } else if firstTime {
                        rr = r;
                    } else if (k == Kind::REGEXP_UNION) == isLower {
                        rr = std::cmp::min(r, rr);
                    } else {
                        rr = std::cmp::max(r, rr);
                    }
                    firstTime = false;
                }
                // if we were successful and didn't ignore all components
                if success && !firstTime {
                    ret = nm.mkConstInt(&rr);
                }
            }
            _ => (),
        }
        if ret.isNull() && isLower {
            ret = self.d_zero.clone();
        }
        Self::setConstantBoundCache(n, ret.clone(), isLower);
        ret
    }

    /// Returns true if we can show that the regular expression `r1` includes
    /// the regular expression `r2` (i.e. `r1` matches a superset of sequences
    /// that `r2` matches). This method only works on a fragment of regular
    /// expressions.
    ///
    /// - r1: The regular expression that may include `r2` (must be in
    ///   rewritten form)
    /// - r2: The regular expression that may be included by `r1` (must be
    ///   in rewritten form)
    ///
    /// Returns true if the inclusion can be shown, false otherwise
    pub fn regExpIncludes_cache(
        r1: &Node,
        r2: &Node,
        cache: &mut BTreeMap<(Node, Node), bool>,
    ) -> bool {
        if r1 == r2 {
            return true;
        }
        let key = (r1.clone(), r2.clone());
        if let Some(&it) = cache.get(&key) {
            return it;
        }
        // first, check some basic inclusions
        let mut ret = false;
        let k2 = r2.getKind();
        // if the right hand side is a constant string, this is a membership test
        if k2 == Kind::STRING_TO_REGEXP {
            // only check if r1 is a constant regular expression
            if r2[0].isConst() && Self::isConstRegExp(r1) {
                let s = r2[0].getConst::<String>().clone();
                ret = Self::testConstStringInRegExp(&s, r1);
            }
            cache.insert(key, ret);
            return ret;
        }
        let k1 = r1.getKind();
        let mut retSet = false;
        if k1 == Kind::REGEXP_UNION {
            retSet = true;
            // if any component of r1 includes r2, return true
            for r in r1 {
                if Self::regExpIncludes_cache(&Node::from(r), r2, cache) {
                    ret = true;
                    break;
                }
            }
        }
        if k2 == Kind::REGEXP_INTER && !ret {
            retSet = true;
            // if r1 includes any component of r2, return true
            for r in r2 {
                if Self::regExpIncludes_cache(r1, &Node::from(r), cache) {
                    ret = true;
                    break;
                }
            }
        }
        if k1 == Kind::REGEXP_STAR {
            retSet = true;
            // eikon: cvc5 does this also when a component of r2 has shown the
            // inclusion, and loses it. See "Regular expression inclusion in a
            // star forgets the intersection case" in docs/cvc5-changes.md.
            if !ret {
                // inclusion if r1 is (re.* re.allchar), or if the body of r1 includes r2
                // (or the body of r2 if it is also a star).
                if r1[0].getKind() == Kind::REGEXP_ALLCHAR {
                    ret = true;
                } else {
                    let body = if k2 == Kind::REGEXP_STAR {
                        Node::from(&r2[0])
                    } else {
                        r2.clone()
                    };
                    ret = Self::regExpIncludes_cache(&Node::from(&r1[0]), &body, cache);
                }
            }
        } else if k1 == Kind::STRING_TO_REGEXP {
            // only way to include is if equal, which was already checked
            retSet = true;
        } else if k1 == Kind::REGEXP_RANGE && utils::isCharacterRange(r1) {
            retSet = true;
            // if comparing subranges, we check inclusion of interval
            if k2 == Kind::REGEXP_RANGE && utils::isCharacterRange(r2) {
                let l1 = r1[0].getConst::<String>().front();
                let u1 = r1[1].getConst::<String>().front();
                let l2 = r2[0].getConst::<String>().front();
                let u2 = r2[1].getConst::<String>().front();
                ret = l1 <= l2 && l2 <= u1 && l1 <= u2 && u2 <= u1;
            }
        }
        if retSet {
            cache.insert(key, ret);
            return ret;
        }
        // avoid infinite loop
        cache.insert(key.clone(), false);
        let nm = r1.getNodeManager();
        let sigma = nm.mkNode(Kind::REGEXP_ALLCHAR, ());
        let sigmaStar = nm.mkNode(Kind::REGEXP_STAR, &sigma);

        let mut v1: Vec<Node> = Vec::new();
        let mut v2: Vec<Node> = Vec::new();
        utils::getRegexpComponents(r1, &mut v1);
        utils::getRegexpComponents(r2, &mut v2);

        // In the following, we iterate over `r2` (the "includee") and try to
        // match it with `r1`. `idxs`/`newIdxs` keep track of all the possible
        // positions in `r1` that we could currently be at.
        let mut newIdxs: HashSet<usize> = HashSet::from_iter([0]);
        let mut idxs: HashSet<usize> = HashSet::default();
        for n2 in &v2 {
            // Transfer elements from `newIdxs` to `idxs`. Out-of-bound indices are
            // removed and for (re.* re.allchar), we additionally include the option of
            // skipping it. Indices must be smaller than the size of `v1`.
            idxs.clear();
            for &idx in &newIdxs {
                if idx < v1.len() {
                    idxs.insert(idx);
                    if idx + 1 < v1.len() && v1[idx] == sigmaStar {
                        Assert!(idx + 1 == v1.len() || v1[idx + 1] != sigmaStar);
                        idxs.insert(idx + 1);
                    }
                }
            }
            newIdxs.clear();

            for &idx in &idxs {
                if Self::regExpIncludes_cache(&v1[idx], n2, cache) {
                    // If this component includes n2, then we can consume it.
                    newIdxs.insert(idx + 1);
                }
                if v1[idx] == sigmaStar {
                    // (re.* re.allchar) can match an arbitrary amount of `r2`
                    newIdxs.insert(idx);
                } else if utils::isUnboundedWildcard(&v1, idx) {
                    // If a series of re.allchar is followed by (re.* re.allchar), we
                    // can decide not to "waste" the re.allchar because the order of
                    // the two wildcards is not observable (i.e. it does not change
                    // the sequences matched by the regular expression)
                    newIdxs.insert(idx);
                }
            }

            if newIdxs.is_empty() {
                // If there are no candidates, we can't match the remainder of r2
                break;
            }
        }

        // We have processed all of `r2`. We are now looking if there was also a
        // path to the end in `r1`. This makes sure that we don't have leftover
        // bits in `r1` that don't match anything in `r2`.
        let result = newIdxs
            .iter()
            .any(|&idx| idx == v1.len() || (idx + 1 == v1.len() && v1[idx] == sigmaStar));
        cache.insert(key, result);
        result
    }

    /// Same as above, without cache
    pub fn regExpIncludes(r1: &Node, r2: &Node) -> bool {
        let mut cache: BTreeMap<(Node, Node), bool> = BTreeMap::new();
        Self::regExpIncludes_cache(r1, r2, &mut cache)
    }

    /// Get generalized constant regular expression.
    /// Given a (possibly non-constant) string, return the most specific regular
    /// expression that is constant and contains the string. For example, given
    /// (str.++ x "A" y), this method returns (re.++ Sigma* (str.to_re "A")
    /// Sigma*). If the regular expression is equivalent to Sigma*, the null node
    /// is returned.
    pub fn getGeneralizedConstRegExp(&self, n: &Node) -> Node {
        Assert!(n.getType(None).isString());
        let nm = n.getNodeManager();
        let mut ncs: Vec<Node> = Vec::new();
        if n.getKind() == Kind::STRING_CONCAT {
            ncs.extend(n.begin().map(Node::from));
        } else {
            ncs.push(n.clone());
        }
        let mut nonTrivial = false;
        let sigmaStar = nm.mkNode(Kind::REGEXP_STAR, nm.mkNode(Kind::REGEXP_ALLCHAR, ()));
        let mut rs: Vec<Node> = Vec::new();
        for nc in &ncs {
            let mut re = sigmaStar.clone();
            if nc.isConst() {
                nonTrivial = true;
                re = nm.mkNode(Kind::STRING_TO_REGEXP, nc);
            } else if nc.getKind() == Kind::STRING_ITOS {
                nonTrivial = true;
                let digRange = nm.mkNode(
                    Kind::REGEXP_RANGE,
                    (
                        nm.mkConst(&String::new_str("0", None)),
                        nm.mkConst(&String::new_str("9", None)),
                    ),
                );
                re = nm.mkNode(Kind::REGEXP_STAR, &digRange);
                // maybe non-empty digit range?
                // relies on RARE rule str-in-re-from-int-dig-range to prove
                if self.d_aent.check_zero(&Node::from(&nc[0]), None, None) {
                    re = nm.mkNode(Kind::REGEXP_CONCAT, (&digRange, &re));
                }
            }
            rs.push(re);
        }
        if nonTrivial {
            return if rs.len() == 1 {
                rs[0].clone()
            } else {
                nm.mkNode(Kind::REGEXP_CONCAT, &rs)
            };
        }
        Node::null()
    }

    /// Set bound cache, used for getConstantBoundLengthForRegexp
    fn setConstantBoundCache(n: &TNode, ret: Node, isLower: bool) {
        if isLower {
            n.setAttribute(RegExpEntailConstantBoundLower, ret);
        } else {
            n.setAttribute(RegExpEntailConstantBoundUpper, ret);
        }
    }

    /// Get bound cache, store in c and return true if the bound for n has been
    /// computed. Used for getConstantBoundLengthForRegexp.
    fn getConstantBoundCache(n: &TNode, isLower: bool, c: &mut Node) -> bool {
        if isLower {
            if n.hasAttribute(RegExpEntailConstantBoundLower) {
                *c = n.getAttribute(RegExpEntailConstantBoundLower);
                return true;
            }
        } else if n.hasAttribute(RegExpEntailConstantBoundUpper) {
            *c = n.getAttribute(RegExpEntailConstantBoundUpper);
            return true;
        }
        false
    }
}

struct RegExpEntailConstantBoundLowerId;
attribute!(RegExpEntailConstantBoundLower = Attribute<RegExpEntailConstantBoundLowerId, Node>);

struct RegExpEntailConstantBoundUpperId;
attribute!(RegExpEntailConstantBoundUpper = Attribute<RegExpEntailConstantBoundUpperId, Node>);
