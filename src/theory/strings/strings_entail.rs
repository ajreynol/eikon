//! Port of src/theory/strings/strings_entail.{h,cpp}.
//!
//! Entailment tests involving strings.
//!
//! Left out: `d_rewriter`, the pointer back to the SequencesRewriter, and the
//! loop over its `rewriteContains` in `checkContains`, which would run when
//! there is no full rewriter. No caller reaches `checkContains` without one
//! (docs/cvc5-changes.md, "Code that nothing reaches"); without one, it knows
//! nothing. Also `canConstantContainConcat`, which nothing calls. Tracing is
//! omitted in the safe build.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use super::arith_entail::ArithEntail;
use super::rewrites::Rewrite;
use super::theory_strings_utils::utils;
use super::word::Word;
use crate::expr::node::{Node, TNode};
use crate::expr::node_builder::NodeBuilder;
use crate::theory::rewriter::Rewriter;
use crate::util::string::String;
use crate::{Assert, AssertEqual, Kind, Rational};

/// Entailment tests involving strings.
/// Some of these techniques are described in Reynolds et al, "High Level
/// Abstractions for Simplifying Extended String Constraints in SMT", CAV 2019.
pub struct StringsEntail {
    /// Pointer to the full rewriter
    d_rr: Option<Weak<Rewriter>>,
    /// The arithmetic entailment module
    d_arithEntail: Rc<ArithEntail>,
}

impl StringsEntail {
    pub fn new(r: Option<&Rewriter>, aent: &Rc<ArithEntail>) -> Self {
        Self {
            d_rr: r.map(Rewriter::this),
            d_arithEntail: aent.clone(),
        }
    }

    /// can constant contain list
    /// return true if constant c can contain the list l in order
    /// firstc/lastc store which indices in l were used to determine the return
    /// value.
    ///   (This is typically used when this function returns false, for minimizing
    /// explanations)
    ///
    /// For example:
    ///   canConstantContainList( "abc", { x, "c", y } ) returns true
    ///     firstc/lastc are updated to 1/1
    ///   canConstantContainList( "abc", { x, "d", y } ) returns false
    ///     firstc/lastc are updated to 1/1
    ///   canConstantContainList( "abcdef", { x, "b", y, "a", z, "c", w }
    ///     returns false
    ///     firstc/lastc are updated to 1/3
    ///   canConstantContainList( "abcdef", { x, "b", y, "e", z, "c", w }
    ///     returns false
    ///     firstc/lastc are updated to 1/5
    pub fn canConstantContainList(c: &Node, l: &[Node], firstc: &mut i32, lastc: &mut i32) -> bool {
        Assert!(c.isConst());
        // must find constant components in order
        let mut pos = 0;
        *firstc = -1;
        *lastc = -1;
        for (i, li) in l.iter().enumerate() {
            if li.isConst() {
                *firstc = if *firstc == -1 { i as i32 } else { *firstc };
                *lastc = i as i32;
                let new_pos = Word::find(c, li, Some(pos));
                if new_pos == usize::MAX {
                    return false;
                }
                pos = new_pos + Word::getLength(li);
            }
        }
        true
    }

    /// strip symbolic length
    ///
    /// This function strips off components of n1 whose length is less than or
    /// equal to argument curr, and stores them in nr. The direction dir
    /// determines whether the components are removed from the start or end of n1.
    /// If `strict` is set to true, then the function only returns true if full
    /// length `curr` can be stripped.
    ///
    /// In detail, this function updates n1 to n1' such that:
    ///   If dir=1,
    ///     n1 = str.++( nr, n1' )
    ///   If dir=-1
    ///     n1 = str.++( n1', nr )
    /// It updates curr to curr' such that:
    ///   curr' = curr - str.len( str.++( nr ) ), and
    ///   curr' >= 0
    /// where the latter fact is determined by checkArithEntail.
    ///
    /// This function returns true if n1 is modified.
    ///
    /// For example:
    ///
    ///  stripSymbolicLength( { x, "abc", y }, {}, 1, str.len(x)+1 )
    ///    returns true
    ///    n1 is updated to { "bc", y }
    ///    nr is updated to { x, "a" }
    ///    curr is updated to 0   *
    ///
    /// stripSymbolicLength( { x, "abc", y }, {}, 1, str.len(x)-1 )
    ///    returns false
    ///
    ///  stripSymbolicLength( { y, "abc", x }, {}, 1, str.len(x)+1 )
    ///    returns false
    ///
    ///  stripSymbolicLength( { x, "abc", y }, {}, -1, 2*str.len(y)+4 )
    ///    returns true
    ///    n1 is updated to { x }
    ///    nr is updated to { "abc", y }
    ///    curr is updated to str.len(y)+1
    pub fn stripSymbolicLength(
        &self,
        n1: &mut Vec<Node>,
        nr: &mut Vec<Node>,
        dir: i32,
        curr: &mut Node,
        strict: Option<bool>,
    ) -> bool {
        let strict = strict.unwrap_or(false);
        Assert!(dir == 1 || dir == -1);
        Assert!(nr.is_empty());
        let nm = curr.getNodeManager();
        let zero = nm.mkConstInt(&Rational::from(0));
        let mut ret = false;
        let mut success = true;
        let mut sindex = 0;
        while success && *curr != zero && sindex < n1.len() {
            Assert!(!curr.isNull());
            success = false;
            let sindex_use = if dir == 1 {
                sindex
            } else {
                (n1.len() - 1) - sindex
            };
            if n1[sindex_use].isConst() {
                // could strip part of a constant
                let lowerBound = self
                    .d_arithEntail
                    .getConstantBound(&self.d_arithEntail.rewriteArith(&mut curr.clone()), None);
                if !lowerBound.isNull() {
                    Assert!(lowerBound.isConst());
                    let lbr = lowerBound.getConst::<Rational>().clone();
                    if lbr.sgn() > 0 {
                        Assert!(self.d_arithEntail.check_zero(curr, Some(true), None));
                        let s = n1[sindex_use].clone();
                        let slen = Word::getLength(&s);
                        let ncl = nm.mkConstInt(&Rational::from(slen as u64));
                        let mut next_s = nm.mkNode(Kind::SUB, (&lowerBound, &ncl));
                        next_s = self.d_arithEntail.rewriteArith(&mut next_s.clone());
                        Assert!(next_s.isConst());
                        // we can remove the entire constant
                        if next_s.getConst::<Rational>().sgn() >= 0 {
                            *curr = self
                                .d_arithEntail
                                .rewriteArith(&mut nm.mkNode(Kind::SUB, (&*curr, &ncl)));
                            success = true;
                            sindex += 1;
                        } else {
                            // we can remove part of the constant
                            // lower bound minus the length of a concrete string is negative,
                            // hence lowerBound cannot be larger than long max
                            Assert!(lbr < String::maxSize() as u64);
                            *curr = self
                                .d_arithEntail
                                .rewriteArith(&mut nm.mkNode(Kind::SUB, (&*curr, &lowerBound)));
                            let lbsize = lbr.getNumerator().toUnsignedInt() as usize;
                            Assert!(lbsize < slen);
                            if dir == 1 {
                                // strip partially from the front
                                nr.push(Word::prefix(&s, lbsize));
                                n1[sindex_use] = Word::suffix(&s, slen - lbsize);
                            } else {
                                // strip partially from the back
                                nr.push(Word::suffix(&s, lbsize));
                                n1[sindex_use] = Word::prefix(&s, slen - lbsize);
                            }
                            ret = true;
                        }
                        Assert!(self.d_arithEntail.check_zero(curr, None, None));
                    } else {
                        // we cannot remove the constant
                    }
                }
            } else {
                let mut next_s = nm.mkNode(
                    Kind::SUB,
                    (&*curr, &nm.mkNode(Kind::STRING_LENGTH, &n1[sindex_use])),
                );
                next_s = self.d_arithEntail.rewriteArith(&mut next_s.clone());
                if self.d_arithEntail.check_zero(&next_s, None, None) {
                    success = true;
                    *curr = next_s;
                    sindex += 1;
                }
            }
        }
        if strict && *curr != zero {
            // return false if we did not strip the entire length
            ret = false;
        } else if sindex > 0 {
            if dir == 1 {
                nr.splice(0..0, n1.drain(..sindex));
            } else {
                nr.extend(n1.drain(n1.len() - sindex..));
            }
            ret = true;
        }
        ret
    }

    /// component contains
    /// This function is used when rewriting str.contains( t1, t2 ), where
    /// n1 is the vector form of t1
    /// n2 is the vector form of t2
    ///
    /// If this function returns n>=0 for some n, then
    ///    n1 = { x1...x{n-1} xn...x{n+s} x{n+s+1}...xm },
    ///    n2 = { y1...ys },
    ///    y1 is a suffix of xn,
    ///    y2...y{s-1} = x{n+1}...x{n+s-1}, and
    ///    ys is a prefix of x{n+s}
    /// Otherwise it returns -1.
    ///
    ///
    /// This function may update n1 if computeRemainder = true.
    ///   We maintain the invariant that the resulting value n1'
    ///   of n1 after this function is such that:
    ///     n1 = str.++( nb, n1', ne )
    /// The vectors nb and ne have the following properties.
    /// If computeRemainder = true, then
    ///   If remainderDir != -1, then
    ///     ne is { x{n+s}' x{n+s+1}...xm }
    ///     where x{n+s} = str.++( ys, x{n+s}' ).
    ///   If remainderDir != 1, then
    ///     nb is { x1, ..., x{n-1}, xn' }
    ///     where xn = str.++( xn', y1 ).
    ///
    /// For example:
    ///
    /// componentContains({ x, "abc", x }, { "b" }, {}, true, 0)
    ///   returns 1,
    ///   n1 is updated to { "b" },
    ///   nb is updated to { x, "a" },
    ///   ne is updated to { "c", x }
    ///
    /// componentContains({ x, "abc", x }, { "b" }, {}, true, 1)
    ///   returns 1,
    ///   n1 is updated to { x, "ab" },
    ///   ne is updated to { "c", x }
    ///
    /// componentContains({ y, z, "abc", x, "def" }, { "c", x, "de" }, {}, true, 1)
    ///   returns 2,
    ///   n1 is updated to { y, z, "abc", x, "de" },
    ///   ne is updated to { "f" }
    ///
    /// componentContains({ y, "abc", x, "def" }, { "c", x, "de" }, {}, true, -1)
    ///   returns 1,
    ///   n1 is updated to { "c", x, "def" },
    ///   nb is updated to { y, "ab" }
    ///
    /// Note that when computeRemainder is true, this check is less aggressive.
    /// In particular, the only terms we add to nb and ne are terms from n1 or
    /// substrings of words that appear in n1. If we would require constructing
    /// a (symbolic) substring term, we fail instead. For example:
    ///
    /// componentContains({ y }, { substr(y,0,1) }, {}, false, 1) returns 1,
    /// while componentContains({ y }, { substr(y,0,1) }, {}, true, 1) returns 0;
    /// it does not return 1 updating nb/ne to
    /// { substr(y,0,1) } / { substr(y,1,len(y)-1) }. This is to avoid
    /// non-termination in the rewriter.
    pub fn componentContains(
        &self,
        n1: &mut Vec<Node>,
        n2: &[Node],
        nb: &mut Vec<Node>,
        ne: &mut Vec<Node>,
        computeRemainder: Option<bool>,
        remainderDir: Option<i32>,
    ) -> i32 {
        self.componentContainsInternal(false, n1, n2, nb, ne, computeRemainder, remainderDir)
    }

    /// Same as above, but with more advanced reasoning, e.g. to infer prefixes
    /// and suffixes.
    pub fn componentContainsExt(
        &self,
        n1: &mut Vec<Node>,
        n2: &[Node],
        nb: &mut Vec<Node>,
        ne: &mut Vec<Node>,
        computeRemainder: Option<bool>,
        remainderDir: Option<i32>,
    ) -> i32 {
        self.componentContainsInternal(true, n1, n2, nb, ne, computeRemainder, remainderDir)
    }

    /// Helper method for componentContains / componentContainsExt.
    #[allow(clippy::too_many_arguments)]
    fn componentContainsInternal(
        &self,
        isExt: bool,
        n1: &mut Vec<Node>,
        n2: &[Node],
        nb: &mut Vec<Node>,
        ne: &mut Vec<Node>,
        computeRemainder: Option<bool>,
        remainderDir: Option<i32>,
    ) -> i32 {
        let computeRemainder = computeRemainder.unwrap_or(false);
        let remainderDir = remainderDir.unwrap_or(0);
        Assert!(nb.is_empty());
        Assert!(ne.is_empty());
        // if n2 is a singleton, we can do optimized version here
        if n2.len() == 1 {
            for i in 0..n1.len() {
                let mut n1rb = Node::null();
                let mut n1re = Node::null();
                if self.componentContainsBase(
                    isExt,
                    &n1[i],
                    &n2[0],
                    &mut n1rb,
                    &mut n1re,
                    0,
                    computeRemainder,
                ) {
                    if computeRemainder {
                        let nm = n2[0].getNodeManager();
                        n1[i] = n2[0].clone();
                        if remainderDir != -1 {
                            if !n1re.isNull() {
                                ne.push(n1re);
                            }
                            ne.extend(n1.drain(i + 1..));
                        } else if !n1re.isNull() {
                            n1[i] = nm.mkNode(Kind::STRING_CONCAT, (&n1[i], &n1re));
                        }
                        if remainderDir != 1 {
                            nb.extend(n1.drain(..i));
                            if !n1rb.isNull() {
                                nb.push(n1rb);
                            }
                        } else if !n1rb.isNull() {
                            n1[i] = nm.mkNode(Kind::STRING_CONCAT, (&n1rb, &n1[i]));
                        }
                    }
                    return i as i32;
                }
            }
        } else if n1.len() >= n2.len() {
            let diff = n1.len() - n2.len();
            for i in 0..=diff {
                let mut n1rb_first = Node::null();
                let mut n1re_first = Node::null();
                // first component of n2 must be a suffix
                if self.componentContainsBase(
                    isExt,
                    &n1[i],
                    &n2[0],
                    &mut n1rb_first,
                    &mut n1re_first,
                    1,
                    computeRemainder && remainderDir != 1,
                ) {
                    Assert!(n1re_first.isNull());
                    for j in 1..n2.len() {
                        // are we in the last component?
                        if j + 1 == n2.len() {
                            let mut n1rb_last = Node::null();
                            let mut n1re_last = Node::null();
                            // last component of n2 must be a prefix
                            if self.componentContainsBase(
                                isExt,
                                &n1[i + j],
                                &n2[j],
                                &mut n1rb_last,
                                &mut n1re_last,
                                -1,
                                computeRemainder && remainderDir != -1,
                            ) {
                                Assert!(n1rb_last.isNull());
                                if computeRemainder {
                                    if remainderDir != -1 {
                                        if !n1re_last.isNull() {
                                            ne.push(n1re_last);
                                        }
                                        ne.extend(n1.drain(i + j + 1..));
                                        n1[i + j] = n2[j].clone();
                                    }
                                    if remainderDir != 1 {
                                        n1[i] = n2[0].clone();
                                        nb.extend(n1.drain(..i));
                                        if !n1rb_first.isNull() {
                                            nb.push(n1rb_first);
                                        }
                                    }
                                }
                                return i as i32;
                            }
                            break;
                        } else if n1[i + j] != n2[j] {
                            break;
                        }
                    }
                }
            }
        }
        -1
    }

    /// component contains base
    ///
    /// This function is a helper for the above function.
    ///
    /// It returns true if n2 is contained in n1 with the following
    /// restrictions:
    ///   If dir=1, then n2 must be a suffix of n1.
    ///   If dir=-1, then n2 must be a prefix of n1.
    ///
    /// If computeRemainder is true, then n1rb and n1re are
    /// updated such that :
    ///   n1 = str.++( n1rb, n2, n1re )
    /// where a null value of n1rb and n1re indicates the
    /// empty string.
    ///
    /// For example:
    ///
    /// componentContainsBase("cabe", "ab", n1rb, n1re, 1, false)
    ///   returns false.
    ///
    /// componentContainsBase("cabe", "ab", n1rb, n1re, 0, true)
    ///   returns true,
    ///   n1rb is set to "c",
    ///   n1re is set to "e".
    ///
    /// componentContainsBase(y, str.substr(y,0,5), n1rb, n1re, -1, true)
    ///   returns true,
    ///   n1re is set to str.substr(y,5,str.len(y)).
    ///
    ///
    /// Notice that this function may return false when it cannot compute a
    /// remainder when it otherwise would have returned true. For example:
    ///
    /// componentContainsBase(y, str.substr(y,x,z), n1rb, n1re, 0, false)
    ///   returns true.
    ///
    /// Hence, we know that str.substr(y,x,z) is contained in y. However:
    ///
    /// componentContainsBase(y, str.substr(y,x,z), n1rb, n1re, 0, true)
    ///   returns false.
    ///
    /// The reason is since computeRemainder=true, it must be that
    ///   y = str.++( n1rb, str.substr(y,x,z), n1re )
    /// for some n1rb, n1re. However, to construct such n1rb, n1re would require
    /// e.g. the terms:
    ///   y = str.++( ite( x+z < 0 OR x < 0, "", str.substr(y,0,x) ),
    ///               str.substr(y,x,z),
    ///               ite( x+z < 0 OR x < 0, y, str.substr(y,x+z,len(y)) ) )
    ///
    /// Since we do not wish to introduce new (symbolic) terms, we
    /// instead return false, indicating that we cannot compute the remainder.
    #[allow(clippy::too_many_arguments)]
    fn componentContainsBase(
        &self,
        isExt: bool,
        n1: &Node,
        n2: &Node,
        n1rb: &mut Node,
        n1re: &mut Node,
        dir: i32,
        computeRemainder: bool,
    ) -> bool {
        Assert!(n1rb.isNull());
        Assert!(n1re.isNull());

        if n1 == n2 {
            return true;
        } else if n1.isConst() && n2.isConst() {
            let len1 = Word::getLength(n1);
            let len2 = Word::getLength(n2);
            if len2 < len1 {
                if dir == 1 {
                    if Word::suffix(n1, len2) == *n2 {
                        if computeRemainder {
                            *n1rb = Word::prefix(n1, len1 - len2);
                        }
                        return true;
                    }
                } else if dir == -1 {
                    if Word::prefix(n1, len2) == *n2 {
                        if computeRemainder {
                            *n1re = Word::suffix(n1, len1 - len2);
                        }
                        return true;
                    }
                } else {
                    let f = Word::find(n1, n2, None);
                    if f != usize::MAX {
                        if computeRemainder {
                            if f > 0 {
                                *n1rb = Word::prefix(n1, f);
                            }
                            if len1 > f + len2 {
                                *n1re = Word::suffix(n1, len1 - (f + len2));
                            }
                        }
                        return true;
                    }
                }
            }
        } else if !isExt || computeRemainder {
            // Note the cases below would require constructing new terms
            // as part of the remainder components. Thus, this is only checked
            // when computeRemainder is false.
            return false;
        } else {
            // cases for:
            //   n1 = x   containing   n2 = substr( x, n2[1], n2[2] )
            if n2.getKind() == Kind::STRING_SUBSTR && n2[0] == *n1 {
                let nm = n2.getNodeManager();
                let mut success = true;
                let start_pos = &n2[1];
                let end_pos = nm.mkNode(Kind::ADD, (&n2[1], &n2[2]));
                let len_n2s = nm.mkNode(Kind::STRING_LENGTH, &n2[0]);
                if dir == 1 {
                    // To be a suffix, start + length must be greater than
                    // or equal to the length of the string.
                    success = self.d_arithEntail.check(&end_pos, &len_n2s, None, None);
                } else if dir == -1 {
                    // To be a prefix, must literally start at 0, since
                    //   if we knew it started at <0, it should be rewritten to "",
                    //   if we knew it started at 0, then n2[1] should be rewritten to
                    //   0.
                    success = start_pos.isConst() && start_pos.getConst::<Rational>().sgn() == 0;
                }
                if success {
                    return true;
                }
            }

            if dir == 0 && n1.getKind() == Kind::STRING_REPLACE {
                // (str.contains (str.replace x y z) w) ---> true
                // if (str.contains x w) --> true and (str.contains z w) ---> true
                let xCtnW = self.checkContains(&n1[0], n2);
                if !xCtnW.isNull() && *xCtnW.getConst::<bool>() {
                    let zCtnW = self.checkContains(&n1[2], n2);
                    if !zCtnW.isNull() && *zCtnW.getConst::<bool>() {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// strip constant endpoints
    /// This function is used when rewriting str.contains( t1, t2 ), where
    /// n1 is the vector form of t1
    /// n2 is the vector form of t2
    ///
    /// It modifies n1 to a new vector n1' such that:
    /// (1) str.contains( str.++( n1 ), str.++( n2 ) ) is equivalent to
    /// str.contains( str.++( n1' ), str.++( n2 ) )
    /// (2) str.++( n1 ) = str.++( nb, n1', ne )
    ///
    /// "dir" is the direction in which we can modify n1:
    /// if dir = 1, then we allow dropping components from the front of n1,
    /// if dir = -1, then we allow dropping components from the back of n1,
    /// if dir = 0, then we allow dropping components from either.
    ///
    /// It returns true if n1 is modified.
    ///
    /// For example:
    /// stripConstantEndpoints({ "ab", x, "de" }, { "c" }, {}, {}, 1)
    ///   returns true,
    ///   n1 is updated to { x, "de" }
    ///   nb is updated to { "ab" }
    /// stripConstantEndpoints({ "ab", x, "de" }, { "bd" }, {}, {}, 0)
    ///   returns true,
    ///   n1 is updated to { "b", x, "d" }
    ///   nb is updated to { "a" }
    ///   ne is updated to { "e" }
    /// stripConstantEndpoints({ "ad", substr("ccc",x,y) }, { "d" }, {}, {}, -1)
    ///   returns true,
    ///   n1 is updated to {"ad"}
    ///   ne is updated to { substr("ccc",x,y) }
    pub fn stripConstantEndpoints(
        n1: &mut Vec<Node>,
        n2: &[Node],
        nb: &mut Vec<Node>,
        ne: &mut Vec<Node>,
        dir: Option<i32>,
    ) -> bool {
        let dir = dir.unwrap_or(0);
        Assert!(nb.is_empty());
        Assert!(ne.is_empty());
        let mut changed = false;
        // for ( forwards, backwards ) direction
        for r in 0..2 {
            if dir == 0 || (r == 0 && dir == 1) || (r == 1 && dir == -1) {
                let index0 = if r == 0 { 0 } else { n1.len() - 1 };
                let index1 = if r == 0 { 0 } else { n2.len() - 1 };
                let mut removeComponent = false;
                let mut n1cmp = n1[index0].clone();

                if n1cmp.isConst() && Word::isEmpty(&n1cmp) {
                    return false;
                }

                let mut sss: Vec<Node> = Vec::new();
                let mut sls: Vec<Node> = Vec::new();
                n1cmp = utils::decomposeSubstrChain(&n1cmp, &mut sss, &mut sls);
                if n1cmp.isConst() {
                    let s = &n1cmp;
                    let slen = Word::getLength(s);
                    // overlap is an overapproximation of the number of characters
                    // n2[index1] can match in s
                    let mut overlap = Word::getLength(s);
                    if n2[index1].isConst() {
                        let t = &n2[index1];
                        let ret = if r == 0 {
                            Word::find(s, t, None)
                        } else {
                            Word::rfind(s, t, None)
                        };
                        if ret == usize::MAX {
                            if n1.len() == 1 {
                                // can remove everything
                                //   e.g. str.contains( "abc", str.++( "ba", x ) ) -->
                                //   str.contains( "", str.++( "ba", x ) )
                                //   or std.contains( str.substr( "abc", x, y ), "d" ) --->
                                //   str.contains( "", "d" )
                                removeComponent = true;
                            } else if sss.is_empty() {
                                // only if not substr

                                // check how much overlap there is
                                // This is used to partially strip off the endpoint
                                // e.g. str.contains( str.++( "abc", x ), str.++( "cd", y ) ) -->
                                // str.contains( str.++( "c", x ), str.++( "cd", y ) )
                                overlap = if r == 0 {
                                    Word::overlap(s, t)
                                } else {
                                    Word::overlap(t, s)
                                };
                            }
                            // note that we cannot process substring here, since t may
                            // match only part of s. Consider:
                            // (str.++ "C" (str.substr "AB" x y)), "CB"
                            // where "AB" and "CB" have no overlap, but "C" is not part of what
                            // is matched with "AB".
                        } else if sss.is_empty() {
                            // only if not substr

                            Assert!(ret < slen);
                            // can strip off up to the find position, e.g.
                            // str.contains( str.++( "abc", x ), str.++( "b", y ) ) -->
                            // str.contains( str.++( "bc", x ), str.++( "b", y ) ),
                            // and
                            // str.contains( str.++( x, "abbd" ), str.++( y, "b" ) ) -->
                            // str.contains( str.++( x, "abb" ), str.++( y, "b" ) )
                            overlap = slen - ret;
                        }
                    } else {
                        // inconclusive
                    }
                    // process the overlap
                    if overlap < slen {
                        changed = true;
                        if overlap == 0 {
                            removeComponent = true;
                        } else {
                            // can drop the prefix (resp. suffix) from the first (resp. last)
                            // component
                            if r == 0 {
                                nb.push(Word::prefix(s, slen - overlap));
                                n1[index0] = Word::suffix(s, overlap);
                            } else {
                                ne.push(Word::suffix(s, slen - overlap));
                                n1[index0] = Word::prefix(s, overlap);
                            }
                        }
                    }
                } else if n1cmp.getKind() == Kind::STRING_ITOS && n2[index1].isConst() {
                    Assert!(n2[index1].getType(None).isString()); // string-only
                    let t = n2[index1].getConst::<String>();
                    if n1.len() == 1 {
                        // if n1.size()==1, then if n2[index1] is not a number, we can drop
                        // the entire component
                        //    e.g. str.contains( int.to.str(x), "123a45") --> false
                        if !t.isNumber() {
                            removeComponent = true;
                        }
                    } else {
                        let tvec = t.getVec();

                        // if n1.size()>1, then if the first (resp. last) character of
                        // n2[index1]
                        //  is not a digit, we can drop the entire component, e.g.:
                        //    str.contains( str.++( int.to.str(x), y ), "a12") -->
                        //    str.contains( y, "a12" )
                        //    str.contains( str.++( y, int.to.str(x) ), "a0b") -->
                        //    str.contains( y, "a0b" )
                        // cvc5 asserts that the constant is not empty, and reads
                        // past its end when it is. The empty word has no first or
                        // last character, so nothing is concluded from it. See
                        // "Stripping endpoints reads a character of the empty
                        // string" in docs/cvc5-changes.md.
                        if !tvec.is_empty() {
                            let i = if r == 0 { 0 } else { tvec.len() - 1 };
                            if !String::isDigit(tvec[i]) {
                                removeComponent = true;
                            }
                        }
                    }
                }
                if removeComponent {
                    // can drop entire first (resp. last) component
                    if r == 0 {
                        nb.push(n1.remove(index0));
                    } else {
                        ne.push(n1.remove(index0));
                    }
                    if n1.is_empty() {
                        // if we've removed everything, just return (we will rewrite to false)
                        return true;
                    }
                    changed = true;
                }
            }
        }
        // TODO (#1180) : computing the maximal overlap in this function may be
        // important.
        // str.contains( str.++( str.to.int(x), str.substr(y,0,3) ), "2aaaa" ) --->
        // false
        //   ...since str.to.int(x) can contain at most 1 character from "2aaaa",
        //   leaving 4 characters
        //      which is larger that the upper bound for length of str.substr(y,0,3),
        //      which is 3.
        changed
    }

    /// Checks whether a string term `a` is entailed to contain or not contain a
    /// string term `b`.
    ///
    /// Returns true node if it can be shown that `a` contains `b`, false node if
    /// it can be shown that `a` does not contain `b`, null node otherwise
    pub fn checkContains(&self, a: &TNode, b: &TNode) -> Node {
        let Some(rr) = Rewriter::upgrade(&self.d_rr) else {
            return Node::null();
        };
        let mut ctn = a.getNodeManager().mkNode(Kind::STRING_CONTAINS, (a, b));
        ctn = rr.rewrite(&ctn);

        Assert!(ctn.getType(None).isBoolean());
        if ctn.isConst() { ctn } else { Node::null() }
    }

    /// entail non-empty
    ///
    /// Checks whether string a is entailed to be non-empty. Is equivalent to
    /// the call checkArithEntail( len( a ), true ).
    pub fn checkNonEmpty(&self, a: &TNode) -> bool {
        if a.isConst() {
            return Word::getLength(a) != 0;
        }
        let mut len = a.getNodeManager().mkNode(Kind::STRING_LENGTH, a);
        len = self.d_arithEntail.rewriteArith(&mut len.clone());
        self.d_arithEntail.check_zero(&len, Some(true), None)
    }

    /// Checks whether string has at most/exactly length one. Length one strings
    /// can be used for more aggressive rewriting because there is guaranteed that
    /// it cannot be overlap multiple components in a string concatenation.
    ///
    /// If strict is true, the string must have exactly length one, otherwise
    /// at most length one.
    pub fn checkLengthOne(&self, s: &TNode, strict: Option<bool>) -> bool {
        let strict = strict.unwrap_or(false);
        if s.isConst() {
            let len = Word::getLength(s);
            return if strict { len == 1 } else { len <= 1 };
        }
        let nm = s.getNodeManager();
        let one = nm.mkConstInt(&Rational::from(1));
        let mut len = nm.mkNode(Kind::STRING_LENGTH, s);
        len = self.d_arithEntail.rewriteArith(&mut len.clone());
        self.d_arithEntail.check(&one, &len, None, None)
            && (!strict || self.d_arithEntail.check_zero(&len, Some(true), None))
    }

    /// Checks whether it is always true that `a` is a strict subset of `b` in the
    /// multiset domain.
    ///
    /// Examples:
    ///
    /// a = (str.++ "A" x), b = (str.++ "A" x "B") ---> true
    /// a = (str.++ "A" x), b = (str.++ "B" x "AA") ---> true
    /// a = (str.++ "A" x), b = (str.++ "B" y "AA") ---> false
    pub fn checkMultisetSubset(a: &Node, b: &Node) -> bool {
        let mut avec: Vec<Node> = Vec::new();
        utils::getConcat(&Self::getMultisetApproximation(a), &mut avec);
        let mut bvec: Vec<Node> = Vec::new();
        utils::getConcat(b, &mut bvec);

        let mut num_nconst: [BTreeMap<Node, u32>; 2] = Default::default();
        let mut num_const: [BTreeMap<Node, u32>; 2] = Default::default();
        for j in 0..2 {
            let jvec = if j == 0 { &avec } else { &bvec };
            for cc in jvec {
                let num = if cc.isConst() {
                    &mut num_const[j]
                } else {
                    &mut num_nconst[j]
                };
                *num.entry(cc.clone()).or_default() += 1;
            }
        }
        let ms_success = num_nconst[0]
            .iter()
            .all(|(n, num)| *num <= num_nconst[1].get(n).copied().unwrap_or(0));
        if ms_success {
            // count the number of constant characters in the first argument
            let mut count_const: [BTreeMap<Node, u32>; 2] = Default::default();
            let mut chars: Vec<Node> = Vec::new();
            for j in 0..2 {
                for (cn, num) in &num_const[j] {
                    Assert!(cn.isConst());
                    let cnChars = Word::getChars(cn);
                    for ch in cnChars {
                        *count_const[j].entry(ch.clone()).or_default() += num;
                        if !chars.contains(&ch) {
                            chars.push(ch);
                        }
                    }
                }
            }
            for ch in &chars {
                let count = |j: usize| count_const[j].get(ch).copied().unwrap_or(0);
                if count(0) < count(1) {
                    return true;
                }
            }

            // TODO (#1180): count the number of 2,3,4,.. character substrings
            // for example:
            // str.contains( str.++( x, "cbabc" ), str.++( "cabbc", x ) ) ---> false
            // since the second argument contains more occurrences of "bb".
            // note this is orthogonal reasoning to inductive reasoning
            // via regular membership reduction in Liang et al CAV 2015.
        }
        false
    }

    /// Returns a character `c` if it is always the case that str.in.re(a, c*),
    /// i.e. if all possible values of `a` only consist of `c` characters, and the
    /// null node otherwise. If `a` is the empty string, the function returns an
    /// empty string.
    pub fn checkHomogeneousString(a: &Node) -> Node {
        let mut avec: Vec<Node> = Vec::new();
        utils::getConcat(&Self::getMultisetApproximation(a), &mut avec);

        let mut cValid = false;
        let mut c = Node::null();
        for ac in &avec {
            if ac.isConst() {
                let acv = Word::getChars(ac);
                for cc in acv {
                    if !cValid {
                        cValid = true;
                        c = cc;
                    } else if c != cc {
                        // Found a different character
                        return Node::null();
                    }
                }
            } else {
                // Could produce a different character
                return Node::null();
            }
        }

        if !cValid {
            return Word::mkEmptyWord(&a.getType(None));
        }

        c
    }

    /// Simplifies a given node `a` s.t. the result is a concatenation of string
    /// terms that can be interpreted as a multiset and which contains all
    /// multisets that `a` could form.
    ///
    /// Examples:
    ///
    /// (str.substr "AA" 0 n) ---> "AA"
    /// (str.replace "AAA" x "BB") ---> (str.++ "AAA" "BB")
    fn getMultisetApproximation(a: &TNode) -> Node {
        let nm = a.getNodeManager();
        let mut a = a;
        while a.getKind() == Kind::STRING_SUBSTR {
            a = &a[0];
        }
        if a.getKind() == Kind::STRING_REPLACE {
            Self::getMultisetApproximation(&nm.mkNode(Kind::STRING_CONCAT, (&a[0], &a[2])))
        } else if a.getKind() == Kind::STRING_CONCAT {
            let mut nb = NodeBuilder::new(&nm, Some(Kind::STRING_CONCAT));
            for ac in a {
                nb.append(Self::getMultisetApproximation(ac));
            }
            nb.constructNode()
        } else {
            Node::from(a)
        }
    }

    /// Overapproximates the possible values of node n. This overapproximation
    /// assumes that n can return a value x or the empty string and tries to find
    /// the simplest x such that this holds. In the general case, x is the same as
    /// the input n. This overapproximation can be used to sort terms with the
    /// same possible values in string concatenation for example.
    ///
    /// Example:
    ///
    /// getStringOrEmpty( (str.replace "" x y) ) --> y because (str.replace "" x y)
    /// either returns y or ""
    ///
    /// getStringOrEmpty( (str.substr "ABC" x y) ) --> (str.substr "ABC" x y)
    /// because the function could not compute a simpler
    pub fn getStringOrEmpty(&self, n: &Node) -> Node {
        let mut n: &TNode = n;
        loop {
            match n.getKind() {
                Kind::STRING_REPLACE => {
                    if Word::isEmpty(&n[0]) {
                        // (str.replace "" x y) --> y
                        n = &n[2];
                        continue;
                    }
                    if self.checkLengthOne(&n[0], None) && Word::isEmpty(&n[2]) {
                        // (str.replace "A" x "") --> "A"
                        return Node::from(&n[0]);
                    }

                    return Node::from(n);
                }
                Kind::STRING_SUBSTR => {
                    if self.checkLengthOne(&n[0], None) {
                        // (str.substr "A" x y) --> "A"
                        return Node::from(&n[0]);
                    }
                    return Node::from(n);
                }
                _ => return Node::from(n),
            }
        }
    }

    /// Infers a conjunction of equalities that correspond to (str.contains x y)
    /// if it can show that the length of y is greater or equal to the length of
    /// x. If y is a concatenation, we get x = y1 ++ ... ++ yn, the conjunction
    /// is of the form:
    ///
    /// (and (= x (str.++ y1' ... ym')) (= y1'' "") ... (= yk'' ""))
    ///
    /// where each yi'' are yi that must be empty for (= x y) to hold and yi' are
    /// yi that the function could not infer anything about.  Returns a null node
    /// if the function cannot infer that str.len(y) >= str.len(x). Returns (= x
    /// y) if the function can infer that str.len(y) >= str.len(x) but cannot
    /// infer that any of the yi must be empty.
    pub fn inferEqsFromContains(&self, x: &TNode, y: &TNode) -> Node {
        let nm = x.getNodeManager();
        let emp = Word::mkEmptyWord(&x.getType(None));
        AssertEqual!(x.getType(None), y.getType(None));
        let stype = x.getType(None);

        let xLen = nm.mkNode(Kind::STRING_LENGTH, x);
        let mut yLens: Vec<Node> = Vec::new();
        if y.getKind() != Kind::STRING_CONCAT {
            yLens.push(nm.mkNode(Kind::STRING_LENGTH, y));
        } else {
            for yi in y {
                yLens.push(nm.mkNode(Kind::STRING_LENGTH, yi));
            }
        }

        let mut zeroLens: Vec<Node> = Vec::new();
        if *x == emp {
            // If x is the empty string, then all ys must be empty, too, and we can
            // skip the expensive checks. Note that this is just a performance
            // optimization.
            std::mem::swap(&mut zeroLens, &mut yLens);
        } else {
            // Check if we can infer that str.len(x) <= str.len(y). If that is the
            // case, try to minimize the sum in str.len(x) <= str.len(y1) + ... +
            // str.len(yn) (where y = y1 ++ ... ++ yn) while keeping the inequality
            // true. The terms that can have length zero without making the inequality
            // false must be all be empty if (str.contains x y) is true.
            if !self
                .d_arithEntail
                .inferZerosInSumGeq(&xLen, &mut yLens, &mut zeroLens)
            {
                // We could not prove that the inequality holds
                return Node::null();
            } else if yLens.len() == y.getNumChildren() {
                // We could only prove that the inequality holds but not that any of the
                // ys must be empty
                return nm.mkNode(Kind::EQUAL, (x, y));
            }
        }

        if y.getKind() != Kind::STRING_CONCAT {
            if zeroLens.len() == 1 {
                // y is not a concatenation and we found that it must be empty, so just
                // return (= y "")
                Assert!(zeroLens[0][0] == *y);
                return nm.mkNode(Kind::EQUAL, (y, &*emp));
            }
            Assert!(yLens.len() == 1 && yLens[0][0] == *y);
            return nm.mkNode(Kind::EQUAL, (x, y));
        }

        let mut cs: Vec<Node> = Vec::new();
        for yiLen in &yLens {
            Assert!(y.into_iter().any(|yi| *yi == yiLen[0]));
            cs.push(Node::from(&yiLen[0]));
        }

        // (= x (str.++ y1' ... ym'))
        let mut eqs: Vec<Node> = Vec::new();
        let mainEq = nm.mkNode(Kind::EQUAL, (x, &*utils::mkConcat(&cs, &stype)));
        eqs.push(mainEq);
        // (= y1'' "") ... (= yk'' "")
        for zeroLen in &zeroLens {
            Assert!(y.into_iter().any(|yi| *yi == zeroLen[0]));
            eqs.push(nm.mkNode(Kind::EQUAL, (&zeroLen[0], &*emp)));
        }
        // (and (= x (str.++ y1' ... ym')) (= y1'' "") ... (= yk'' ""))
        nm.mkAnd(&eqs)
    }

    /// Rewrite for MACRO_SUBSTR_STRIP_SYM_LENGTH.
    ///
    /// The node to rewrite should be of the form (str.substr s n m).
    /// If we rewrite via this method, rule is updated to the internal
    /// rewrite identifier (strings/rewrites.h) that was used.
    ///
    /// Along with ch2, ch1 stores how the argument s of node was
    /// partitioned. In particular, s is equivalent to (str.++ ch1 ch2)
    /// (respectively (str.++ ch2 ch1) if rule was set to
    /// Rewrite::SS_STRIP_END_PT), and we have determined based on n and m that
    /// ch1/ch2 are in separate parts of the computation of the substring, e.g.
    /// ch1 is what is contained in the substring, and ch2 is not contained, or
    /// vice versa.
    pub fn rewriteViaMacroSubstrStripSymLength(
        &self,
        node: &TNode,
        rule: &mut Rewrite,
        ch1: &mut Vec<Node>,
        ch2: &mut Vec<Node>,
    ) -> Node {
        Assert!(node.getKind() == Kind::STRING_SUBSTR);
        let nm = node.getNodeManager();
        utils::getConcat(&Node::from(&node[0]), ch1);
        let stype = node[0].getType(None);
        let zero = nm.mkConstInt(&Rational::from(0));
        // definite inclusion
        if node[1] == zero {
            let mut curr = Node::from(&node[2]);
            if self.stripSymbolicLength(ch1, ch2, 1, &mut curr, None) {
                let mut chr = ch2.clone();
                if curr != zero && !ch1.is_empty() {
                    // make the length explicitly, which helps proof reconstruction
                    let cpulled = utils::mkConcat(ch2, &stype);
                    let resultLen = nm.mkNode(
                        Kind::SUB,
                        (&node[2], &*nm.mkNode(Kind::STRING_LENGTH, &cpulled)),
                    );
                    chr.push(nm.mkNode(
                        Kind::STRING_SUBSTR,
                        (&*utils::mkConcat(ch1, &stype), &node[1], &*resultLen),
                    ));
                }
                let ret = utils::mkConcat(&chr, &stype);
                *rule = Rewrite::SS_LEN_INCLUDE;
                return ret;
            }
        }
        for r in 0..2 {
            // the amount of characters we can strip
            let mut curr = Node::null();
            if r == 0 {
                if node[1] != zero {
                    // strip up to start point off the start of the string
                    curr = Node::from(&node[1]);
                }
            } else if r == 1 {
                let tot_len = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
                if node[2] != tot_len {
                    let end_pt = nm.mkNode(Kind::ADD, (&node[1], &node[2]));
                    // strip up to ( str.len(node[0]) - end_pt ) off the end of the string
                    curr = nm.mkNode(Kind::SUB, (&tot_len, &end_pt));
                    curr = self.d_arithEntail.rewriteArith(&mut curr.clone());
                }
            }
            if !curr.isNull() {
                // strip off components while quantity is entailed positive
                let dir = if r == 0 { 1 } else { -1 };
                ch2.clear();
                if self.stripSymbolicLength(ch1, ch2, dir, &mut curr, None) {
                    if r == 0 {
                        // make the length explicitly, which helps proof reconstruction
                        let cskipped = utils::mkConcat(ch2, &stype);
                        let resultStart = nm.mkNode(
                            Kind::SUB,
                            (&node[1], &*nm.mkNode(Kind::STRING_LENGTH, &cskipped)),
                        );
                        let ret = nm.mkNode(
                            Kind::STRING_SUBSTR,
                            (&*utils::mkConcat(ch1, &stype), &*resultStart, &node[2]),
                        );
                        *rule = Rewrite::SS_STRIP_START_PT;
                        return ret;
                    }
                    let ret = nm.mkNode(
                        Kind::STRING_SUBSTR,
                        (&*utils::mkConcat(ch1, &stype), &node[1], &node[2]),
                    );
                    *rule = Rewrite::SS_STRIP_END_PT;
                    return ret;
                }
            }
        }

        Node::null()
    }
}
