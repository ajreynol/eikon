//! Port of src/theory/strings/theory_strings_preprocess.{h,cpp}.
//!
//! Strings Preprocess.
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"): `processAssertion` and `simplifyRec`, with the cache
//! `d_visited` that only `simplifyRec` uses. Their one caller is the
//! preprocessing pass strings-eager-pp, which ProcessAssertions applies only
//! under `--no-strings-lazy-pp`; `--strings-lazy-pp` does not support proofs,
//! so safe mode refuses it from the user, and nothing in cvc5 sets it, so the
//! pass never runs (src/smt/process_assertions.rs). The `Trace` statements,
//! and the count of assertions that only they print, are not ported (tracing
//! is not built), nor are the vectors `argTypes` of the reductions of
//! `str.from_int` and `str.to_int`, which nothing reads.
//!
//! The skolem cache, which cvc5 points to, is an `Rc`. The statistic, which
//! cvc5 points to (null by default), is an `Option` of eikon's handle on it.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::strings::skolem_cache::{SkolemCache, StringSkolemId};
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::util::statistics_stats::HistogramStat;
use crate::util::string::String as CvcString;
use crate::{Kind, Rational, SkolemId};

/// Strings preprocessor
///
/// This class is responsible for extended function reductions. It is used as
/// a preprocessor when --no-strings-lazy-pp is enabled. By default, it is
/// used for reducing extended functions on-demand during the "extended function
/// reductions" inference schema of TheoryStrings.
pub struct StringsPreprocess {
    base: EnvObj,
    /// pointer to the skolem cache used by this class
    d_sc: Rc<SkolemCache>,
    /// Reference to the statistics for the theory of strings/sequences.
    d_statReductions: Option<HistogramStat<Kind>>,
}

impl StringsPreprocess {
    pub fn new(
        env: &Rc<Env>,
        sc: &Rc<SkolemCache>,
        statReductions: Option<HistogramStat<Kind>>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_sc: sc.clone(),
            d_statReductions: statReductions,
        }
    }

    /// The reduce routine
    ///
    /// This is the main routine for constructing the reduction lemma for
    /// an extended function t. It returns the simplified form of t, as well
    /// as assertions for t, interpeted conjunctively.  The reduction lemma
    /// for t is:
    ///   asserts[0] ^ ... ^ asserts[n] ^ t = t'
    /// where t' is the term returned by this method.
    /// The argument sc defines the methods for generating new Skolem variables.
    /// The return value is t itself if it is not reduced by this class.
    ///
    /// The reduction lemma for t is a way of specifying the complete semantics
    /// of t. In other words, any model satisfying the reduction lemma of t
    /// correctly interprets t.
    ///
    /// @param t The node to reduce,
    /// @param asserts The vector for storing the assertions that correspond to
    /// the reduction of t,
    /// @param sc The skolem cache for generating new variables,
    /// @param alphaCard The cardinality of the alphabet
    /// @return The reduced form of t.
    #[allow(clippy::vec_init_then_push)]
    pub fn reduce(t: &Node, asserts: &mut Vec<Node>, sc: &SkolemCache, alphaCard: usize) -> Node {
        let mut retNode = t.clone();
        let nm = t.getNodeManager();
        let zero = nm.mkConstInt(&Rational::from(0));
        let one = nm.mkConstInt(&Rational::from(1));
        let negOne = nm.mkConstInt(&Rational::from(-1));

        if t.getKind() == Kind::STRING_SUBSTR {
            // processing term:  substr( s, n, m )
            let s = Node::from(&t[0]);
            let n = Node::from(&t[1]);
            let m = Node::from(&t[2]);
            let skt = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "sst");
            let t12 = nm.mkNode(Kind::ADD, (&n, &m));
            let lt0 = nm.mkNode(Kind::STRING_LENGTH, &s);
            // start point is greater than or equal zero
            let c1 = nm.mkNode(Kind::GEQ, (&n, &zero));
            // start point is less than end of string
            let c2 = nm.mkNode(Kind::GT, (&lt0, &n));
            // length is positive
            let c3 = nm.mkNode(Kind::GT, (&m, &zero));
            let cond = nm.mkNode(Kind::AND, (&c1, &c2, &c3));

            let emp = Word::mkEmptyWord(&t.getType(None));

            let sk1 = sc.mkSkolemCached(&s, &n, StringSkolemId::SK_PREFIX, "sspre");
            let sk2 = sc.mkSkolemCached(&s, &t12, StringSkolemId::SK_SUFFIX_REM, "sssufr");
            let b11 = s.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&sk1, &skt, &sk2)));
            // length of first skolem is second argument
            let b12 = nm.mkNode(Kind::STRING_LENGTH, &sk1).eqNode(&n);
            let lsk2 = nm.mkNode(Kind::STRING_LENGTH, &sk2);
            // Length of the suffix is either 0 (in the case where m + n > len(s)) or
            // len(s) - n -m
            let b13 = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(
                        Kind::EQUAL,
                        (
                            &lsk2,
                            nm.mkNode(Kind::SUB, (&lt0, nm.mkNode(Kind::ADD, (&n, &m)))),
                        ),
                    ),
                    nm.mkNode(Kind::EQUAL, (&lsk2, &zero)),
                ],
            );
            // Length of the result is at most m
            let b14 = nm.mkNode(Kind::LEQ, (nm.mkNode(Kind::STRING_LENGTH, &skt), &m));

            let b1 = nm.mkNode(Kind::AND, &[b11, b12, b13, b14]);
            let b2 = skt.eqNode(&emp);
            let lemma = nm.mkNode(Kind::ITE, (&cond, &b1, &b2));

            // assert:
            // IF    n >=0 AND len( s ) > n AND m > 0
            // THEN: s = sk1 ++ skt ++ sk2 AND
            //       len( sk1 ) = n AND
            //       ( len( sk2 ) = len( s )-(n+m) OR len( sk2 ) = 0 ) AND
            //       len( skt ) <= m
            // ELSE: skt = ""
            //
            // Note: The length of sk2 is either 0 (if the n + m is greater or equal to
            // the length of s) or len(s) - (n + m) otherwise. If n + m is greater or
            // equal to the length of s, then len(s) - (n + m) is negative and in
            // conflict with lengths always being positive, so only len(sk2) = 0 may be
            // satisfied. If n + m is less than the length of s, then len(sk2) = 0
            // cannot be satisfied because we have the constraint that len(skt) <= m,
            // so sk2 must be greater than 0.
            asserts.push(lemma);

            // Thus, substr( s, n, m ) = skt
            retNode = skt;
        } else if t.getKind() == Kind::STRING_UPDATE {
            // processing term:  update( s, n, r )
            let s = Node::from(&t[0]);
            let n = Node::from(&t[1]);
            let r = Node::from(&t[2]);
            let skt = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "sst");
            let ls = nm.mkNode(Kind::STRING_LENGTH, &s);
            // start point is greater than or equal zero
            let c1 = nm.mkNode(Kind::GEQ, (&n, &zero));
            // start point is less than end of string
            let c2 = nm.mkNode(Kind::GT, (&ls, &n));
            let cond = nm.mkNode(Kind::AND, (&c1, &c2));

            // substr(r,0,|s|-n)
            let lens = nm.mkNode(Kind::STRING_LENGTH, &s);
            let rs = if (r.isConst() && Word::getLength(&r) == 1) || r.getKind() == Kind::SEQ_UNIT {
                // optimization: don't need to take substring for single characters, due
                // to guard on where it is used in the reduction below.
                r.clone()
            } else {
                nm.mkNode(
                    Kind::STRING_SUBSTR,
                    (&r, &zero, nm.mkNode(Kind::SUB, (&lens, &n))),
                )
            };
            let rslen = nm.mkNode(Kind::STRING_LENGTH, &rs);
            let nsuf = nm.mkNode(Kind::ADD, (&n, &rslen));
            // substr(s, n, len(substr(r,0,|s|-n))), which is used for formalizing the
            // purification variable sk3 below.
            let ssubstr = nm.mkNode(Kind::STRING_SUBSTR, (&s, &n, &rslen));

            let sk1 = sc.mkSkolemCached(&s, &n, StringSkolemId::SK_PREFIX, "sspre");
            let sk2 = sc.mkSkolemCached(&s, &nsuf, StringSkolemId::SK_SUFFIX_REM, "sssufr");
            let sk3 = sc.mkSkolemCached_single(&ssubstr, StringSkolemId::SK_PURIFY, "ssubstr");
            let a1 = skt.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&sk1, &rs, &sk2)));
            let a2 = s.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&sk1, &sk3, &sk2)));
            // length of first skolem is second argument
            let a3 = nm.mkNode(Kind::STRING_LENGTH, &sk1).eqNode(&n);
            let a4 = nm
                .mkNode(Kind::STRING_LENGTH, &rs)
                .eqNode(&nm.mkNode(Kind::STRING_LENGTH, &sk3));

            let b1 = nm.mkNode(Kind::AND, &[a1, a2, a3, a4]);
            let b2 = skt.eqNode(&s);
            let lemma = nm.mkNode(Kind::ITE, (&cond, &b1, &b2));

            // assert:
            // IF    n >=0 AND n < len( s )
            // THEN: skt = sk1 ++ substr(r,0,len(s)-n) ++ sk2 AND
            //       s = sk1 ++ sk3 ++ sk2 AND
            //       len( sk1 ) = n AND
            //       len( substr(r,0,len(s)-n) ) = len( sk3 )
            // ELSE: skt = s
            // We use an optimization where r is used instead of substr(r,0,len(s)-n)
            // if r is a constant of length one.
            asserts.push(lemma);

            // Thus, str.update( s, n, r ) = skt
            retNode = skt;
        } else if t.getKind() == Kind::STRING_INDEXOF {
            // processing term:  indexof( x, y, n )
            let x = Node::from(&t[0]);
            let y = Node::from(&t[1]);
            let n = Node::from(&t[2]);
            let skk = sc.mkTypedSkolemCached_single(
                &nm.integerType(),
                t,
                StringSkolemId::SK_PURIFY,
                "iok",
            );

            let negone = nm.mkConstInt(&Rational::from(-1));

            // substr( x, n, len( x ) - n )
            let st = nm.mkNode(
                Kind::STRING_SUBSTR,
                (
                    &x,
                    &n,
                    nm.mkNode(Kind::SUB, (nm.mkNode(Kind::STRING_LENGTH, &x), &n)),
                ),
            );
            let io2 = sc.mkSkolemCached(&st, &y, StringSkolemId::SK_FIRST_CTN_PRE, "iopre");
            let io4 = sc.mkSkolemCached(&st, &y, StringSkolemId::SK_FIRST_CTN_POST, "iopost");

            // ~contains( substr( x, n, len( x ) - n ), y )
            let c11 = nm.mkNode(Kind::STRING_CONTAINS, (&st, &y)).negate();
            // n > len( x )
            let c12 = nm.mkNode(Kind::GT, (&n, nm.mkNode(Kind::STRING_LENGTH, &x)));
            // 0 > n
            let c13 = nm.mkNode(Kind::GT, (&zero, &n));
            let cond1 = nm.mkNode(Kind::OR, (&c11, &c12, &c13));
            // skk = -1
            let cc1 = skk.eqNode(&negone);

            // y = ""
            let emp = Word::mkEmptyWord(&x.getType(None));
            let cond2 = y.eqNode(&emp);
            // skk = n
            let cc2 = skk.eqNode(&t[2]);

            // substr( x, n, len( x ) - n ) = str.++( io2, y, io4 )
            let c31 = st.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&io2, &y, &io4)));
            // ~contains( str.++( io2, substr( y, 0, len( y ) - 1) ), y )
            let c32 = nm
                .mkNode(
                    Kind::STRING_CONTAINS,
                    (
                        nm.mkNode(
                            Kind::STRING_CONCAT,
                            (
                                &io2,
                                nm.mkNode(
                                    Kind::STRING_SUBSTR,
                                    (
                                        &y,
                                        &zero,
                                        nm.mkNode(
                                            Kind::SUB,
                                            (nm.mkNode(Kind::STRING_LENGTH, &y), &one),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        &y,
                    ),
                )
                .negate();
            // skk = n + len( io2 )
            let c33 = skk.eqNode(&nm.mkNode(Kind::ADD, (&n, nm.mkNode(Kind::STRING_LENGTH, &io2))));
            let cc3 = nm.mkNode(Kind::AND, (&c31, &c32, &c33));

            // assert:
            // IF:   ~contains( substr( x, n, len( x ) - n ), y ) OR n > len(x) OR 0 > n
            // THEN: skk = -1
            // ELIF: y = ""
            // THEN: skk = n
            // ELSE: substr( x, n, len( x ) - n ) = str.++( io2, y, io4 ) ^
            //       ~contains( str.++( io2, substr( y, 0, len( y ) - 1) ), y ) ^
            //       skk = n + len( io2 )
            // for fresh io2, io4.
            let rr = nm.mkNode(
                Kind::ITE,
                (&cond1, &cc1, nm.mkNode(Kind::ITE, (&cond2, &cc2, &cc3))),
            );
            asserts.push(rr);

            // Thus, indexof( x, y, n ) = skk.
            retNode = skk;
        } else if t.getKind() == Kind::STRING_INDEXOF_RE {
            // processing term:  indexof_re(s, r, n)
            let s = Node::from(&t[0]);
            let r = Node::from(&t[1]);
            let n = Node::from(&t[2]);
            let skk = sc.mkTypedSkolemCached_single(
                &nm.integerType(),
                t,
                StringSkolemId::SK_PURIFY,
                "iork",
            );
            let sLen = nm.mkNode(Kind::STRING_LENGTH, &s);

            // n > len(x)
            let ub = nm.mkNode(Kind::GT, (&n, &sLen));
            // 0 > n
            let lb = nm.mkNode(Kind::GT, (&zero, &n));
            // n > len(x) OR 0 > n
            let condNegOne = nm.mkNode(Kind::OR, (&ub, &lb));
            // skk = -1
            let retNegOne = skk.eqNode(&negOne);

            let emp = Word::mkEmptyWord(&s.getType(None));
            // in_re("", r)
            let matchEmptyStr = nm.mkNode(Kind::STRING_IN_REGEXP, (&emp, &r));
            // skk = n
            let retN = skk.eqNode(&n);

            let i = SkolemCache::mkIndexVar(&nm, t);
            let l = SkolemCache::mkLengthVar(&nm, t);
            let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, (&i, &l));
            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&i, &n)).notNode(),
                    nm.mkNode(
                        Kind::LT,
                        (&i, nm.mkNode(Kind::ITE, (&retNegOne, &sLen, &skk))),
                    )
                    .notNode(),
                    nm.mkNode(Kind::GT, (&l, &zero)).notNode(),
                    nm.mkNode(Kind::LEQ, (&l, nm.mkNode(Kind::SUB, (&sLen, &i))))
                        .notNode(),
                    nm.mkNode(
                        Kind::STRING_IN_REGEXP,
                        (nm.mkNode(Kind::STRING_SUBSTR, (&s, &i, &l)), &r),
                    )
                    .notNode(),
                ],
            );
            // forall il.
            //   n <= i < ite(skk = -1, len(s), skk) ^ 0 < l <= len(s) - i =>
            //     ~in_re(substr(s, i, l), r)
            let firstMatch = utils::mkForallInternal(&nm, &bvl, &body);
            let bvll = nm.mkNode(Kind::BOUND_VAR_LIST, &l);
            let matchBody = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&l, &zero)).notNode(),
                    nm.mkNode(Kind::LEQ, (&l, nm.mkNode(Kind::SUB, (&sLen, &skk))))
                        .notNode(),
                    nm.mkNode(
                        Kind::STRING_IN_REGEXP,
                        (nm.mkNode(Kind::STRING_SUBSTR, (&s, &skk, &l)), &r),
                    )
                    .notNode(),
                ],
            );
            // skk != -1 =>
            //   skk >= n ^ exists l. (0 <= l < len(s) - skk) ^ in_re(substr(s, skk, l),
            //   r))
            let r#match = nm.mkNode(
                Kind::OR,
                (
                    &retNegOne,
                    nm.mkNode(
                        Kind::AND,
                        &[
                            nm.mkNode(Kind::GEQ, (&skk, &n)),
                            utils::mkForallInternal(&nm, &bvll, &matchBody).negate(),
                        ],
                    ),
                ),
            );

            // assert:
            // IF:   n > len(s) OR 0 > n
            // THEN: skk = -1
            // ELIF: in_re("", r)
            // THEN: skk = n
            // ELSE: (forall il.
            //         n <= i < ite(skk = -1, len(s), skk) ^ 0 < l <= len(s) - i =>
            //           ~in_re(substr(s, i, l), r)) ^
            //       (skk != -1 =>
            //          skk >= n ^ exists l. 0 <= l <= len(s) - skk ^ in_re(substr(s,
            //          skk, l), r))
            //
            // Note that this reduction relies on eager reduction lemmas being sent to
            // properly limit the range of skk.
            let rr = nm.mkNode(
                Kind::ITE,
                (
                    &condNegOne,
                    &retNegOne,
                    nm.mkNode(
                        Kind::ITE,
                        (
                            &matchEmptyStr,
                            &retN,
                            nm.mkNode(Kind::AND, (&firstMatch, &r#match)),
                        ),
                    ),
                ),
            );
            asserts.push(rr);

            // Thus, indexof_re(s, r, n) = skk.
            retNode = skk;
        } else if t.getKind() == Kind::STRING_ITOS {
            // processing term:  int.to.str( n )
            let n = Node::from(&t[0]);
            let itost = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "itost");
            let leni = nm.mkNode(Kind::STRING_LENGTH, &itost);

            let mut conc: Vec<Node> = Vec::new();
            let u = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_ITOS_RESULT,
                Some(&Node::from(&t[0])),
                None,
                None,
            );

            let mut lem = nm.mkNode(Kind::GEQ, (&leni, &one));
            conc.push(lem);

            lem = n.eqNode(&nm.mkNode(Kind::APPLY_UF, (&u, &leni)));
            conc.push(lem);

            lem = zero.eqNode(&nm.mkNode(Kind::APPLY_UF, (&u, &zero)));
            conc.push(lem);

            let x = SkolemCache::mkIndexVar(&nm, t);
            let xPlusOne = nm.mkNode(Kind::ADD, (&x, &one));
            let xbv = nm.mkNode(Kind::BOUND_VAR_LIST, &x);
            let g1 = nm.mkNode(Kind::GEQ, (&x, &zero));
            let g2 = nm.mkNode(Kind::LT, (&x, &leni));
            let ux = nm.mkNode(Kind::APPLY_UF, (&u, &x));
            let ux1 = nm.mkNode(Kind::APPLY_UF, (&u, &xPlusOne));
            // the code point of "0", "1" ... is 48, 49 ....
            let c0 = nm.mkConstInt(&Rational::from(48));
            let c = nm.mkNode(Kind::SUB, (Self::mkCodePointAtIndex(&itost, &x), &c0));

            let ten = nm.mkConstInt(&Rational::from(10));
            let eq = ux1.eqNode(&nm.mkNode(Kind::ADD, (&c, nm.mkNode(Kind::MULT, (&ten, &ux)))));
            let leadingZeroPos = nm.mkNode(
                Kind::AND,
                &[x.eqNode(&zero), nm.mkNode(Kind::GT, (&leni, &one))],
            );
            let cb = nm.mkNode(
                Kind::AND,
                &[
                    nm.mkNode(
                        Kind::GEQ,
                        (&c, nm.mkNode(Kind::ITE, (&leadingZeroPos, &one, &zero))),
                    ),
                    nm.mkNode(Kind::LT, (&c, &ten)),
                ],
            );

            let ux1lem = nm.mkNode(Kind::GEQ, (&n, &ux1));

            let mut disj: Vec<Node> = Vec::new();
            disj.push(g1.notNode());
            disj.push(g2.notNode());
            disj.push(nm.mkNode(Kind::AND, (&eq, &cb, &ux1lem)));
            lem = nm.mkNode(Kind::OR, &disj);
            lem = utils::mkForallInternal(&nm, &xbv, &lem);
            conc.push(lem);

            let nonneg = nm.mkNode(Kind::GEQ, (&n, &zero));

            let emp = Word::mkEmptyWord(&t.getType(None));
            lem = nm.mkNode(
                Kind::ITE,
                (&nonneg, nm.mkNode(Kind::AND, &conc), itost.eqNode(&emp)),
            );
            asserts.push(lem);
            // assert:
            // IF n>=0
            // THEN:
            //   len( itost ) >= 1 ^
            //   n = U( len( itost ) ) ^ U( 0 ) = 0 ^
            //   forall x. (x>=0 ^ x < str.len(itost)) =>
            //     U( x+1 ) = (str.code( str.at(itost, x) )-48) + 10*U( x ) ^
            //     ite( x=0 AND str.len(itost)>1, 49, 48 ) <=
            //       str.code( str.at(itost, x) ) < 58 ^
            //     n >= U(x + 1)
            // ELSE
            //   itost = ""
            // thus:
            //   int.to.str( n ) = itost
            //
            // Note: The conjunct `n >= U(x + 1)` is not needed for correctness but is
            // just an optimization.

            // The function U is an accumulator, where U( x ) for x>0 is the value of
            // str.to.int( str.substr( int.to.str( n ), 0, x ) ). For example, for
            // n=345, we have that U(1), U(2), U(3) = 3, 34, 345.
            // Above, we use str.code to map characters to their integer value, where
            // note that str.code( "0" ) = 48. Further notice that
            //   ite( x=0 AND str.len(itost)>1, 49, 48 )
            // enforces that int.to.str( n ) has no leading zeroes.
            retNode = itost;
        } else if t.getKind() == Kind::STRING_STOI {
            let s = Node::from(&t[0]);
            let stoit = sc.mkTypedSkolemCached_single(
                &nm.integerType(),
                t,
                StringSkolemId::SK_PURIFY,
                "stoit",
            );
            let lens = nm.mkNode(Kind::STRING_LENGTH, &s);

            let mut conc1: Vec<Node> = Vec::new();
            let mut lem = stoit.eqNode(&negOne);
            conc1.push(lem);

            let emp = Word::mkEmptyWord(&s.getType(None));
            let sEmpty = s.eqNode(&emp);
            let k = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_STOI_NON_DIGIT,
                Some(&Node::from(&t[0])),
                None,
                None,
            );
            let kc1 = nm.mkNode(Kind::GEQ, (&k, &zero));
            let kc2 = nm.mkNode(Kind::LT, (&k, &lens));
            // the code point of "0", "1" ... is 48, 49 ....
            let c0 = nm.mkConstInt(&Rational::from(48));
            let codeSk = nm.mkNode(Kind::SUB, (Self::mkCodePointAtIndex(&s, &k), &c0));
            let ten = nm.mkConstInt(&Rational::from(10));
            let kc3 = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::LT, (&codeSk, &zero)),
                    nm.mkNode(Kind::GEQ, (&codeSk, &ten)),
                ],
            );
            conc1.push(nm.mkNode(
                Kind::OR,
                (&sEmpty, nm.mkNode(Kind::AND, (&kc1, &kc2, &kc3))),
            ));

            let mut conc2: Vec<Node> = Vec::new();
            let u = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_STOI_RESULT,
                Some(&Node::from(&t[0])),
                None,
                None,
            );

            lem = stoit.eqNode(&nm.mkNode(Kind::APPLY_UF, (&u, &lens)));
            conc2.push(lem);

            lem = zero.eqNode(&nm.mkNode(Kind::APPLY_UF, (&u, &zero)));
            conc2.push(lem);

            lem = nm.mkNode(Kind::GT, (&lens, &zero));
            conc2.push(lem);

            let x = SkolemCache::mkIndexVar(&nm, t);
            let xbv = nm.mkNode(Kind::BOUND_VAR_LIST, &x);
            let g1 = nm.mkNode(Kind::GEQ, (&x, &zero));
            let g2 = nm.mkNode(Kind::LT, (&x, &lens));
            let ux = nm.mkNode(Kind::APPLY_UF, (&u, &x));
            let ux1 = nm.mkNode(Kind::APPLY_UF, (&u, nm.mkNode(Kind::ADD, (&x, &one))));
            let c = nm.mkNode(Kind::SUB, (Self::mkCodePointAtIndex(&s, &x), &c0));

            let eq = ux1.eqNode(&nm.mkNode(Kind::ADD, (&c, nm.mkNode(Kind::MULT, (&ten, &ux)))));
            let cb = nm.mkNode(
                Kind::AND,
                &[
                    nm.mkNode(Kind::GEQ, (&c, &zero)),
                    nm.mkNode(Kind::LT, (&c, &ten)),
                ],
            );

            let ux1lem = nm.mkNode(Kind::GEQ, (&stoit, &ux1));

            let mut disj: Vec<Node> = Vec::new();
            disj.push(g1.notNode());
            disj.push(g2.notNode());
            disj.push(nm.mkNode(Kind::AND, (&eq, &cb, &ux1lem)));
            lem = nm.mkNode(Kind::OR, &disj);
            lem = utils::mkForallInternal(&nm, &xbv, &lem);
            conc2.push(lem);

            let sneg = nm.mkNode(Kind::LT, (&stoit, &zero));
            lem = nm.mkNode(
                Kind::ITE,
                (
                    &sneg,
                    nm.mkNode(Kind::AND, &conc1),
                    nm.mkNode(Kind::AND, &conc2),
                ),
            );
            asserts.push(lem);

            // assert:
            // IF stoit < 0
            // THEN:
            //   stoit = -1 ^
            //   ( s = "" OR
            //     ( k>=0 ^ k<len( s ) ^ ( str.code( str.at(s, k) ) < 48 OR
            //                             str.code( str.at(s, k) ) >= 58 )))
            // ELSE:
            //   stoit = U( len( s ) ) ^ U( 0 ) = 0 ^
            //   str.len( s ) > 0 ^
            //   forall x. (x>=0 ^ x < str.len(s)) =>
            //     U( x+1 ) = ( str.code( str.at(s, x) ) - 48 ) + 10*U( x ) ^
            //     48 <= str.code( str.at(s, x) ) < 58 ^
            //     stoit >= U( x+1 )
            // Thus, str.to.int( s ) = stoit
            //
            // Note: The conjunct `stoit >= U( x+1 )` is not needed for correctness but
            // is just an optimization.

            retNode = stoit;
        } else if t.getKind() == Kind::SEQ_NTH {
            // processing term:  str.nth( s, n)
            // similar to substr.
            let s = Node::from(&t[0]);
            let n = Node::from(&t[1]);
            let skt = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "sst");
            let t12 = nm.mkNode(Kind::ADD, (&n, &one));
            let lt0 = nm.mkNode(Kind::STRING_LENGTH, &s);
            // start point is greater than or equal zero
            let c1 = nm.mkNode(Kind::GEQ, (&n, &zero));
            // start point is less than end of string
            let c2 = nm.mkNode(Kind::GT, (&lt0, &n));
            // check whether this application of seq.nth is defined.
            let cond = nm.mkNode(Kind::AND, (&c1, &c2));

            // nodes for the case where `seq.nth` is defined.
            let sk1 = sc.mkSkolemCached(&s, &n, StringSkolemId::SK_PREFIX, "sspre");
            let sk2 = sc.mkSkolemCached(&s, &t12, StringSkolemId::SK_SUFFIX_REM, "sssufr");
            let unit = utils::mkUnit(&s.getType(None), &skt);
            let b11 = s.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&sk1, &unit, &sk2)));
            // length of first skolem is second argument
            let b12 = nm.mkNode(Kind::STRING_LENGTH, &sk1).eqNode(&n);
            let lsk2 = nm.mkNode(Kind::STRING_LENGTH, &sk2);
            let b13 = nm.mkNode(Kind::EQUAL, (&lsk2, nm.mkNode(Kind::SUB, (&lt0, &t12))));
            let mut bchildren: Vec<Node> = vec![b11, b12, b13];
            if s.getType(None).isString() {
                let crange = utils::mkCodeRange(&skt, alphaCard as u32);
                bchildren.push(crange);
            }
            let b1 = nm.mkNode(Kind::AND, &bchildren);

            // the lemma for `seq.nth`
            let lemma = nm.mkNode(Kind::IMPLIES, (&cond, &b1));

            // assert:
            // n >=0 AND n < len( s )
            // IMPLIES: s = sk1 ++ unit(skt) ++ sk2 AND
            //          len( sk1 ) = n AND
            //          len( sk2 ) = len( s )- (n+1)
            // We also ensure skt is a valid code point if s is of type String
            asserts.push(lemma);
            retNode = skt;
        } else if t.getKind() == Kind::STRING_REPLACE {
            // processing term: replace( x, y, z )
            let x = Node::from(&t[0]);
            let y = Node::from(&t[1]);
            let z = Node::from(&t[2]);
            let tn = t[0].getType(None);
            let rp1 = sc.mkSkolemCached(&x, &y, StringSkolemId::SK_FIRST_CTN_PRE, "rfcpre");
            let rp2 = sc.mkSkolemCached(&x, &y, StringSkolemId::SK_FIRST_CTN_POST, "rfcpost");
            let rpw = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "rpw");

            // y = ""
            let emp = Word::mkEmptyWord(&tn);
            let cond1 = y.eqNode(&emp);
            // rpw = str.++( z, x )
            let c1 = rpw.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&z, &x)));

            // contains( x, y )
            let cond2 = nm.mkNode(Kind::STRING_CONTAINS, (&x, &y));
            // x = str.++( rp1, y, rp2 )
            let c21 = x.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&rp1, &y, &rp2)));
            // rpw = str.++( rp1, z, rp2 )
            let c22 = rpw.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&rp1, &z, &rp2)));
            // ~contains( str.++( rp1, substr( y, 0, len(y)-1 ) ), y )
            let c23 = nm
                .mkNode(
                    Kind::STRING_CONTAINS,
                    (
                        nm.mkNode(
                            Kind::STRING_CONCAT,
                            (
                                &rp1,
                                nm.mkNode(
                                    Kind::STRING_SUBSTR,
                                    (
                                        &y,
                                        &zero,
                                        nm.mkNode(
                                            Kind::SUB,
                                            (nm.mkNode(Kind::STRING_LENGTH, &y), &one),
                                        ),
                                    ),
                                ),
                            ),
                        ),
                        &y,
                    ),
                )
                .negate();

            // assert:
            //   IF    y=""
            //   THEN: rpw = str.++( z, x )
            //   ELIF: contains( x, y )
            //   THEN: x = str.++( rp1, y, rp2 ) ^
            //         rpw = str.++( rp1, z, rp2 ) ^
            //         ~contains( str.++( rp1, substr( y, 0, len(y)-1 ) ), y ),
            //   ELSE: rpw = x
            // for fresh rp1, rp2, rpw
            let rr = nm.mkNode(
                Kind::ITE,
                (
                    &cond1,
                    &c1,
                    nm.mkNode(
                        Kind::ITE,
                        (
                            &cond2,
                            nm.mkNode(Kind::AND, (&c21, &c22, &c23)),
                            rpw.eqNode(&x),
                        ),
                    ),
                ),
            );
            asserts.push(rr);

            // Thus, replace( x, y, z ) = rpw.
            retNode = rpw;
        } else if t.getKind() == Kind::STRING_REPLACE_ALL {
            // processing term: replaceall( x, y, z )
            let x = Node::from(&t[0]);
            let y = Node::from(&t[1]);
            let z = Node::from(&t[2]);
            let rpaw = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "rpaw");

            let numOcc = sc.mkSkolemFun(&nm, SkolemId::STRINGS_NUM_OCCUR, Some(&x), Some(&y), None);
            let us = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_REPLACE_ALL_RESULT,
                Some(&x),
                Some(&y),
                Some(&z),
            );
            let uf = sc.mkSkolemFun(&nm, SkolemId::STRINGS_OCCUR_INDEX, Some(&x), Some(&y), None);

            let ufno = nm.mkNode(Kind::APPLY_UF, (&uf, &numOcc));
            let usno = nm.mkNode(Kind::APPLY_UF, (&us, &numOcc));
            let rem = nm.mkNode(
                Kind::STRING_SUBSTR,
                (&x, &ufno, nm.mkNode(Kind::STRING_LENGTH, &x)),
            );

            let mut lem: Vec<Node> = Vec::new();
            lem.push(nm.mkNode(Kind::GEQ, (&numOcc, &zero)));
            lem.push(rpaw.eqNode(&nm.mkNode(Kind::APPLY_UF, (&us, &zero))));
            lem.push(usno.eqNode(&rem));
            lem.push(nm.mkNode(Kind::APPLY_UF, (&uf, &zero)).eqNode(&zero));
            lem.push(
                nm.mkNode(Kind::STRING_INDEXOF, (&x, &y, &ufno))
                    .eqNode(&negOne),
            );

            let i = SkolemCache::mkIndexVar(&nm, t);
            let bvli = nm.mkNode(Kind::BOUND_VAR_LIST, &i);
            let ufi = nm.mkNode(Kind::APPLY_UF, (&uf, &i));
            let ufip1 = nm.mkNode(Kind::APPLY_UF, (&uf, nm.mkNode(Kind::ADD, (&i, &one))));
            let ii = nm.mkNode(Kind::STRING_INDEXOF, (&x, &y, &ufi));
            let cc = nm.mkNode(
                Kind::STRING_CONCAT,
                &[
                    nm.mkNode(
                        Kind::STRING_SUBSTR,
                        (&x, &ufi, nm.mkNode(Kind::SUB, (&ii, &ufi))),
                    ),
                    z.clone(),
                    nm.mkNode(Kind::APPLY_UF, (&us, nm.mkNode(Kind::ADD, (&i, &one)))),
                ],
            );

            let mut flem: Vec<Node> = Vec::new();
            flem.push(ii.eqNode(&negOne).negate());
            flem.push(nm.mkNode(Kind::APPLY_UF, (&us, &i)).eqNode(&cc));
            flem.push(
                ufip1.eqNode(&nm.mkNode(Kind::ADD, (&ii, nm.mkNode(Kind::STRING_LENGTH, &y)))),
            );

            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&i, &zero)).notNode(),
                    nm.mkNode(Kind::LT, (&i, &numOcc)).notNode(),
                    nm.mkNode(Kind::AND, &flem),
                ],
            );
            let q = utils::mkForallInternal(&nm, &bvli, &body);
            lem.push(q);

            // assert:
            //   IF y=""
            //   THEN: rpaw = x
            //   ELSE:
            //     numOcc >= 0 ^
            //     rpaw = Us(0) ^ Us(numOcc) = substr(x, Uf(numOcc), len(x)) ^
            //     Uf(0) = 0 ^ indexof( x, y, Uf(numOcc) ) = -1 ^
            //     forall i. 0 <= i < numOcc =>
            //        ii != -1 ^
            //        Us( i ) = str.substr( x, Uf(i), ii - Uf(i) ) ++ z ++ Us(i+1) ^
            //        Uf( i+1 ) = ii + len(y)
            //        where ii == indexof( x, y, Uf(i) )

            // Conceptually, numOcc is the number of occurrences of y in x, Uf( i ) is
            // the index to begin searching in x for y after the i^th occurrence of y in
            // x, and Us( i ) is the result of processing the remainder after processing
            // the i^th occurrence of y in x.
            let emp = Word::mkEmptyWord(&t.getType(None));
            let assert = nm.mkNode(
                Kind::ITE,
                (y.eqNode(&emp), rpaw.eqNode(&x), nm.mkNode(Kind::AND, &lem)),
            );
            asserts.push(assert);

            // Thus, replaceall( x, y, z ) = rpaw
            retNode = rpaw;
        } else if t.getKind() == Kind::STRING_REPLACE_RE {
            // processing term: replace_re( x, y, z )
            let x = Node::from(&t[0]);
            let y = Node::from(&t[1]);
            let z = Node::from(&t[2]);
            let k = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "k");

            // indexof_re(x, y, 0)
            let idx = nm.mkNode(Kind::STRING_INDEXOF_RE, (&x, &y, &zero));

            // in_re("", y)
            let matchesEmpty = nm.mkNode(
                Kind::STRING_IN_REGEXP,
                (nm.mkConst(&CvcString::new_str("", None)), &y),
            );
            // k = z ++ x
            let res1 = k.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&z, &x)));

            let k1 = sc.mkSkolemCached(&x, &y, StringSkolemId::RE_FIRST_MATCH_PRE, "kmatch_pre");
            let k2 = sc.mkSkolemCached(&x, &y, StringSkolemId::RE_FIRST_MATCH, "kmatch");
            let k3 = sc.mkSkolemCached(&x, &y, StringSkolemId::RE_FIRST_MATCH_POST, "kmatch_post");
            let k2Len = nm.mkNode(Kind::STRING_LENGTH, &k2);
            // x = k1 ++ k2 ++ k3
            let split = x.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&k1, &k2, &k3)));
            // len(k1) = indexof_re(x, y, 0)
            let k1Len = nm.mkNode(Kind::STRING_LENGTH, &k1).eqNode(&idx);
            let l = SkolemCache::mkLengthVar(&nm, t);
            let bvll = nm.mkNode(Kind::BOUND_VAR_LIST, &l);
            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&l, &zero)).notNode(),
                    nm.mkNode(Kind::LT, (&l, &k2Len)).notNode(),
                    nm.mkNode(
                        Kind::STRING_IN_REGEXP,
                        (nm.mkNode(Kind::STRING_SUBSTR, (&k2, &zero, &l)), &y),
                    )
                    .negate(),
                ],
            );
            // forall l. 0 <= l < len(k2) => ~in_re(substr(k2, 0, l), r)
            let shortestMatch = utils::mkForallInternal(&nm, &bvll, &body);
            // in_re(k2, y)
            let r#match = nm.mkNode(Kind::STRING_IN_REGEXP, (&k2, &y));
            // k = k1 ++ z ++ k3
            let res = k.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&k1, &z, &k3)));

            // IF: in_re("", y)
            // THEN: k = z ++ x
            // ELSE:
            //   IF: indexof_re(x, y, 0) = -1
            //   THEN: k = x
            //   ELSE:
            //     x = k1 ++ k2 ++ k3 ^
            //     len(k1) = indexof_re(x, y, 0) ^
            //     (forall l. 0 <= l < len(k2) => ~in_re(substr(k2, 0, l), r)) ^
            //     in_re(k2, y) ^
            //     k = k1 ++ z ++ k3
            asserts.push(nm.mkNode(
                Kind::ITE,
                (
                    &matchesEmpty,
                    &res1,
                    nm.mkNode(
                        Kind::ITE,
                        (
                            idx.eqNode(&negOne),
                            k.eqNode(&x),
                            nm.mkNode(Kind::AND, &[split, k1Len, shortestMatch, r#match, res]),
                        ),
                    ),
                ),
            ));
            retNode = k;
        } else if t.getKind() == Kind::STRING_REPLACE_RE_ALL {
            let x = Node::from(&t[0]);
            let y = Node::from(&t[1]);
            let z = Node::from(&t[2]);
            let k = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "k");

            let numOcc = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_NUM_OCCUR_RE,
                Some(&x),
                Some(&y),
                None,
            );
            let us = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_REPLACE_RE_ALL_RESULT,
                Some(&x),
                Some(&y),
                Some(&z),
            );
            let uf = sc.mkSkolemFun(
                &nm,
                SkolemId::STRINGS_OCCUR_INDEX_RE,
                Some(&x),
                Some(&y),
                None,
            );

            let emp = Word::mkEmptyWord(&t.getType(None));

            let yp = nm.mkNode(
                Kind::REGEXP_DIFF,
                (&y, nm.mkNode(Kind::STRING_TO_REGEXP, &emp)),
            );
            // indexof_re(x, y', 0) = -1
            let noMatch = nm
                .mkNode(Kind::STRING_INDEXOF_RE, (&x, &yp, &zero))
                .eqNode(&negOne);

            let ufno = nm.mkNode(Kind::APPLY_UF, (&uf, &numOcc));
            let usno = nm.mkNode(Kind::APPLY_UF, (&us, &numOcc));
            let rem = nm.mkNode(
                Kind::STRING_SUBSTR,
                (&x, &ufno, nm.mkNode(Kind::STRING_LENGTH, &x)),
            );

            let mut lemmas: Vec<Node> = Vec::new();
            // numOcc > 0
            lemmas.push(nm.mkNode(Kind::GT, (&numOcc, &zero)));
            // k = Us(0)
            lemmas.push(k.eqNode(&nm.mkNode(Kind::APPLY_UF, (&us, &zero))));
            // Us(numOcc) = substr(x, Uf(numOcc))
            lemmas.push(usno.eqNode(&rem));
            // Uf(0) = 0
            lemmas.push(nm.mkNode(Kind::APPLY_UF, (&uf, &zero)).eqNode(&zero));
            // indexof_re(substr(x, Uf(numOcc)), y', 0) = -1
            lemmas.push(
                nm.mkNode(Kind::STRING_INDEXOF_RE, (&rem, &yp, &zero))
                    .eqNode(&negOne),
            );

            let i = SkolemCache::mkIndexVar(&nm, t);
            let bvli = nm.mkNode(Kind::BOUND_VAR_LIST, &i);
            let ip1 = nm.mkNode(Kind::ADD, (&i, &one));
            let ufi = nm.mkNode(Kind::APPLY_UF, (&uf, &i));
            let ufip1 = nm.mkNode(Kind::APPLY_UF, (&uf, &ip1));
            let ii = nm.mkNode(Kind::STRING_INDEXOF_RE, (&x, &yp, &ufi));
            let ulip1 = nm.mkNode(Kind::SUB, (&ufip1, &ii));

            let mut flem: Vec<Node> = Vec::new();
            // Ul(i + 1) > 0
            flem.push(nm.mkNode(Kind::GT, (&ulip1, &zero)));
            // in_re(substr(x, ii, Ul(i + 1)), y')
            flem.push(nm.mkNode(
                Kind::STRING_IN_REGEXP,
                (nm.mkNode(Kind::STRING_SUBSTR, (&x, &ii, &ulip1)), &yp),
            ));
            let l = SkolemCache::mkLengthVar(&nm, t);
            let bvll = nm.mkNode(Kind::BOUND_VAR_LIST, &l);
            let shortestMatchBody = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GT, (&l, &zero)).notNode(),
                    nm.mkNode(Kind::LT, (&l, &ulip1)).notNode(),
                    nm.mkNode(
                        Kind::STRING_IN_REGEXP,
                        (nm.mkNode(Kind::STRING_SUBSTR, (&x, &ii, &l)), &y),
                    )
                    .negate(),
                ],
            );
            // forall l. 0 < l < Ul(i + 1) =>
            //   ~in_re(substr(x, Uf(i + 1) - Ul(i + 1), l), y')
            flem.push(utils::mkForallInternal(&nm, &bvll, &shortestMatchBody));
            let pfxMatch = nm.mkNode(
                Kind::STRING_SUBSTR,
                (&x, &ufi, nm.mkNode(Kind::SUB, (&ii, &ufi))),
            );
            // Us(i) = substr(x, Uf(i), ii - Uf(i)) ++ z ++ Us(i + 1)
            flem.push(nm.mkNode(Kind::APPLY_UF, (&us, &i)).eqNode(&nm.mkNode(
                Kind::STRING_CONCAT,
                (&pfxMatch, &z, nm.mkNode(Kind::APPLY_UF, (&us, &ip1))),
            )));
            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&i, &zero)).notNode(),
                    nm.mkNode(Kind::LT, (&i, &numOcc)).notNode(),
                    nm.mkNode(Kind::AND, &flem),
                ],
            );
            let forall = utils::mkForallInternal(&nm, &bvli, &body);
            lemmas.push(forall);

            // IF indexof(x, y', 0) = -1
            // THEN: k = x
            // ELSE:
            //   numOcc > 0 ^
            //   k = Us(0) ^ Us(numOcc) = substr(x, Uf(numOcc)) ^
            //   Uf(0) = 0 ^ indexof_re(substr(x, Uf(numOcc)), y', 0) = -1 ^
            //   forall i. 0 <= i < nummOcc =>
            //     Ul(i + 1) > 0 ^
            //     in_re(substr(x, ii, Ul(i + 1)), y') ^
            //     forall l. 0 < l < Ul(i + 1) =>
            //       ~in_re(substr(x, ii, l), y')
            //     Us(i) = substr(x, Uf(i), ii - Uf(i)) ++ z ++ Us(i + 1)
            // where ii = indexof_re(x, yp, Uf(i)), Ul(i + 1) = Uf(i + 1) - ii,
            // and y' = re.diff(y, "").
            //
            // Conceptually, y' is the regex y but excluding the empty string (because
            // we do not want to match empty strings), numOcc is the number of shortest
            // matches of y' in x, Uf(i) is the end position of the i-th match, Ul(i)
            // is the length of the i^th match, and Us(i) is the result of processing
            // the remainder after processing the i^th occurrence of y in x.
            //
            // Visualization of Uf(i) and Ul(i):
            //
            // x = |------------| match 1 |-----------| match 2   |---|
            //     |                      |                       |
            //     Uf(0)                  Uf(1)                   Uf(2)
            //
            //                  |---------|           |-----------|
            //                    Ul(1)                 Ul(2)
            asserts.push(nm.mkNode(
                Kind::ITE,
                (&noMatch, k.eqNode(&x), nm.mkNode(Kind::AND, &lemmas)),
            ));
            retNode = k;
        } else if t.getKind() == Kind::STRING_TO_LOWER || t.getKind() == Kind::STRING_TO_UPPER {
            let x = Node::from(&t[0]);
            let r = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "r");

            let lenx = nm.mkNode(Kind::STRING_LENGTH, &x);
            let lenr = nm.mkNode(Kind::STRING_LENGTH, &r);
            let eqLenA = lenx.eqNode(&lenr);

            let i = SkolemCache::mkIndexVar(&nm, t);
            let bvi = nm.mkNode(Kind::BOUND_VAR_LIST, &i);

            let ci = Self::mkCodePointAtIndex(&x, &i);
            let ri = Self::mkCodePointAtIndex(&r, &i);

            let lb = nm.mkConstInt(&Rational::from(if t.getKind() == Kind::STRING_TO_UPPER {
                97
            } else {
                65
            }));
            let ub = nm.mkConstInt(&Rational::from(if t.getKind() == Kind::STRING_TO_UPPER {
                122
            } else {
                90
            }));
            let offset = nm.mkConstInt(&Rational::from(if t.getKind() == Kind::STRING_TO_UPPER {
                -32
            } else {
                32
            }));

            let res = nm.mkNode(
                Kind::ITE,
                (
                    nm.mkNode(
                        Kind::AND,
                        &[
                            nm.mkNode(Kind::LEQ, (&lb, &ci)),
                            nm.mkNode(Kind::LEQ, (&ci, &ub)),
                        ],
                    ),
                    nm.mkNode(Kind::ADD, (&ci, &offset)),
                    &ci,
                ),
            );

            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&i, &zero)).notNode(),
                    nm.mkNode(Kind::LT, (&i, &lenr)).notNode(),
                    ri.eqNode(&res),
                ],
            );
            let rangeA = utils::mkForallInternal(&nm, &bvi, &body);

            // upper 65 ... 90
            // lower 97 ... 122
            // assert:
            //   len(r) = len(x) ^
            //   forall i. 0 <= i < len(r) =>
            //     str.code( str.substr(r,i,1) ) = ite( 97 <= ci <= 122, ci-32, ci)
            // where ci = str.code( str.substr(x,i,1) )
            let assert = nm.mkNode(Kind::AND, (&eqLenA, &rangeA));
            asserts.push(assert);

            // Thus, toLower( x ) = r
            retNode = r;
        } else if t.getKind() == Kind::STRING_REV {
            let x = Node::from(&t[0]);
            let r = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "r");

            let lenx = nm.mkNode(Kind::STRING_LENGTH, &x);
            let lenr = nm.mkNode(Kind::STRING_LENGTH, &r);
            let eqLenA = lenx.eqNode(&lenr);

            let i = SkolemCache::mkIndexVar(&nm, t);
            let bvi = nm.mkNode(Kind::BOUND_VAR_LIST, &i);

            let revi = nm.mkNode(
                Kind::SUB,
                &[
                    nm.mkNode(Kind::STRING_LENGTH, &x),
                    nm.mkNode(Kind::ADD, (&i, &one)),
                ],
            );
            let ssr = nm.mkNode(Kind::STRING_SUBSTR, (&r, &i, &one));
            let ssx = nm.mkNode(Kind::STRING_SUBSTR, (&x, &revi, &one));

            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&i, &zero)).notNode(),
                    nm.mkNode(Kind::LT, (&i, &lenr)).notNode(),
                    ssr.eqNode(&ssx),
                ],
            );
            let rangeA = utils::mkForallInternal(&nm, &bvi, &body);
            // assert:
            //   len(r) = len(x) ^
            //   forall i. 0 <= i < len(r) =>
            //     substr(r,i,1) = substr(x,len(x)-(i+1),1)
            let assert = nm.mkNode(Kind::AND, (&eqLenA, &rangeA));
            asserts.push(assert);

            // Thus, (str.rev x) = r
            retNode = r;
        } else if t.getKind() == Kind::STRING_CONTAINS {
            let x = Node::from(&t[0]);
            let s = Node::from(&t[1]);
            // negative contains reduces to existential
            let lenx = nm.mkNode(Kind::STRING_LENGTH, &x);
            let lens = nm.mkNode(Kind::STRING_LENGTH, &s);
            let b1 = SkolemCache::mkIndexVar(&nm, t);
            let b1v = nm.mkNode(Kind::BOUND_VAR_LIST, &b1);
            let body = nm.mkNode(
                Kind::OR,
                &[
                    nm.mkNode(Kind::GEQ, (&b1, &zero)).notNode(),
                    nm.mkNode(Kind::LEQ, (&b1, nm.mkNode(Kind::SUB, (&lenx, &lens))))
                        .notNode(),
                    nm.mkNode(
                        Kind::EQUAL,
                        (nm.mkNode(Kind::STRING_SUBSTR, (&x, &b1, &lens)), &s),
                    )
                    .notNode(),
                ],
            );
            let k = sc.mkTypedSkolemCached_single(
                &nm.booleanType(),
                t,
                StringSkolemId::SK_PURIFY,
                "ctn",
            );
            let actn = utils::mkForallInternal(&nm, &b1v, &body).negate();
            asserts.push(k.eqNode(&actn));
            retNode = k;
        } else if t.getKind() == Kind::STRING_LEQ {
            let ltp = sc.mkTypedSkolemCached_single(
                &nm.booleanType(),
                t,
                StringSkolemId::SK_PURIFY,
                "ltp",
            );
            let k = SkolemCache::mkIndexVar(&nm, t);

            let mut disj: Vec<Node> = Vec::new();
            disj.push(nm.mkNode(Kind::GEQ, (&k, &zero)).notNode());
            let mut substr: [Node; 2] = [Node::null(), Node::null()];
            let mut code: [Node; 2] = [Node::null(), Node::null()];
            for r in 0..2 {
                let ta = Node::from(&t[r]);
                substr[r] = nm.mkNode(Kind::STRING_SUBSTR, (&ta, &zero, &k));
                code[r] = nm.mkNode(
                    Kind::STRING_TO_CODE,
                    nm.mkNode(Kind::STRING_SUBSTR, (&ta, &k, &one)),
                );
                disj.push(
                    nm.mkNode(Kind::LEQ, (&k, nm.mkNode(Kind::STRING_LENGTH, &ta)))
                        .notNode(),
                );
            }
            disj.push(substr[0].eqNode(&substr[1]).notNode());
            let mut ite_ch: Vec<Node> = Vec::new();
            ite_ch.push(ltp.clone());
            for r in 0..2 {
                ite_ch.push(nm.mkNode(Kind::GEQ, (&code[r], &code[1 - r])));
            }
            disj.push(nm.mkNode(Kind::ITE, &ite_ch));

            // Use disjNode to ensure deterministic node ID assignments
            let disjNode = nm.mkNode(Kind::OR, &disj);
            let conjn =
                utils::mkForallInternal(&nm, &nm.mkNode(Kind::BOUND_VAR_LIST, &k), &disjNode)
                    .negate();
            // Intuitively, the reduction says either x and y are equal, or they have
            // some (maximal) common prefix after which their characters at position k
            // are distinct, and the comparison of their code matches the return value
            // of the overall term.
            // Notice the below reduction relies on the semantics of str.code being -1
            // for the empty string. In particular, say x = "a" and y = "ab", then the
            // reduction below is satisfied for k = 1, since
            //   str.code(substr( "a", 1, 1 )) = str.code( "" ) = -1 <
            //   str.code(substr( "ab", 1, 1 )) = str.code( "b" ) = 66

            // assert:
            //  IF x=y
            //  THEN: ltp
            //  ELSE: exists k.
            //        k >= 0 AND k <= len( x ) AND k <= len( y ) AND
            //        substr( x, 0, k ) = substr( y, 0, k ) AND
            //        IF    ltp
            //        THEN: str.code(substr( x, k, 1 )) < str.code(substr( y, k, 1 ))
            //        ELSE: str.code(substr( x, k, 1 )) > str.code(substr( y, k, 1 ))
            let assert = nm.mkNode(Kind::ITE, (t[0].eqNode(&t[1]), &ltp, &conjn));
            asserts.push(assert);

            // Thus, str.<=( x, y ) = ltp
            retNode = ltp;
        }
        retNode
    }

    /// Calls the above method for the skolem cache owned by this class, and
    /// records statistics.
    pub fn simplify(&self, t: &Node, asserts: &mut Vec<Node>) -> Node {
        // call the static reduce routine
        let alphaCard = self.base.options().borrow().strings().stringsAlphaCard;
        let retNode = Self::reduce(t, asserts, &self.d_sc, alphaCard as usize);
        if *t != retNode
            && let Some(d_statReductions) = &self.d_statReductions
        {
            d_statReductions.add(t.getKind());
        }
        retNode
    }

    /// Makes the term returning the code point of string x at point i.
    fn mkCodePointAtIndex(x: &Node, i: &Node) -> Node {
        // If x is a string, we use (STRING_TO_CODE, (STRING_SUBSTR, x, i, 1)).
        // It is possible to have an extension where (STRING_NTH x i) is generated
        // here for a new STRING_NTH kind, if there was a native way of handling nth
        // for strings, but this is not explored here.
        let nm = x.getNodeManager();
        if x.getType(None).isString() {
            let one = nm.mkConstInt(&Rational::from(1));
            return nm.mkNode(
                Kind::STRING_TO_CODE,
                nm.mkNode(Kind::STRING_SUBSTR, &[x.clone(), i.clone(), one]),
            );
        }
        nm.mkNode(Kind::SEQ_NTH, (x, i))
    }
}
