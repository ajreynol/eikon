//! Port of test/unit/theory/regexp_operation_black.cpp, and checks of
//! RegExpEntail against the languages of small regular expressions, which
//! have no upstream counterpart.
//!
//! cvc5's tests rewrite what they compare. Strings have no rewriter here yet,
//! so the two terms that rewriting changes (`_sc_` and `_s_s_`) are given as
//! cvc5 rewrites them.

use std::collections::BTreeSet;

use eikon::theory::strings::regexp_entail::RegExpEntail;
use eikon::{Kind, Node, NodeManager, Rational, String, TNode};

fn includes(r1: &Node, r2: &Node) {
    assert!(
        RegExpEntail::regExpIncludes(r1, r2),
        "{} includes {}",
        r1.toString(),
        r2.toString()
    );
}

fn doesNotInclude(r1: &Node, r2: &Node) {
    assert!(
        !RegExpEntail::regExpIncludes(r1, r2),
        "{} does not include {}",
        r1.toString(),
        r2.toString()
    );
}

fn string(nm: &NodeManager, s: &str) -> Node {
    nm.mkConst(&String::new_str(s, None))
}

fn lit(nm: &NodeManager, s: &str) -> Node {
    nm.mkNode(Kind::STRING_TO_REGEXP, string(nm, s))
}

fn concat(nm: &NodeManager, rs: &[&Node]) -> Node {
    let rs: Vec<Node> = rs.iter().map(|&r| r.clone()).collect();
    nm.mkNode(Kind::REGEXP_CONCAT, &rs)
}

#[test]
fn basic() {
    let nm = NodeManager::new();
    let sigma = nm.mkNode(Kind::REGEXP_ALLCHAR, ());
    let sigmaStar = nm.mkNode(Kind::REGEXP_STAR, &sigma);
    let a = lit(&nm, "a");
    let c = lit(&nm, "c");
    let abc = lit(&nm, "abc");
    let sigma3 = concat(&nm, &[&sigma, &sigma, &sigma]);
    let asc = concat(&nm, &[&a, &sigma, &c]);
    let asw = concat(&nm, &[&a, &sigma, &sigmaStar]);

    includes(&sigma3, &abc);
    doesNotInclude(&abc, &sigma3);

    includes(&sigma3, &asc);
    doesNotInclude(&asc, &sigma3);

    includes(&asc, &abc);
    doesNotInclude(&abc, &asc);

    includes(&asw, &asc);
    doesNotInclude(&asc, &asw);
}

#[test]
fn star_wildcards() {
    let nm = NodeManager::new();
    let sigma = nm.mkNode(Kind::REGEXP_ALLCHAR, ());
    let sigmaStar = nm.mkNode(Kind::REGEXP_STAR, &sigma);
    let a = lit(&nm, "a");
    let c = lit(&nm, "c");
    let abc = lit(&nm, "abc");

    let _abc_ = concat(&nm, &[&sigmaStar, &abc, &sigmaStar]);
    let _asc_ = concat(&nm, &[&sigmaStar, &a, &sigma, &c, &sigmaStar]);
    let _sc_ = concat(&nm, &[&sigma, &sigmaStar, &c, &sigmaStar]);
    let _as_ = concat(&nm, &[&sigmaStar, &a, &sigma, &sigmaStar]);
    let _assc_ = concat(&nm, &[&sigmaStar, &a, &sigma, &sigma, &c, &sigmaStar]);
    let _csa_ = concat(&nm, &[&sigmaStar, &c, &sigma, &a, &sigmaStar]);
    let _c_a_ = concat(&nm, &[&sigmaStar, &c, &sigmaStar, &a, &sigmaStar]);
    let _s_s_ = concat(&nm, &[&sigma, &sigma, &sigmaStar]);
    let _a_abc_ = concat(&nm, &[&sigmaStar, &a, &sigmaStar, &abc, &sigmaStar]);

    includes(&_asc_, &_abc_);
    doesNotInclude(&_abc_, &_asc_);
    doesNotInclude(&_csa_, &_abc_);
    doesNotInclude(&_assc_, &_asc_);
    doesNotInclude(&_asc_, &_assc_);
    includes(&_sc_, &abc);
    includes(&_sc_, &_abc_);
    includes(&_sc_, &_asc_);
    includes(&_sc_, &_assc_);
    doesNotInclude(&_sc_, &_csa_);
    includes(&_as_, &abc);
    includes(&_as_, &_abc_);
    includes(&_as_, &_asc_);
    includes(&_as_, &_assc_);
    doesNotInclude(&_sc_, &_csa_);
    includes(&_s_s_, &_c_a_);
    doesNotInclude(&_c_a_, &_s_s_);
    includes(&_abc_, &_a_abc_);
    doesNotInclude(&_a_abc_, &_abc_);
}

#[test]
fn generalizedRegExp() {
    let nm = NodeManager::new();
    let sm = nm.getSkolemManager();
    let re = RegExpEntail::new(&nm, None);

    let strType = nm.stringType();
    let intType = nm.integerType();

    let abc = string(&nm, "abc");
    let a = sm.mkDummySkolem("a", &intType, None);
    let s = sm.mkDummySkolem("s", &strType, None);
    let fia = nm.mkNode(Kind::STRING_ITOS, &a);
    let fils = nm.mkNode(Kind::STRING_ITOS, nm.mkNode(Kind::STRING_LENGTH, &s));

    let rabc = lit(&nm, "abc");
    let digRange = nm.mkNode(Kind::REGEXP_RANGE, (string(&nm, "0"), string(&nm, "9")));
    let digRangeStar = nm.mkNode(Kind::REGEXP_STAR, &digRange);
    let digRangePlus = nm.mkNode(Kind::REGEXP_CONCAT, (&digRange, &digRangeStar));

    assert!(re.getGeneralizedConstRegExp(&s).isNull());
    assert_eq!(re.getGeneralizedConstRegExp(&fia), digRangeStar);
    assert_eq!(re.getGeneralizedConstRegExp(&fils), digRangePlus);
    assert_eq!(re.getGeneralizedConstRegExp(&abc), rabc);

    let ss = nm.mkNode(Kind::STRING_CONCAT, (&s, &s));
    assert!(re.getGeneralizedConstRegExp(&ss).isNull());
}

/// "Regular expression inclusion in a star forgets the intersection case" in
/// docs/cvc5-changes.md: the second operand of the intersection is included in
/// the star, whose body includes neither operand.
#[test]
fn inclusion_in_a_star_keeps_what_the_intersection_shows() {
    let nm = NodeManager::new();
    let a = lit(&nm, "a");
    let b = lit(&nm, "b");
    let aStar = nm.mkNode(Kind::REGEXP_STAR, &a);
    let abStar = nm.mkNode(Kind::REGEXP_STAR, concat(&nm, &[&aStar, &b]));
    let range = nm.mkNode(Kind::REGEXP_RANGE, (string(&nm, "a"), string(&nm, "c")));
    let plus = concat(&nm, &[&range, &nm.mkNode(Kind::REGEXP_STAR, &range)]);
    doesNotInclude(&abStar, &plus);
    includes(&abStar, &nm.mkNode(Kind::REGEXP_INTER, (&plus, &abStar)));
    includes(&abStar, &nm.mkNode(Kind::REGEXP_INTER, (&abStar, &plus)));
}

/// The examples in the documentation of simpleRegexpConsume.
#[test]
fn consume_examples() {
    let nm = NodeManager::new();
    let x = NodeManager::mkBoundVar("x", &nm.stringType());
    let y = NodeManager::mkBoundVar("y", &nm.stringType());
    let (rx, ry) = (
        nm.mkNode(Kind::STRING_TO_REGEXP, &x),
        nm.mkNode(Kind::STRING_TO_REGEXP, &y),
    );
    let star = |s: &str| nm.mkNode(Kind::REGEXP_STAR, lit(&nm, s));
    let check = |ss: &[Node], rs: &[Node], dir: i32, left: Option<(&[Node], &[Node])>| {
        let (mut ss, mut rs) = (ss.to_vec(), rs.to_vec());
        let result = RegExpEntail::simpleRegexpConsume(&nm, &mut ss, &mut rs, Some(dir));
        match left {
            Some(left) => {
                assert!(result.isNull());
                assert_eq!((&ss[..], &rs[..]), left);
            }
            None => assert_eq!(result, nm.mkConst(&false)),
        }
    };
    let s = |s: &str| string(&nm, s);
    check(
        &[s("ab"), x.clone()],
        &[lit(&nm, "a"), star("cd")],
        1,
        Some((&[s("b"), x.clone()], &[])),
    );
    let range = nm.mkNode(Kind::REGEXP_RANGE, (s("a"), s("b")));
    let sigma = nm.mkNode(Kind::REGEXP_ALLCHAR, ());
    check(
        &[x.clone(), s("abb"), x.clone()],
        &[rx.clone(), range, sigma, ry.clone(), rx],
        -1,
        Some((&[s("b")], &[ry])),
    );
    let rs = [lit(&nm, "b"), star("a")];
    check(
        &[s("bb"), x.clone()],
        &rs,
        -1,
        Some((&[s("b"), x.clone()], &[])),
    );
    check(&[s("cb"), x], &rs, -1, None);
}

/// The strings over a, b and c of length at most 3, as strings of codes.
type Language = BTreeSet<Vec<u32>>;
const LENGTH: usize = 3;

fn everything() -> Language {
    let mut all = Language::from([vec![]]);
    for _ in 0..LENGTH {
        for s in all.clone() {
            if s.len() < LENGTH {
                all.extend((97..100).map(|c| [&s[..], &[c]].concat()));
            }
        }
    }
    all
}

fn product(a: &Language, b: &Language) -> Language {
    let mut result = Language::new();
    for s in a {
        for t in b {
            if s.len() + t.len() <= LENGTH {
                result.insert([&s[..], &t[..]].concat());
            }
        }
    }
    result
}

/// What the constant regular expression r contains of `everything`, from the
/// meaning of each operator.
fn language(r: &TNode) -> Language {
    match r.getKind() {
        Kind::STRING_TO_REGEXP => Language::from([r[0].getConst::<String>().getVec().to_vec()]),
        Kind::REGEXP_NONE => Language::new(),
        Kind::REGEXP_ALLCHAR => (97..100).map(|c| vec![c]).collect(),
        Kind::REGEXP_RANGE => {
            let bound = |i: usize| r[i].getConst::<String>().front();
            (97..100)
                .filter(|&c| bound(0) <= c && c <= bound(1))
                .map(|c| vec![c])
                .collect()
        }
        Kind::REGEXP_CONCAT => r
            .begin()
            .fold(Language::from([vec![]]), |l, c| product(&l, &language(c))),
        Kind::REGEXP_UNION => r.begin().flat_map(language).collect(),
        Kind::REGEXP_INTER => r.begin().fold(everything(), |l, c| &l & &language(c)),
        Kind::REGEXP_COMPLEMENT => &everything() - &language(&r[0]),
        Kind::REGEXP_STAR => {
            let body = language(&r[0]);
            let mut l = Language::from([vec![]]);
            for _ in 0..LENGTH {
                l.extend(product(&l, &body));
            }
            l
        }
        k => panic!("not a constant regular expression: {k:?}"),
    }
}

/// Constant regular expressions over a, b and c: some leaves, every operator
/// applied to them, and some operators applied to those. No concatenation has
/// an empty string, or two (re.* re.allchar) in a row, in it, as in rewritten
/// form.
fn regexps(nm: &NodeManager) -> Vec<Node> {
    let sigma = nm.mkNode(Kind::REGEXP_ALLCHAR, ());
    let sigmaStar = nm.mkNode(Kind::REGEXP_STAR, &sigma);
    let range = nm.mkNode(Kind::REGEXP_RANGE, (string(nm, "a"), string(nm, "b")));
    let leaves = vec![
        lit(nm, "a"),
        lit(nm, "ab"),
        sigma,
        sigmaStar.clone(),
        range,
        nm.mkNode(Kind::REGEXP_NONE, ()),
    ];
    let mut result = leaves.clone();
    result.push(lit(nm, ""));
    for a in &leaves {
        result.push(nm.mkNode(Kind::REGEXP_COMPLEMENT, a));
        for b in &leaves {
            for k in [Kind::REGEXP_UNION, Kind::REGEXP_INTER, Kind::REGEXP_CONCAT] {
                if k != Kind::REGEXP_CONCAT || (a, b) != (&sigmaStar, &sigmaStar) {
                    result.push(nm.mkNode(k, (a, b)));
                }
            }
        }
    }
    let a = &leaves[0];
    for r in result.clone() {
        let star = nm.mkNode(Kind::REGEXP_STAR, &r);
        result.push(nm.mkNode(Kind::REGEXP_INTER, (&star, &leaves[4])));
        if star != sigmaStar {
            result.push(star);
        }
        let mut parts: Vec<Node> = if r.getKind() == Kind::REGEXP_CONCAT {
            r.begin().map(Node::from).collect()
        } else {
            vec![r]
        };
        parts.push(a.clone());
        if parts[0] != lit(nm, "") {
            result.push(nm.mkNode(Kind::REGEXP_CONCAT, &parts));
        }
    }
    result
}

#[test]
fn membership_lengths_and_inclusion_agree_with_the_languages() {
    let nm = NodeManager::new();
    let re = RegExpEntail::new(&nm, None);
    let all = everything();
    let rs = regexps(&nm);
    let languages: Vec<Language> = rs.iter().map(|r| language(r)).collect();
    let no = nm.mkNode(Kind::REGEXP_NONE, ());
    for (r, l) in rs.iter().zip(&languages) {
        assert!(RegExpEntail::isConstRegExp(r));
        // An intersection has no NFA, so this takes the other evaluation.
        let other = nm.mkNode(
            Kind::REGEXP_INTER,
            (r, nm.mkNode(Kind::REGEXP_COMPLEMENT, &no)),
        );
        for s in &all {
            let str = String::new(s.clone());
            for r in [r, &other] {
                assert_eq!(
                    RegExpEntail::testConstStringInRegExp(&str, r),
                    l.contains(s),
                    "{s:?} in {}",
                    r.toString()
                );
            }
        }
        let mut res = false;
        assert!(RegExpEntail::isNullable(r, &mut res));
        assert_eq!(res, l.contains(&vec![]), "{}", r.toString());
        let fixed = RegExpEntail::getFixedLengthForRegexp(r);
        let lower = re.getConstantBoundLengthForRegexp(r, true);
        let upper = re.getConstantBoundLengthForRegexp(r, false);
        for s in l {
            let len = Rational::from(s.len() as u64);
            assert!(fixed.isNull() || *fixed.getConst::<Rational>() == len);
            assert!(*lower.getConst::<Rational>() <= len, "{}", r.toString());
            assert!(
                upper.isNull() || len <= *upper.getConst::<Rational>(),
                "{}",
                r.toString()
            );
        }
    }
    let mut shown = 0;
    for (r1, l1) in rs.iter().zip(&languages) {
        for (r2, l2) in rs.iter().zip(&languages) {
            if RegExpEntail::regExpIncludes(r1, r2) {
                shown += 1;
                assert!(
                    l2.is_subset(l1),
                    "{} includes {}",
                    r1.toString(),
                    r2.toString()
                );
            }
        }
    }
    assert!(shown > rs.len());
}

/// Consuming keeps the membership: that of what is left is equivalent to the
/// given one, and false means that there is none.
#[test]
fn consuming_keeps_the_membership() {
    let nm = NodeManager::new();
    let rs = regexps(&nm);
    for r in &rs {
        let l = language(r);
        for s in everything() {
            let str = nm.mkConst(&String::new(s.clone()));
            for dir in [-1, 0, 1] {
                let mut mchildren = vec![str.clone()];
                let mut children: Vec<Node> = if r.getKind() == Kind::REGEXP_CONCAT {
                    r.begin().map(Node::from).collect()
                } else {
                    vec![r.clone()]
                };
                let result = RegExpEntail::simpleRegexpConsume(
                    &nm,
                    &mut mchildren,
                    &mut children,
                    Some(dir),
                );
                let left = if result.isNull() {
                    let s: Vec<u32> = mchildren
                        .iter()
                        .flat_map(|c| c.getConst::<String>().getVec().to_vec())
                        .collect();
                    children
                        .iter()
                        .fold(Language::from([vec![]]), |l, c| product(&l, &language(c)))
                        .contains(&s)
                } else {
                    false
                };
                assert_eq!(left, l.contains(&s), "{s:?} in {} ({dir})", r.toString());
            }
        }
    }
}
