//! Port of test/unit/theory/theory_strings_word_white.cpp: strings.
//! findLongPatterns exercises the underlying String search, already covered
//! in util comparisons; additional cases here exercise sequence dispatch,
//! Unicode extraction and splitConstant's output parameter.

use eikon::expr::sequence::Sequence;
use eikon::theory::strings::word::Word;
use eikon::{Node, NodeManager, Rational, String};

#[test]
fn strings() {
    let nm = NodeManager::new();

    let empty = nm.mkConst(&String::new_str("", None));
    let a = nm.mkConst(&String::new_str("a", None));
    let b = nm.mkConst(&String::new_str("b", None));
    let aa = nm.mkConst(&String::new_str("aa", None));
    let aab = nm.mkConst(&String::new_str("aab", None));
    let aaaaa = nm.mkConst(&String::new_str("aaaaa", None));
    let abc = nm.mkConst(&String::new_str("abc", None));
    let bbc = nm.mkConst(&String::new_str("bbc", None));
    let cac = nm.mkConst(&String::new_str("cac", None));
    let abca = nm.mkConst(&String::new_str("abca", None));
    let abcd = nm.mkConst(&String::new_str("abcd", None));
    let cd = nm.mkConst(&String::new_str("cd", None));

    let stringType = nm.stringType();
    assert!(Word::mkEmptyWord(&stringType) == empty);

    let mut vec = Vec::new();
    vec.push(abc.clone());
    let abcMk = Word::mkWordFlatten(&vec);
    assert_eq!(abc, abcMk);
    vec.push(a.clone());
    let abcaMk = Word::mkWordFlatten(&vec);
    assert_eq!(abca, abcaMk);

    assert!(Word::getLength(&empty) == 0);
    assert!(Word::getLength(&aaaaa) == 5);

    assert!(Word::isEmpty(&empty));
    assert!(!(Word::isEmpty(&a)));

    assert!(Word::find(&empty, &empty, None) == 0);
    assert!(Word::find(&a, &empty, None) == 0);
    assert!(Word::find(&empty, &empty, Some(1)) == usize::MAX);
    assert!(Word::find(&cac, &a, Some(0)) == 1);
    assert!(Word::find(&cac, &abc, None) == usize::MAX);

    assert!(Word::rfind(&aaaaa, &empty, None) == 0);
    assert!(Word::rfind(&aaaaa, &a, None) == 0);
    assert!(Word::rfind(&abca, &abc, Some(1)) == 1);

    assert!(Word::hasPrefix(&empty, &empty));
    assert!(Word::hasPrefix(&a, &empty));
    assert!(Word::hasPrefix(&aaaaa, &a));
    assert!(!(Word::hasPrefix(&abca, &b)));
    assert!(!(Word::hasPrefix(&empty, &a)));

    assert!(Word::hasSuffix(&empty, &empty));
    assert!(Word::hasSuffix(&a, &empty));
    assert!(Word::hasSuffix(&a, &a));
    assert!(!(Word::hasSuffix(&abca, &b)));
    assert!(!(Word::hasSuffix(&empty, &abc)));

    assert_eq!(bbc, Word::replace(&abc, &a, &b));
    assert_eq!(aaaaa, Word::replace(&aaaaa, &b, &a));
    assert_eq!(aa, Word::replace(&a, &empty, &a));

    assert_eq!(empty, Word::substr(&a, 1, None));
    assert_eq!(empty, Word::substr(&empty, 0, None));
    assert_eq!(a, Word::substr(&abca, 3, None));

    assert_eq!(a, Word::substr(&abc, 0, Some(1)));
    assert_eq!(aa, Word::substr(&aaaaa, 3, Some(2)));

    assert_eq!(a, Word::prefix(&a, 1));
    assert_eq!(empty, Word::prefix(&empty, 0));
    assert_eq!(a, Word::prefix(&aaaaa, 1));

    assert_eq!(a, Word::suffix(&a, 1));
    assert_eq!(empty, Word::suffix(&empty, 0));
    assert_eq!(aa, Word::suffix(&aaaaa, 2));

    assert!(Word::hasBidirectionalOverlap(&abc, &empty));
    assert!(!(Word::hasBidirectionalOverlap(&cac, &aa)));
    assert!(Word::hasBidirectionalOverlap(&cac, &abc));
    assert!(!(Word::hasBidirectionalOverlap(&cac, &b)));
    assert!(Word::hasBidirectionalOverlap(&cac, &a));
    assert!(Word::hasBidirectionalOverlap(&abca, &a));

    assert!(Word::overlap(&abc, &empty) == 0);
    assert!(Word::overlap(&aaaaa, &abc) == 1);
    assert!(Word::overlap(&cac, &abc) == 0);
    assert!(Word::overlap(&empty, &abc) == 0);
    assert!(Word::overlap(&aaaaa, &aa) == 2);

    assert!(Word::roverlap(&abc, &empty) == 0);
    assert!(Word::roverlap(&aaaaa, &abc) == 0);
    assert!(Word::roverlap(&cac, &abc) == 1);
    assert!(Word::roverlap(&empty, &abc) == 0);
    assert!(Word::roverlap(&aaaaa, &aa) == 2);

    assert!(!(Word::hasOverlap(&empty, &empty, false)));
    assert!(!(Word::hasOverlap(&empty, &a, false)));
    assert!(Word::hasOverlap(&abc, &empty, false));
    assert!(!(Word::hasOverlap(&abc, &aa, false)));
    assert!(Word::hasOverlap(&abc, &cd, false));
    assert!(Word::hasOverlap(&abc, &b, false));
    assert!(Word::hasOverlap(&abc, &abcd, false));
    assert!(!(Word::hasOverlap(&abc, &aab, false)));

    assert!(!(Word::hasOverlap(&empty, &empty, true)));
    assert!(!(Word::hasOverlap(&empty, &a, true)));
    assert!(Word::hasOverlap(&abc, &empty, true));
    assert!(Word::hasOverlap(&abc, &aa, true));
    assert!(!(Word::hasOverlap(&abc, &cd, true)));
    assert!(Word::hasOverlap(&abc, &b, true));
    assert!(!(Word::hasOverlap(&abc, &abcd, true)));
    assert!(Word::hasOverlap(&abc, &aab, true));
}

#[test]
fn sequences_reassemble_and_extract_elements_at_their_original_type() {
    let nm = NodeManager::new();
    let one = nm.mkConstInt(&Rational::from(1));
    let two = nm.mkConstInt(&Rational::from(2));
    for (ty, elems) in [
        (
            nm.integerType(),
            vec![one.clone(), two.clone(), one.clone()],
        ),
        (
            nm.stringType(),
            vec![
                nm.mkConst(&String::new_str("", None)),
                nm.mkConst(&String::new_str("ab", None)),
            ],
        ),
    ] {
        let seq = nm.mkConst(&Sequence::new(&ty, &elems));
        let chars = Word::getChars(&seq);
        assert_eq!(Word::getLength(&seq), elems.len());
        assert_eq!(Word::mkWordFlatten(&chars), seq);
        for (i, c) in chars.iter().enumerate() {
            assert_eq!(Word::getLength(c), 1);
            assert_eq!(Word::getNth(&seq, i), elems[i]);
            assert_eq!(Word::getNth(c, 0).getType(None), ty);
        }
        let empty = Word::mkEmptyWord(&seq.getType(None));
        assert!(Word::isEmpty(&empty));
        assert!(Word::getChars(&empty).is_empty());
        let reversed = Word::reverse(&seq);
        assert_eq!(Word::reverse(&reversed), seq);
        assert_eq!(Word::update(&seq, elems.len(), &reversed), seq);
        assert_eq!(
            Word::getLength(&Word::update(&seq, 1, &reversed)),
            elems.len()
        );
    }
}

#[test]
fn unicode_character_codes_and_splits_preserve_all_output_cases() {
    let nm = NodeManager::new();
    let unicode = nm.mkConst(&String::new(vec![0x1f642, 0, 0x30000]));
    let chars = Word::getChars(&unicode);
    assert_eq!(Word::mkWordFlatten(&chars), unicode);
    for (i, expected) in [0x1f642, 0, 0x30000].iter().enumerate() {
        assert_eq!(
            Word::getNth(&unicode, i),
            nm.mkConstInt(&Rational::from(*expected))
        );
    }
    let a = nm.mkConst(&String::new_str("a", None));
    let b = nm.mkConst(&String::new_str("b", None));
    let ab = nm.mkConst(&String::new_str("ab", None));
    let empty = Word::mkEmptyWord(&nm.stringType());
    for (x, y, rev, expected, index) in [
        (&ab, &a, false, Some(&b), 0),
        (&a, &ab, false, Some(&b), 1),
        (&ab, &b, true, Some(&a), 0),
        (&b, &ab, true, Some(&a), 1),
        (&ab, &ab, false, Some(&empty), 1),
        (&empty, &ab, true, Some(&ab), 1),
        (&ab, &b, false, None, 0),
        (&b, &ab, false, None, 1),
    ] {
        let mut output = 42;
        let result = Word::splitConstant(x, y, &mut output, rev);
        assert_eq!(output, index);
        assert_eq!(result, expected.cloned().unwrap_or_else(Node::null));
    }
    assert!(Word::isRepeated(&empty));
    assert!(Word::isRepeated(&a));
    assert!(!Word::isRepeated(&ab));
    let variable = NodeManager::mkBoundVar("word", &nm.stringType());
    assert!(!Word::isEmpty(&variable));
}
