//! Port of test/unit/theory/theory_strings_utils_white.cpp, and checks of the
//! lemmas and conclusions of the string utilities, which have no upstream
//! counterpart: with each skolem replaced by the term it purifies, they must
//! hold for all short strings that satisfy their premises.

use eikon::theory::evaluator::Evaluator;
use eikon::theory::strings::skolem_cache::SkolemCache;
use eikon::theory::strings::utils;
use eikon::util::hash::HashSet;
use eikon::{Kind, Node, NodeManager, ProofRule, Rational, SkolemManager, String};

#[test]
fn collect_empty_eqs() {
    let nm = NodeManager::new();
    let strType = nm.stringType();

    let empty = nm.mkConst(&String::new_str("", None));
    let a = nm.mkConst(&String::new_str("A", None));
    let x = NodeManager::mkBoundVar("x", &strType);

    let emptyEqX = empty.eqNode(&x);
    let emptyEqA = a.eqNode(&empty);
    let xEqA = x.eqNode(&a);

    let expected: HashSet<Node> = HashSet::from_iter([a, x]);

    let (allEmptyEqs, emptyNodes) =
        utils::collectEmptyEqs(&nm.mkNode(Kind::AND, (&emptyEqX, &emptyEqA)));
    assert!(allEmptyEqs);
    assert_eq!(HashSet::from_iter(emptyNodes), expected);

    let (allEmptyEqs, emptyNodes) =
        utils::collectEmptyEqs(&nm.mkNode(Kind::AND, (&emptyEqX, &xEqA, &emptyEqA)));
    assert!(!allEmptyEqs);
    assert_eq!(HashSet::from_iter(emptyNodes), expected);
}

/// The strings over `alphabet` of length at most n.
fn strings(alphabet: &[u32], n: usize) -> Vec<Vec<u32>> {
    let mut all = vec![vec![]];
    let mut last = all.clone();
    for _ in 0..n {
        last = last
            .iter()
            .flat_map(|s: &Vec<u32>| alphabet.iter().map(|&c| [&s[..], &[c]].concat()))
            .collect();
        all.extend(last.iter().cloned());
    }
    all
}

fn constant(nm: &NodeManager, s: &[u32]) -> Node {
    nm.mkConst(&String::new(s.to_vec()))
}

/// n holds where vars have the values vals, once its skolems are replaced by
/// what they purify.
fn holds(n: &Node, vars: &[Node], vals: &[Node]) {
    let original = SkolemManager::getOriginalForm(n);
    let value = Evaluator::new(None, None).eval(&original, vars, vals, None);
    assert!(
        !value.isNull() && *value.getConst::<bool>(),
        "{} is {} at {}",
        original.toString(),
        value.toString(),
        vals.iter()
            .map(|v| v.toString())
            .collect::<Vec<_>>()
            .join(" ")
    );
}

#[test]
fn eager_reductions_hold() {
    let nm = NodeManager::new();
    let sc = SkolemCache::new(&nm, None);
    let x = NodeManager::mkBoundVar("x", &nm.stringType());
    let y = NodeManager::mkBoundVar("y", &nm.stringType());
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let vars = [x.clone(), y.clone(), i.clone()];
    let alphabet = utils::getDefaultAlphabetCardinality();
    let lemmas = [
        utils::eagerReduce(&nm.mkNode(Kind::STRING_TO_CODE, &x), &sc, alphabet),
        utils::eagerReduce(
            &nm.mkNode(Kind::STRING_INDEXOF, (&x, &y, &i)),
            &sc,
            alphabet,
        ),
        utils::eagerReduce(&nm.mkNode(Kind::STRING_STOI, &x), &sc, alphabet),
        utils::eagerReduce(&nm.mkNode(Kind::STRING_CONTAINS, (&x, &y)), &sc, alphabet),
        utils::eagerReduce(&nm.mkNode(Kind::STRING_FROM_CODE, &i), &sc, alphabet),
        utils::lengthPositive(&x),
    ];
    // a digit, for str.to_int, and two letters
    let words = strings(&[48, 97, 98], 3);
    for s in &words {
        for t in words.iter().filter(|t| t.len() <= 2) {
            for j in [-2i64, -1, 0, 1, 2, 3, 4, 97, 196607, 196608] {
                let vals = [
                    constant(&nm, s),
                    constant(&nm, t),
                    nm.mkConstInt(&Rational::from(j)),
                ];
                for lemma in &lemmas {
                    holds(lemma, &vars, &vals);
                }
            }
        }
    }
    // no reduction for the others
    let len = nm.mkNode(Kind::STRING_LENGTH, &x);
    assert!(utils::eagerReduce(&len, &sc, alphabet).isNull());
}

/// Whether some x' and y' make x ++ x' = y ++ y', or x' ++ x = y' ++ y if isRev.
fn compatible(x: &[u32], y: &[u32], isRev: bool) -> bool {
    if isRev {
        x.ends_with(y) || y.ends_with(x)
    } else {
        x.starts_with(y) || y.starts_with(x)
    }
}

#[test]
fn concat_conclusions_follow_from_their_premises() {
    let nm = NodeManager::new();
    let sc = SkolemCache::new(&nm, None);
    let x = NodeManager::mkBoundVar("x", &nm.stringType());
    let y = NodeManager::mkBoundVar("y", &nm.stringType());
    let vars = [x.clone(), y.clone()];
    let words = strings(&[97, 98], 4);
    let concat = |isRev: bool, a: &Node, b: &Node| {
        let args = if isRev { (b, a) } else { (a, b) };
        nm.mkNode(Kind::STRING_CONCAT, args)
    };
    for isRev in [false, true] {
        let mut sks = Vec::new();
        let mut conclusion = |x: &Node, y: &Node, rule: ProofRule| {
            utils::getConcatConclusion(&nm, x, y, rule, isRev, &sc, &mut sks)
        };
        let split = conclusion(&x, &y, ProofRule::CONCAT_SPLIT);
        let lprop = conclusion(&x, &y, ProofRule::CONCAT_LPROP);
        for s in &words {
            let csplit = (!s.is_empty())
                .then(|| conclusion(&x, &constant(&nm, s), ProofRule::CONCAT_CSPLIT));
            for t in &words {
                let vals = [constant(&nm, t), constant(&nm, s)];
                if t.is_empty() || s.is_empty() || !compatible(t, s, isRev) {
                    continue;
                }
                if t.len() != s.len() {
                    holds(&split, &vars, &vals);
                }
                if t.len() > s.len() {
                    holds(&lprop, &vars, &vals);
                }
                holds(csplit.as_ref().unwrap(), &vars, &vals);
            }
        }
        // x ++ d ++ x' = c ++ y', for constant d and c
        for c in words.iter().filter(|c| !c.is_empty()) {
            for d in words.iter().filter(|d| !d.is_empty() && d.len() <= 3) {
                let (cn, dn) = (constant(&nm, c), constant(&nm, d));
                let cprop = conclusion(&concat(isRev, &x, &dn), &cn, ProofRule::CONCAT_CPROP);
                for s in words.iter().filter(|s| !s.is_empty()) {
                    let xd = if isRev {
                        [&d[..], &s[..]].concat()
                    } else {
                        [&s[..], &d[..]].concat()
                    };
                    if compatible(&xd, c, isRev) {
                        holds(&cprop, &vars[..1], &[constant(&nm, s)]);
                    }
                }
            }
        }
        // x has length at least l
        for l in 0..=4u32 {
            let ln = nm.mkConstInt(&Rational::from(l));
            let decomp = utils::getDecomposeConclusion(&nm, &x, &ln, isRev, &sc, &mut sks);
            for s in words.iter().filter(|s| s.len() >= l as usize) {
                holds(&decomp, &vars[..1], &[constant(&nm, s)]);
            }
        }
        assert!(sks.iter().all(|sk| sc.isSkolem(sk)));
    }
}

#[test]
fn bounded_quantified_formulas_share_their_mark() {
    use eikon::theory::quantifiers::fmf::bounded_integers::BoundedIntegers;
    let nm = NodeManager::new();
    let i = NodeManager::mkBoundVar("i", &nm.integerType());
    let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &i);
    let (t, f) = (nm.mkConst(&true), nm.mkConst(&false));
    let q = utils::mkForallInternal(&nm, &bvl, &t);
    assert_eq!(q, utils::mkForallInternal(&nm, &bvl, &t));
    let mark = Node::from(&q[2][0][0]);
    assert!(BoundedIntegers::isBoundedForallAttribute(&mark));
    assert!(!BoundedIntegers::isBoundedForallAttribute(&i));
    let r = utils::mkForallInternal(&nm, &bvl, &f);
    assert_eq!(mark, Node::from(&r[2][0][0]));
}

#[test]
fn abstract_string_values_carry_their_proof_rule() {
    use eikon::SortToTerm;
    use eikon::proof::proof_rule_checker::ProofRuleChecker;
    use eikon::proof::valid_witness_proof_generator::ValidWitnessProofGenerator;
    use eikon::theory::quantifiers::proof_checker::QuantifiersProofRuleChecker;
    let nm = NodeManager::new();
    let x = NodeManager::mkDummySkolem("x", &nm.stringType(), None);
    let len = nm.mkConstInt(&Rational::from(100001));
    let w = utils::mkAbstractStringValueForLength(&x, &len, 2);
    assert_eq!(w, utils::mkAbstractStringValueForLength(&x, &len, 2));
    assert_eq!(w.getKind(), Kind::WITNESS);
    assert!(w.getType(None).isString());
    // the proof specification is (EXISTS_STRING_LENGTH String len 2)
    let mut r = ProofRule::UNKNOWN;
    let mut args = Vec::new();
    let spec = Node::from(&w[2][0]);
    assert!(ValidWitnessProofGenerator::getProofSpec(
        &spec, &mut r, &mut args
    ));
    assert_eq!(r, ProofRule::EXISTS_STRING_LENGTH);
    let tn = nm.mkConst(&SortToTerm::new(&nm.stringType()));
    assert_eq!(
        args,
        vec![tn, len.clone(), nm.mkConstInt(&Rational::from(2))]
    );
    // the body is the axiom of the rule, for the witness's variable
    let k = ValidWitnessProofGenerator::mkSkolem(&nm, r, &args);
    let ax = ValidWitnessProofGenerator::mkAxiom(&nm, &k, r, &args);
    assert_eq!(ax, nm.mkNode(Kind::STRING_LENGTH, (&k,)).eqNode(&len));
    assert_eq!(Node::from(&w[1]), ax.substitute(&k, &w[0][0], None));
    // which the quantifiers checker concludes
    let pc = QuantifiersProofRuleChecker::new(&nm);
    assert_eq!(pc.checkInternal(r, &[], &args), ax);
    // a negative length has no axiom
    let neg = nm.mkConstInt(&Rational::from(-1));
    assert!(utils::mkAbstractStringValueForLength(&x, &neg, 3).isNull());
}
