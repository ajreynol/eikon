//! Port of src/theory/strings/theory_strings_utils.{h,cpp}.
//!
//! Util functions for theory strings.
//!
//! eikon: cvc5's namespace `strings::utils` is the module `utils` here,
//! which `crate::theory::strings` re-exports.
//!
//! Left out, as nothing in cvc5 calls them, or nothing in the safe
//! build (docs/cvc5-changes.md, "Code that nothing reaches"):
//! `mkPrefixExceptLen`, `mkSubstrChain`, `isSimpleRegExp`, the `SEQ_NTH` case
//! of `eagerReduce`, and `printConcat` and `printConcatTrace`, which only trace.

pub mod utils {
    use std::collections::BTreeSet;

    use crate::expr::kind::Kind;
    use crate::expr::node::{Node, TNode};
    use crate::expr::node_manager::NodeManager;
    use crate::expr::sequence::Sequence;
    use crate::expr::sort_to_term::SortToTerm;
    use crate::expr::type_node::TypeNode;
    use crate::include::cvc5::cvc5_proof_rule::ProofRule;
    use crate::include::cvc5::cvc5_skolem_id::SkolemId;
    use crate::proof::valid_witness_proof_generator::ValidWitnessProofGenerator;
    use crate::theory::quantifiers::fmf::bounded_integers::BoundedIntegers;
    use crate::theory::strings::regexp_entail::RegExpEntail;
    use crate::theory::strings::skolem_cache::{SkolemCache, StringSkolemId};
    use crate::theory::strings::word::Word;
    use crate::util::hash::HashSet;
    use crate::util::regexp::{RegExpLoop, RegExpRepeat};
    use crate::util::string::String;
    use crate::{Assert, Rational};

    /// get the default cardinality of the alphabet used
    pub fn getDefaultAlphabetCardinality() -> u32 {
        // 3*16^4 = 196608 values in the SMT-LIB standard for Unicode strings
        const _: () = assert!(String::smtlibNumCodes() == 196608);
        Assert!(String::smtlibNumCodes() <= String::num_codes());
        String::smtlibNumCodes()
    }

    /// Make the conjunction of nodes in a. Removes duplicate conjuncts, returns
    /// true if a is empty, and a single literal if a has size 1.
    pub fn mkAnd(nm: &NodeManager, a: &[Node]) -> Node {
        let mut au: Vec<Node> = Vec::new();
        for ai in a {
            if !au.contains(ai) {
                au.push(ai.clone());
            }
        }
        if au.is_empty() {
            return nm.mkConst(&true);
        } else if au.len() == 1 {
            return au.swap_remove(0);
        }
        nm.mkNode(Kind::AND, &au)
    }

    /// Adds all (non-duplicate) children of \<k\> applications from n to conj. For
    /// example, given (\<k\> (\<k\> A B) C A), we add { A, B, C } to conj.
    pub fn flattenOp(k: Kind, n: &Node, conj: &mut Vec<Node>) {
        if n.getKind() != k {
            // easy case, just add to conj if non-duplicate
            if !conj.contains(n) {
                conj.push(n.clone());
            }
            return;
        }
        // otherwise, traverse
        let mut visited: HashSet<TNode> = HashSet::default();
        let mut visit: Vec<TNode> = vec![(**n).clone()];
        while let Some(cur) = visit.pop() {
            if visited.insert(cur.clone()) {
                if cur.getKind() == k {
                    // Add in reverse order, so that we traverse left to right.
                    // This is important so that explantaions aren't reversed when they
                    // are flattened, which is important for proofs involving substitutions.
                    visit.extend(cur.begin().rev().cloned());
                } else if !conj.iter().any(|c| **c == cur) {
                    conj.push(Node::from(&cur));
                }
            }
        }
    }

    /// Gets the "vector form" of term n, adds it to c.
    ///
    /// For example:
    /// when n = str.++( x, y ), c is { x, y }
    /// when n = str.++( x, str.++( y, z ), w ), c is { x, str.++( y, z ), w )
    /// when n = x, c is { x }
    /// when n = "", c is { "" }
    ///
    /// Also applies to regular expressions (re.++ above).
    pub fn getConcat(n: &TNode, c: &mut Vec<Node>) {
        if matches!(n.getKind(), Kind::STRING_CONCAT | Kind::REGEXP_CONCAT) {
            c.extend(n.begin().map(Node::from));
        } else {
            c.push(Node::from(n));
        }
    }

    /// Make the concatenation from vector c of (string-like or regular
    /// expression) type tn.
    pub fn mkConcat(c: &[Node], tn: &TypeNode) -> Node {
        Assert!(tn.isStringLike() || tn.isRegExp());
        if c.len() == 1 {
            return c[0].clone();
        }
        let nm = tn.getNodeManager();
        if c.is_empty() {
            if tn.isRegExp() {
                let stn = nm.stringType();
                let emp = Word::mkEmptyWord(&stn);
                return nm.mkNode(Kind::STRING_TO_REGEXP, &emp);
            }
            return Word::mkEmptyWord(tn);
        }
        let k = if tn.isStringLike() {
            Kind::STRING_CONCAT
        } else {
            Kind::REGEXP_CONCAT
        };
        nm.mkNode(k, c)
    }

    /// Returns (pre t n), which is (str.substr t 0 n).
    pub fn mkPrefix(t: &Node, n: &Node) -> Node {
        let nm = t.getNodeManager();
        nm.mkNode(
            Kind::STRING_SUBSTR,
            (t, nm.mkConstInt(&Rational::from(0)), n),
        )
    }

    /// Returns (suf t n), which is (str.substr t n (- (str.len t) n)).
    pub fn mkSuffix(t: &Node, n: &Node) -> Node {
        let nm = t.getNodeManager();
        nm.mkNode(
            Kind::STRING_SUBSTR,
            (
                t,
                n,
                nm.mkNode(Kind::SUB, (nm.mkNode(Kind::STRING_LENGTH, t), n)),
            ),
        )
    }

    /// Returns (str.substr t (- (str.len t) n) n).
    pub fn mkSuffixOfLen(t: &Node, n: &Node) -> Node {
        let nm = t.getNodeManager();
        let lent = nm.mkNode(Kind::STRING_LENGTH, t);
        nm.mkNode(
            Kind::STRING_SUBSTR,
            (t, nm.mkNode(Kind::SUB, (&lent, n)), n),
        )
    }

    /// Make a unit, returns either (str.unit n) or (seq.unit n) depending
    /// on if tn is a string or a sequence.
    pub fn mkUnit(tn: &TypeNode, n: &Node) -> Node {
        let nm = n.getNodeManager();
        if tn.isString() {
            return nm.mkNode(Kind::STRING_UNIT, n);
        }
        Assert!(tn.isSequence());
        nm.mkNode(Kind::SEQ_UNIT, n)
    }

    /// Get constant component. Returns the string constant represented by the
    /// string or regular expression t. For example:
    ///   "ABC" -> "ABC", (str.to.re "ABC") -> "ABC", (str.++ x "ABC") -> null
    pub fn getConstantComponent(t: &TNode) -> Node {
        if t.getKind() == Kind::STRING_TO_REGEXP {
            return if t[0].isConst() {
                Node::from(&t[0])
            } else {
                Node::null()
            };
        }
        if t.isConst() {
            Node::from(t)
        } else {
            Node::null()
        }
    }

    /// Get constant prefix / suffix from expression. For example, if isSuf=false:
    ///   "ABC" -> "ABC"
    ///   (str.++ "ABC" x) -> "ABC"
    ///   (str.to.re "ABC") -> "ABC"
    ///   (re.++ (str.to.re "ABC") ...) -> "ABC"
    ///   (re.in x (str.to.re "ABC")) -> "ABC"
    ///   (re.in x (re.++ (str.to.re "ABC") ...)) -> "ABC"
    ///   (str.++ x "ABC") -> null
    ///   (re.in x (re.++ (re.* "D") (str.to.re "ABC"))) -> null
    pub fn getConstantEndpoint(e: &TNode, isSuf: bool) -> Node {
        let mut e = e;
        if e.getKind() == Kind::STRING_IN_REGEXP {
            e = &e[1];
        }
        if matches!(e.getKind(), Kind::STRING_CONCAT | Kind::REGEXP_CONCAT) {
            return getConstantComponent(&e[if isSuf { e.getNumChildren() - 1 } else { 0 }]);
        }
        getConstantComponent(e)
    }

    /// decompose substr chain
    ///
    /// If s is substr( ... substr( base, x1, y1 ) ..., xn, yn ), then this
    /// function returns base, adds { x1 ... xn } to ss, and { y1 ... yn } to ls.
    pub fn decomposeSubstrChain(s: &Node, ss: &mut Vec<Node>, ls: &mut Vec<Node>) -> Node {
        Assert!(ss.is_empty());
        Assert!(ls.is_empty());
        let mut s: &TNode = s;
        while s.getKind() == Kind::STRING_SUBSTR {
            ss.push(Node::from(&s[1]));
            ls.push(Node::from(&s[2]));
            s = &s[0];
        }
        ss.reverse();
        ls.reverse();
        Node::from(s)
    }

    /// Make the concatenation of seq.unit chains for a given constant
    /// sequence.
    pub fn mkConcatForConstSequence(c: &Node) -> Node {
        Assert!(c.getKind() == Kind::CONST_SEQUENCE);
        let charVec: Vec<Node> = c.getConst::<Sequence>().getVec().clone();
        let mut vec: Vec<Node> = Vec::new();
        for cc in &charVec {
            vec.push(cc.getNodeManager().mkNode(Kind::SEQ_UNIT, cc));
        }
        mkConcat(&vec, &c.getType(None))
    }

    /// Collects equal-to-empty nodes from a conjunction or a single
    /// node. Returns a list of nodes that are compared to empty nodes
    /// and a boolean that indicates whether all nodes in the
    /// conjunction were a comparison with the empty node. The nodes in
    /// the list are sorted and duplicates removed.
    ///
    /// Examples:
    ///
    /// collectEmptyEqs( (= "" x) ) = { true, \[x\] }
    /// collectEmptyEqs( (and (= "" x) (= "" y)) ) = { true, \[x, y\] }
    /// collectEmptyEqs( (and (= "A" x) (= "" y) (= "" y)) ) = { false, \[y\] }
    ///
    /// @param x The conjunction of equalities or a single equality
    /// @return A pair of a boolean that indicates whether the
    /// conjunction consists only of comparisons to the empty string
    /// and the list of nodes that are compared to the empty string
    pub fn collectEmptyEqs(x: &TNode) -> (bool, Vec<Node>) {
        // Collect the equalities of the form (= x "") (sorted)
        let mut emptyNodes: BTreeSet<TNode> = BTreeSet::new();
        let mut allEmptyEqs = true;
        if x.getKind() == Kind::EQUAL {
            if Word::isEmpty(&x[0]) {
                emptyNodes.insert(x[1].clone());
            } else if Word::isEmpty(&x[1]) {
                emptyNodes.insert(x[0].clone());
            } else {
                allEmptyEqs = false;
            }
        } else if x.getKind() == Kind::AND {
            for c in x {
                if c.getKind() != Kind::EQUAL {
                    allEmptyEqs = false;
                    continue;
                }

                if Word::isEmpty(&c[0]) {
                    emptyNodes.insert(c[1].clone());
                } else if Word::isEmpty(&c[1]) {
                    emptyNodes.insert(c[0].clone());
                } else {
                    allEmptyEqs = false;
                }
            }
        }

        if emptyNodes.is_empty() {
            allEmptyEqs = false;
        }

        (allEmptyEqs, emptyNodes.iter().map(Node::from).collect())
    }

    /// Return if a string-like term n is "constant-like", that is, either a
    /// constant string/sequence, or an application of seq.unit.
    ///
    /// @param n The string-like term
    /// @return true if n is constant-like.
    pub fn isConstantLike(n: &TNode) -> bool {
        n.isConst() || n.getKind() == Kind::SEQ_UNIT || n.getKind() == Kind::STRING_UNIT
    }

    /// Return true if the arguments of REGEXP_RANGE term t are characters.
    pub fn isCharacterRange(t: &TNode) -> bool {
        Assert!(t.getKind() == Kind::REGEXP_RANGE);
        for i in 0..2 {
            if !t[i].isConst() || t[i].getConst::<String>().size() != 1 {
                return false;
            }
        }
        true
    }

    /// Given a vector of regular expression nodes and a start index that points to
    /// a wildcard, returns true if the wildcard is unbounded (i.e. it is followed
    /// by an arbitrary number of `re.allchar`s and then an `re.*(re.allchar)`. If
    /// the start index is not a wilcard or the wildcards are not followed by
    /// `re.*(re.allchar)`, the function returns false.
    pub fn isUnboundedWildcard(rs: &[Node], start: usize) -> bool {
        let mut i = start;
        while i < rs.len() && rs[i].getKind() == Kind::REGEXP_ALLCHAR {
            i += 1;
        }

        if i >= rs.len() {
            return false;
        }

        rs[i].getKind() == Kind::REGEXP_STAR && rs[i][0].getKind() == Kind::REGEXP_ALLCHAR
    }

    /// Helper function that takes a regular expression concatenation and
    /// returns the components of the concatenation. Letters of string literals
    /// are treated as individual components.
    pub fn getRegexpComponents(r: &TNode, result: &mut Vec<Node>) {
        Assert!(r.getType(None).isRegExp());

        if r.getKind() == Kind::REGEXP_CONCAT {
            for n in r {
                getRegexpComponents(n, result);
            }
        } else if r.getKind() == Kind::STRING_TO_REGEXP && r[0].isConst() {
            let rlen = Word::getLength(&r[0]);
            for i in 0..rlen {
                result.push(
                    r.getNodeManager()
                        .mkNode(Kind::STRING_TO_REGEXP, Word::substr(&r[0], i, Some(1))),
                );
            }
        } else {
            result.push(Node::from(r));
        }
    }

    /// Is k a string-specific kind?
    pub fn isStringKind(k: Kind) -> bool {
        matches!(
            k,
            Kind::STRING_STOI
                | Kind::STRING_ITOS
                | Kind::STRING_TO_LOWER
                | Kind::STRING_TO_UPPER
                | Kind::STRING_LEQ
                | Kind::STRING_LT
                | Kind::STRING_FROM_CODE
                | Kind::STRING_TO_CODE
        )
    }

    /// is k a native operator whose return type is a regular expression?
    pub fn isRegExpKind(k: Kind) -> bool {
        matches!(
            k,
            Kind::REGEXP_NONE
                | Kind::REGEXP_ALL
                | Kind::REGEXP_ALLCHAR
                | Kind::STRING_TO_REGEXP
                | Kind::REGEXP_CONCAT
                | Kind::REGEXP_UNION
                | Kind::REGEXP_INTER
                | Kind::REGEXP_STAR
                | Kind::REGEXP_PLUS
                | Kind::REGEXP_OPT
                | Kind::REGEXP_RANGE
                | Kind::REGEXP_LOOP
                | Kind::REGEXP_RV
                | Kind::REGEXP_COMPLEMENT
        )
    }

    /// Get owner string type
    ///
    /// This returns a string-like type for a term n that belongs to the theory of
    /// strings. This type conceptually represents the subtheory of strings
    /// (Sequence(T) or String) that owns n. This is typically the type of n,
    /// but for instance, operators like str.indexof( s, t, n ), this is the type
    /// of s.
    pub fn getOwnerStringType(n: &TNode) -> TypeNode {
        let k = n.getKind();
        if matches!(
            k,
            Kind::STRING_INDEXOF
                | Kind::STRING_INDEXOF_RE
                | Kind::STRING_LENGTH
                | Kind::STRING_CONTAINS
                | Kind::SEQ_NTH
                | Kind::STRING_PREFIX
                | Kind::STRING_SUFFIX
        ) {
            // owning string type is the type of first argument
            n[0].getType(None)
        } else if isStringKind(k) {
            n.getNodeManager().stringType()
        } else {
            n.getType(None)
        }
    }

    /// Get the number of repetitions for a regexp repeat node
    pub fn getRepeatAmount(node: &TNode) -> u32 {
        Assert!(node.getKind() == Kind::REGEXP_REPEAT);
        node.getOperator().getConst::<RegExpRepeat>().d_repeatAmount
    }

    /// Get the maximum occurrences of given regexp loop node.
    pub fn getLoopMaxOccurrences(node: &TNode) -> u32 {
        Assert!(node.getKind() == Kind::REGEXP_LOOP);
        node.getOperator().getConst::<RegExpLoop>().d_loopMaxOcc
    }

    /// Get the minimum occurrences of given regexp loop node.
    pub fn getLoopMinOccurrences(node: &TNode) -> u32 {
        Assert!(node.getKind() == Kind::REGEXP_LOOP);
        node.getOperator().getConst::<RegExpLoop>().d_loopMinOcc
    }

    /// Make internal quantified formula with bound variable list bvl and body.
    /// Internally, we get a node corresponding to marking a quantified formula as
    /// an "internal" one. This node is provided as the third argument of the
    /// FORALL returned by this method. This ensures that E-matching is not applied
    /// to the quantified formula.
    pub fn mkForallInternal(nm: &NodeManager, bvl: &Node, body: &Node) -> Node {
        BoundedIntegers::mkBoundedForall(nm, bvl, body)
    }

    /// Make abstract value for string-like term n whose length is given by
    /// len. This is used for constructing models for strings whose lengths
    /// are too large to represent in memory.
    pub fn mkAbstractStringValueForLength(n: &Node, len: &Node, id: usize) -> Node {
        let nm = n.getNodeManager();
        let tn = nm.mkConst(&SortToTerm::new(&n.getType(None)));
        let idn = nm.mkConstInt(&Rational::from(id as u64));
        ValidWitnessProofGenerator::mkWitness(
            &nm,
            ProofRule::EXISTS_STRING_LENGTH,
            &[tn, len.clone(), idn],
        )
    }

    /// Make the formula (and (>= t 0) (< t alphaCard)).
    pub fn mkCodeRange(t: &Node, alphaCard: u32) -> Node {
        let nm = t.getNodeManager();
        nm.mkNode(
            Kind::AND,
            (
                nm.mkNode(Kind::GEQ, (t, nm.mkConstInt(&Rational::from(0)))),
                nm.mkNode(Kind::LT, (t, nm.mkConstInt(&Rational::from(alphaCard)))),
            ),
        )
    }

    /// The eager reduce routine
    ///
    /// Constructs a lemma for t that is incomplete, but communicates pertinent
    /// information about t. This is analogous to StringsPreprocess::reduce.
    ///
    /// In practice, we send this lemma eagerly, as soon as t is registered.
    ///
    /// @param t The node to reduce,
    /// @param sc The Skolem cache to use for new variables,
    /// @param alphaCard The cardinality of the alphabet we are assuming
    /// @return The eager reduction for t.
    pub fn eagerReduce(t: &Node, sc: &SkolemCache, alphaCard: u32) -> Node {
        let nm = t.getNodeManager();
        let mut lemma = Node::null();
        match t.getKind() {
            Kind::STRING_TO_CODE => {
                // ite( str.len(s)==1, 0 <= str.code(s) < |A|, str.code(s)=-1 )
                let len = nm.mkNode(Kind::STRING_LENGTH, &t[0]);
                let code_len = len.eqNode(&nm.mkConstInt(&Rational::from(1)));
                let code_eq_neg1 = t.eqNode(&nm.mkConstInt(&Rational::from(-1)));
                let code_range = mkCodeRange(t, alphaCard);
                lemma = nm.mkNode(Kind::ITE, (&code_len, &code_range, &code_eq_neg1));
            }
            Kind::STRING_INDEXOF | Kind::STRING_INDEXOF_RE => {
                // (and
                //   (or (= (f x y n) (- 1)) (>= (f x y n) n))
                //   (<= (f x y n) (str.len x)))
                //
                // where f in { str.indexof, str.indexof_re }
                let l = nm.mkNode(Kind::STRING_LENGTH, &t[0]);
                lemma = nm.mkNode(
                    Kind::AND,
                    (
                        nm.mkNode(
                            Kind::OR,
                            (
                                t.eqNode(&nm.mkConstInt(&Rational::from(-1))),
                                nm.mkNode(Kind::GEQ, (&**t, &t[2])),
                            ),
                        ),
                        nm.mkNode(Kind::LEQ, (t, &l)),
                    ),
                );
            }
            Kind::STRING_STOI => {
                // (>= (str.to_int x) (- 1))
                lemma = nm.mkNode(Kind::GEQ, (t, nm.mkConstInt(&Rational::from(-1))));
            }
            Kind::STRING_CONTAINS => {
                // ite( (str.contains s r), (= s (str.++ sk1 r sk2)), (not (= s r)))
                let (s, r) = (Node::from(&t[0]), Node::from(&t[1]));
                let sk1 = sc.mkSkolemCached(&s, &r, StringSkolemId::SK_FIRST_CTN_PRE, "sc1");
                let sk2 = sc.mkSkolemCached(&s, &r, StringSkolemId::SK_FIRST_CTN_POST, "sc2");
                lemma = s.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&sk1, &r, &sk2)));
                lemma = nm.mkNode(Kind::ITE, (t, &lemma, s.eqNode(&r).notNode()));
            }
            Kind::STRING_IN_REGEXP => {
                // for (str.in_re t R), if R has a fixed length L, then we infer the lemma:
                // (str.in_re t R) => (= (str.len t) L).
                let len = RegExpEntail::getFixedLengthForRegexp(&t[1]);
                if !len.isNull() {
                    lemma = nm.mkNode(
                        Kind::IMPLIES,
                        (t, nm.mkNode(Kind::STRING_LENGTH, &t[0]).eqNode(&len)),
                    );
                }
            }
            Kind::STRING_FROM_CODE => {
                // str.from_code(t) ---> ite(0 <= t < |A|, t = str.to_code(k), k = "")
                let k = sc.mkSkolemCached_single(t, StringSkolemId::SK_PURIFY, "kFromCode");
                let tc = &t[0];
                let card = nm.mkConstInt(&Rational::from(alphaCard));
                let cond = nm.mkNode(
                    Kind::AND,
                    (
                        nm.mkNode(Kind::LEQ, (&*nm.mkConstInt(&Rational::from(0)), tc)),
                        nm.mkNode(Kind::LT, (tc, &*card)),
                    ),
                );
                let emp = Word::mkEmptyWord(&t.getType(None));
                lemma = nm.mkNode(
                    Kind::ITE,
                    (
                        &cond,
                        tc.eqNode(&nm.mkNode(Kind::STRING_TO_CODE, &k)),
                        k.eqNode(&emp),
                    ),
                );
            }
            _ => (),
        }
        lemma
    }

    /// Returns a lemma indicating that the length of a term t whose type is
    /// string-like has positive length. The exact form of this lemma depends
    /// on what works best in practice, currently:
    ///   (or (and (= (str.len t) 0) (= t "")) (> (str.len t) 0))
    ///
    /// @param t The node to reduce,
    /// @return The positive length lemma for t.
    pub fn lengthPositive(t: &Node) -> Node {
        let nm = t.getNodeManager();
        let zero = nm.mkConstInt(&Rational::from(0));
        let emp = Word::mkEmptyWord(&t.getType(None));
        let tlen = nm.mkNode(Kind::STRING_LENGTH, t);
        let tlenEqZero = tlen.eqNode(&zero);
        let tEqEmp = t.eqNode(&emp);
        let caseEmpty = nm.mkNode(Kind::AND, (&tlenEqZero, &tEqEmp));
        let caseNEmpty = nm.mkNode(Kind::GT, (&tlen, &zero));
        // (or (and (= (str.len t) 0) (= t "")) (> (str.len t) 0))
        nm.mkNode(Kind::OR, (&caseEmpty, &caseNEmpty))
    }

    /// This returns the conclusion of the proof rule corresponding to splitting
    /// on the arrangement of terms x and y appearing in an equation of the form
    ///   x ++ x' = y ++ y' or x' ++ x = y' ++ y
    /// where we are in the second case if isRev is true. This method is called
    /// both by the core solver and by the strings proof checker.
    ///
    /// @param nm Pointer to the node manager
    /// @param x The first term
    /// @param y The second term
    /// @param rule The proof rule whose conclusion we are asking for
    /// @param isRev Whether the equation is in a reverse direction
    /// @param skc The skolem cache (to allocate fresh variables if necessary)
    /// @param newSkolems The vector to add new variables to
    /// @return The conclusion of the inference.
    pub fn getConcatConclusion(
        nm: &NodeManager,
        x: &Node,
        y: &Node,
        rule: ProofRule,
        isRev: bool,
        skc: &SkolemCache,
        newSkolems: &mut Vec<Node>,
    ) -> Node {
        // a and b, or b and a if isRev
        let mkConcatRev = |a: &Node, b: &Node| {
            if isRev {
                nm.mkNode(Kind::STRING_CONCAT, (b, a))
            } else {
                nm.mkNode(Kind::STRING_CONCAT, (a, b))
            }
        };
        match rule {
            ProofRule::CONCAT_SPLIT | ProofRule::CONCAT_LPROP => {
                let sk = skc.mkSkolemCached(
                    x,
                    y,
                    if isRev {
                        StringSkolemId::SK_ID_V_UNIFIED_SPT_REV
                    } else {
                        StringSkolemId::SK_ID_V_UNIFIED_SPT
                    },
                    "v_spt",
                );
                newSkolems.push(sk.clone());
                let eq1 = x.eqNode(&mkConcatRev(y, &sk));

                let conc = if rule == ProofRule::CONCAT_LPROP {
                    eq1
                } else {
                    let eq2 = y.eqNode(&mkConcatRev(x, &sk));
                    nm.mkNode(Kind::OR, (&eq1, &eq2))
                };
                // we can assume its length is greater than zero
                let emp = Word::mkEmptyWord(&sk.getType(None));
                nm.mkNode(
                    Kind::AND,
                    (
                        &conc,
                        sk.eqNode(&emp).negate(),
                        nm.mkNode(
                            Kind::GT,
                            (
                                nm.mkNode(Kind::STRING_LENGTH, &sk),
                                nm.mkConstInt(&Rational::from(0)),
                            ),
                        ),
                    ),
                )
            }
            ProofRule::CONCAT_CSPLIT => {
                Assert!(y.isConst());
                let yLen = Word::getLength(y);
                let firstChar = if yLen == 1 {
                    y.clone()
                } else if isRev {
                    Word::suffix(y, 1)
                } else {
                    Word::prefix(y, 1)
                };
                let sk = skc.mkSkolemCached_single(
                    x,
                    if isRev {
                        StringSkolemId::SK_ID_VC_SPT_REV
                    } else {
                        StringSkolemId::SK_ID_VC_SPT
                    },
                    "c_spt",
                );
                newSkolems.push(sk.clone());
                x.eqNode(&mkConcatRev(&firstChar, &sk))
            }
            ProofRule::CONCAT_CPROP => {
                // expect (str.++ z d) and c
                Assert!(x.getKind() == Kind::STRING_CONCAT && x.getNumChildren() == 2);
                let z = Node::from(&x[if isRev { 1 } else { 0 }]);
                let d = Node::from(&x[if isRev { 0 } else { 1 }]);
                Assert!(d.isConst());
                let c = y;
                Assert!(c.isConst());
                let p = getSufficientNonEmptyOverlap(c, &d, isRev);
                let rp = nm.mkConstInt(&Rational::from(p as u64));
                let preC = if isRev {
                    mkSuffixOfLen(c, &rp)
                } else {
                    mkPrefix(c, &rp)
                };
                let sk = skc.mkSkolemCached(
                    &z,
                    &preC,
                    if isRev {
                        StringSkolemId::SK_ID_C_SPT_REV
                    } else {
                        StringSkolemId::SK_ID_C_SPT
                    },
                    "c_spt",
                );
                newSkolems.push(sk.clone());
                z.eqNode(&mkConcatRev(&preC, &sk))
            }
            _ => Node::null(),
        }
    }

    /// Get sufficient non-empty overlap of string constants c and d.
    ///
    /// This is called when handling equations of the form:
    ///   x ++ d ++ ... = c ++ ...
    /// when x is non-empty and non-constant.
    ///
    /// This returns the maximal index in c which x must have as a prefix, which
    /// notice is an integer >= 1 since x is non-empty.
    ///
    /// @param c The first constant
    /// @param d The second constant
    /// @param isRev Whether the equation is in the reverse direction
    /// @return The position in c.
    pub fn getSufficientNonEmptyOverlap(c: &Node, d: &Node, isRev: bool) -> usize {
        Assert!(c.isConst() && c.getType(None).isStringLike());
        Assert!(d.isConst() && d.getType(None).isStringLike());
        let cLen = Word::getLength(c);
        let (p, p2) = if isRev {
            // Since non-empty, we start with character 1
            let c1 = Word::prefix(c, cLen - 1);
            (cLen - Word::roverlap(&c1, d), Word::rfind(&c1, d, None))
        } else {
            let c1 = Word::substr(c, 1, None);
            (cLen - Word::overlap(&c1, d), Word::find(&c1, d, None))
        };
        // std::string::npos, which is what find returns on failure
        if p2 == usize::MAX || p <= p2 + 1 {
            p
        } else {
            p2 + 1
        }
    }

    /// This returns the conclusion of the decompose proof rule. This returns
    /// a conjunction of splitting string x into pieces based on length l, e.g.:
    ///   x = k_1 ++ k_2
    /// where k_1 (resp. k_2) is a skolem corresponding to a substring of x of
    /// length l if isRev is false (resp. true). The function also adds a
    /// length constraint len(k_1) = l (resp. len(k_2) = l). Note that adding this
    /// constraint to the conclusion is *not* optional, since the skolems k_1 and
    /// k_2 may be shared, hence their length constraint must be guarded by the
    /// premises of this inference.
    ///
    /// @param nm Pointer to the node manager
    /// @param x The string term
    /// @param l The length term
    /// @param isRev Whether the equation is in a reverse direction
    /// @param skc The skolem cache (to allocate fresh variables if necessary)
    /// @param newSkolems The vector to add new variables to
    /// @return The conclusion of the inference.
    pub fn getDecomposeConclusion(
        nm: &NodeManager,
        x: &Node,
        l: &Node,
        isRev: bool,
        skc: &SkolemCache,
        newSkolems: &mut Vec<Node>,
    ) -> Node {
        Assert!(l.getType(None).isInteger());
        let n = if isRev {
            nm.mkNode(Kind::SUB, (nm.mkNode(Kind::STRING_LENGTH, x), l))
        } else {
            l.clone()
        };
        let sk1 = skc.mkSkolemCached(x, &n, StringSkolemId::SK_PREFIX, "dc_spt1");
        newSkolems.push(sk1.clone());
        let sk2 = skc.mkSkolemCached(x, &n, StringSkolemId::SK_SUFFIX_REM, "dc_spt2");
        newSkolems.push(sk2.clone());
        let conc = x.eqNode(&nm.mkNode(Kind::STRING_CONCAT, (&sk1, &sk2)));
        // add the length constraint to the conclusion
        let lc = nm
            .mkNode(Kind::STRING_LENGTH, if isRev { &sk2 } else { &sk1 })
            .eqNode(l);
        nm.mkNode(Kind::AND, (&conc, &lc))
    }

    /// This returns the conclusion of the extensionality rule, see
    /// ProofRule::STRING_EXT.
    ///
    /// @param nm Pointer to the node manager
    /// @param a The first string term
    /// @param b The second string term
    /// @param skc The skolem cache (to allocate fresh variables if necessary)
    /// @return The conclusion of the inference.
    pub fn getExtensionalityConclusion(
        nm: &NodeManager,
        a: &Node,
        b: &Node,
        skc: &SkolemCache,
    ) -> Node {
        let k = skc.mkSkolemFun(nm, SkolemId::STRINGS_DEQ_DIFF, Some(a), Some(b), None);
        // we could use seq.nth instead of substr
        let (ss1, ss2) = if a.getType(None).isString() {
            // substring of length 1
            let one = nm.mkConstInt(&Rational::from(1));
            (
                nm.mkNode(Kind::STRING_SUBSTR, (a, &k, &one)),
                nm.mkNode(Kind::STRING_SUBSTR, (b, &k, &one)),
            )
        } else {
            // as an optimization, for sequences, use seq.nth
            (
                nm.mkNode(Kind::SEQ_NTH, (a, &k)),
                nm.mkNode(Kind::SEQ_NTH, (b, &k)),
            )
        };

        // disequality between nth/substr
        let conc1 = ss1.eqNode(&ss2).negate();

        // The skolem k is in the bounds of at least
        // one string/sequence
        let len1 = nm.mkNode(Kind::STRING_LENGTH, a);
        let len2 = nm.mkNode(Kind::STRING_LENGTH, b);
        let zero = nm.mkConstInt(&Rational::from(0));
        let conc2 = nm.mkNode(Kind::LEQ, (&zero, &k));
        let conc3 = nm.mkNode(Kind::LT, (&k, &len1));
        let lenDeq = nm.mkNode(Kind::EQUAL, (&len1, &len2)).negate();

        let concs = [conc1, conc2, conc3];
        nm.mkNode(Kind::OR, (&lenDeq, nm.mkAnd(&concs)))
    }
}
