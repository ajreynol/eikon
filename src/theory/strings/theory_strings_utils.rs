//! Port of src/theory/strings/theory_strings_utils.{h,cpp}.
//!
//! Util functions for theory strings.
//!
//! eikon: cvc5's namespace `strings::utils` is the module `utils` here,
//! which `crate::theory::strings` re-exports.
//!
//! Not yet ported: all but `getDefaultAlphabetCardinality`, which the string
//! enumerators use, `mkConcat` and `mkConcatForConstSequence`, which the
//! printer uses, `getConcat`, for arithmetic entailment, and
//! `isCharacterRange`, `isUnboundedWildcard`, `getRegexpComponents` and
//! `isRegExpKind`, for regular expression entailment. `isSimpleRegExp` is left
//! out, as nothing calls it (docs/cvc5-changes.md, "Code that nothing
//! reaches").

pub mod utils {
    use crate::Assert;
    use crate::expr::kind::Kind;
    use crate::expr::node::{Node, TNode};
    use crate::expr::sequence::Sequence;
    use crate::expr::type_node::TypeNode;
    use crate::theory::strings::word::Word;
    use crate::util::string::String;

    /// get the default cardinality of the alphabet used
    pub fn getDefaultAlphabetCardinality() -> u32 {
        // 3*16^4 = 196608 values in the SMT-LIB standard for Unicode strings
        const _: () = assert!(String::smtlibNumCodes() == 196608);
        Assert!(String::smtlibNumCodes() <= String::num_codes());
        String::smtlibNumCodes()
    }

    pub fn getConcat(n: &Node, c: &mut Vec<Node>) {
        if matches!(n.getKind(), Kind::STRING_CONCAT | Kind::REGEXP_CONCAT) {
            c.extend(n.begin().map(Node::from));
        } else {
            c.push(n.clone());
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
}
