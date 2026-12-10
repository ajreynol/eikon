//! Port of src/theory/strings/theory_strings_utils.{h,cpp}.
//!
//! Util functions for theory strings.
//!
//! eikon: cvc5's namespace `strings::utils` is the module `utils` here,
//! which `crate::theory::strings` re-exports.
//!
//! Not yet ported: all but `getDefaultAlphabetCardinality`, which the string
//! enumerators use, and `mkConcat` and `mkConcatForConstSequence`, which the
//! printer uses. getConcat is ported for arithmetic entailment.

pub mod utils {
    use crate::Assert;
    use crate::expr::kind::Kind;
    use crate::expr::node::Node;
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
}
