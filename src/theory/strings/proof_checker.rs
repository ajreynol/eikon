//! Port of src/theory/strings/proof_checker.{h,cpp}.
//!
//! Implementation of strings proof checker.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::proof::proof_checker::ProofChecker;
use crate::proof::proof_rule_checker::{ProofRuleChecker, ProofRuleChecker_data};
use crate::theory::strings::regexp_entail::RegExpEntail;
use crate::theory::strings::regexp_operation::RegExpOpr;
use crate::theory::strings::skolem_cache::SkolemCache;
use crate::theory::strings::theory_strings_preprocess::StringsPreprocess;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::{AlwaysAssert, Assert, Kind, ProofRule, Rational};

/// A checker for strings proofs
pub struct StringProofRuleChecker {
    base: ProofRuleChecker_data,
    /// cardinality of the alphabet, which impacts certain inferences
    d_alphaCard: u32,
}

impl StringProofRuleChecker {
    pub fn new(nm: &NodeManager, alphaCard: u32) -> Self {
        Self {
            base: ProofRuleChecker_data::new(nm),
            d_alphaCard: alphaCard,
        }
    }
}

impl ProofRuleChecker for StringProofRuleChecker {
    fn ProofRuleChecker_data(&self) -> &ProofRuleChecker_data {
        &self.base
    }

    /// Register all rules owned by this rule checker in pc.
    fn registerTo(self: Rc<Self>, pc: &ProofChecker) {
        for id in [
            ProofRule::CONCAT_EQ,
            ProofRule::CONCAT_UNIFY,
            ProofRule::CONCAT_SPLIT,
            ProofRule::CONCAT_CSPLIT,
            ProofRule::CONCAT_LPROP,
            ProofRule::CONCAT_CPROP,
            ProofRule::STRING_DECOMPOSE,
            ProofRule::STRING_LENGTH_POS,
            ProofRule::STRING_LENGTH_NON_EMPTY,
            ProofRule::STRING_REDUCTION,
            ProofRule::STRING_EAGER_REDUCTION,
            ProofRule::RE_INTER,
            ProofRule::RE_CONCAT,
            ProofRule::RE_UNFOLD_POS,
            ProofRule::RE_UNFOLD_NEG,
            ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED,
            ProofRule::STRING_CODE_INJ,
            ProofRule::STRING_SEQ_UNIT_INJ,
            ProofRule::STRING_EXT,
        ] {
            pc.registerChecker(id, Some(self.clone()));
        }
        // trusted rule
        pc.registerTrustedChecker(ProofRule::MACRO_STRING_INFERENCE, Some(self), 2);
    }

    /// Return the conclusion of the given proof step, or null if it is invalid
    fn checkInternal(&self, id: ProofRule, children: &[Node], args: &[Node]) -> Node {
        let nm = self.nodeManager();
        // core rules for word equations
        if id == ProofRule::CONCAT_EQ
            || id == ProofRule::CONCAT_UNIFY
            || id == ProofRule::CONCAT_SPLIT
            || id == ProofRule::CONCAT_CSPLIT
            || id == ProofRule::CONCAT_LPROP
            || id == ProofRule::CONCAT_CPROP
        {
            Assert!(!children.is_empty());
            Assert!(args.len() == 1);
            // all rules have an equality
            if children[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            // convert to concatenation form
            let mut tvec: Vec<Node> = Vec::new();
            let mut svec: Vec<Node> = Vec::new();
            utils::getConcat(&children[0][0], &mut tvec);
            utils::getConcat(&children[0][1], &mut svec);
            let nchildt = tvec.len();
            let nchilds = svec.len();
            let stringType = children[0][0].getType(None);
            // extract the Boolean corresponding to whether the rule is
            // reversed
            let mut isRev = false;
            if !<dyn ProofRuleChecker>::getBool(&args[0], &mut isRev) {
                return Node::null();
            }
            if id == ProofRule::CONCAT_EQ {
                Assert!(children.len() == 1);
                let mut index = 0;
                // scan the concatenation until we exhaust child proofs
                while index < nchilds && index < nchildt {
                    let currT = &tvec[if isRev { nchildt - 1 - index } else { index }];
                    let currS = &svec[if isRev { nchilds - 1 - index } else { index }];
                    if currT != currS {
                        break;
                    }
                    index += 1;
                }
                Assert!(index <= nchildt);
                Assert!(index <= nchilds);
                // the remainders are equal
                let tremVec: Vec<Node> = tvec
                    [(if isRev { 0 } else { index })..(nchildt - if isRev { index } else { 0 })]
                    .to_vec();
                let sremVec: Vec<Node> = svec
                    [(if isRev { 0 } else { index })..(nchilds - if isRev { index } else { 0 })]
                    .to_vec();
                // convert back to node
                let trem = utils::mkConcat(&tremVec, &stringType);
                let srem = utils::mkConcat(&sremVec, &stringType);
                return trem.eqNode(&srem);
            }
            // all remaining rules do something with the first child of each
            // side
            let mut t0 = tvec[if isRev { nchildt - 1 } else { 0 }].clone();
            let s0 = svec[if isRev { nchilds - 1 } else { 0 }].clone();
            if id == ProofRule::CONCAT_UNIFY {
                Assert!(children.len() == 2);
                if children[1].getKind() != Kind::EQUAL {
                    return Node::null();
                }
                for i in 0..2 {
                    let l = &children[1][i];
                    if l.getKind() != Kind::STRING_LENGTH {
                        return Node::null();
                    }
                    let term = if i == 0 { &t0 } else { &s0 };
                    if l[0] == **term {
                        continue;
                    }
                    return Node::null();
                }
                return children[1][0][0].eqNode(&children[1][1][0]);
            } else if id == ProofRule::CONCAT_SPLIT {
                Assert!(children.len() == 2);
                if children[1].getKind() != Kind::NOT
                    || children[1][0].getKind() != Kind::EQUAL
                    || children[1][0][0].getKind() != Kind::STRING_LENGTH
                    || children[1][0][0][0] != *t0
                    || children[1][0][1].getKind() != Kind::STRING_LENGTH
                    || children[1][0][1][0] != *s0
                {
                    return Node::null();
                }
            } else if id == ProofRule::CONCAT_CSPLIT {
                Assert!(children.len() == 2);
                let zero = nm.mkConstInt(&Rational::from(0));
                if children[1].getKind() != Kind::NOT
                    || children[1][0].getKind() != Kind::EQUAL
                    || children[1][0][0].getKind() != Kind::STRING_LENGTH
                    || children[1][0][0][0] != *t0
                    || children[1][0][1] != *zero
                {
                    return Node::null();
                }
                // note we guard that the length must be one here, despite
                // utils::getConcatConclusion allowing splicing below.
                if !s0.isConst() || !s0.getType(None).isStringLike() || Word::getLength(&s0) != 1 {
                    return Node::null();
                }
            } else if id == ProofRule::CONCAT_LPROP {
                Assert!(children.len() == 2);
                if children[1].getKind() != Kind::GT
                    || children[1][0].getKind() != Kind::STRING_LENGTH
                    || children[1][0][0] != *t0
                    || children[1][1].getKind() != Kind::STRING_LENGTH
                    || children[1][1][0] != *s0
                {
                    return Node::null();
                }
            } else if id == ProofRule::CONCAT_CPROP {
                Assert!(children.len() == 2);
                let zero = nm.mkConstInt(&Rational::from(0));

                if children[1].getKind() != Kind::NOT
                    || children[1][0].getKind() != Kind::EQUAL
                    || children[1][0][0].getKind() != Kind::STRING_LENGTH
                    || children[1][0][0][0] != *t0
                    || children[1][0][1] != *zero
                {
                    return Node::null();
                }
                if tvec.len() <= 1 {
                    return Node::null();
                }
                let w1 = tvec[if isRev { nchildt - 2 } else { 1 }].clone();
                if !w1.isConst() || !w1.getType(None).isStringLike() || Word::isEmpty(&w1) {
                    return Node::null();
                }
                let w2 = &s0;
                if !w2.isConst() || !w2.getType(None).isStringLike() || Word::isEmpty(w2) {
                    return Node::null();
                }
                // getConcatConclusion expects the adjacent constant to be
                // included
                t0 = if isRev {
                    nm.mkNode(Kind::STRING_CONCAT, (&w1, &t0))
                } else {
                    nm.mkNode(Kind::STRING_CONCAT, (&t0, &w1))
                };
            }
            // use skolem cache
            let skc = SkolemCache::new(nm, None);
            let mut newSkolems: Vec<Node> = Vec::new();
            let conc = utils::getConcatConclusion(nm, &t0, &s0, id, isRev, &skc, &mut newSkolems);
            return conc;
        } else if id == ProofRule::STRING_DECOMPOSE {
            Assert!(children.len() == 2);
            Assert!(args.len() == 1);
            let mut isRev = false;
            if !<dyn ProofRuleChecker>::getBool(&args[0], &mut isRev) {
                return Node::null();
            }
            let geq = &children[0];
            let atom = &children[1];
            let zero = nm.mkConstInt(&Rational::from(0));
            if geq.getKind() != Kind::GEQ || geq[1] != *zero {
                return Node::null();
            }
            if atom.getKind() != Kind::GEQ
                || atom[0].getKind() != Kind::STRING_LENGTH
                || geq[0] != atom[1]
            {
                return Node::null();
            }
            let skc = SkolemCache::new(nm, None);
            let mut newSkolems: Vec<Node> = Vec::new();
            let conc = utils::getDecomposeConclusion(
                nm,
                &Node::from(&atom[0][0]),
                &Node::from(&atom[1]),
                isRev,
                &skc,
                &mut newSkolems,
            );
            return conc;
        } else if id == ProofRule::STRING_REDUCTION
            || id == ProofRule::STRING_EAGER_REDUCTION
            || id == ProofRule::STRING_LENGTH_POS
        {
            Assert!(children.is_empty());
            Assert!(!args.is_empty());
            // These rules are based on calling a C++ method for returning a
            // valid lemma involving a single argument term.
            // Must convert to skolem form.
            let t = &args[0];
            let mut ret = Node::null();
            if id == ProofRule::STRING_REDUCTION {
                Assert!(args.len() == 1);
                // we do not use optimizations
                let skc = SkolemCache::new(nm, None);
                let mut conj: Vec<Node> = Vec::new();
                ret = StringsPreprocess::reduce(t, &mut conj, &skc, self.d_alphaCard as usize);
                conj.push(t.eqNode(&ret));
                ret = nm.mkAnd(&conj);
            } else if id == ProofRule::STRING_EAGER_REDUCTION {
                Assert!(args.len() == 1);
                let skc = SkolemCache::new(nm, None);
                ret = utils::eagerReduce(t, &skc, self.d_alphaCard);
            } else if id == ProofRule::STRING_LENGTH_POS {
                Assert!(args.len() == 1);
                ret = utils::lengthPositive(t);
            }
            if ret.isNull() {
                return Node::null();
            }
            return ret;
        } else if id == ProofRule::STRING_LENGTH_NON_EMPTY {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            let nemp = &children[0];
            if nemp.getKind() != Kind::NOT
                || nemp[0].getKind() != Kind::EQUAL
                || !nemp[0][1].isConst()
                || !nemp[0][1].getType(None).isStringLike()
            {
                return Node::null();
            }
            if !Word::isEmpty(&nemp[0][1]) {
                return Node::null();
            }
            let zero = nm.mkConstInt(&Rational::from(0));
            let clen = nm.mkNode(Kind::STRING_LENGTH, &nemp[0][0]);
            return clen.eqNode(&zero).notNode();
        } else if id == ProofRule::RE_INTER {
            if children.len() < 2 {
                return Node::null();
            }
            Assert!(args.is_empty());
            let mut reis: Vec<Node> = Vec::new();
            let mut x = Node::null();
            // make the regular expression intersection that summarizes all
            // memberships in the explanation
            for c in children {
                if c.getKind() != Kind::STRING_IN_REGEXP {
                    return Node::null();
                }
                if x.isNull() {
                    x = Node::from(&c[0]);
                } else if *x != c[0] {
                    // different LHS
                    return Node::null();
                }
                reis.push(Node::from(&c[1]));
            }
            let rei = nm.mkNode(Kind::REGEXP_INTER, &reis);
            return nm.mkNode(Kind::STRING_IN_REGEXP, (&x, &rei));
        } else if id == ProofRule::RE_CONCAT {
            if children.len() < 2 {
                return Node::null();
            }
            Assert!(args.is_empty());
            let mut ts: Vec<Node> = Vec::new();
            let mut rs: Vec<Node> = Vec::new();
            // make the regular expression concatenation
            for c in children {
                if c.getKind() != Kind::STRING_IN_REGEXP {
                    return Node::null();
                }
                ts.push(Node::from(&c[0]));
                rs.push(Node::from(&c[1]));
            }
            let tc = nm.mkNode(Kind::STRING_CONCAT, &ts);
            let rc = nm.mkNode(Kind::REGEXP_CONCAT, &rs);
            return nm.mkNode(Kind::STRING_IN_REGEXP, (&tc, &rc));
        } else if id == ProofRule::RE_UNFOLD_POS
            || id == ProofRule::RE_UNFOLD_NEG
            || id == ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED
        {
            Assert!(children.len() == 1);
            let skChild = &children[0];
            if id == ProofRule::RE_UNFOLD_NEG || id == ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED {
                if skChild.getKind() != Kind::NOT || skChild[0].getKind() != Kind::STRING_IN_REGEXP
                {
                    return Node::null();
                }
            } else if skChild.getKind() != Kind::STRING_IN_REGEXP {
                return Node::null();
            }
            let mut conc = Node::null();
            if id == ProofRule::RE_UNFOLD_POS {
                Assert!(args.is_empty());
                let mut newSkolems: Vec<Node> = Vec::new();
                let skc = SkolemCache::new(nm, None);
                conc = RegExpOpr::reduceRegExpPos(nm, skChild, &skc, &mut newSkolems);
            } else if id == ProofRule::RE_UNFOLD_NEG {
                Assert!(args.is_empty());
                conc = RegExpOpr::reduceRegExpNeg(nm, skChild);
            } else if id == ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED {
                Assert!(args.len() == 1);
                let mut isRev = false;
                if !<dyn ProofRuleChecker>::getBool(&args[0], &mut isRev) {
                    return Node::null();
                }
                let r = Node::from(&skChild[0][1]);
                if r.getKind() != Kind::REGEXP_CONCAT {
                    return Node::null();
                }
                let index = if isRev { r.getNumChildren() - 1 } else { 0 };
                let reLen = RegExpEntail::getFixedLengthForRegexp(&r[index]);
                if reLen.isNull() {
                    return Node::null();
                }
                conc = RegExpOpr::reduceRegExpNegConcatFixed(nm, skChild, &reLen, isRev);
            }
            return conc;
        } else if id == ProofRule::STRING_CODE_INJ {
            Assert!(children.is_empty());
            Assert!(args.len() == 2);
            Assert!(args[0].getType(None).isStringLike() && args[1].getType(None).isStringLike());
            let c1 = nm.mkNode(Kind::STRING_TO_CODE, &args[0]);
            let c2 = nm.mkNode(Kind::STRING_TO_CODE, &args[1]);
            let eqNegOne = c1.eqNode(&nm.mkConstInt(&Rational::from(-1)));
            let deq = c1.eqNode(&c2).negate();
            let eqn = args[0].eqNode(&args[1]);
            return nm.mkNode(Kind::OR, (&eqNegOne, &deq, &eqn));
        } else if id == ProofRule::STRING_SEQ_UNIT_INJ {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            if children[0].getKind() != Kind::EQUAL {
                return Node::null();
            }
            let mut t: [Node; 2] = [Node::null(), Node::null()];
            for i in 0..2 {
                let c = Node::from(&children[0][i]);
                let k = c.getKind();
                if k == Kind::SEQ_UNIT || k == Kind::STRING_UNIT {
                    t[i] = Node::from(&c[0]);
                } else if c.isConst() {
                    // notice that Word::getChars is not the right call here,
                    // since it gets a vector of sequences of length one. We
                    // actually need to extract the character.
                    if Word::getLength(&c) == 1 {
                        t[i] = Word::getNth(&c, 0);
                    }
                }
                if t[i].isNull() {
                    return Node::null();
                }
            }
            AlwaysAssert!(t[0].getType(None) == t[1].getType(None));
            return t[0].eqNode(&t[1]);
        } else if id == ProofRule::STRING_EXT {
            Assert!(children.len() == 1);
            Assert!(args.is_empty());
            let deq = &children[0];
            if deq.getKind() != Kind::NOT
                || deq[0].getKind() != Kind::EQUAL
                || !deq[0][0].getType(None).isStringLike()
            {
                return Node::null();
            }
            let skc = SkolemCache::new(nm, None);
            return utils::getExtensionalityConclusion(
                nm,
                &Node::from(&deq[0][0]),
                &Node::from(&deq[0][1]),
                &skc,
            );
        } else if id == ProofRule::MACRO_STRING_INFERENCE {
            Assert!(args.len() >= 3);
            return args[0].clone();
        }
        Node::null()
    }
}
