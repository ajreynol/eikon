//! Port of src/theory/strings/eqc_info.{h,cpp}.
//!
//! Equivalence class info for the theory of strings.

use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::{Assert, Kind};

/// SAT-context-dependent information about an equivalence class. This
/// information is updated eagerly as assertions are processed by the theory of
/// strings at standard effort.
pub struct EqcInfo {
    /// If non-null, this is a term x from this eq class such that str.len( x )
    /// occurs as a term in this SAT context.
    pub d_lengthTerm: CDO<Node>,
    /// If non-null, this is a term x from this eq class such that str.code( x )
    /// occurs as a term in this SAT context.
    pub d_codeTerm: CDO<Node>,
    pub d_cardinalityLemK: CDO<u32>,
    pub d_normalizedLength: CDO<Node>,
    /// If this is a string equivalence class, this is
    /// a node that explains the longest constant prefix known of this
    /// equivalence class. This can either be:
    /// (1) A term from this equivalence class, including a constant "ABC" or
    /// concatenation term (str.++ "ABC" ...), or
    /// (2) A membership of the form (str.in.re x R) where x is in this
    /// equivalence class and R is a regular expression of the form
    /// (str.to.re "ABC") or (re.++ (str.to.re "ABC") ...).
    ///
    /// If this is an integer equivalence class, this is the lower bound
    /// of the value of this equivalence class.
    pub d_firstBound: CDO<Node>,
    /// same as above, for suffix and integer upper bounds.
    pub d_secondBound: CDO<Node>,
}

impl EqcInfo {
    pub fn new(c: &Context) -> Self {
        Self {
            d_lengthTerm: CDO::new(c, None),
            d_codeTerm: CDO::new(c, None),
            d_cardinalityLemK: CDO::new(c, None),
            d_normalizedLength: CDO::new(c, None),
            d_firstBound: CDO::new(c, None),
            d_secondBound: CDO::new(c, None),
        }
    }

    /// add prefix constant
    ///
    /// This informs this equivalence class info that a term t in its
    /// equivalence class has a constant prefix (if isSuf=true) or suffix
    /// (if isSuf=false). The constant c (if non-null) is the value of that
    /// constant, if it has been computed already.
    ///
    /// If this method returns a non-null node ret, then ret is a conjunction
    /// corresponding to a conflict that holds in the current context.
    pub fn addEndpointConst(&self, t: &Node, c: &Node, isSuf: bool) -> Node {
        let mut c = c.clone();
        // check conflict
        let prev = if isSuf {
            self.d_secondBound.get().clone()
        } else {
            self.d_firstBound.get().clone()
        };
        if !prev.isNull() {
            let prevC = utils::getConstantEndpoint(&TNode::from(&prev), isSuf);
            Assert!(!prevC.isNull());
            Assert!(prevC.isConst());
            if c.isNull() {
                c = utils::getConstantEndpoint(&TNode::from(t), isSuf);
                Assert!(!c.isNull());
            }
            Assert!(c.isConst());
            let mut conflict = false;
            // if the constant prefixes are different
            if c != prevC {
                // conflicts between constants should be handled by equality
                // engine
                Assert!(!t.isConst() || !prev.isConst());
                let pvs = Word::getLength(&TNode::from(&prevC));
                let cvs = Word::getLength(&TNode::from(&c));
                if pvs == cvs || (pvs > cvs && t.isConst()) || (cvs > pvs && prev.isConst()) {
                    // If equal length, cannot be equal due to node check above.
                    // If one is fully constant and has less length than the
                    // other, then the other will not fit and we are in
                    // conflict.
                    conflict = true;
                } else {
                    let larges = if pvs > cvs { &prevC } else { &c };
                    let smalls = if pvs > cvs { &c } else { &prevC };
                    if isSuf {
                        conflict = !Word::hasSuffix(&TNode::from(larges), &TNode::from(smalls));
                    } else {
                        conflict = !Word::hasPrefix(&TNode::from(larges), &TNode::from(smalls));
                    }
                }
                if !conflict && (pvs > cvs || prev.isConst()) {
                    // current is subsumed, either shorter prefix or the other
                    // is a full constant
                    return Node::null();
                }
            } else if !t.isConst() {
                // current is subsumed since the other may be a full constant
                return Node::null();
            }
            if conflict {
                return Self::mkMergeConflict(t, &prev, false);
            }
        }
        if isSuf {
            self.d_secondBound.set(t);
        } else {
            self.d_firstBound.set(t);
        }
        Node::null()
    }

    /// Make merge conflict. Let "bound term" refer to a term that is set
    /// as the data member of this class for d_firstBound or d_secondBound.
    /// This method is called when this implies that two terms occur in an
    /// equivalence class that have conflicting properties. For example,
    /// t may be (str.in_re x (re.++ (str.to_re "A") R2)) and prev may be
    /// (str.++ "B" y), where the equivalence class of x has merged into
    /// the equivalence class of (str.++ "B" y). This method would return
    /// the conflict:
    ///   (and (= x (str.++ "B" y)) (str.in_re x (re.++ (str.to_re "A") R2)))
    /// for this input.
    ///
    /// @param t The first bound term
    /// @param prev The second bound term
    /// @param isArith Whether this is an arithmetic conflict. This impacts
    /// whether (str.in_re x R) is processed as x or (str.len x).
    /// @return The node corresponding to the conflict.
    pub fn mkMergeConflict(t: &Node, prev: &Node, isArith: bool) -> Node {
        let nm = t.getNodeManager();
        let mut ccs: Vec<Node> = Vec::new();
        let mut r: [Node; 2] = [Node::null(), Node::null()];
        for (i, ri) in r.iter_mut().enumerate() {
            let tp = if i == 0 { t } else { prev };
            if tp.getKind() == Kind::STRING_IN_REGEXP {
                ccs.push(tp.clone());
                *ri = if isArith {
                    nm.mkNode(Kind::STRING_LENGTH, &tp[0])
                } else {
                    Node::from(&tp[0])
                };
            } else {
                *ri = tp.clone();
            }
        }
        if r[0] != r[1] {
            ccs.push(r[0].eqNode(&r[1]));
        }
        Assert!(!ccs.is_empty());
        nm.mkAnd(&ccs)
    }
}
