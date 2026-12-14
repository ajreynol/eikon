//! Port of src/theory/quantifiers/extended_rewrite.{h,cpp}.
//!
//! extended rewriting class
//!
//! The flag `isXor` of `extendedRewriteEqRes` and `extendedRewriteEqChain`,
//! which is false in every call, is left out with the branches for it, and so
//! is `solveEquality`, which returns null (docs/cvc5-changes.md, "Code that
//! nothing reaches"). Trace output is not ported; the names of the rewrites,
//! which only tracing prints, are kept as arguments of `debugExtendedRewrite`.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::rewriter::Rewriter;
use crate::theory::strings::arith_entail::ArithEntail;
use crate::theory::strings::sequences_rewriter::SequencesRewriter;
use crate::theory::strings::strings_entail::StringsEntail;
use crate::theory::strings::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory::Theory;
use crate::theory::theory_id::{THEORY_ARITH, THEORY_SETS, THEORY_STRINGS};
use crate::theory::theory_rewriter::TheoryRewriter;
use crate::util::hash::{HashMap, HashSet};
use crate::util::rational::Rational;
use crate::{Assert, attribute};

struct ExtRewriteAttributeId;
attribute!(ExtRewriteAttribute = Attribute<ExtRewriteAttributeId, Node>);

struct ExtRewriteAggAttributeId;
attribute!(ExtRewriteAggAttribute = Attribute<ExtRewriteAggAttributeId, Node>);

/// Extended rewriter
///
/// This class is used for all rewriting that is not necessarily
/// helpful for quantifier-free solving, but is helpful
/// in other use cases. An example of this is SyGuS, where rewriting
/// can be used for generalizing refinement lemmas, and hence
/// should be highly aggressive.
///
/// This class extended the standard techniques for rewriting
/// with techniques, including but not limited to:
/// - Redundant child elimination,
/// - Sorting children of commutative operators,
/// - Boolean constraint propagation,
/// - Equality chain normalization,
/// - Negation normal form,
/// - Simple ITE pulling,
/// - ITE conditional variable elimination,
/// - ITE condition subsumption.
pub struct ExtendedRewriter<'a> {
    /// Pointer to the underlying node manager
    d_nm: Rc<NodeManager>,
    /// The underlying rewriter that we are extending
    d_rew: &'a Rewriter,
    /// Whether this extended rewriter applies aggressive rewriting techniques,
    /// which are more expensive. Examples of aggressive rewriting include:
    /// - conditional rewriting,
    /// - condition merging,
    /// - sorting childing of commutative operators with more than 5 children.
    ///
    /// Aggressive rewriting is applied for SyGuS, whereas non-aggressive rewriting
    /// may be applied as a preprocessing step.
    d_aggr: bool,
    /// Common constant nodes
    d_true: Node,
    d_false: Node,
    d_intZero: Node,
}

impl Drop for ExtendedRewriter<'_> {
    fn drop(&mut self) {
        // C++ destroys members in reverse declaration order.
        self.d_intZero = Node::null();
        self.d_false = Node::null();
        self.d_true = Node::null();
    }
}

impl<'a> ExtendedRewriter<'a> {
    pub fn new(nm: &Rc<NodeManager>, rew: &'a Rewriter, aggr: Option<bool>) -> Self {
        let d_true = nm.mkConst(&true);
        let d_false = nm.mkConst(&false);
        let d_intZero = nm.mkConstInt(&Rational::from(0));
        Self {
            d_nm: nm.clone(),
            d_rew: rew,
            d_aggr: aggr.unwrap_or(true),
            d_true,
            d_false,
            d_intZero,
        }
    }

    /// cache that the extended rewritten form of n is ret
    fn setCache(&self, n: &Node, ret: &Node) {
        if self.d_aggr {
            n.setAttribute(ExtRewriteAggAttribute, ret.clone());
        } else {
            n.setAttribute(ExtRewriteAttribute, ret.clone());
        }
    }

    /// get the cache for n
    fn getCache(&self, n: &Node) -> Node {
        if self.d_aggr {
            if n.hasAttribute(ExtRewriteAggAttribute) {
                return n.getAttribute(ExtRewriteAggAttribute);
            }
        } else if n.hasAttribute(ExtRewriteAttribute) {
            return n.getAttribute(ExtRewriteAttribute);
        }
        Node::null()
    }

    /// add to children
    ///
    /// Adds nc to the vector of children, if dropDup is true, we do not add
    /// nc if it already occurs in children. This method returns false in this
    /// case, otherwise it returns true.
    fn addToChildren(&self, nc: &TNode, children: &mut Vec<Node>, dropDup: bool) -> bool {
        // If the operator is non-additive, do not consider duplicates
        if dropDup && children.iter().any(|c| c == nc) {
            return false;
        }
        children.push(Node::from(nc));
        true
    }

    /// return the extended rewritten form of n
    ///
    /// eikon: n is passed by value in cvc5 and assigned to (docs/porting.md,
    /// "Order of destruction").
    pub fn extendedRewrite(&self, n: &mut Node) -> Node {
        *n = self.d_rew.rewrite(n);

        // has it already been computed?
        let ncache = self.getCache(n);
        if !ncache.isNull() {
            return ncache;
        }

        let mut ret = n.clone();
        let nm = &self.d_nm;

        //--------------------pre-rewrite
        if self.d_aggr {
            let mut pre_new_ret = Node::null();
            if ret.getKind() == Kind::IMPLIES {
                pre_new_ret = nm.mkNode(Kind::OR, (&*ret[0].negate(), &ret[1]));
                self.debugExtendedRewrite(&ret, &pre_new_ret, "IMPLIES elim");
            } else if ret.getKind() == Kind::XOR {
                pre_new_ret = nm.mkNode(Kind::EQUAL, (&*ret[0].negate(), &ret[1]));
                self.debugExtendedRewrite(&ret, &pre_new_ret, "XOR elim");
            } else if ret.getKind() == Kind::NOT {
                pre_new_ret = self.extendedRewriteNnf(&ret);
                self.debugExtendedRewrite(&ret, &pre_new_ret, "NNF");
            }
            if !pre_new_ret.isNull() {
                ret = self.extendedRewrite(&mut pre_new_ret.clone());
                self.setCache(n, &ret);
                return ret;
            }
        }
        //--------------------end pre-rewrite

        //--------------------rewrite children
        if n.getNumChildren() > 0 {
            let mut children: Vec<Node> = Vec::new();
            if n.getMetaKind() == metakind::PARAMETERIZED {
                children.push(n.getOperator());
            }
            let k = n.getKind();
            let mut childChanged = false;
            let isNonAdditive = TermUtil::isNonAdditive(k);
            // We flatten associative operators below, which requires k to be n-ary.
            let isAssoc = TermUtil::isAssoc(k, Some(true));
            for i in 0..n.getNumChildren() {
                let nc = self.extendedRewrite(&mut Node::from(&n[i]));
                childChanged = nc != n[i] || childChanged;
                if isAssoc && nc.getKind() == n.getKind() {
                    for ncc in &nc {
                        if !self.addToChildren(ncc, &mut children, isNonAdditive) {
                            childChanged = true;
                        }
                    }
                } else if !self.addToChildren(&nc, &mut children, isNonAdditive) {
                    childChanged = true;
                }
            }
            Assert!(!children.is_empty());
            // Some commutative operators have rewriters that are agnostic to order,
            // thus, we sort here.
            if TermUtil::isComm(k, None) && (self.d_aggr || children.len() <= 5) {
                childChanged = true;
                children.sort();
            }
            if childChanged {
                if isNonAdditive && children.len() == 1 {
                    // we may have subsumed children down to one
                    ret = children[0].clone();
                } else if isAssoc && children.len() > metakind::getMaxArityForKind(k) as usize {
                    Assert!(metakind::getMaxArityForKind(k) >= 2);
                    // kind may require binary construction
                    ret = children[0].clone();
                    for child in &children[1..] {
                        ret = nm.mkNode(k, (&ret, child));
                    }
                } else {
                    ret = nm.mkNode(k, &children);
                }
            }
        }
        ret = self.d_rew.rewrite(&ret);
        //--------------------end rewrite children

        // now, do extended rewrite
        let mut new_ret = Node::null();

        //---------------------- theory-independent post-rewriting
        if ret.getKind() == Kind::ITE {
            new_ret = self.extendedRewriteIte(Kind::ITE, &ret, None);
        } else if matches!(ret.getKind(), Kind::AND | Kind::OR) {
            new_ret = self.extendedRewriteAndOr(&ret);
        } else if ret.getKind() == Kind::EQUAL {
            new_ret =
                self.extendedRewriteEqChain(Kind::EQUAL, Kind::AND, Kind::OR, Kind::NOT, &ret);
            if !new_ret.isNull() {
                self.debugExtendedRewrite(&ret, &new_ret, "Bool eq-chain simplify");
            } else {
                let tret = ret[0].getType(None);
                if tret.isInteger() {
                    let ae = ArithEntail::new(nm, Some(self.d_rew), None);
                    new_ret = ae.rewritePredViaEntailment(&ret, None);
                    if !new_ret.isNull() {
                        self.debugExtendedRewrite(&ret, &new_ret, "String EQUAL len entailment");
                    }
                } else if tret.isStringLike() {
                    new_ret = self.extendedRewriteStrings(&ret);
                }
            }
        } else if ret.getKind() == Kind::GEQ && ret[0].getType(None).isInteger() {
            let ae = ArithEntail::new(nm, Some(self.d_rew), None);
            new_ret = ae.rewritePredViaEntailment(&ret, None);
            if !new_ret.isNull() {
                self.debugExtendedRewrite(&ret, &new_ret, "String GEQ len entailment");
            }
        }
        Assert!(new_ret.isNull() || new_ret != ret);
        if new_ret.isNull() && ret.getKind() != Kind::ITE {
            // simple ITE pulling
            new_ret = self.extendedRewritePullIte(Kind::ITE, &ret);
        }
        //----------------------end theory-independent post-rewriting

        //----------------------theory-specific post-rewriting
        if new_ret.isNull() {
            let tid = if ret.getKind() == Kind::ITE {
                <dyn Theory>::theoryOf(&ret.getType(None), None)
            } else {
                <dyn Theory>::theoryOf_node(&ret, None, None)
            };
            match tid {
                THEORY_STRINGS => new_ret = self.extendedRewriteStrings(&ret),
                THEORY_SETS => new_ret = self.extendedRewriteSets(&ret),
                THEORY_ARITH => new_ret = self.extendedRewriteArith(&ret),
                _ => {}
            }
        }
        //----------------------end theory-specific post-rewriting

        //----------------------aggressive rewrites
        if new_ret.isNull() && self.d_aggr {
            new_ret = self.extendedRewriteAggr(&ret);
        }
        //----------------------end aggressive rewrites

        self.setCache(n, &ret);
        if !new_ret.isNull() {
            ret = self.extendedRewrite(&mut new_ret.clone());
        }
        self.setCache(n, &ret);
        ret
    }

    /// extended rewrite aggressive
    ///
    /// All aggressive rewriting techniques (those that should be prioritized
    /// at a lower level) go in this function.
    fn extendedRewriteAggr(&self, n: &Node) -> Node {
        let mut new_ret = Node::null();
        let polarity = n.getKind() != Kind::NOT;
        let ret_atom = if n.getKind() == Kind::NOT {
            Node::from(&n[0])
        } else {
            n.clone()
        };
        if (ret_atom.getKind() == Kind::EQUAL && ret_atom[0].getType(None).isRealOrInt())
            || ret_atom.getKind() == Kind::GEQ
        {
            // ITE term removal in polynomials
            // e.g. ite( x=0, x, y ) = x+1 ---> ( x=0 ^ y = x+1 )
            // compute monomial sum
            let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
            if ArithMSum::getMonomialSumLit(&ret_atom, &mut msum) {
                for v in msum.keys() {
                    if v.getKind() == Kind::ITE {
                        let mut veq = Node::null();
                        let res = ArithMSum::isolate_literal(
                            v,
                            &msum,
                            &mut veq,
                            ret_atom.getKind(),
                            None,
                        );
                        if res != 0 {
                            // try pulling ITE
                            new_ret = self.extendedRewritePullIte(Kind::ITE, &veq);
                            if !new_ret.isNull() {
                                if !polarity {
                                    new_ret = new_ret.negate();
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        // TODO (#1706) : conditional rewriting, condition merging
        new_ret
    }

    //--------------------------------------generic utilities
    /// Rewrite ITE, for example:
    ///
    /// ite( ~C, s, t ) ---> ite( C, t, s )
    /// ite( A or B, s, t ) ---> ite( ~A and ~B, t, s )
    /// ite( x = c, x, t ) --> ite( x = c, c, t )
    /// t * { x -> c } = s => ite( x = c, s, t ) ---> t
    ///
    /// The parameter "full" (true by default) indicates an effort level that
    /// this rewrite will take. If full is false, then we do only perform
    /// rewrites that strictly decrease the term size of n.
    fn extendedRewriteIte(&self, itek: Kind, n: &Node, full: Option<bool>) -> Node {
        let full = full.unwrap_or(true);
        Assert!(n.getKind() == itek);
        Assert!(n[1] != n[2]);

        let nm = &self.d_nm;

        let mut flip_cond = Node::null();
        if n[0].getKind() == Kind::NOT {
            flip_cond = Node::from(&n[0][0]);
        } else if n[0].getKind() == Kind::OR {
            // a | b ---> ~( ~a & ~b )
            flip_cond = TermUtil::simpleNegate(&n[0]);
        }
        if !flip_cond.isNull() {
            let new_ret = nm.mkNode(Kind::ITE, (&*flip_cond, &n[2], &n[1]));
            // only print debug trace if full=true
            if full {
                self.debugExtendedRewrite(n, &new_ret, "ITE flip");
            }
            return new_ret;
        }
        // Boolean true/false return
        let tn = n.getType(None);
        if tn.isBoolean() {
            for i in 1..=2 {
                if n[i].isConst() {
                    let mut cond = if i == 1 {
                        Node::from(&n[0])
                    } else {
                        n[0].negate()
                    };
                    let other = &n[if i == 1 { 2 } else { 1 }];
                    let mut retk = Kind::AND;
                    if *n[i].getConst::<bool>() {
                        retk = Kind::OR;
                    } else {
                        cond = cond.negate();
                    }
                    let new_ret = nm.mkNode(retk, (&*cond, other));
                    if full {
                        // ite( A, true, B ) ---> A V B
                        // ite( A, false, B ) ---> ~A /\ B
                        // ite( A, B,  true ) ---> ~A V B
                        // ite( A, B, false ) ---> A /\ B
                        self.debugExtendedRewrite(n, &new_ret, "ITE const return");
                    }
                    return new_ret;
                }
            }
        }

        // get entailed equalities in the condition
        let mut eq_conds: Vec<Node> = Vec::new();
        let ck = n[0].getKind();
        if ck == Kind::EQUAL {
            eq_conds.push(Node::from(&n[0]));
        } else if ck == Kind::AND {
            for cn in &n[0] {
                if cn.getKind() == Kind::EQUAL {
                    eq_conds.push(Node::from(cn));
                }
            }
        }

        let mut new_ret = Node::null();
        let t1 = Node::from(&n[1]);
        let t2 = Node::from(&n[2]);
        let mut ss_reason = "";

        'eq_conds: for eq in &eq_conds {
            // simple invariant ITE
            for i in 0..=1 {
                // ite( x = y ^ C, y, x ) ---> x
                // this is subsumed by the rewrites below
                if t2 == eq[i] && t1 == eq[1 - i] {
                    new_ret = t2.clone();
                    ss_reason = "ITE simple rev subs";
                    break 'eq_conds;
                }
            }
        }
        if new_ret.isNull() {
            // merging branches
            'branches: for i in 1..=2 {
                if n[i].getKind() == Kind::ITE {
                    let no = &n[3 - i];
                    for j in 1..=2 {
                        if n[i][j] == *no {
                            // e.g.
                            // ite( C1, ite( C2, t1, t2 ), t1 ) ----> ite( C1 ^ ~C2, t2, t1 )
                            let nc1 = if i == 2 {
                                n[0].negate()
                            } else {
                                Node::from(&n[0])
                            };
                            let nc2 = if j == 1 {
                                n[i][0].negate()
                            } else {
                                Node::from(&n[i][0])
                            };
                            let new_cond = nm.mkNode(Kind::AND, (&nc1, &nc2));
                            new_ret = nm.mkNode(Kind::ITE, (&*new_cond, &n[i][3 - j], no));
                            ss_reason = "ITE merge branch";
                            break 'branches;
                        }
                    }
                }
            }
        }

        if new_ret.isNull() && self.d_aggr {
            // If x is less than t based on an ordering, then we use { x -> t } as a
            // substitution to the children of ite( x = t ^ C, s, t ) below.
            let subs = Subs::default();
            self.inferSubstitution(&n[0], &subs, Some(true));

            if !subs.empty() {
                // reverse substitution to opposite child
                // r{ x -> t } = s  implies  ite( x=t ^ C, s, r ) ---> r
                // We can use ordinary substitute since the result of the substitution
                // is not being returned. In other words, nn is only being used to query
                // whether the second branch is a generalization of the first.
                let mut nn = subs.apply(&t2);
                if nn != t2 {
                    nn = self.d_rew.rewrite(&nn);
                    if nn == t1 {
                        new_ret = t2.clone();
                        ss_reason = "ITE rev subs";
                    }
                }

                // ite( x=t ^ C, s, r ) ---> ite( x=t ^ C, s{ x -> t }, r )
                // must use partial substitute here, to avoid substitution into witness
                let rkinds: BTreeMap<Kind, bool> = BTreeMap::new();
                nn = self.partialSubstitute_subs(&t1, &subs, &rkinds);
                nn = self.d_rew.rewrite(&nn);
                if nn != t1 {
                    // If full=false, then we've duplicated a term u in the children of n.
                    // For example, when ITE pulling, we have n is of the form:
                    //   ite( C, f( u, t1 ), f( u, t2 ) )
                    // We must show that at least one copy of u dissappears in this case.
                    if nn == t2 {
                        new_ret = nn;
                        ss_reason = "ITE subs invariant";
                    } else if full || nn.isConst() {
                        new_ret = nm.mkNode(itek, (&n[0], &*nn, &*t2));
                        ss_reason = "ITE subs";
                    }
                }
            }
            if new_ret.isNull() {
                // ite( C, t, s ) ----> ite( C, t, s { C -> false } )
                // use partial substitute to avoid substitution into witness
                let mut assign: BTreeMap<Node, Node> = BTreeMap::new();
                assign.insert(Node::from(&n[0]), self.d_false.clone());
                let rkinds: BTreeMap<Kind, bool> = BTreeMap::new();
                let mut nn = self.partialSubstitute(&t2, &assign, &rkinds);
                if nn != t2 {
                    nn = self.d_rew.rewrite(&nn);
                    if nn == t1 {
                        new_ret = nn;
                        ss_reason = "ITE subs invariant false";
                    } else if full || nn.isConst() {
                        new_ret = nm.mkNode(itek, (&n[0], &*t1, &*nn));
                        ss_reason = "ITE subs false";
                    }
                }
            }
        }

        // only print debug trace if full=true
        if !new_ret.isNull() && full {
            self.debugExtendedRewrite(n, &new_ret, ss_reason);
        }

        new_ret
    }

    /// Rewrite AND/OR
    ///
    /// This implements BCP, factoring, and equality resolution for the Boolean
    /// term n whose top symbolic is AND/OR.
    fn extendedRewriteAndOr(&self, n: &Node) -> Node {
        // all the below rewrites are aggressive
        if !self.d_aggr {
            return Node::null();
        }
        // we allow substitutions to recurse over any kind, except WITNESS which is
        // managed by partialSubstitute.
        let bcp_kinds: BTreeMap<Kind, bool> = BTreeMap::new();
        let mut new_ret = self.extendedRewriteBcp(Kind::AND, Kind::OR, Kind::NOT, &bcp_kinds, n);
        if !new_ret.isNull() {
            self.debugExtendedRewrite(n, &new_ret, "Bool bcp");
            return new_ret;
        }
        // factoring
        new_ret = self.extendedRewriteFactoring(Kind::AND, Kind::OR, n);
        if !new_ret.isNull() {
            self.debugExtendedRewrite(n, &new_ret, "Bool factoring");
            return new_ret;
        }

        // equality resolution
        new_ret =
            self.extendedRewriteEqRes(Kind::AND, Kind::OR, Kind::EQUAL, Kind::NOT, &bcp_kinds, n);
        self.debugExtendedRewrite(n, &new_ret, "Bool eq res");
        new_ret
    }

    /// Pull ITE, for example:
    ///
    ///   D=C2 ---> false
    ///     implies
    ///   D=ite( C, C1, C2 ) --->  C ^ D=C1
    ///
    ///   f(t,t1) --> s  and  f(t,t2)---> s
    ///     implies
    ///   f(t,ite(C,t1,t2)) ---> s
    ///
    /// If this function returns a non-null node ret, then n ---> ret.
    fn extendedRewritePullIte(&self, itek: Kind, n: &Node) -> Node {
        Assert!(n.getKind() != Kind::ITE);
        if n.isClosure() {
            // don't pull ITE out of quantifiers
            return n.clone();
        }
        let nm = &self.d_nm;
        let tn = n.getType(None);
        let mut children: Vec<Node> = Vec::new();
        let hasOp = n.getMetaKind() == metakind::PARAMETERIZED;
        if hasOp {
            children.push(n.getOperator());
        }
        let nchildren = n.getNumChildren();
        for i in 0..nchildren {
            children.push(Node::from(&n[i]));
        }
        let mut ite_c: BTreeMap<usize, [Node; 2]> = BTreeMap::new();
        for i in 0..nchildren {
            // these rewrites in this loop are currently classified as not aggressive,
            // although in previous versions they were classified as aggressive. These
            // are shown to help in some Kind2 problems.
            if n[i].getKind() == itek {
                let ii = if hasOp { i + 1 } else { i };
                let ite_ci = ite_c.entry(i).or_default();
                for j in 0..2 {
                    children[ii] = Node::from(&n[i][j + 1]);
                    let pull = nm.mkNode(n.getKind(), &children);
                    let pullr = self.d_rew.rewrite(&pull);
                    children[ii] = Node::from(&n[i]);
                    ite_ci[j] = pullr;
                }
                if ite_ci[0] == ite_ci[1] {
                    // ITE dual invariance
                    // f( t1..s1..tn ) ---> t  and  f( t1..s2..tn ) ---> t implies
                    // f( t1..ite( A, s1, s2 )..tn ) ---> t
                    self.debugExtendedRewrite(n, &ite_ci[0], "ITE dual invariant");
                    return ite_ci[0].clone();
                }
                if nchildren == 2
                    && (n[1 - i].isVar() || n[1 - i].isConst())
                    && !n[1 - i].getType(None).isBoolean()
                    && tn.isBoolean()
                {
                    // always pull variable or constant with binary (theory) predicate
                    // e.g. P( x, ite( A, t1, t2 ) ) ---> ite( A, P( x, t1 ), P( x, t2 ) )
                    let new_ret = nm.mkNode(Kind::ITE, (&n[i][0], &*ite_ci[0], &*ite_ci[1]));
                    self.debugExtendedRewrite(n, &new_ret, "ITE pull var predicate");
                    return new_ret;
                }
                for j in 0..2 {
                    let pullr = &ite_ci[j];
                    if pullr.isConst() || *pullr == n[i][j + 1] {
                        // ITE single child elimination
                        // f( t1..s1..tn ) ---> t  where t is a constant or s1 itself
                        // implies
                        // f( t1..ite( A, s1, s2 )..tn ) ---> ite( A, t, f( t1..s2..tn ) )
                        let new_ret;
                        if tn.isBoolean() && pullr.isConst() {
                            // remove false/true child immediately
                            let pol = *pullr.getConst::<bool>();
                            let mut new_children: Vec<Node> = Vec::new();
                            new_children.push(if (j == 0) == pol {
                                Node::from(&n[i][0])
                            } else {
                                n[i][0].negate()
                            });
                            new_children.push(ite_ci[1 - j].clone());
                            new_ret =
                                nm.mkNode(if pol { Kind::OR } else { Kind::AND }, &new_children);
                            self.debugExtendedRewrite(n, &new_ret, "ITE Bool single elim");
                        } else {
                            new_ret = nm.mkNode(itek, (&n[i][0], &*ite_ci[0], &*ite_ci[1]));
                            self.debugExtendedRewrite(n, &new_ret, "ITE single elim");
                        }
                        return new_ret;
                    }
                }
            }
        }
        if self.d_aggr {
            for (i, ite_ci) in &ite_c {
                let nite = &n[*i];
                Assert!(nite.getKind() == itek);
                // now, simply pull the ITE and try ITE rewrites
                let mut pull_ite = nm.mkNode(itek, (&nite[0], &*ite_ci[0], &*ite_ci[1]));
                pull_ite = self.d_rew.rewrite(&pull_ite);
                if pull_ite.getKind() == Kind::ITE {
                    let new_pull_ite = self.extendedRewriteIte(itek, &pull_ite, Some(false));
                    if !new_pull_ite.isNull() {
                        self.debugExtendedRewrite(n, &new_pull_ite, "ITE pull rewrite");
                        return new_pull_ite;
                    }
                } else {
                    // A general rewrite could eliminate the ITE by pulling.
                    // An example is:
                    //   ~( ite( C, ~x, ~ite( C, y, x ) ) ) --->
                    //   ite( C, ~~x, ite( C, y, x ) ) --->
                    //   x
                    // where ~ is bitvector negation.
                    self.debugExtendedRewrite(n, &pull_ite, "ITE pull basic elim");
                    return pull_ite;
                }
            }
        }

        Node::null()
    }

    /// Negation Normal Form (NNF), for example:
    ///
    ///   ~( A & B ) ---> ( ~ A | ~B )
    ///   ~( ite( A, B, C ) ---> ite( A, ~B, ~C )
    ///
    /// If this function returns a non-null node ret, then n ---> ret.
    fn extendedRewriteNnf(&self, ret: &Node) -> Node {
        Assert!(ret.getKind() == Kind::NOT);

        let mut nk = ret[0].getKind();
        let mut neg_ch = false;
        let mut neg_ch_1 = false;
        if matches!(nk, Kind::AND | Kind::OR) {
            neg_ch = true;
            nk = if nk == Kind::AND { Kind::OR } else { Kind::AND };
        } else if nk == Kind::IMPLIES {
            neg_ch = true;
            neg_ch_1 = true;
            nk = Kind::AND;
        } else if nk == Kind::ITE {
            neg_ch = true;
            neg_ch_1 = true;
        } else if nk == Kind::XOR {
            nk = Kind::EQUAL;
        } else if nk == Kind::EQUAL && ret[0][0].getType(None).isBoolean() {
            neg_ch_1 = true;
        } else {
            return Node::null();
        }

        let mut new_children: Vec<Node> = Vec::new();
        for (i, c) in ret[0].begin().enumerate() {
            let c = if (i == 0 && neg_ch_1) != neg_ch {
                c.negate()
            } else {
                Node::from(c)
            };
            new_children.push(c);
        }
        self.d_nm.mkNode(nk, &new_children)
    }

    /// (type-independent) Boolean constraint propagation, for example:
    ///
    ///   ~A & ( B V A ) ---> ~A & B
    ///   A & ( B = ( A V C ) ) ---> A & B
    ///
    /// This function takes as arguments the kinds that specify AND, OR, and NOT.
    /// It additionally takes as argument a map bcp_kinds. If this map is
    /// non-empty, then all terms that have a Kind that is *not* in this map should
    /// be treated as immutable. This is for instance to prevent propagation
    /// beneath illegal terms. As an example:
    ///   (bvand A (bvor A B)) is equivalent to (bvand A (bvor 1...1 B)), but
    ///   (bvand A (bvadd A B)) is not equivalent to (bvand A (bvadd 1..1 B)),
    /// hence, when using this function to do BCP for bit-vectors, we have that
    /// BITVECTOR_AND is a bcp_kind, but BITVECTOR_ADD is not.
    ///
    /// If this function returns a non-null node ret, then n ---> ret.
    fn extendedRewriteBcp(
        &self,
        andk: Kind,
        ork: Kind,
        notk: Kind,
        bcp_kinds: &BTreeMap<Kind, bool>,
        ret: &Node,
    ) -> Node {
        let k = ret.getKind();
        Assert!(k == andk || k == ork);

        let nm = &self.d_nm;

        let tn = ret.getType(None);
        let truen = TermUtil::mkTypeMaxValue(&tn);
        let falsen = TermUtil::mkTypeValue(&tn, 0);

        // terms to process
        let mut to_process: Vec<Node> = ret.begin().map(Node::from).collect();
        // the processing terms
        let mut clauses: Vec<Node> = Vec::new();
        // the terms we have propagated information to
        let mut prop_clauses: HashSet<Node> = HashSet::default();
        // the assignment
        let mut assign: BTreeMap<Node, Node> = BTreeMap::new();

        let ok = if k == andk { ork } else { andk };
        // global polarity : when k=ork, everything is negated
        let gpol = k == andk;

        loop {
            // process the current nodes
            while !to_process.is_empty() {
                let mut new_to_process: Vec<Node> = Vec::new();
                for cn in &to_process {
                    let cnk = cn.getKind();
                    let pol = cnk != notk;
                    let cln = if cnk == notk {
                        Node::from(&cn[0])
                    } else {
                        cn.clone()
                    };
                    Assert!(cln.getKind() != notk);
                    if (pol && cln.getKind() == k) || (!pol && cln.getKind() == ok) {
                        // flatten
                        for ccln in &cln {
                            let lccln = if pol {
                                Node::from(ccln)
                            } else {
                                TermUtil::mkNegate(notk, ccln)
                            };
                            new_to_process.push(lccln);
                        }
                    } else {
                        // add it to the assignment
                        let val = if gpol == pol { &truen } else { &falsen };
                        if let Some(it) = assign.get(&cln) {
                            if val != it {
                                // a conflicting assignment: we are done
                                return if gpol { falsen.clone() } else { truen.clone() };
                            }
                        } else {
                            assign.insert(cln.clone(), val.clone());
                        }

                        // also, treat it as clause if possible
                        if cln.getNumChildren() > 0
                            && (bcp_kinds.is_empty() || bcp_kinds.contains_key(&cln.getKind()))
                            && !clauses.contains(cn)
                            && !prop_clauses.contains(cn)
                        {
                            clauses.push(cn.clone());
                        }
                    }
                }
                to_process = new_to_process;
            }

            // apply substitution to all subterms of clauses
            let mut new_clauses: Vec<Node> = Vec::new();
            for c in &clauses {
                let cpol = c.getKind() != notk;
                let ca = if c.getKind() == notk {
                    Node::from(&c[0])
                } else {
                    c.clone()
                };
                let mut childChanged = false;
                let mut ccs_children: Vec<Node> = Vec::new();
                for cc in &ca {
                    // always use partial substitute, to avoid substitution in witness
                    // substitution is only applicable to compatible kinds in bcp_kinds
                    let ccs = self.partialSubstitute(cc, &assign, bcp_kinds);
                    childChanged = childChanged || ccs != *cc;
                    ccs_children.push(ccs);
                }
                if childChanged {
                    if ca.getMetaKind() == metakind::PARAMETERIZED {
                        ccs_children.insert(0, ca.getOperator());
                    }
                    let mut ccs = nm.mkNode(ca.getKind(), &ccs_children);
                    ccs = if cpol {
                        ccs
                    } else {
                        TermUtil::mkNegate(notk, &ccs)
                    };
                    ccs = self.d_rew.rewrite(&ccs);
                    to_process.push(ccs);
                    // store this as a node that propagation touched. This marks c so that
                    // it will not be included in the final construction.
                    prop_clauses.insert(ca);
                } else {
                    new_clauses.push(c.clone());
                }
            }
            clauses = new_clauses;
            if to_process.is_empty() {
                break;
            }
        }

        // remake the node
        if !prop_clauses.is_empty() {
            let mut children: Vec<Node> = Vec::new();
            for (a, val) in &assign {
                // if propagation did not touch a
                if !prop_clauses.contains(a) {
                    Assert!(*val == truen || *val == falsen);
                    let ln = if (*val == truen) == gpol {
                        a.clone()
                    } else {
                        TermUtil::mkNegate(notk, a)
                    };
                    children.push(ln);
                }
            }
            return if children.len() == 1 {
                children[0].clone()
            } else {
                nm.mkNode(k, &children)
            };
        }

        // libc++ destroys the vector from the back, after the maps, which
        // frees the negated clauses in that order.
        drop(assign);
        drop(prop_clauses);
        while clauses.pop().is_some() {}
        Node::null()
    }

    /// (type-independent) factoring, for example:
    ///
    ///   ( A V B ) ^ ( A V C ) ----> A V ( B ^ C )
    ///   ( A ^ B ) V ( A ^ C ) ----> A ^ ( B V C )
    ///
    /// This function takes as arguments the kinds that specify AND, OR.
    /// We assume that the children of n do not contain duplicates.
    fn extendedRewriteFactoring(&self, andk: Kind, ork: Kind, n: &Node) -> Node {
        let nm = &self.d_nm;

        let nk = n.getKind();
        Assert!(nk == andk || nk == ork);
        let onk = if nk == andk { ork } else { andk };
        // count the number of times atoms occur
        let mut lit_to_cl: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut cl_to_lits: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for nc in n {
            let nc = Node::from(nc);
            if nc.getKind() == onk {
                for ncl in &nc {
                    let ncl = Node::from(ncl);
                    let cls = lit_to_cl.entry(ncl.clone()).or_default();
                    if !cls.contains(&nc) {
                        cls.push(nc.clone());
                        cl_to_lits.entry(nc.clone()).or_default().push(ncl);
                    }
                }
            } else {
                lit_to_cl.entry(nc.clone()).or_default().push(nc.clone());
                cl_to_lits.entry(nc.clone()).or_default().push(nc);
            }
        }
        // get the maximum shared literal to factor
        let mut max_size = 0;
        let mut flit = Node::null();
        for (lit, cls) in &lit_to_cl {
            if cls.len() > max_size {
                max_size = cls.len();
                flit = lit.clone();
            }
        }
        if max_size > 1 {
            // do the factoring
            let mut children: Vec<Node> = Vec::new();
            let mut fchildren: Vec<Node> = Vec::new();
            let cls = &lit_to_cl[&flit];
            for nc in n {
                let nc = Node::from(nc);
                if !cls.contains(&nc) {
                    children.push(nc);
                } else {
                    // rebuild
                    let lits = cl_to_lits.entry(nc).or_default();
                    let itlfl = lits.iter().position(|l| *l == flit);
                    Assert!(itlfl.is_some());
                    if let Some(itlfl) = itlfl {
                        lits.remove(itlfl);
                    }
                    // rebuild
                    if !lits.is_empty() {
                        let new_cl = if lits.len() == 1 {
                            lits[0].clone()
                        } else {
                            nm.mkNode(onk, &*lits)
                        };
                        fchildren.push(new_cl);
                    }
                }
            }
            // rebuild the factored children
            Assert!(!fchildren.is_empty());
            let fcn = if fchildren.len() == 1 {
                fchildren[0].clone()
            } else {
                nm.mkNode(nk, &fchildren)
            };
            children.push(nm.mkNode(onk, (&flit, &fcn)));
            return if children.len() == 1 {
                children[0].clone()
            } else {
                nm.mkNode(nk, &children)
            };
        }
        Node::null()
    }

    /// (type-independent) equality resolution, for example:
    ///
    ///   ( A V C ) & ( A = B ) ---> ( B V C ) & ( A = B )
    ///   ( A V ~B ) & ( A = B ) ----> ( A = B )
    ///   ( A V B ) & ( A xor B ) ----> ( A xor B )
    ///   ( A & B ) V ( A xor B ) ----> B V ( A xor B )
    ///
    /// This function takes as arguments the kinds that specify AND, OR, EQUAL,
    /// and NOT.
    /// It additionally takes as argument a map bcp_kinds, which
    /// serves the same purpose as the above function.
    /// If this function returns a non-null node ret, then n ---> ret.
    fn extendedRewriteEqRes(
        &self,
        andk: Kind,
        ork: Kind,
        eqk: Kind,
        notk: Kind,
        bcp_kinds: &BTreeMap<Kind, bool>,
        n: &Node,
    ) -> Node {
        Assert!(n.getKind() == andk || n.getKind() == ork);

        let nm = &self.d_nm;
        let nk = n.getKind();
        let gpol = nk == andk;
        for i in 0..n.getNumChildren() {
            let lit = &n[i];
            if lit.getKind() == eqk {
                // eq is the equality we are basing a substitution on
                let mut eq = Node::null();
                if !gpol {
                    // can only turn disequality into equality if types are the same
                    if lit[1].getType(None) == lit.getType(None) {
                        // t != s ---> ~t = s
                        if lit[1].getKind() == notk && lit[0].getKind() != notk {
                            eq = nm.mkNode(
                                Kind::EQUAL,
                                (&lit[0], &*TermUtil::mkNegate(notk, &lit[1])),
                            );
                        } else {
                            eq = nm.mkNode(
                                Kind::EQUAL,
                                (&*TermUtil::mkNegate(notk, &lit[0]), &lit[1]),
                            );
                        }
                    }
                } else {
                    eq = if eqk == Kind::EQUAL {
                        Node::from(lit)
                    } else {
                        nm.mkNode(Kind::EQUAL, (&lit[0], &lit[1]))
                    };
                }
                if !eq.isNull() {
                    // see if it corresponds to a substitution
                    let subs = Subs::default();
                    if self.inferSubstitution(&eq, &subs, None) {
                        Assert!(subs.size() == 1);
                        let mut children: Vec<Node> = Vec::new();
                        let mut childrenChanged = false;
                        // apply to all other children
                        for j in 0..n.getNumChildren() {
                            let mut ccs = Node::from(&n[j]);
                            if i != j {
                                // Substitution is only applicable to compatible kinds. We always
                                // use the partialSubstitute method to avoid substitution into
                                // witness terms.
                                ccs = self.partialSubstitute_subs(&ccs, &subs, bcp_kinds);
                                childrenChanged = childrenChanged || n[j] != ccs;
                            }
                            children.push(ccs);
                        }
                        if childrenChanged {
                            return nm.mkNode(nk, &children);
                        }
                    }
                }
            }
        }

        Node::null()
    }
}

/// A simple subsumption trie used to compute pairwise list subsets
#[derive(Default)]
struct SimpSubsumeTrie {
    /// the children of this node
    d_children: BTreeMap<Node, SimpSubsumeTrie>,
    /// the term at this node
    d_data: Node,
}

impl SimpSubsumeTrie {
    /// add term to the trie
    ///
    /// This adds term c to this trie, whose atom list is alist. This adds terms
    /// s to subsumes such that the atom list of s is a subset of the atom list
    /// of c. For example, say:
    ///   c1.alist = { A }
    ///   c2.alist = { C }
    ///   c3.alist = { B, C }
    ///   c4.alist = { A, B, D }
    ///   c5.alist = { A, B, C }
    /// If these terms are added in the order c1, c2, c3, c4, c5, then:
    ///   addTerm c1 results in subsumes = {}
    ///   addTerm c2 results in subsumes = {}
    ///   addTerm c3 results in subsumes = { c2 }
    ///   addTerm c4 results in subsumes = { c1 }
    ///   addTerm c5 results in subsumes = { c1, c2, c3 }
    /// Notice that the intended use case of this trie is to add term t before t'
    /// only when size( t.alist ) <= size( t'.alist ).
    ///
    /// The last two arguments (0 and true by default) describe the state of the
    /// path [t0...tn] we have followed in the trie during the recursive call.
    /// If doAdd = true,
    ///   then n+1 = index and alist[1]...alist[n] = t1...tn. If index=alist.size()
    ///   we add c as the current node of this trie.
    /// If doAdd = false,
    ///   then t1...tn occur in alist.
    fn addTerm(
        &mut self,
        c: &Node,
        alist: &[Node],
        subsumes: &mut Vec<Node>,
        index: Option<usize>,
        doAdd: Option<bool>,
    ) {
        let index = index.unwrap_or(0);
        let doAdd = doAdd.unwrap_or(true);
        if !self.d_data.isNull() {
            subsumes.push(self.d_data.clone());
        }
        if doAdd && index == alist.len() {
            self.d_data = c.clone();
            return;
        }
        // try all children where we have this atom
        for (a, cp) in &mut self.d_children {
            if alist.contains(a) {
                cp.addTerm(c, alist, subsumes, Some(0), Some(false));
            }
        }
        if doAdd {
            self.d_children
                .entry(alist[index].clone())
                .or_default()
                .addTerm(c, alist, subsumes, Some(index + 1), Some(doAdd));
        }
    }
}

impl ExtendedRewriter<'_> {
    /// (type-independent) Equality chain rewriting, for example:
    ///
    ///   A = ( A = B ) ---> B
    ///   ( A = D ) = ( C = B ) ---> A = ( B = ( C = D ) )
    ///   A = ( A & B ) ---> ~A | B
    ///
    /// If this function returns a non-null node ret, then n ---> ret.
    /// This function takes as arguments the kinds that specify EQUAL, AND, OR,
    /// and NOT.
    fn extendedRewriteEqChain(
        &self,
        eqk: Kind,
        andk: Kind,
        ork: Kind,
        notk: Kind,
        ret: &Node,
    ) -> Node {
        Assert!(ret.getKind() == eqk);

        // this rewrite is aggressive; it in fact has the precondition that other
        // aggressive rewrites (including BCP) have been applied.
        if !self.d_aggr {
            return Node::null();
        }

        let nm = &self.d_nm;

        let tn = ret[0].getType(None);

        // sort/cancelling for Boolean EQUAL/XOR-chains

        // get the children on either side
        let mut gpol = true;
        let mut children: Vec<Node> = Vec::new();
        for curr in ret {
            let mut curr = curr;
            // assume, if necessary, right associative
            while curr.getKind() == eqk && curr[0].getType(None) == tn {
                children.push(Node::from(&curr[0]));
                curr = &curr[1];
            }
            children.push(Node::from(curr));
        }

        let mut cstatus: BTreeMap<Node, bool> = BTreeMap::new();
        // add children to status
        for c in &children {
            let mut a = c.clone();
            if a.getKind() == notk {
                gpol = !gpol;
                a = Node::from(&a[0]);
            }
            if cstatus.remove(&a).is_none() {
                cstatus.insert(a, true);
            }
            // otherwise, cancels
        }

        if cstatus.is_empty() {
            return TermUtil::mkTypeConst(&ret.getType(None), gpol);
        }

        children.clear();

        // compute the atoms of each child
        let mut atoms: BTreeMap<Node, BTreeMap<Node, bool>> = BTreeMap::new();
        let mut alist: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        let mut atom_count: Vec<(Node, usize)> = Vec::new();
        let cs: Vec<Node> = cstatus.keys().cloned().collect();
        for c in &cs {
            if !cstatus[c] {
                // already eliminated
                continue;
            }
            let ck = c.getKind();
            if ck == andk || ck == ork {
                for (j, cl) in c.begin().enumerate() {
                    let pol = cl.getKind() != notk;
                    let ca = if pol {
                        Node::from(cl)
                    } else {
                        Node::from(&cl[0])
                    };
                    let newVal = if ck == andk { !pol } else { pol };
                    let atomsc = atoms.entry(c.clone()).or_default();
                    Assert!(!atomsc.contains_key(&ca));
                    // polarity is flipped when we are AND
                    atomsc.insert(ca.clone(), newVal);
                    alist.entry(c.clone()).or_default().push(ca.clone());

                    // if this already exists as a child of the equality chain, eliminate.
                    // this catches cases like ( x & y ) = ( ( x & y ) | z ), where we
                    // consider ( x & y ) a unit, whereas below it is expanded to
                    // ~( ~x | ~y ).
                    if cstatus.get(&ca) == Some(&true) {
                        // cancel it
                        cstatus.insert(ca, false);
                        cstatus.insert(c.clone(), false);
                        // make new child
                        // x = ( y | ~x ) ---> y & x
                        // x = ( y | x ) ---> ~y | x
                        // x = ( y & x ) ---> y | ~x
                        // x = ( y & ~x ) ---> ~y & ~x
                        let mut new_children: Vec<Node> = Vec::new();
                        for (k, ck) in c.begin().enumerate() {
                            if j != k {
                                new_children.push(Node::from(ck));
                            }
                        }
                        let mut nc = [
                            Node::from(&c[j]),
                            if new_children.len() == 1 {
                                new_children[0].clone()
                            } else {
                                nm.mkNode(ck, &new_children)
                            },
                        ];
                        // negate the proper child
                        let nindex = if (ck == andk) == pol { 0 } else { 1 };
                        nc[nindex] = TermUtil::mkNegate(notk, &nc[nindex]);
                        let nk = if pol { ork } else { andk };
                        // store as new child
                        children.push(nm.mkNode(nk, (&nc[0], &nc[1])));
                        break;
                    }
                }
            } else {
                let pol = ck != notk;
                let ca = if pol { c.clone() } else { Node::from(&c[0]) };
                atoms.entry(c.clone()).or_default().insert(ca.clone(), pol);
                alist.entry(c.clone()).or_default().push(ca);
            }
            atom_count.push((c.clone(), alist[c].len()));
        }
        // sort the atoms in each atom list
        for al in alist.values_mut() {
            al.sort();
        }
        // check subsumptions
        // sort by #atoms
        atom_count.sort_by_key(|ac| ac.1);
        let mut sst = SimpSubsumeTrie::default();
        // eikon: cvc5 sorts atom_count and then loops over cstatus, by node id.
        // See "Subsumption in an equality chain depends on which clause is
        // older" in docs/cvc5-changes.md.
        for (c, _) in &atom_count {
            if !cstatus[c] {
                // already eliminated
                continue;
            }
            let itc = &atoms[c];
            let mut subsumes: Vec<Node> = Vec::new();
            sst.addTerm(c, &alist[c], &mut subsumes, None, None);
            for cc in &subsumes {
                if !cstatus[cc] {
                    // subsumes a child that was already eliminated
                    continue;
                }
                // for each of the atoms in cc
                let itcc = &atoms[cc];
                let mut common_children: Vec<Node> = Vec::new();
                let mut diff_children: Vec<Node> = Vec::new();
                for (a, polcc) in itcc {
                    // compare the polarity
                    Assert!(itc.contains_key(a));
                    let polc = itc[a];
                    let lit = if polc {
                        a.clone()
                    } else {
                        TermUtil::mkNegate(notk, a)
                    };
                    if polc != *polcc {
                        diff_children.push(lit);
                    } else {
                        common_children.push(lit);
                    }
                }
                let mut rem_children: Vec<Node> = Vec::new();
                for (a, polc) in itc {
                    if !itcc.contains_key(a) {
                        rem_children.push(if *polc {
                            a.clone()
                        } else {
                            TermUtil::mkNegate(notk, a)
                        });
                    }
                }
                let mut do_rewrite = false;
                if common_children.is_empty() && itc.len() == itcc.len() && itcc.len() == 2 {
                    // x | y = ~x | ~y ---> ~( x = y )
                    do_rewrite = true;
                    children.push(diff_children[0].clone());
                    children.push(diff_children[1].clone());
                    gpol = !gpol;
                } else if common_children.is_empty() && diff_children.len() == 1 {
                    do_rewrite = true;
                    // x = ( ~x | y ) ---> ~( ~x | ~y )
                    let mut remn = if rem_children.len() == 1 {
                        rem_children[0].clone()
                    } else {
                        nm.mkNode(ork, &rem_children)
                    };
                    remn = TermUtil::mkNegate(notk, &remn);
                    children.push(nm.mkNode(ork, (&diff_children[0], &remn)));
                    gpol = !gpol;
                } else if diff_children.len() == 1 && itc.len() == itcc.len() {
                    // ( x | y | z ) = ( x | ~y | z ) ---> ( x | z )
                    do_rewrite = true;
                    Assert!(!common_children.is_empty());
                    let comn = if common_children.len() == 1 {
                        common_children[0].clone()
                    } else {
                        nm.mkNode(ork, &common_children)
                    };
                    children.push(comn);
                } else if diff_children.is_empty() {
                    do_rewrite = true;
                    if rem_children.is_empty() {
                        // x | y = x | y ---> true
                        // this can happen if we have ( ~x & ~y ) = ( x | y )
                        children.push(TermUtil::mkTypeMaxValue(&tn));
                    } else {
                        // x | y = ( x | y | z ) ---> ( x | y | ~z )
                        let mut remn = if rem_children.len() == 1 {
                            rem_children[0].clone()
                        } else {
                            nm.mkNode(ork, &rem_children)
                        };
                        remn = TermUtil::mkNegate(notk, &remn);
                        let comn = if common_children.len() == 1 {
                            common_children[0].clone()
                        } else {
                            nm.mkNode(ork, &common_children)
                        };
                        children.push(nm.mkNode(ork, (&comn, &remn)));
                    }
                }
                if do_rewrite {
                    // eliminate the children, reverse polarity as needed
                    for c_rem in [c, cc] {
                        cstatus.insert(c_rem.clone(), false);
                        if c_rem.getKind() == andk {
                            gpol = !gpol;
                        }
                    }
                    break;
                }
            }
        }

        // sorted right associative chain
        let mut has_nvar = false;
        let mut nvar_index = 0;
        for (c, status) in &cstatus {
            if *status {
                if !c.isVar() {
                    has_nvar = true;
                    nvar_index = children.len();
                }
                children.push(c.clone());
            }
        }
        children.sort();

        if !gpol {
            // negate the constant child if it exists
            let nindex = if has_nvar { nvar_index } else { 0 };
            children[nindex] = TermUtil::mkNegate(notk, &children[nindex]);
        }
        let mut new_ret = children[children.len() - 1].clone();
        let mut index = children.len() - 1;
        while index > 0 {
            index -= 1;
            new_ret = nm.mkNode(eqk, (&children[index], &new_ret));
        }
        new_ret = self.d_rew.rewrite(&new_ret);
        if new_ret != *ret {
            return new_ret;
        }
        Node::null()
    }

    /// Partial substitute
    ///
    /// Applies the substitution specified by assign to n, recursing only beneath
    /// terms whose Kind appears in rkinds (when rkinds is empty), and additionally
    /// never recursing beneath WITNESS.
    fn partialSubstitute(
        &self,
        n: &TNode,
        assign: &BTreeMap<Node, Node>,
        rkinds: &BTreeMap<Kind, bool>,
    ) -> Node {
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let mut visit: Vec<TNode> = vec![n.clone()];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur) {
                None => {
                    if let Some(ita) = assign.get(&cur) {
                        visited.insert(cur, ita.clone());
                    } else {
                        // If rkinds is non-empty, then can only recurse on its kinds.
                        // We also always disallow substitution into witness. Notice that
                        // we disallow witness here, due to unsoundness when applying contextual
                        // substitutions over witness terms (see #4620).
                        let k = cur.getKind();
                        if k != Kind::WITNESS && (rkinds.is_empty() || rkinds.contains_key(&k)) {
                            visited.insert(cur.clone(), Node::null());
                            visit.push(cur.clone());
                            for cn in &cur {
                                visit.push(cn.clone());
                            }
                        } else {
                            let ret = Node::from(&cur);
                            visited.insert(cur, ret);
                        }
                    }
                }
                Some(it) if it.isNull() => {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    if cur.getMetaKind() == metakind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    }
                    for cn in &cur {
                        let it = &visited[cn];
                        Assert!(!it.isNull());
                        childChanged = childChanged || *cn != *it;
                        children.push(it.clone());
                    }
                    if childChanged {
                        ret = self.d_nm.mkNode(cur.getKind(), &children);
                    }
                    visited.insert(cur, ret);
                }
                Some(_) => {}
            }
        }
        Assert!(visited.contains_key(n));
        Assert!(!visited[n].isNull());
        visited[n].clone()
    }

    /// same as above, with the subs utility
    fn partialSubstitute_subs(
        &self,
        n: &TNode,
        subs: &Subs,
        rkinds: &BTreeMap<Kind, bool>,
    ) -> Node {
        let mut assign: BTreeMap<Node, Node> = BTreeMap::new();
        for (v, s) in subs.d_vars.borrow().iter().zip(subs.d_subs.borrow().iter()) {
            assign.insert(v.clone(), s.clone());
        }
        self.partialSubstitute(n, &assign, rkinds)
    }

    /// infer substitution
    ///
    /// If n is an equality of the form x = t, where t is either:
    /// (1) a constant, or
    /// (2) a variable y such that x < y based on an ordering,
    /// then this method adds {x -> y} to subs and return true, otherwise
    /// it returns false.
    /// If usePred is true (it is false by default), we may additionally add
    /// n -> true, or n\[0\] -> false is n is a negation.
    fn inferSubstitution(&self, n: &TNode, subs: &Subs, usePred: Option<bool>) -> bool {
        if n.getKind() == Kind::AND {
            let mut ret = false;
            for nc in n {
                let cret = self.inferSubstitution(nc, subs, usePred);
                ret = ret || cret;
            }
            return ret;
        }
        if n.getKind() == Kind::EQUAL {
            // see if it can be put into form x = y
            // TODO (#1706) : implement solveEquality
            let mut v = [Node::null(), Node::null()];
            for i in 0..2 {
                if n[i].isConst() {
                    subs.add(&Node::from(&n[1 - i]), Some(&Node::from(&n[i])));
                    return true;
                }
                if n[i].isVar() {
                    v[i] = Node::from(&n[i]);
                } else if TermUtil::isNegate(n[i].getKind()) && n[i][0].isVar() {
                    v[i] = Node::from(&n[i][0]);
                }
            }
            for i in 0..2 {
                let r1 = &v[i];
                let mut r2 = v[1 - i].clone();
                if r1.isVar() && ((r2.isVar() && *r1 < r2) || r2.isConst()) {
                    r2 = Node::from(&n[1 - i]);
                    if v[i] != n[i] {
                        Assert!(TermUtil::isNegate(n[i].getKind()));
                        r2 = TermUtil::mkNegate(n[i].getKind(), &r2);
                    }
                    if !subs.contains(r1) {
                        subs.add(r1, Some(&r2));
                        return true;
                    }
                }
            }
        }
        if usePred.unwrap_or(false) {
            let negated = n.getKind() == Kind::NOT;
            let var = Node::from(if negated { &n[0] } else { n });
            let s = self.d_nm.mkConst(&!negated);
            subs.add(&var, Some(&s));
            return true;
        }
        false
    }
    //--------------------------------------end generic utilities

    //--------------------------------------theory-specific top-level calls
    // If these methods return a non-null node ret', then ret is equivalent to
    // ret'.
    fn extendedRewriteStrings(&self, node: &Node) -> Node {
        // allow recursive approximations
        let nm = &self.d_nm;
        let ae = Rc::new(ArithEntail::new(nm, Some(self.d_rew), Some(true)));
        let se = Rc::new(StringsEntail::new(Some(self.d_rew), &ae));
        let sr = SequencesRewriter::new(nm, &ae, &se, None);

        let k = node.getKind();
        if k == Kind::EQUAL {
            // we invoke the extended equality rewriter, which does standard
            // rewrites, which notice are only invoked at preprocessing
            // and not during Rewriter::rewrite.
            let ret = sr.rewriteEqualityExt(node);
            if ret != *node {
                self.debugExtendedRewrite(node, &ret, "STR_EXT_EQ_REWRITE");
                return ret;
            }

            // ------- length entailment
            let len0 = nm.mkNode(Kind::STRING_LENGTH, &node[0]);
            let len1 = nm.mkNode(Kind::STRING_LENGTH, &node[1]);
            let mut len_eq = len0.eqNode(&len1);
            len_eq = self.d_rew.rewrite(&len_eq);
            if len_eq == self.d_false {
                self.debugExtendedRewrite(node, &self.d_false, "String EQUAL len entailment");
                return self.d_false.clone();
            }

            let stype = node[0].getType(None);
            let mut c: [Vec<Node>; 2] = Default::default();
            for (i, ci) in c.iter_mut().enumerate() {
                utils::getConcat(&node[i], ci);
            }

            // ------- homogeneous constants
            for i in 0..2 {
                let cn = StringsEntail::checkHomogeneousString(&Node::from(&node[i]));
                if !cn.isNull() && !Word::isEmpty(&cn) {
                    Assert!(cn.isConst());
                    Assert!(Word::getLength(&cn) == 1);

                    // The operands of the concat on each side of the equality without
                    // constant strings
                    let mut trimmed: [Vec<Node>; 2] = Default::default();
                    // Counts the number of `cn`s on each side
                    let mut numCns = [0usize; 2];
                    for j in 0..2 {
                        // Sort the operands of the concats on both sides of the equality
                        // (since both sides may only contain one char, the order does not
                        // matter)
                        c[j].sort();
                        for cc in &c[j] {
                            if cc.isConst() {
                                // Count the number of `cn`s in the string constant and make
                                // sure that all chars are `cn`s
                                let veccc = Word::getChars(cc);
                                for cv in &veccc {
                                    if *cv != cn {
                                        // This conflict case should mostly should be taken care of by
                                        // multiset reasoning in the strings rewriter, but we
                                        // recognize this conflict just in case.
                                        self.debugExtendedRewrite(
                                            node,
                                            &self.d_false,
                                            "STR_EQ_CONST_NHOMOG",
                                        );
                                        return self.d_false.clone();
                                    }
                                    numCns[j] += 1;
                                }
                            } else {
                                trimmed[j].push(cc.clone());
                            }
                        }
                    }

                    // We have to remove the same number of `cn`s from both sides, so the
                    // side with less `cn`s determines how many we can remove
                    let trimmedConst = numCns[0].min(numCns[1]);
                    for j in 0..2 {
                        let diff = numCns[j] - trimmedConst;
                        if diff != 0 {
                            // Add a constant string to the side with more `cn`s to restore
                            // the difference in number of `cn`s
                            let vec = vec![cn.clone(); diff];
                            trimmed[j].push(Word::mkWordFlatten(&vec));
                        }
                    }

                    let lhs = utils::mkConcat(&trimmed[i], &stype);
                    let ss = utils::mkConcat(&trimmed[1 - i], &stype);
                    if lhs != node[i] || ss != node[1 - i] {
                        // e.g.
                        //  "AA" = y ++ x ---> "AA" = x ++ y if x < y
                        //  "AAA" = y ++ "A" ++ z ---> "AA" = y ++ z
                        //
                        // We generally don't apply the extended equality rewriter if the
                        // original node was an equality but we may be able to do additional
                        // rewriting here.
                        let new_ret = lhs.eqNode(&ss);
                        self.debugExtendedRewrite(node, &new_ret, "STR_EQ_CONST_NHOMOG");
                        return new_ret;
                    }
                }
            }
        } else if k == Kind::STRING_CONCAT {
            // Sort adjacent operands in str.++ that all result in the same string or
            // the empty string.
            //
            // E.g.: (str.++ ... (str.replace "A" x "") "A" (str.substr "A" 0 z) ...)
            // --> (str.++ ... [sort those 3 arguments] ... )
            let mut vec: Vec<Node> = node.begin().map(Node::from).collect();
            let mut lastIdx = 0;
            let mut lastX = Node::null();
            for i in 0..vec.len() {
                let s = se.getStringOrEmpty(&vec[i]);
                if s != lastX {
                    vec[lastIdx..i].sort();
                    lastX = s;
                    lastIdx = i;
                }
            }
            vec[lastIdx..].sort();
            let tn = node.getType(None);
            let retNode = utils::mkConcat(&vec, &tn);
            if retNode != *node {
                self.debugExtendedRewrite(node, &retNode, "CONCAT_NORM_SORT");
                return retNode;
            }
        } else if k == Kind::STRING_SUBSTR {
            let tot_len = self
                .d_rew
                .rewrite(&nm.mkNode(Kind::STRING_LENGTH, &node[0]));
            // (str.substr s x y) --> "" if x < len(s) |= 0 >= y
            let n1_lt_tot_len = self
                .d_rew
                .rewrite(&nm.mkNode(Kind::LT, (&node[1], &*tot_len)));
            if ae.checkWithAssumption(
                &n1_lt_tot_len,
                &self.d_intZero,
                &Node::from(&node[2]),
                Some(false),
            ) {
                let ret = Word::mkEmptyWord(&node.getType(None));
                self.debugExtendedRewrite(node, &ret, "SS_START_ENTAILS_ZERO_LEN");
                return ret;
            }

            // (str.substr s x y) --> "" if 0 < y |= x >= str.len(s)
            let non_zero_len = self
                .d_rew
                .rewrite(&nm.mkNode(Kind::LT, (&*self.d_intZero, &node[2])));
            if ae.checkWithAssumption(&non_zero_len, &Node::from(&node[1]), &tot_len, Some(false)) {
                let ret = Word::mkEmptyWord(&node.getType(None));
                self.debugExtendedRewrite(node, &ret, "SS_NON_ZERO_LEN_ENTAILS_OOB");
                return ret;
            }
            // (str.substr s x y) --> "" if x >= 0 |= 0 >= str.len(s)
            let geq_zero_start = self
                .d_rew
                .rewrite(&nm.mkNode(Kind::GEQ, (&node[1], &*self.d_intZero)));
            if ae.checkWithAssumption(&geq_zero_start, &self.d_intZero, &tot_len, Some(false)) {
                let ret = Word::mkEmptyWord(&node.getType(None));
                self.debugExtendedRewrite(node, &ret, "SS_GEQ_ZERO_START_ENTAILS_EMP_S");
                return ret;
            }
        } else if k == Kind::STRING_REPLACE {
            if node[0] == node[2] {
                // (str.replace x y x) ---> (str.replace x (str.++ y1 ... yn) x)
                // if 1 >= (str.len x) and (= y "") ---> (= y1 "") ... (= yn "")
                if se.checkLengthOne(&node[0], None) {
                    let stype = node.getType(None);
                    let empty = Word::mkEmptyWord(&stype);
                    let rn1 = self.d_rew.rewrite(
                        &self
                            .d_rew
                            .rewriteEqualityExt(&nm.mkNode(Kind::EQUAL, (&node[1], &*empty))),
                    );
                    if rn1 != node[1] {
                        let (allEmptyEqs, emptyNodes) = utils::collectEmptyEqs(&rn1);

                        if allEmptyEqs {
                            let nn1 = utils::mkConcat(&emptyNodes, &stype);
                            if node[1] != nn1 {
                                let ret =
                                    nm.mkNode(Kind::STRING_REPLACE, (&node[0], &*nn1, &node[2]));
                                self.debugExtendedRewrite(node, &ret, "RPL_X_Y_X_SIMP");
                                return ret;
                            }
                        }
                    }
                }
            }
            let cmp_con = nm.mkNode(Kind::STRING_CONTAINS, (&node[0], &node[1]));
            // note we make a full recursive call to extended rewrite here, which should
            // be fine since the term we are rewriting is simpler than the current one.
            let cmp_conr = self.extendedRewrite(&mut cmp_con.clone());
            if matches!(cmp_conr.getKind(), Kind::EQUAL | Kind::AND) {
                let stype = node.getType(None);
                // Rewriting the str.contains may return equalities of the form (= x "").
                // In that case, we can substitute the variables appearing in those
                // equalities with the empty string in the third argument of the
                // str.replace. For example:
                //
                // (str.replace x (str.++ x y) y) --> (str.replace x (str.++ x y) "")
                //
                // This can be done because str.replace changes x iff (str.++ x y) is in x
                // but that means that y must be empty in that case. Thus, we can
                // substitute y with "" in the third argument. Note that the third
                // argument does not matter when the str.replace does not apply.
                //
                let empty = Word::mkEmptyWord(&stype);
                let (allEmptyEqs, emptyNodes) = utils::collectEmptyEqs(&cmp_conr);
                if !emptyNodes.is_empty() {
                    // Perform the substitutions
                    let substs = vec![TNode::from(&empty); emptyNodes.len()];
                    let nn2 = node[2].substitute_iter(&emptyNodes, &substs, None);

                    // If the contains rewrites to a conjunction of empty-string equalities
                    // and we are doing the replacement in an empty string, we can rewrite
                    // the string-to-replace with a concatenation of all the terms that must
                    // be empty:
                    //
                    // (str.replace "" y z) ---> (str.replace "" (str.++ y1 ... yn)  z)
                    // if (str.contains "" y) ---> (and (= y1 "") ... (= yn ""))
                    if node[0] == empty && allEmptyEqs {
                        let nn1 = utils::mkConcat(&emptyNodes, &stype);
                        if nn1 != node[1] || nn2 != node[2] {
                            let res = nm.mkNode(Kind::STRING_REPLACE, (&node[0], &*nn1, &*nn2));
                            self.debugExtendedRewrite(node, &res, "RPL_EMP_CNTS_SUBSTS");
                            return res;
                        }
                    }

                    if nn2 != node[2] {
                        let res = nm.mkNode(Kind::STRING_REPLACE, (&node[0], &node[1], &*nn2));
                        self.debugExtendedRewrite(node, &res, "RPL_CNTS_SUBSTS");
                        return res;
                    }
                }
            }
        } else if k == Kind::STRING_INDEXOF {
            let ret = sr.rewriteIndexofNormPrefix(node);
            if ret != *node {
                self.debugExtendedRewrite(node, &ret, "IDOF_NORM_PREFIX");
                return ret;
            }
        } else if k == Kind::STRING_CONTAINS {
            if node[0].getKind() == Kind::STRING_REPLACE {
                let stype = node[0].getType(None);
                let empty = Word::mkEmptyWord(&stype);
                if node[1].isConst()
                    && node[0][1].isConst()
                    && node[0][2].isConst()
                    && node[1] != empty
                    && node[0][1] != empty
                    && node[0][2] != empty
                    && !Word::hasBidirectionalOverlap(&node[1], &node[0][1])
                    && !Word::hasBidirectionalOverlap(&node[1], &node[0][2])
                {
                    // (str.contains (str.replace x c1 c2) c3) ---> (str.contains x c3)
                    // if there is no overlap between c1 and c3 and none between c2 and c3
                    let ret = nm.mkNode(Kind::STRING_CONTAINS, (&node[0][0], &node[1]));
                    self.debugExtendedRewrite(node, &ret, "CTN_REPL_CNSTS_TO_CTN");
                    return ret;
                }
                // (str.contains (str.replace x y z) w) --->
                //   (str.contains (str.replace x y "") w)
                // if (str.contains z w) ---> false and (str.len w) = 1
                if se.checkLengthOne(&node[1], None) {
                    let ctn = se.checkContains(&node[0][2], &node[1]);
                    if !ctn.isNull() && !*ctn.getConst::<bool>() {
                        let ret = nm.mkNode(
                            Kind::STRING_CONTAINS,
                            (
                                &*nm.mkNode(
                                    Kind::STRING_REPLACE,
                                    (&node[0][0], &node[0][1], &*empty),
                                ),
                                &node[1],
                            ),
                        );
                        self.debugExtendedRewrite(node, &ret, "CTN_REPL_SIMP_REPL");
                        return ret;
                    }
                }
            }
            let mut nc1: Vec<Node> = Vec::new();
            utils::getConcat(&node[0], &mut nc1);
            let mut nc2: Vec<Node> = Vec::new();
            utils::getConcat(&node[1], &mut nc2);

            // extended component-wise containment
            let mut nc1rb: Vec<Node> = Vec::new();
            let mut nc1re: Vec<Node> = Vec::new();
            if se.componentContainsExt(&mut nc1, &nc2, &mut nc1rb, &mut nc1re, None, None) != -1 {
                self.debugExtendedRewrite(node, &self.d_true, "CTN_COMPONENT_EXT");
                return self.d_true.clone();
            }

            for n in &nc2 {
                // (str.contains x (str.++ w (str.replace x y x) z)) --->
                //   (= x (str.++ w (str.replace x y x) z))
                //
                if n.getKind() == Kind::STRING_REPLACE && node[0] == n[0] && node[0] == n[2] {
                    let ret = nm.mkNode(Kind::EQUAL, (&node[0], &node[1]));
                    self.debugExtendedRewrite(node, &ret, "CTN_REPL_SELF");
                    return ret;
                }
            }
        }
        // otherwise, the use of recursive approximations and rewriting via
        // the entailment utilities may make a standard conditional rewrite
        // applicable.
        let rr = sr.postRewrite(node);
        if rr.d_node != *node {
            return rr.d_node.clone();
        }

        Node::null()
    }

    fn extendedRewriteArith(&self, node: &Node) -> Node {
        if node.getKind() == Kind::EQUAL {
            // We invoke the extended equality rewriter, which normalizes the equality.
            // Notice this is not applied by Rewriter::rewrite, since it does not
            // preserve the terms of the equality, see rewriter::normalizeEquality.
            let ret = self.d_rew.rewriteEqualityExt(node);
            if ret != *node {
                self.debugExtendedRewrite(node, &ret, "ARITH_EXT_EQ_REWRITE");
                return ret;
            }
        }
        Node::null()
    }

    fn extendedRewriteSets(&self, node: &Node) -> Node {
        if node.getKind() == Kind::SET_MINUS
            && node[1].getKind() == Kind::SET_MINUS
            && node[1][0] == node[0]
        {
            // Note this cannot be a rewrite rule or a ppRewrite, since it impacts the
            // cardinality graph. In particular, if we internally inspect (set.minus A
            // (setminus A B)), for instance if we are splitting the Venn regions of A
            // and (set.minus A B), then we should not transform this to an intersection
            // term. (set.minus A (set.minus A B)) = (set.inter A B)
            let ret = self.d_nm.mkNode(Kind::SET_INTER, (&node[0], &node[1][1]));
            self.debugExtendedRewrite(node, &ret, "SET_MINUS_MINUS");
            return ret;
        }
        Node::null()
    }
    //--------------------------------------end theory-specific top-level calls

    /// extended rewrite
    ///
    /// Prints debug information, indicating the rewrite n ---> ret was found.
    ///
    /// eikon: only checks the type, as tracing is not ported.
    fn debugExtendedRewrite(&self, n: &Node, ret: &Node, _c: &str) {
        Assert!(
            ret.isNull() || n.getType(None).isComparableTo(&ret.getType(None)),
            "Extended rewrite does not preserve type: {} --> {}",
            n.toString(),
            ret.toString()
        );
    }
}
