//! Port of src/theory/strings/regexp_operation.{h,cpp}.
//!
//! Symbolic Regular Expresion Operations
//!
//! What safe mode cannot reach is left out (docs/porting.md, "Safe mode
//! decides the scope"):
//! - `intersect`, and with it `intersectInternal`, `removeIntersection`,
//!   `convert1`, `convert2`, `containC2`, `isPairNodesInSet`, `firstChars`,
//!   `mkAllExceptOne`, `derivativeSingle` and their caches (`d_inter_cache`,
//!   `d_fset_cache`, `d_dv_cache`): their one caller,
//!   `RegExpSolver::checkEqcIntersect`, returns first when
//!   `--re-inter-mode` is `none`, and the option is expert and nothing sets
//!   it, so it is always `none`. `d_lastchar`, which only `firstChars` reads,
//!   goes with them.
//! - `derivativeS` and its cache (`d_deriv_cache`): its one caller,
//!   `RegExpSolver::deriveRegExp`, calls it only under the expert
//!   `--strings-regexp-derive-conflicts`, which nothing sets.
//! - `mkString` and `niceChar`, which only `Trace` statements call (tracing
//!   is not built).
//! - The members that only the code above reads (`d_true`, `d_false`,
//!   `d_emptySingleton`, `d_emptyRegexp`, `d_zero`, `d_one`, `d_sigma`,
//!   `d_sigma_star`), and `d_split_cache`, which nothing reads.
//!
//! The caches are behind `RefCell`s, as the methods take `&self`.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::strings::regexp_entail::RegExpEntail;
use crate::theory::strings::skolem_cache::SkolemCache;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::{Assert, Kind, Rational, SkolemId};

/// Information on whether regular expressions contain constants or
/// re.allchar.
///
/// The order of this enumeration matters: the larger the value, the more
/// possible regular expressions could fit the description.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegExpConstType {
    /// the regular expression doesn't contain variables or re.comp,
    /// re.allchar or re.range (call these three operators "non-concrete
    /// operators"). Notice that re.comp is a non-concrete operator
    /// since it can be seen as indirectly defined in terms of re.allchar.
    RE_C_CONCRETE_CONSTANT,
    /// the regular expression doesn't contain variables, but may contain
    /// re.comp, re.allchar or re.range
    RE_C_CONSTANT,
    /// the regular expression may contain variables
    RE_C_VARIABLE,
    /// the status of the regular expression is unknown (used internally)
    RE_C_UNKNOWN,
}
pub use RegExpConstType::*;

pub struct RegExpOpr {
    base: EnvObj,
    d_emptyString: Node,
    d_simpCache: RefCell<BTreeMap<Node, Node>>,
    d_delta_cache: RefCell<BTreeMap<Node, (i32, Node)>>,
    /// cache for checkConstRegExp
    d_constCache: RefCell<HashMap<Node, RegExpConstType>>,
    d_inclusionCache: RefCell<BTreeMap<(Node, Node), bool>>,
    /// pointer to the skolem cache used by this class
    d_sc: Rc<SkolemCache>,
}

impl RegExpOpr {
    pub fn new(env: &Rc<Env>, sc: &Rc<SkolemCache>) -> Self {
        let base = EnvObj::new(env);
        let nm = base.nodeManager();
        let d_emptyString = Word::mkEmptyWord(&nm.stringType());
        Self {
            base,
            d_emptyString,
            d_simpCache: RefCell::new(BTreeMap::new()),
            d_delta_cache: RefCell::new(BTreeMap::new()),
            d_constCache: RefCell::new(HashMap::new()),
            d_inclusionCache: RefCell::new(BTreeMap::new()),
            d_sc: sc.clone(),
        }
    }

    fn nodeManager(&self) -> Rc<NodeManager> {
        self.base.nodeManager()
    }

    fn rewrite(&self, node: &TNode) -> Node {
        self.base.rewrite(node)
    }

    /// Returns true if r is a "constant" regular expression, that is, a set
    /// of regular expression operators whose subterms of the form
    /// (str.to.re t) are such that t is a constant (or rewrites to one).
    pub fn checkConstRegExp(&self, r: &Node) -> bool {
        Assert!(r.getType(None).isRegExp());
        let rct = self.getRegExpConstType(r);
        rct != RE_C_VARIABLE
    }

    /// get the constant type for regular expression r
    pub fn getRegExpConstType(&self, r: &Node) -> RegExpConstType {
        Assert!(r.getType(None).isRegExp());
        let mut visit: Vec<Node> = vec![r.clone()];
        loop {
            let cur = visit.pop().expect("visit is not empty");
            let it = self.d_constCache.borrow().get(&cur).copied();
            let ck = cur.getKind();
            match it {
                None => {
                    if ck == Kind::STRING_TO_REGEXP {
                        let tmp = self.rewrite(&cur[0]);
                        let v = if tmp.isConst() {
                            RE_C_CONCRETE_CONSTANT
                        } else {
                            RE_C_VARIABLE
                        };
                        self.d_constCache.borrow_mut().insert(cur.clone(), v);
                    } else if ck == Kind::REGEXP_ALLCHAR || ck == Kind::REGEXP_RANGE {
                        self.d_constCache
                            .borrow_mut()
                            .insert(cur.clone(), RE_C_CONSTANT);
                    } else if !utils::isRegExpKind(ck) {
                        // non-regular expression applications, e.g. function
                        // applications with regular expression return type are
                        // treated as variables.
                        self.d_constCache
                            .borrow_mut()
                            .insert(cur.clone(), RE_C_VARIABLE);
                    } else {
                        self.d_constCache
                            .borrow_mut()
                            .insert(cur.clone(), RE_C_UNKNOWN);
                        visit.push(cur.clone());
                        visit.extend(cur.begin().map(Node::from));
                    }
                }
                Some(RE_C_UNKNOWN) => {
                    let mut ret = if ck == Kind::REGEXP_COMPLEMENT {
                        RE_C_CONSTANT
                    } else {
                        RE_C_CONCRETE_CONSTANT
                    };
                    for cn in &cur {
                        let itc = self.d_constCache.borrow().get(&Node::from(cn)).copied();
                        Assert!(itc.is_some());
                        let itc = itc.expect("child type computed");
                        if itc > ret {
                            ret = itc;
                        }
                    }
                    self.d_constCache.borrow_mut().insert(cur.clone(), ret);
                }
                Some(_) => {}
            }
            if visit.is_empty() {
                break;
            }
        }
        let res = self.d_constCache.borrow().get(r).copied();
        Assert!(res.is_some());
        res.expect("type computed")
    }

    /// Simplify
    ///
    /// This is the main method to simplify (unfold) a regular expression
    /// membership. It is called where t is of the form (str.in_re s r),
    /// and t (or (not t), when polarity=false) holds in the current context.
    /// It returns the unfolded form of t.
    pub fn simplify(&self, t: &Node, polarity: bool) -> Node {
        Assert!(t.getKind() == Kind::STRING_IN_REGEXP);
        let tlit = if polarity { t.clone() } else { t.notNode() };
        let mut conc = Node::null();
        if let Some(itr) = self.d_simpCache.borrow().get(&tlit) {
            return itr.clone();
        }
        let nm = self.nodeManager();
        if polarity {
            let mut newSkolems = Vec::new();
            conc = Self::reduceRegExpPos(&nm, &tlit, &self.d_sc, &mut newSkolems);
        } else {
            // see if we can use an optimized version of the reduction for
            // re.++.
            let r = Node::from(&t[1]);
            if r.getKind() == Kind::REGEXP_CONCAT {
                // the index we are removing from the RE concatenation
                let mut isRev = false;
                // As an optimization to the reduction, if we can determine
                // that all strings in the language of R1 have the same length,
                // say n, then the conclusion of the reduction is
                // quantifier-free:
                //    ~( substr(s,0,n) in R1 ) OR ~( substr(s,len(s)-n,n) in R2)
                let reLen = Self::getRegExpConcatFixed(&r, &mut isRev);
                if !reLen.isNull() {
                    conc = Self::reduceRegExpNegConcatFixed(&nm, &tlit, &reLen, isRev);
                }
            }
            if conc.isNull() {
                conc = Self::reduceRegExpNeg(&nm, &tlit);
            }
        }
        self.d_simpCache.borrow_mut().insert(tlit, conc.clone());
        conc
    }

    /// Given regular expression of the form
    ///   (re.++ r_0 ... r_{n-1})
    /// This returns a non-null node reLen and updates isRev such that
    ///   RegExpEntail::getFixedLengthForRegexp(r_index) = reLen
    /// where index is either 0 or n-1 when isRev is false or true
    /// respectively.
    pub fn getRegExpConcatFixed(r: &Node, isRev: &mut bool) -> Node {
        Assert!(r.getKind() == Kind::REGEXP_CONCAT);
        *isRev = false;
        let reLen = RegExpEntail::getFixedLengthForRegexp(&r[0]);
        if !reLen.isNull() {
            return reLen;
        }
        // try from the opposite end
        let indexE = r.getNumChildren() - 1;
        let reLen = RegExpEntail::getFixedLengthForRegexp(&r[indexE]);
        if !reLen.isNull() {
            *isRev = true;
            return reLen;
        }
        Node::null()
    }

    //------------------------ trusted reductions
    /// Return the unfolded form of mem of the form (not (str.in_re s r)).
    pub fn reduceRegExpNeg(nm: &NodeManager, mem: &Node) -> Node {
        Assert!(mem.getKind() == Kind::NOT && mem[0].getKind() == Kind::STRING_IN_REGEXP);
        let s = Node::from(&mem[0][0]);
        let r = Node::from(&mem[0][1]);
        let k = r.getKind();
        let zero = nm.mkConstInt(&Rational::from(0));
        let mut conc = Node::null();
        if k == Kind::REGEXP_CONCAT {
            // do not use length entailment, call regular expression concat
            let reLen = Node::null();
            conc = Self::reduceRegExpNegConcatFixed(nm, mem, &reLen, false);
        } else if k == Kind::REGEXP_STAR {
            let emp = Word::mkEmptyWord(&s.getType(None));
            let lens = nm.mkNode(Kind::STRING_LENGTH, &s);
            let sne = s.eqNode(&emp).negate();
            let b1 = SkolemCache::mkIndexVar(nm, mem);
            let b1v = nm.mkNode(Kind::BOUND_VAR_LIST, &b1);
            let g11n = nm.mkNode(Kind::LEQ, (&b1, &zero));
            let g12n = nm.mkNode(Kind::LT, (&lens, &b1));
            // internal
            let s1 = utils::mkPrefix(&s, &b1);
            let s2 = utils::mkSuffix(&s, &b1);
            let s1r1 = nm.mkNode(Kind::STRING_IN_REGEXP, (&s1, &r[0])).negate();
            let s2r2 = nm.mkNode(Kind::STRING_IN_REGEXP, (&s2, &r)).negate();

            conc = nm.mkNode(Kind::OR, &[g11n, g12n, s1r1, s2r2]);
            // must mark as an internal quantifier
            conc = utils::mkForallInternal(nm, &b1v, &conc);
            conc = nm.mkNode(Kind::AND, (&sne, &conc));
        } else {
            Assert!(!utils::isRegExpKind(k));
        }
        conc
    }

    /// Return the unfolded form of mem of the form
    ///   (not (str.in_re s (re.++ r_0 ... r_{n-1})))
    /// Called when RegExpEntail::getFixedLengthForRegexp(r_index) = reLen
    /// where index is either 0 or n-1 where isRev is false or true
    /// respectively.
    ///
    /// This uses reLen as an optimization to improve the reduction. If reLen
    /// is null, then this optimization is not applied.
    pub fn reduceRegExpNegConcatFixed(
        nm: &NodeManager,
        mem: &Node,
        reLen: &Node,
        isRev: bool,
    ) -> Node {
        Assert!(mem.getKind() == Kind::NOT && mem[0].getKind() == Kind::STRING_IN_REGEXP);
        let s = Node::from(&mem[0][0]);
        let r = Node::from(&mem[0][1]);
        Assert!(r.getKind() == Kind::REGEXP_CONCAT);
        let zero = nm.mkConstInt(&Rational::from(0));
        // The following simplification states that
        //    ~( s in R1 ++ R2 ++... ++ Rn )
        // is equivalent to
        //    forall x.
        //      0 <= x <= len(s) =>
        //        ~(substr(s,0,x) in R1) OR ~(substr(s,x,len(s)-x) in R2 ++ ... ++ Rn)
        // Index is the child index of r that we are stripping off, which is
        // either from the beginning or the end.
        let lens = nm.mkNode(Kind::STRING_LENGTH, &s);
        let b1;
        let mut b1v = Node::null();
        let mut guard1n = Node::null();
        let mut guard2n = Node::null();
        if reLen.isNull() {
            b1 = SkolemCache::mkIndexVar(nm, mem);
            b1v = nm.mkNode(Kind::BOUND_VAR_LIST, &b1);
            guard1n = nm.mkNode(Kind::LT, (&b1, &zero));
            guard2n = nm.mkNode(Kind::LT, (&nm.mkNode(Kind::STRING_LENGTH, &s), &b1));
        } else {
            b1 = reLen.clone();
        }
        let s1;
        let s2;
        if !isRev {
            s1 = utils::mkPrefix(&s, &b1);
            s2 = utils::mkSuffix(&s, &b1);
        } else {
            s1 = utils::mkSuffixOfLen(&s, &b1);
            s2 = utils::mkPrefix(&s, &nm.mkNode(Kind::SUB, (&lens, &b1)));
        }
        let index = if isRev { r.getNumChildren() - 1 } else { 0 };
        let s1r1 = nm.mkNode(Kind::STRING_IN_REGEXP, (&s1, &r[index])).negate();
        let mut nvec: Vec<Node> = Vec::new();
        for i in 0..r.getNumChildren() {
            if i != index {
                nvec.push(Node::from(&r[i]));
            }
        }
        let r2 = if nvec.len() == 1 {
            nvec[0].clone()
        } else {
            nm.mkNode(Kind::REGEXP_CONCAT, &nvec)
        };
        let s2r2 = nm.mkNode(Kind::STRING_IN_REGEXP, (&s2, &r2)).negate();
        let conc;
        if !b1v.isNull() {
            let c = nm.mkNode(Kind::OR, &[guard1n, guard2n, s1r1, s2r2]);
            // must mark as an internal quantifier
            conc = utils::mkForallInternal(nm, &b1v, &c);
        } else {
            conc = nm.mkNode(Kind::OR, (&s1r1, &s2r2));
        }
        conc
    }

    /// Return the unfolded form of mem of the form (str.in_re s r).
    pub fn reduceRegExpPos(
        nm: &NodeManager,
        mem: &Node,
        sc: &SkolemCache,
        newSkolems: &mut Vec<Node>,
    ) -> Node {
        Assert!(mem.getKind() == Kind::STRING_IN_REGEXP);
        let s = Node::from(&mem[0]);
        let r = Node::from(&mem[1]);
        let k = r.getKind();
        let mut conc = Node::null();
        if k == Kind::REGEXP_CONCAT {
            let mut nvec: Vec<Node> = Vec::new();
            let sm = nm.getSkolemManager();
            // Look up skolems for each of the components. If sc has
            // optimizations enabled, this will return arguments of str.to_re.
            for i in 0..r.getNumChildren() {
                if r[i].getKind() == Kind::STRING_TO_REGEXP {
                    // optimization, just take the body
                    newSkolems.push(Node::from(&r[i][0]));
                } else {
                    let ivalue = nm.mkConstInt(&Rational::from(i as i64));
                    let sk = sm.mkSkolemFunction_cacheVals(
                        SkolemId::RE_UNFOLD_POS_COMPONENT,
                        &[Node::from(&mem[0]), Node::from(&mem[1]), ivalue],
                    );
                    newSkolems.push(sk);
                    nvec.push(nm.mkNode(Kind::STRING_IN_REGEXP, (&newSkolems[i], &r[i])));
                }
            }
            // (str.in_re x (re.++ R0 .... Rn)) =>
            // (and (= x (str.++ k0 ... kn)) (str.in_re k0 R0) ... (str.in_re kn Rn) )
            let lem = s.eqNode(&nm.mkNode(Kind::STRING_CONCAT, &*newSkolems));
            nvec.insert(0, lem);
            conc = if nvec.len() == 1 {
                nvec[0].clone()
            } else {
                nm.mkNode(Kind::AND, &nvec)
            };
        } else if k == Kind::REGEXP_STAR {
            let emp = Word::mkEmptyWord(&s.getType(None));
            let se = s.eqNode(&emp);
            let sinr = nm.mkNode(Kind::STRING_IN_REGEXP, (&s, &r[0]));
            let empr = nm.mkNode(Kind::STRING_TO_REGEXP, &emp);
            let rd = nm.mkNode(Kind::REGEXP_DIFF, (&r[0], &empr));
            let reExpand = nm.mkNode(Kind::REGEXP_CONCAT, (&rd, &r, &rd));
            let mut sinRExp = nm.mkNode(Kind::STRING_IN_REGEXP, (&s, &reExpand));
            // We unfold `x in R*` by considering three cases: `x` is empty,
            // `x` is matched by `R`, or `x` is matched by two or more `R`s.
            // For the last case, `x` will break into three pieces, making the
            // beginning and the end each match `R` and the middle match `R*`.
            // Matching the beginning and the end with `R` allows us to reason
            // about the beginning and the end of `x` simultaneously.
            //
            // x in R* ---> (x = "") v (x in R) v (x in (re.++ R (re.* R) R))

            // We also immediately unfold the last disjunct for re.*. The
            // advantage of doing this is that we use the same scheme for
            // skolems above.
            let mut newSkolemsC = Vec::new();
            sinRExp = Self::reduceRegExpPos(nm, &sinRExp, sc, &mut newSkolemsC);
            Assert!(newSkolemsC.len() == 3);
            // make the return lemma
            // can also assume the component match the first and last R are
            // non-empty. This means that the overall conclusion is:
            //  (x = "") v (x in R) v (x = (str.++ k1 k2 k3) ^
            //                         k1 in (R \ "") ^ k2 in (re.* R) ^ k3 in (R \ ""))
            conc = nm.mkNode(Kind::OR, (&se, &sinr, &sinRExp));
        } else {
            Assert!(!utils::isRegExpKind(k));
        }
        conc
    }
    //------------------------ end trusted reductions

    /// This method returns 1 if the empty string is in r, 2 if the empty
    /// string is not in r, or 0 if it is unknown whether the empty string is
    /// in r.
    /// TODO (project #2): refactor the return value of this function.
    ///
    /// If this method returns 0, then exp is updated to an explanation that
    /// would imply that the empty string is in r.
    ///
    /// For example,
    /// - delta( (re.inter (str.to.re x) (re.* "A")) ) returns 0 and sets exp
    ///   to x = "",
    /// - delta( (re.++ (str.to.re "A") R) ) returns 2,
    /// - delta( (re.union (re.* "A") R) ) returns 1.
    pub fn delta(&self, r: &TNode, exp: &mut Node) -> i32 {
        if let Some(itd) = self.d_delta_cache.borrow().get(&Node::from(r)) {
            // already computed
            *exp = itd.1.clone();
            return itd.0;
        }
        let mut ret = 0;
        let nm = self.nodeManager();
        let k = r.getKind();
        match k {
            Kind::REGEXP_NONE | Kind::REGEXP_ALLCHAR | Kind::REGEXP_RANGE => {
                // does not contain empty string
                ret = 2;
            }
            Kind::STRING_TO_REGEXP => {
                let tmp = self.rewrite(&r[0]);
                if tmp.isConst() {
                    if tmp == self.d_emptyString {
                        ret = 1;
                    } else {
                        ret = 2;
                    }
                } else {
                    ret = 0;
                    if tmp.getKind() == Kind::STRING_CONCAT {
                        for tmpc in &tmp {
                            if tmpc.isConst() {
                                ret = 2;
                                break;
                            }
                        }
                    }
                    if ret == 0 {
                        *exp = r[0].eqNode(&self.d_emptyString);
                    }
                }
            }
            Kind::REGEXP_CONCAT | Kind::REGEXP_UNION | Kind::REGEXP_INTER => {
                // has there been an unknown child?
                let mut hasUnknownChild = false;
                let mut vec: Vec<Node> = Vec::new();
                let checkTmp = if k == Kind::REGEXP_UNION { 1 } else { 2 };
                let retTmp = if k == Kind::REGEXP_UNION { 2 } else { 1 };
                for rc in r {
                    let mut exp2 = Node::null();
                    let tmp = self.delta(rc, &mut exp2);
                    if tmp == checkTmp {
                        // return is implied by the child's return value
                        ret = checkTmp;
                        break;
                    } else if tmp == 0 {
                        // unknown if child contains empty string
                        Assert!(!exp2.isNull());
                        vec.push(exp2);
                        hasUnknownChild = true;
                    }
                }
                if ret != checkTmp {
                    if !hasUnknownChild {
                        ret = retTmp;
                    } else {
                        let kr = if k == Kind::REGEXP_UNION {
                            Kind::OR
                        } else {
                            Kind::AND
                        };
                        *exp = if vec.len() == 1 {
                            vec[0].clone()
                        } else {
                            nm.mkNode(kr, &vec)
                        };
                    }
                }
            }
            Kind::REGEXP_STAR | Kind::REGEXP_OPT => {
                // contains empty string
                ret = 1;
            }
            Kind::REGEXP_PLUS => {
                ret = self.delta(&r[0], exp);
            }
            Kind::REGEXP_LOOP => {
                let lo = utils::getLoopMinOccurrences(r);
                if lo == 0 {
                    ret = 1;
                } else {
                    ret = self.delta(&r[0], exp);
                }
            }
            Kind::REGEXP_COMPLEMENT => {
                let tmp = self.delta(&r[0], exp);
                // flip the result if known
                ret = if tmp == 0 { 0 } else { 3 - tmp };
                *exp = if exp.isNull() {
                    exp.clone()
                } else {
                    exp.negate()
                };
            }
            _ => {
                Assert!(!utils::isRegExpKind(k));
            }
        }
        if !exp.isNull() {
            *exp = self.rewrite(exp);
        }
        self.d_delta_cache
            .borrow_mut()
            .insert(Node::from(r), (ret, exp.clone()));
        ret
    }

    /// Returns true if we can show that the regular expression `r1` includes
    /// the regular expression `r2` (i.e. `r1` matches a superset of sequences
    /// that `r2` matches). See documentation in RegExpEntail::regExpIncludes
    /// for more details. This call caches the result (which is
    /// context-independent), for performance reasons.
    pub fn regExpIncludes(&self, r1: &Node, r2: &Node) -> bool {
        RegExpEntail::regExpIncludes_cache(r1, r2, &mut self.d_inclusionCache.borrow_mut())
    }
}
