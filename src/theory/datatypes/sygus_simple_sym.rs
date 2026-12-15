//! Port of src/theory/datatypes/sygus_simple_sym.{h,cpp}.
//!
//! Simple symmetry breaking for sygus.
//!
//! eikon: the pointer to the sygus term database is a `Weak` (docs/
//! porting.md, "Mutual references"). Two tests are ported as cvc5 has them,
//! although they look wrong, as no input has shown them to change an answer:
//! `considerArgKind` takes the negation of a bit-vector sum to require the
//! arithmetic `ADD`, which a bit-vector grammar never has, and `considerConst`
//! compares the argument types of the constructor of `ok` with those of the
//! constructor whose index is the argument position `arg`. `ReqTrie::print`,
//! which only traces, and the `Trace` statements are not ported.

use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::dtype::DType;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::util::rational::Rational;
use crate::{Assert, Kind};

/// Requirement trie
///
/// This class is used to make queries about sygus grammars, including what
/// constructors they contain, and their types.
///
/// As a simple example, consider the trie:
/// root:
///   d_req_kind = ADD
///   d_children[0]:
///     d_req_type = A
///   d_children[1]:
///     d_req_type = A
/// This trie is satisfied by sygus types that have a constructor whose builtin
/// kind is ADD and whose argument types are both A.
struct ReqTrie {
    /// the children of this node
    d_children: BTreeMap<u32, ReqTrie>,
    /// the (builtin) kind required by this node
    d_req_kind: Kind,
    /// the type that this node is required to be
    d_req_type: TypeNode,
    /// the constant required by this node
    d_req_const: Node,
}

impl Default for ReqTrie {
    fn default() -> Self {
        ReqTrie {
            d_children: BTreeMap::new(),
            d_req_kind: Kind::UNDEFINED_KIND,
            d_req_type: TypeNode::null(),
            d_req_const: Node::null(),
        }
    }
}

impl ReqTrie {
    /// eikon: `d_children[i]`, which makes the child if it is not there.
    fn child(&mut self, i: u32) -> &mut ReqTrie {
        self.d_children.entry(i).or_default()
    }

    /// Are the requirements of this trie satisfied by sygus type tn?
    /// tdb is a reference to the sygus term database.
    fn satisfiedBy(&self, tdb: &TermDbSygus, tn: &TypeNode) -> bool {
        if !self.d_req_const.isNull() {
            let sti = tdb.getTypeInfo(tn);
            if !sti.hasConst(&self.d_req_const) {
                return false;
            }
        }
        if !self.d_req_type.isNull() && *tn != self.d_req_type {
            return false;
        }
        if self.d_req_kind != Kind::UNDEFINED_KIND {
            let mut argts: Vec<TypeNode> = Vec::new();
            if tdb.canConstructKind(tn, self.d_req_kind, &mut argts) {
                for (first, second) in &self.d_children {
                    if (*first as usize) < argts.len() {
                        let tnc = &argts[*first as usize];
                        if !second.satisfiedBy(tdb, tnc) {
                            return false;
                        }
                    } else {
                        return false;
                    }
                }
            } else {
                return false;
            }
        }
        true
    }

    /// is this the empty (trivially satisfied) trie?
    fn empty(&self) -> bool {
        self.d_req_kind == Kind::UNDEFINED_KIND
            && self.d_req_const.isNull()
            && self.d_req_type.isNull()
            && self.d_children.is_empty()
    }
}

/// SygusSimpleSymBreak
///
/// This class implements queries that can be queried to determine whether
/// a sygus term is redundant based on its structure.
pub struct SygusSimpleSymBreak {
    /// Pointer to the sygus term database
    d_tds: Weak<TermDbSygus>,
}

impl SygusSimpleSymBreak {
    pub fn new(tds: &Rc<TermDbSygus>) -> Self {
        SygusSimpleSymBreak {
            d_tds: Rc::downgrade(tds),
        }
    }

    /// consider argument kind
    ///
    /// This method returns false if the arg^th argument of terms of parent
    /// kind pk need not be of kind k. The type tnp is the sygus type of type
    /// containing pk, and tn is the sygus type of the arg^th argument of the
    /// constructor whose builtin kind is pk.
    ///
    /// For example, given grammar:
    ///   A -> A + A | 0 | 1 | x | -A
    /// This method will return false for inputs such as:
    ///   A, A, -, -, 0  (due to cancelling of double unary minus)
    ///   A, A, +, +, 1  (due to commutativity of addition, we can assume all
    ///                   nested + occurs in the 0^th argument)
    pub fn considerArgKind(
        &self,
        tn: &TypeNode,
        tnp: &TypeNode,
        k: Kind,
        pk: Kind,
        arg: i32,
    ) -> bool {
        let tds = self.d_tds.get();
        let pdt = tnp.getDType();
        let dt = tn.getDType();
        let ti = tds.getTypeInfo(tn);
        let pti = tds.getTypeInfo(tnp);
        Assert!(ti.hasKind(k));
        Assert!(pti.hasKind(pk));
        let c = ti.getKindConsNum(k) as usize;
        let pc = pti.getKindConsNum(pk) as usize;
        let dc = dt.index(c);
        let pdc = pdt.index(pc);
        // check for associativity
        if k == pk && TermUtil::isAssoc(k, None) {
            // if the operator is associative, then a repeated occurrence should
            // only occur in the leftmost argument position
            let firstArg = Self::getFirstArgOccurrence(&pdc, tn);
            Assert!(firstArg != -1);
            if arg == firstArg {
                return true;
            }
            // the argument types of the child must be the parent's type
            for i in 0..dc.getNumArgs() {
                let r#type = dc.getArgType(i);
                if r#type != *tnp {
                    return true;
                }
            }
            return false;
        }
        // describes the shape of an alternate term to construct
        //  we check whether this term is in the sygus grammar below
        let mut rt = ReqTrie::default();
        Assert!(rt.empty());

        // construct rt by cases
        if pk == Kind::NOT
            || pk == Kind::BITVECTOR_NOT
            || pk == Kind::NEG
            || pk == Kind::BITVECTOR_NEG
        {
            // negation normal form
            if pk == k {
                rt.d_req_type = dc.getArgType(0);
            } else {
                // required kind for all children
                let mut reqk = Kind::UNDEFINED_KIND;
                // required kind for some children
                let mut reqkc: BTreeMap<u32, Kind> = BTreeMap::new();
                if pk == Kind::NOT {
                    if k == Kind::AND {
                        rt.d_req_kind = Kind::OR;
                        reqk = Kind::NOT;
                    } else if k == Kind::OR {
                        rt.d_req_kind = Kind::AND;
                        reqk = Kind::NOT;
                    } else if k == Kind::EQUAL {
                        rt.d_req_kind = Kind::XOR;
                    } else if k == Kind::XOR {
                        rt.d_req_kind = Kind::EQUAL;
                    } else if k == Kind::ITE {
                        rt.d_req_kind = Kind::ITE;
                        reqkc.insert(1, Kind::NOT);
                        reqkc.insert(2, Kind::NOT);
                        rt.child(0).d_req_type = dc.getArgType(0);
                    } else if k == Kind::LEQ || k == Kind::GT {
                        //  (not (~ x y)) ----->  (~ (+ y 1) x)
                        rt.d_req_kind = k;
                        rt.child(0).d_req_kind = Kind::ADD;
                        rt.child(0).child(0).d_req_type = dc.getArgType(1);
                        let nm = tn.getNodeManager();
                        rt.child(0).child(1).d_req_const = nm.mkConstInt(&Rational::from(1));
                        rt.child(1).d_req_type = dc.getArgType(0);
                    } else if k == Kind::LT || k == Kind::GEQ {
                        //  (not (~ x y)) ----->  (~ y (+ x 1))
                        rt.d_req_kind = k;
                        rt.child(0).d_req_type = dc.getArgType(1);
                        rt.child(1).d_req_kind = Kind::ADD;
                        rt.child(1).child(0).d_req_type = dc.getArgType(0);
                        let nm = tn.getNodeManager();
                        rt.child(1).child(1).d_req_const = nm.mkConstInt(&Rational::from(1));
                    }
                } else if pk == Kind::BITVECTOR_NOT {
                    if k == Kind::BITVECTOR_AND {
                        rt.d_req_kind = Kind::BITVECTOR_OR;
                        reqk = Kind::BITVECTOR_NOT;
                    } else if k == Kind::BITVECTOR_OR {
                        rt.d_req_kind = Kind::BITVECTOR_AND;
                        reqk = Kind::BITVECTOR_NOT;
                    } else if k == Kind::BITVECTOR_XNOR {
                        rt.d_req_kind = Kind::BITVECTOR_XOR;
                    } else if k == Kind::BITVECTOR_XOR {
                        rt.d_req_kind = Kind::BITVECTOR_XNOR;
                    }
                } else if pk == Kind::NEG {
                    if k == Kind::ADD {
                        rt.d_req_kind = Kind::ADD;
                        reqk = Kind::NEG;
                    }
                } else if pk == Kind::BITVECTOR_NEG {
                    // eikon: `ADD`, as in cvc5 (see the header)
                    if k == Kind::ADD {
                        rt.d_req_kind = Kind::ADD;
                        reqk = Kind::BITVECTOR_NEG;
                    }
                }
                if !rt.empty() && (reqk != Kind::UNDEFINED_KIND || !reqkc.is_empty()) {
                    let pcr = pti.getKindConsNum(rt.d_req_kind);
                    if pcr != -1 {
                        Assert!((pcr as usize) < pdt.getNumConstructors());
                        // must have same number of arguments
                        let pdcr = pdt.index(pcr as usize);
                        if pdcr.getNumArgs() == dc.getNumArgs() {
                            for i in 0..pdcr.getNumArgs() as u32 {
                                let mut rk = reqk;
                                if reqk == Kind::UNDEFINED_KIND {
                                    if let Some(itr) = reqkc.get(&i) {
                                        rk = *itr;
                                    }
                                }
                                if rk != Kind::UNDEFINED_KIND {
                                    rt.child(i).d_req_kind = rk;
                                    rt.child(i).child(0).d_req_type = dc.getArgType(i as usize);
                                }
                            }
                        }
                    }
                }
            }
        } else if k == Kind::SUB || k == Kind::BITVECTOR_SUB {
            if pk == Kind::EQUAL
                || pk == Kind::SUB
                || pk == Kind::BITVECTOR_SUB
                || pk == Kind::LEQ
                || pk == Kind::LT
                || pk == Kind::GEQ
                || pk == Kind::GT
            {
                let oarg: u32 = if arg == 0 { 1 } else { 0 };
                //  (~ x (- y z))  ---->  (~ (+ x z) y)
                //  (~ (- y z) x)  ---->  (~ y (+ x z))
                rt.d_req_kind = pk;
                rt.child(arg as u32).d_req_type = dc.getArgType(0);
                rt.child(oarg).d_req_kind = if k == Kind::SUB {
                    Kind::ADD
                } else {
                    Kind::BITVECTOR_ADD
                };
                rt.child(oarg).child(0).d_req_type = pdc.getArgType(oarg as usize);
                rt.child(oarg).child(1).d_req_type = dc.getArgType(1);
            } else if pk == Kind::ADD || pk == Kind::BITVECTOR_ADD {
                //  (+ x (- y z))  -----> (- (+ x y) z)
                //  (+ (- y z) x)  -----> (- (+ x y) z)
                rt.d_req_kind = if pk == Kind::ADD {
                    Kind::SUB
                } else {
                    Kind::BITVECTOR_SUB
                };
                let oarg: usize = if arg == 0 { 1 } else { 0 };
                rt.child(0).d_req_kind = pk;
                rt.child(0).child(0).d_req_type = pdc.getArgType(oarg);
                rt.child(0).child(1).d_req_type = dc.getArgType(0);
                rt.child(1).d_req_type = dc.getArgType(1);
            }
        } else if k == Kind::ITE {
            if pk != Kind::ITE {
                //  (o X (ite y z w) X')  -----> (ite y (o X z X') (o X w X'))
                rt.d_req_kind = Kind::ITE;
                rt.child(0).d_req_type = dc.getArgType(0);
                let n_args = pdc.getNumArgs() as u32;
                for r in 1..=2u32 {
                    rt.child(r).d_req_kind = pk;
                    for q in 0..n_args {
                        if q as i32 == arg {
                            rt.child(r).child(q).d_req_type = dc.getArgType(r as usize);
                        } else {
                            rt.child(r).child(q).d_req_type = pdc.getArgType(q as usize);
                        }
                    }
                }
                // this increases term size but is probably a good idea
            }
        } else if k == Kind::NOT && pk == Kind::ITE {
            //  (ite (not y) z w)  -----> (ite y w z)
            rt.d_req_kind = Kind::ITE;
            rt.child(0).d_req_type = dc.getArgType(0);
            rt.child(1).d_req_type = pdc.getArgType(2);
            rt.child(2).d_req_type = pdc.getArgType(1);
        }
        // check if it meets the requirements
        if !rt.empty() && rt.satisfiedBy(&tds, tnp) {
            // do not need to consider the kind in the search since there are
            // ways to construct equivalent terms
            return false;
        }
        // must consider this kind in the search
        true
    }

    /// consider constant
    ///
    /// Similar to the above function, this method returns false if the arg^th
    /// argument of terms of parent kind pk need not be the constant c. The type
    /// tnp is the sygus type of type containing pk, and tn is the sygus type of
    /// the arg^th argument of the constructor whose builtin kind is pk.
    ///
    /// For example, given grammar:
    ///   A -> B * B | A + A | 0 | 1 | x | -A
    ///   B -> 0 | x
    /// This method will return false for inputs such as:
    ///   A, A, 0, +, 0 (due to identity of addition with zero)
    ///   B, A, 0, *, 0 (due to simplification 0*x --> 0, and 0 is generated by A)
    pub fn considerConst(
        &self,
        tn: &TypeNode,
        tnp: &TypeNode,
        c: &Node,
        pk: Kind,
        arg: i32,
    ) -> bool {
        let pdt = tnp.getDType();
        // child grammar-independent
        if !self.considerConst_dt(&pdt, tnp, c, pk, arg) {
            return false;
        }
        let tds = self.d_tds.get();
        // this can probably be made child grammar independent
        let ti = tds.getTypeInfo(tn);
        let pti = tds.getTypeInfo(tnp);
        let pc = pti.getKindConsNum(pk);
        if pdt.index(pc as usize).getNumArgs() == 2 {
            let mut ok = Kind::UNDEFINED_KIND;
            let mut offset = 0;
            if TermUtil::hasOffsetArg(pk, arg, &mut offset, &mut ok) {
                let ok_arg = pti.getKindConsNum(ok);
                // other operator be the same type
                // eikon: `pdt[arg]`, as in cvc5 (see the header)
                if ok_arg != -1
                    && tds.isTypeMatch(&pdt.index(ok_arg as usize), &pdt.index(arg as usize))
                {
                    let mut status = 0;
                    let co = TermUtil::mkTypeValueOffset(&c.getType(None), c, offset, &mut status);
                    if status == 0 && !co.isNull() && ti.hasConst(&co) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// solve for argument
    ///
    /// If this method returns a non-negative integer n, then all terms at
    /// the arg^th position of the cindex^th constructor of sygus type tnp need
    /// only be of the n^th constructor of that argument.
    ///
    /// For example, given grammar:
    ///   A -> A - A | A + A | 0 | 1 | x | y
    /// Say solveForArgument(A, 0, 0)=2. This indicates that all terms of the
    /// form x1-x2 need only be such that x1 is 0.
    pub fn solveForArgument(&self, _tnp: &TypeNode, _cindex: u32, _arg: u32) -> i32 {
        // we currently do not solve for arguments
        -1
    }

    /// return the index of the first argument position of c that has type tn
    fn getFirstArgOccurrence(c: &DTypeConstructor, tn: &TypeNode) -> i32 {
        for i in 0..c.getNumArgs() {
            if c.getArgType(i) == *tn {
                return i as i32;
            }
        }
        -1
    }

    /// Helper function for consider const above, pdt is the datatype of the
    /// type of tnp.
    ///
    /// eikon: the overload of `considerConst` on the parent's datatype.
    fn considerConst_dt(&self, pdt: &DType, tnp: &TypeNode, c: &Node, pk: Kind, arg: i32) -> bool {
        let tds = self.d_tds.get();
        let pti = tds.getTypeInfo(tnp);
        Assert!(pti.hasKind(pk));
        let pc = pti.getKindConsNum(pk) as usize;
        let pdc = pdt.index(pc);
        let mut ret = true;
        if TermUtil::isIdempotentArg(c, pk, arg) {
            if pdc.getNumArgs() == 2 {
                let oarg = if arg == 0 { 1 } else { 0 };
                let otn = pdc.getArgType(oarg);
                if otn == *tnp {
                    ret = false;
                }
            }
        } else {
            let sc = TermUtil::isSingularArg(c, pk, arg as u32);
            if !sc.isNull() && pti.hasConst(&sc) {
                ret = false;
            }
        }
        if ret {
            let mut rt = ReqTrie::default();
            Assert!(rt.empty());
            let ctn = c.getType(None);
            let max_c = TermUtil::mkTypeMaxValue(&ctn);
            let zero_c = TermUtil::mkTypeValue(&ctn, 0);
            let one_c = TermUtil::mkTypeValue(&ctn, 1);
            if pk == Kind::XOR || pk == Kind::BITVECTOR_XOR {
                if *c == max_c {
                    rt.d_req_kind = if pk == Kind::XOR {
                        Kind::NOT
                    } else {
                        Kind::BITVECTOR_NOT
                    };
                }
            } else if pk == Kind::ITE {
                if arg == 0 {
                    if *c == max_c {
                        rt.child(1).d_req_type = tnp.clone();
                    } else if *c == zero_c {
                        rt.child(2).d_req_type = tnp.clone();
                    }
                }
            } else if pk == Kind::STRING_SUBSTR && *c == one_c && arg == 2 {
                rt.d_req_kind = Kind::STRING_CHARAT;
                rt.child(0).d_req_type = pdc.getArgType(0);
                rt.child(1).d_req_type = pdc.getArgType(1);
            }
            // check if satisfied
            if !rt.empty() && rt.satisfiedBy(&tds, tnp) {
                // do not need to consider the constant in the search since
                // there are ways to construct equivalent terms
                ret = false;
            }
        }
        ret
    }
}
