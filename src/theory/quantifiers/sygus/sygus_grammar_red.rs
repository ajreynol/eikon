//! Port of src/theory/quantifiers/sygus/sygus_grammar_red.{h,cpp}.
//!
//! sygus_grammar_red
//!
//! eikon: `d_gen_terms`, the generic term of each constructor, is left out:
//! cvc5 only prints it in traces, which eikon does not port. The term
//! database is a reference, which is never null, so the assertion that it is
//! not is gone.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::Assert;
use crate::expr::dtype::DType;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;

/// SygusRedundantCons
///
/// This class computes the subset of indices of the constructors of a sygus
/// type that are redundant. To use this class, first call initialize( qe, tn
/// ), where tn is a sygus tn. Then, use getRedundant and/or isRedundant to get
/// the indicies of the constructors of tn that are redundant.
pub struct SygusRedundantCons {
    base: EnvObj,
    /// the registered type
    d_type: TypeNode,
    /// redundant status
    ///
    /// For each constructor, status indicating whether the constructor is
    /// redundant, where:
    ///
    /// 0 : not redundant,
    /// 1 : redundant since another constructor can be used to construct
    /// values for this constructor.
    ///
    /// For example, for grammar:
    ///   A -> C > B | B < C | not D
    ///   B -> x | y
    ///   C -> 0 | 1 | C+C
    ///   D -> B >= C
    /// If A is register with this class, then we store may store { 0, 1, 0 },
    /// noting that the second constructor of A can be simulated with the
    /// first. Notice that the third constructor is not considered redundant.
    d_sygus_red_status: Vec<i32>,
    /// Map from the rewritten form of generic terms for constructors of the
    /// registered type to their corresponding constructor index.
    d_gen_cons: BTreeMap<Node, u32>,
}

impl SygusRedundantCons {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_type: TypeNode::null(),
            d_sygus_red_status: Vec::new(),
            d_gen_cons: BTreeMap::new(),
        }
    }

    /// register type tn
    ///
    /// qe : pointer to the quantifiers engine,
    /// tn : the (sygus) type to compute redundant constructors for
    pub fn initialize(&mut self, tds: &TermDbSygus, tn: &TypeNode) {
        self.d_type = tn.clone();
        Assert!(tn.isDatatype());
        tds.registerSygusType(tn);
        let dt = tn.getDType();
        Assert!(dt.isSygus());
        for i in 0..dt.getNumConstructors() {
            let dti = dt.index(i);
            if dti.isSygusAnyConstant() {
                // the any constant constructor is never redundant
                self.d_sygus_red_status.push(0);
                continue;
            }
            let sop = dti.getSygusOp();
            let mut pre: BTreeMap<i32, Node> = BTreeMap::new();
            // We do not do beta reduction, since we want the arguments to
            // match the the types of the datatype.
            let g = tds.mkGeneric_pre(&dt, i as i32, &pre, Some(false));
            // is the operator a lambda of the form (lambda x1...xn.
            // f(x1...xn))?
            let mut lamInOrder = false;
            if sop.getKind() == Kind::LAMBDA && sop[0].getNumChildren() == sop[1].getNumChildren() {
                Assert!(g.getNumChildren() == sop[0].getNumChildren());
                lamInOrder = true;
                for j in 0..sop[1].getNumChildren() {
                    if sop[0][j] != sop[1][j] {
                        // arguments not in order
                        lamInOrder = false;
                        break;
                    }
                }
            }
            // a list of variants of the generic term (see getGenericList).
            let mut glist: Vec<Node> = Vec::new();
            if lamInOrder {
                // If it is a lambda whose arguments are one-to-one with the
                // datatype arguments, then we can add variants of this
                // operator by permuting the argument list (see
                // getGenericList).
                Assert!(g.getNumChildren() == dti.getNumArgs());
                for j in 0..dti.getNumArgs() {
                    pre.insert(j as i32, Node::from(&g[j]));
                }
                self.getGenericList(tds, &dt, i, 0, &mut pre, &mut glist);
            } else {
                // It is a builtin (possibly) ground term. Its children do not
                // correspond one-to-one with the arugments of the
                // constructor. Hence, we consider only g itself as a variant.
                // eikon: g is rewritten, as getGenericList rewrites its
                // variants; cvc5 pushes g as it is, so that a constructor with
                // a constant or a variable in it is never found redundant
                // (cvc5-changes.md, "Redundant grammar constructors are
                // compared unrewritten unless their operator is a plain
                // lambda").
                glist.push(self.base.extendedRewrite(&g, None));
            }
            // call the extended rewriter
            let mut red = false;
            for gr in &glist {
                match self.d_gen_cons.get(gr) {
                    Some(&itg) if itg != i as u32 => {
                        red = true;
                        break;
                    }
                    _ => {
                        self.d_gen_cons.insert(gr.clone(), i as u32);
                    }
                }
            }
            self.d_sygus_red_status.push(if red { 1 } else { 0 });
        }
    }

    /// Get the indices of the redundant constructors of the register type
    pub fn getRedundant(&self, indices: &mut Vec<u32>) {
        let dt = self.d_type.getDType();
        for i in 0..dt.getNumConstructors() as u32 {
            if self.isRedundant(i) {
                indices.push(i);
            }
        }
    }

    /// This function returns true if the i^th constructor of the registered
    /// type is redundant.
    pub fn isRedundant(&self, i: u32) -> bool {
        Assert!((i as usize) < self.d_sygus_red_status.len());
        self.d_sygus_red_status[i as usize] == 1
    }

    /// get generic list
    ///
    /// This function constructs all well-typed variants of a term of the form
    ///    op( x1, ..., xn )
    /// where op is the builtin operator for dt[c], and xi = pre[i] for
    /// i=1,...,n.
    ///
    /// It constructs a list of terms of the form g * sigma, where sigma
    /// is an automorphism on { x1...xn } such that for all xi -> xj in sigma,
    /// the type for arguments i and j of dt[c] are the same. We store this
    /// list of terms in terms.
    ///
    /// This function recurses on the arguments of g, index is the current
    /// argument we are processing, and pre stores the current arguments of
    ///
    /// For example, for a sygus grammar
    ///   A -> and( A, A, B )
    ///   B -> false
    /// passing arguments such that g=and( x1, x2, x3 ) to this function will
    /// add:
    ///   and( x1, x2, x3 ) and and( x2, x1, x3 )
    /// to terms.
    fn getGenericList(
        &self,
        tds: &TermDbSygus,
        dt: &DType,
        c: usize,
        index: usize,
        pre: &mut BTreeMap<i32, Node>,
        terms: &mut Vec<Node>,
    ) {
        let dtc = dt.index(c);
        if index == dtc.getNumArgs() {
            let mut gt = tds.mkGeneric_pre(dt, c as i32, pre, None);
            gt = self.base.extendedRewrite(&gt, None);
            terms.push(gt);
            return;
        }
        // with no swap
        self.getGenericList(tds, dt, c, index + 1, pre, terms);
        // swapping is exponential, only use for operators with small # args.
        if dtc.getNumArgs() <= 5 {
            let atype = tds.getArgType(&dtc, index as u32);
            for s in index + 1..dtc.getNumArgs() {
                if tds.getArgType(&dtc, s as u32) == atype {
                    // swap s and index
                    let tmp = pre.entry(s as i32).or_default().clone();
                    let pi = pre.entry(index as i32).or_default().clone();
                    pre.insert(s as i32, pi);
                    pre.insert(index as i32, tmp);
                    self.getGenericList(tds, dt, c, index + 1, pre, terms);
                    // revert
                    let tmp = pre.entry(s as i32).or_default().clone();
                    let pi = pre.entry(index as i32).or_default().clone();
                    pre.insert(s as i32, pi);
                    pre.insert(index as i32, tmp);
                }
            }
        }
    }
}
