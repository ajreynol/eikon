//! Port of src/theory/arith/nl/ext/constraint.{h,cpp}: utilities for
//! non-linear constraints.
//!
//! ConstraintDb refers to the monomial database of ExtState, which ExtState
//! owns in an `Rc`, by `Weak`; its maps are in cells, as its owner,
//! MonomialBoundsCheck, is shared (docs/porting.md, "Ownership"), and
//! `getConstraints` lends the map for as long as the caller holds it (cvc5
//! returns a reference, which sees later registrations; eikon's callers
//! read it again after each). Trace output is omitted, as in the safe
//! build.

use std::cell::{Ref, RefCell};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::theory::arith::arith_msum::ArithMSum;
use crate::theory::arith::arith_utilities::reverseRelationKind;
use crate::theory::arith::nl::ext::monomial::MonomialDb;
use crate::{Assert, Kind, Node};

/// constraint information
/// The struct ( d_rhs, d_coeff, d_type ) represents that a literal is of the
/// form (d_coeff * x) <d_type> d_rhs.
#[derive(Clone)]
pub struct ConstraintInfo {
    /// The term on the right hand side of the constraint
    pub d_rhs: Node,
    /// The coefficent
    pub d_coeff: Node,
    /// The type (relation) of the constraint
    pub d_type: Kind,
}

/// A database for constraints
pub struct ConstraintDb {
    /// Reference to a monomial database
    d_mdb: Weak<MonomialDb>,
    /// List of all constraints
    d_constraints: RefCell<Vec<Node>>,
    /// Is maximal degree
    d_c_info_maxm: RefCell<BTreeMap<Node, BTreeMap<Node, bool>>>,
    /// Constraint information
    d_c_info: RefCell<BTreeMap<Node, BTreeMap<Node, ConstraintInfo>>>,
}

impl ConstraintDb {
    pub fn new(mdb: &Rc<MonomialDb>) -> Self {
        Self {
            d_mdb: Rc::downgrade(mdb),
            d_constraints: RefCell::new(Vec::new()),
            d_c_info_maxm: RefCell::new(BTreeMap::new()),
            d_c_info: RefCell::new(BTreeMap::new()),
        }
    }

    /// register constraint
    /// This ensures that atom is in the domain of the constraints maintained
    /// by this database.
    pub fn registerConstraint(&self, atom: &Node) {
        if self.d_constraints.borrow().contains(atom) {
            return;
        }
        self.d_constraints.borrow_mut().push(atom.clone());
        let mut msum: BTreeMap<Node, Node> = BTreeMap::new();
        if ArithMSum::getMonomialSumLit(atom, &mut msum) {
            let mdb = self.d_mdb.get();
            let mut max_degree = 0;
            let mut all_m: Vec<Node> = Vec::new();
            let mut max_deg_m: Vec<Node> = Vec::new();
            for m in msum.keys() {
                if !m.isNull() {
                    all_m.push(m.clone());
                    mdb.registerMonomial(m);
                    let d = mdb.getDegree(m);
                    if d > max_degree {
                        max_degree = d;
                        max_deg_m.clear();
                    }
                    if d >= max_degree {
                        max_deg_m.push(m.clone());
                    }
                }
            }
            // isolate for each maximal degree monomial
            for m in &all_m {
                let mut rhs = Node::null();
                let mut coeff = Node::null();
                let res = ArithMSum::isolate(m, &msum, &mut coeff, &mut rhs, atom.getKind());
                if res != 0 {
                    let mut ty = atom.getKind();
                    if res == -1 {
                        ty = reverseRelationKind(ty);
                    }
                    self.d_c_info
                        .borrow_mut()
                        .entry(atom.clone())
                        .or_default()
                        .insert(
                            m.clone(),
                            ConstraintInfo {
                                d_rhs: rhs,
                                d_coeff: coeff,
                                d_type: ty,
                            },
                        );
                }
            }
            for m in &max_deg_m {
                self.d_c_info_maxm
                    .borrow_mut()
                    .entry(atom.clone())
                    .or_default()
                    .insert(m.clone(), true);
            }
        }
    }

    /// get constraints
    /// Returns a map m such that whenever
    /// m[lit][x] = ( r, coeff, k ), then
    /// ( lit <=>  (coeff * x) <k> r )
    pub fn getConstraints(&self) -> Ref<'_, BTreeMap<Node, BTreeMap<Node, ConstraintInfo>>> {
        self.d_c_info.borrow()
    }

    /// Returns true if m is of maximal degree in atom
    /// For example, for atom x^2 + x*y + y >=0, the monomials x^2 and x*y
    /// are of maximal degree (2).
    pub fn isMaximal(&self, atom: &Node, x: &Node) -> bool {
        let maxm = self.d_c_info_maxm.borrow();
        let itcm = maxm.get(atom);
        Assert!(itcm.is_some());
        itcm.is_some_and(|m| m.contains_key(x))
    }
}
