//! Port of src/theory/rep_set_iterator.{h,cpp}.
//!
//! Representative set iterator.
//!
//! eikon: the iterator's representative set is the `RefCell` that holds it,
//! which the iterator borrows for each read: the bound information
//! completes the set of a type while the iterator is set up
//! (`RepBoundExt::initializeRepresentativesForType`, which the quantifiers
//! model answers by adding to the set), where cvc5 reads the same set
//! through a `const` pointer (docs/porting.md, "Mutual references"). The
//! bound information is a `&dyn RepBoundExt`, whose methods take `&self`.
//! When it resets a field, it is given the iterator and the field's domain,
//! which the iterator lends by taking the domain out for the call (it reads
//! other fields of the iterator, never that one). The debug print methods,
//! which only trace, are omitted.

use std::cell::RefCell;

use crate::Assert;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::rep_set::RepSet;

// representative domain
pub type RepDomain = Vec<i32>;

/// Representative set iterator enumeration type, which indicates how the
/// bound on a variable was determined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RsiEnumType {
    /// the bound on the variable is invalid
    ENUM_INVALID = 0,
    /// the bound on the variable was determined in the default way, i.e. based
    /// on an enumeration of terms in the model.
    ENUM_DEFAULT,
    /// The bound on the variable was determined in a custom way, i.e. via a
    /// quantifiers module like the BoundedIntegers module.
    ENUM_CUSTOM,
}
pub use RsiEnumType::*;

/// Rep set iterator.
///
/// This class is used for iterating over (tuples of) terms
/// in the domain(s) of a RepSet.
///
/// To use it, first it must
/// be initialized with a call to:
/// - setQuantifier or setFunctionDomain
///
/// which initializes the d_owner field and sets up
/// initial information.
///
/// Then, we increment over the tuples of terms in the
/// domains of the owner of this iterator using:
/// - increment and incrementAtIndex
pub struct RepSetIterator<'a> {
    /// enumeration type for each field
    pub d_enum_type: Vec<RsiEnumType>,
    /// the current tuple we are considering
    pub d_index: Vec<i32>,
    /// rep set associated with this iterator
    d_rs: &'a RefCell<RepSet>,
    /// rep set external bound information for this iterator
    d_rext: Option<&'a dyn RepBoundExt>,
    /// types we are considering
    d_types: Vec<TypeNode>,
    /// for each argument, the domain we are iterating over
    d_domain_elements: Vec<Vec<Node>>,
    /// owner
    /// This is the term that we are iterating for, which may either be:
    /// (1) a quantified formula, or
    /// (2) a function.
    d_owner: Node,
    /// ordering for variables we are iterating over
    ///  For example, given reps = { a, b } and quantifier
    ///    forall( x, y, z ) P( x, y, z )
    ///  with d_index_order = { 2, 0, 1 },
    ///    then we consider instantiations in this order:
    ///      a/x a/y a/z
    ///      a/x b/y a/z
    ///      b/x a/y a/z
    ///      b/x b/y a/z
    ///      ...
    d_index_order: Vec<usize>,
    /// Map from variables to the index they are considered at
    /// For example, if d_index_order = { 2, 0, 1 }
    ///    then d_var_order = { 0 -> 1, 1 -> 2, 2 -> 0 }
    d_var_order: Vec<usize>,
    /// incomplete flag
    d_incomplete: bool,
}

impl<'a> RepSetIterator<'a> {
    pub fn new(rs: &'a RefCell<RepSet>, rext: Option<&'a dyn RepBoundExt>) -> Self {
        Self {
            d_enum_type: Vec::new(),
            d_index: Vec::new(),
            d_rs: rs,
            d_rext: rext,
            d_types: Vec::new(),
            d_domain_elements: Vec::new(),
            d_owner: Node::null(),
            d_index_order: Vec::new(),
            d_var_order: Vec::new(),
            d_incomplete: false,
        }
    }

    /// set that this iterator will be iterating over instantiations for a
    /// quantifier
    pub fn setQuantifier(&mut self, q: &Node) -> bool {
        Assert!(self.d_types.is_empty());
        // store indicies
        for v in q[0].begin() {
            self.d_types.push(v.getType(None));
        }
        self.d_owner = q.clone();
        self.initialize()
    }

    /// set that this iterator will be iterating over the domain of a function
    pub fn setFunctionDomain(&mut self, op: &Node) -> bool {
        Assert!(self.d_types.is_empty());
        let tn = op.getType(None);
        for i in 0..tn.getNumChildren() - 1 {
            self.d_types.push(tn.index(i));
        }
        self.d_owner = op.clone();
        self.initialize()
    }

    /// increment the iterator
    pub fn increment(&mut self) -> i32 {
        if !self.isFinished() {
            self.incrementAtIndex(self.d_index.len() as i32 - 1)
        } else {
            -1
        }
    }

    /// increment the iterator at index
    /// This increments the i^th field of the
    /// iterator, for examples, see operator next_i
    /// in Figure 2 of Reynolds et al. CADE 2013.
    pub fn incrementAtIndex(&mut self, i: i32) -> i32 {
        Assert!(!self.isFinished());
        let mut i = i;
        // increment d_index
        // eikon: cvc5 compares with `(int)(domainSize(i) - 1)`, which is -1
        // for an empty domain.
        while i >= 0
            && i64::from(self.d_index[i as usize]) >= self.domainSize(i as usize) as i64 - 1
        {
            i -= 1;
        }
        if i == -1 {
            self.d_index.clear();
            -1
        } else {
            self.d_index[i as usize] += 1;
            self.doResetIncrement(i, None)
        }
    }

    /// is the iterator finished?
    pub fn isFinished(&self) -> bool {
        self.d_index.is_empty()
    }

    /// get domain size of the i^th field of this iterator
    pub fn domainSize(&self, i: usize) -> usize {
        let v = self.d_var_order[i];
        self.d_domain_elements[v].len()
    }

    /// Get the type of terms in the i^th field of this iterator
    pub fn getTypeOf(&self, i: usize) -> TypeNode {
        self.d_types[i].clone()
    }

    /// Get the value for the i^th field in the tuple we are currently
    /// considering. If valTerm is true, we return a term instead of a value by
    /// calling RepSet::getTermForRepresentative on the value.
    pub fn getCurrentTerm(&self, i: usize, valTerm: Option<bool>) -> Node {
        let valTerm = valTerm.unwrap_or(false);
        let ii = self.d_index_order[i];
        let curr = self.d_index[ii] as usize;
        Assert!(curr < self.d_domain_elements[i].len());
        let t = self.d_domain_elements[i][curr].clone();
        if valTerm {
            let tt = self.d_rs.borrow().getTermForRepresentative(&t);
            if !tt.isNull() {
                return tt;
            }
        }
        t
    }

    /// get the number of terms in the tuple we are considering
    pub fn getNumTerms(&self) -> usize {
        self.d_index_order.len()
    }

    /// get current terms
    pub fn getCurrentTerms(&self, terms: &mut Vec<Node>) {
        for i in 0..self.d_index_order.len() {
            terms.push(self.getCurrentTerm(i, None));
        }
    }

    /// get index order, returns var #
    pub fn getIndexOrder(&self, v: usize) -> usize {
        self.d_index_order[v]
    }

    /// get variable order, returns index #
    pub fn getVariableOrder(&self, i: usize) -> usize {
        self.d_var_order[i]
    }

    /// is incomplete
    /// Returns true if we are iterating over a strict subset of
    /// the domain of the quantified formula or function.
    pub fn isIncomplete(&self) -> bool {
        self.d_incomplete
    }

    /// initialize
    /// This is called when the owner of this iterator is set.
    /// It initializes the typing information for the types
    /// that are involved in this iterator, initializes the
    /// domain elements we are iterating over, and variable
    /// and index orderings we are considering.
    fn initialize(&mut self) -> bool {
        let ntypes = self.d_types.len();
        self.d_var_order.resize(ntypes, 0);
        for v in 0..ntypes {
            self.d_index.push(0);
            // store default index order
            self.d_index_order.push(v);
            self.d_var_order[v] = v;
            // store default domain
            // d_domain.push_back( RepDomain() );
            self.d_domain_elements.push(Vec::new());
            let tn = self.d_types[v].clone();
            let mut inc = true;
            let mut setEnum = false;
            // check if it is externally bound
            if let Some(rext) = self.d_rext {
                inc = !rext.initializeRepresentativesForType(&tn);
                let rsiet = rext.setBound(&self.d_owner, v, &mut self.d_domain_elements[v]);
                if rsiet != ENUM_INVALID {
                    self.d_enum_type.push(rsiet);
                    inc = false;
                    setEnum = true;
                }
            }
            if inc {
                self.d_incomplete = true;
            }
            // if we have yet to determine the type of enumeration
            if !setEnum {
                if self.d_rs.borrow().hasType(&tn) {
                    self.d_enum_type.push(ENUM_DEFAULT);
                    if let Some(type_reps) = self.d_rs.borrow().getTypeRepsOrNull(&tn) {
                        self.d_domain_elements[v].extend(type_reps.iter().cloned());
                    }
                } else {
                    Assert!(self.d_incomplete);
                    return false;
                }
            }
        }
        if let Some(rext) = self.d_rext {
            let mut varOrder: Vec<usize> = Vec::new();
            if rext.getVariableOrder(&self.d_owner, &mut varOrder) {
                let nvars = varOrder.len();
                let mut indexOrder: Vec<usize> = vec![0; nvars];
                for (i, &vo) in varOrder.iter().enumerate() {
                    Assert!(vo < indexOrder.len());
                    indexOrder[vo] = i;
                }
                self.setIndexOrder(&indexOrder);
            }
        }
        // now reset the indices
        self.doResetIncrement(-1, Some(true));
        true
    }

    /// reset index, 1:success, 0:empty, -1:fail
    fn resetIndex(&mut self, i: usize, initial: Option<bool>) -> i32 {
        let initial = initial.unwrap_or(false);
        self.d_index[i] = 0;
        let v = self.d_var_order[i];
        if let Some(rext) = self.d_rext {
            // eikon: the domain is taken out for the call (see the header).
            let mut elements = std::mem::take(&mut self.d_domain_elements[v]);
            let owner = self.d_owner.clone();
            let ok = rext.resetIndex(self, &owner, v, initial, &mut elements);
            self.d_domain_elements[v] = elements;
            if !ok {
                return -1;
            }
        }
        if self.d_domain_elements[v].is_empty() {
            0
        } else {
            1
        }
    }

    /// set index order (see below)
    fn setIndexOrder(&mut self, indexOrder: &[usize]) {
        self.d_index_order.clear();
        self.d_index_order.extend_from_slice(indexOrder);
        // make the d_var_order mapping
        for i in 0..self.d_index_order.len() {
            self.d_var_order[self.d_index_order[i]] = i;
        }
    }

    /// do reset increment the iterator at index=counter
    fn doResetIncrement(&mut self, i: i32, initial: Option<bool>) -> i32 {
        let initial = initial.unwrap_or(false);
        let mut ii = (i + 1) as usize;
        while ii < self.d_index.len() {
            let mut emptyDomain = false;
            let ri_res = self.resetIndex(ii, Some(initial));
            if ri_res == -1 {
                // failed
                self.d_index.clear();
                self.d_incomplete = true;
                break;
            } else if ri_res == 0 {
                emptyDomain = true;
            }
            // force next iteration if currently an empty domain
            if emptyDomain {
                if ii > 0 {
                    // increment at the previous index
                    return self.incrementAtIndex(ii as i32 - 1);
                } else {
                    // this is the first index, we are done
                    self.d_index.clear();
                    return -1;
                }
            }
            ii += 1;
        }
        i
    }
}

/// Representative bound external
///
/// This class manages bound information
/// for an instance of a RepSetIterator.
/// Its main functionalities are to set
/// bounds on the domain of the iterator
/// over quantifiers and function arguments.
pub trait RepBoundExt {
    /// set bound
    ///
    /// This method initializes the vector "elements"
    /// with list of terms to iterate over for the i^th
    /// field of owner, where owner may be :
    /// (1) A function, in which case we are iterating
    ///     over domain elements of its argument type,
    /// (2) A quantified formula, in which case we are
    ///     iterating over domain elements of the type
    ///     of its i^th bound variable.
    fn setBound(&self, owner: &Node, i: usize, elements: &mut Vec<Node>) -> RsiEnumType;

    /// reset index
    ///
    /// This method initializes iteration for the i^th
    /// field of owner, based on the current state of
    /// the iterator rsi. It initializes the vector
    /// "elements" with all appropriate terms to
    /// iterate over in this context.
    /// initial is whether this is the first call
    /// to this function for this iterator.
    ///
    /// This method returns false if we were unable
    /// to establish (finite) bounds for the current
    /// field we are considering, which indicates that
    /// the iterator will terminate with a failure.
    fn resetIndex(
        &self,
        _rsi: &RepSetIterator<'_>,
        _owner: &Node,
        _i: usize,
        _initial: bool,
        _elements: &mut Vec<Node>,
    ) -> bool {
        true
    }

    /// initialize representative set for type
    ///
    /// Returns true if the representative set associated
    /// with this bound has been given a complete interpretation
    /// for type tn.
    fn initializeRepresentativesForType(&self, _tn: &TypeNode) -> bool {
        false
    }

    /// get variable order
    /// If this method returns true, then varOrder is the order
    /// in which we want to consider variables for the iterator.
    /// If this method returns false, then varOrder is unchanged
    /// and the RepSetIterator is free to choose a default
    /// variable order.
    fn getVariableOrder(&self, _owner: &Node, _varOrder: &mut Vec<usize>) -> bool {
        false
    }
}
