//! Port of src/theory/quantifiers/sygus/sygus_unif_io.{h,cpp}.
//!
//! sygus_unif_io
//!
//! eikon: `SygusUnifIo` derives from `SygusUnif`, whose members it holds as
//! `base` (docs/porting.md, "Inheritance and virtual methods"). Its methods
//! take `&self`, with its members in `RefCell`s and `Cell`s, borrowed for no
//! longer than a statement that calls no other object; the unification
//! context's methods take `&mut self`, and are called on a short borrow of
//! it. `constructSol` reads the strategy it is trying from its strategy node
//! at each turn, as cvc5 does through its reference to the node, since the
//! recursive calls may shuffle that node's strategies again. The synthesis
//! conjecture, which `SygusUnifIo` does not own, is kept by a `Weak`
//! (docs/porting.md, "Mutual references"). `SubsumeTrie::addTermInternal`
//! takes the node manager from the value it builds a constant from, where
//! cvc5 takes that of `vals[index]`, which is null (and eikon panics on its
//! node manager) when the value is unknown and no constant is built. The
//! nested class `SygusUnifIo::EnumCache` is `EnumCache`, beside it.
//! `UnifContextIo`'s node manager, `d_nm`, which only its constructor uses, is
//! not kept. The
//! `Trace` statements, and the code under `TraceIsOn`, are not ported.
//!
//! The order of `d_psolutions`' sets of solutions is eikon's own
//! (docs/porting.md, "Hash tables"): it decides which cached solution is
//! returned when minimality is not yet enabled, and which of the minimal ones
//! when it is.

use std::cell::{Cell, RefCell, RefMut};
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::base::std_random::shuffle;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::theory::datatypes::sygus_datatype_utils::getSygusTermSize;
use crate::theory::quantifiers::sygus::sygus_invariance::NegContainsSygusInvarianceTest;
use crate::theory::quantifiers::sygus::sygus_unif::{
    SygusUnif, SygusUnif_constructBestConditional, SygusUnif_data, SygusUnif_initializeCandidate,
};
use crate::theory::quantifiers::sygus::sygus_unif_strat::{
    EnumInfo, EnumRole, NodeRole, StrategyType, UnifContext,
};
use crate::theory::quantifiers::sygus::synth_conjecture::SynthConjecture;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::strings::word::Word;
use crate::util::hash::HashSet;
use crate::util::random::Random;
use crate::{AlwaysAssert, Assert, AssertEqual, CVC5_EQUAL, Kind};

/// Unification context
///
/// This class maintains state information during calls to
/// SygusUnifIo::constructSolution, which implements unification-based
/// approaches for constructing solutions to synthesis conjectures.
pub struct UnifContextIo {
    //----------for ITE strategy
    /// the value of the context conditional
    ///
    /// This stores a list of Boolean constants that is the same length of the
    /// number of input/output example pairs we are considering. For each i,
    /// if d_vals[i] = true, i/o pair #i is active according to this context
    /// if d_vals[i] = false, i/o pair #i is inactive according to this context
    pub d_vals: Vec<Node>,
    //----------end for ITE strategy
    //----------for CONCAT strategies
    /// the position in the strings
    ///
    /// For each i/o example pair, this stores the length of the current solution
    /// for the input of the pair, where the solution for that input is a prefix
    /// or
    /// suffix of the output of the pair. For example, if our i/o pairs are:
    ///   f( "abcd" ) = "abcdcd"
    ///   f( "aa" ) = "aacd"
    /// If the solution we have currently constructed is str.++( x1, "c", ... ),
    /// then d_str_pos = ( 5, 3 ), where notice that
    ///   str.++( "abc", "c" ) is a prefix of "abcdcd" and
    ///   str.++( "aa", "c" ) is a prefix of "aacd".
    pub d_str_pos: Vec<u32>,
    //----------end for CONCAT strategies
    /// visited role
    ///
    /// This is the current set of enumerator/node role pairs we are currently
    /// visiting. This set is cleared when the context is updated.
    pub d_visit_role: BTreeMap<Node, BTreeMap<NodeRole, bool>>,
    /// true and false nodes
    d_true: Node,
    d_false: Node,
    /// current role (see getCurrentRole).
    d_curr_role: NodeRole,
}

impl UnifContext for UnifContextIo {
    /// get current role
    fn getCurrentRole(&self) -> NodeRole {
        self.d_curr_role
    }
}

impl UnifContextIo {
    pub fn new(nm: &NodeManager) -> Self {
        let d_true = nm.mkConst(&true);
        let d_false = nm.mkConst(&false);
        UnifContextIo {
            d_vals: Vec::new(),
            d_str_pos: Vec::new(),
            d_visit_role: BTreeMap::new(),
            d_true,
            d_false,
            d_curr_role: NodeRole::role_invalid,
        }
    }

    /// This intiializes this context based on information in sui regarding the
    /// kinds of examples it contains.
    pub fn initialize(&mut self, sui: &SygusUnifIo) {
        // clear previous data
        self.d_vals.clear();
        self.d_str_pos.clear();
        self.d_curr_role = NodeRole::role_equal;
        self.d_visit_role.clear();

        // initialize with #examples
        let sz = sui.d_examples.borrow().len();
        for _ in 0..sz {
            self.d_vals.push(self.d_true.clone());
        }

        let examples_out = sui.d_examples_out.borrow();
        if !examples_out.is_empty() {
            // output type of the examples
            let exotn = examples_out[0].getType(None);

            if exotn.isStringLike() {
                for _ in 0..sz {
                    self.d_str_pos.push(0);
                }
            }
        }
        self.d_visit_role.clear();
    }

    /// update the examples
    ///
    /// if pol=true, this method updates d_vals to d_vals & vals
    /// if pol=false, this method updates d_vals to d_vals & ( ~vals )
    pub fn updateContext(&mut self, vals: &[Node], pol: bool) -> bool {
        Assert!(self.d_vals.len() == vals.len());
        let mut changed = false;
        let poln = if pol {
            self.d_true.clone()
        } else {
            self.d_false.clone()
        };
        for (i, v) in vals.iter().enumerate() {
            if v.isNull() {
                // nothing can be inferred if the evaluation is unknown, e.g. if using
                // partial functions.
                continue;
            }
            if *v != poln && self.d_vals[i] == self.d_true {
                self.d_vals[i] = self.d_false.clone();
                changed = true;
            }
        }
        if changed {
            self.d_visit_role.clear();
        }
        changed
    }

    /// update the string examples
    ///
    /// This method updates d_str_pos to d_str_pos + pos, and updates the current
    /// role to nrole.
    pub fn updateStringPosition(&mut self, pos: &[usize], nrole: NodeRole) -> bool {
        Assert!(pos.len() == self.d_str_pos.len());
        let mut changed = false;
        for (i, &p) in pos.iter().enumerate() {
            if p > 0 {
                self.d_str_pos[i] += p as u32;
                changed = true;
            }
        }
        if changed {
            self.d_visit_role.clear();
        }
        self.d_curr_role = nrole;
        changed
    }

    /// get current strings
    ///
    /// This returns the prefix/suffix of the string constants stored in vals
    /// of size d_str_pos, and stores the result in ex_vals. For example, if vals
    /// is (abcdcd", "aacde") and d_str_pos = ( 5, 3 ), then we add
    /// "d" and "de" to ex_vals.
    pub fn getCurrentStrings(&self, sui: &SygusUnifIo, vals: &[Node], ex_vals: &mut Vec<Node>) {
        let isPrefix = self.d_curr_role == NodeRole::role_string_prefix;
        let dummy = Node::null();
        for (i, vi) in vals.iter().enumerate() {
            if self.d_vals[i] == sui.d_true {
                Assert!(vi.isConst());
                let pos_value = self.d_str_pos[i] as usize;
                if pos_value > 0 {
                    Assert!(self.d_curr_role != NodeRole::role_invalid);
                    let s = vi;
                    let sSize = Word::getLength(s);
                    Assert!(pos_value <= sSize);
                    ex_vals.push(if isPrefix {
                        Word::suffix(s, sSize - pos_value)
                    } else {
                        Word::prefix(s, sSize - pos_value)
                    });
                } else {
                    ex_vals.push(vi.clone());
                }
            } else {
                // irrelevant, add dummy
                ex_vals.push(dummy.clone());
            }
        }
    }

    /// get string increment
    ///
    /// If this method returns true, then inc and tot are updated such that
    ///   for all active indices i,
    ///      vals[i] is a prefix (or suffix if isPrefix=false) of ex_vals[i], and
    ///      inc[i] = str.len(vals[i])
    ///   for all inactive indices i, inc[i] = 0
    /// We set tot to the sum of inc[i] for i=1,...,n. This indicates the total
    /// number of characters incremented across all examples.
    pub fn getStringIncrement(
        &self,
        sui: &SygusUnifIo,
        isPrefix: bool,
        ex_vals: &[Node],
        vals: &[Node],
        inc: &mut Vec<usize>,
        tot: &mut usize,
    ) -> bool {
        for (j, vj) in vals.iter().enumerate() {
            let mut ival: usize = 0;
            if self.d_vals[j] == sui.d_true {
                // example is active in this context
                if !vj.isConst() {
                    // the value is unknown, thus we cannot use it to increment the strings
                    // position
                    return false;
                }
                ival = Word::getLength(vj);
                let exjLen = Word::getLength(&ex_vals[j]);
                if ival <= exjLen {
                    if !(if isPrefix {
                        Word::strncmp(&ex_vals[j], vj, ival)
                    } else {
                        Word::rstrncmp(&ex_vals[j], vj, ival)
                    }) {
                        return false;
                    }
                } else {
                    return false;
                }
                *tot += ival;
            }
            inc.push(ival);
        }
        true
    }

    /// returns true if ex_vals[i] = vals[i] for all active indices i.
    pub fn isStringSolved(&self, sui: &SygusUnifIo, ex_vals: &[Node], vals: &[Node]) -> bool {
        for (j, vj) in vals.iter().enumerate() {
            if self.d_vals[j] == sui.d_true {
                // example is active in this context
                if !vj.isConst() {
                    // value is unknown, thus it does not solve
                    return false;
                }
                if ex_vals[j] != *vj {
                    return false;
                }
            }
        }
        true
    }
}

/// Subsumption trie
///
/// This class manages a set of terms for a PBE sygus enumerator.
///
/// In PBE sygus, we are interested in, for each term t, the set of I/O examples
/// that it satisfies, which can be represented by a vector of Booleans.
/// For example, given conjecture:
///   f( 1 ) = 2 ^ f( 3 ) = 4 ^ f( -1 ) = 1 ^ f( 5 ) = 5
/// If solutions for f are of the form (lambda x. [term]), then:
///   Term x satisfies 0001,
///   Term x+1 satisfies 1100,
///   Term 2 satisfies 0100.
/// Above, term 2 is subsumed by term x+1, since the set of I/O examples that
/// x+1 satisfies are a superset of those satisfied by 2.
#[derive(Default)]
pub struct SubsumeTrie {
    /// the term at this node
    d_term: Node,
    /// the children nodes of this trie
    d_children: BTreeMap<Node, SubsumeTrie>,
}

impl SubsumeTrie {
    /// Adds term t to the trie, removes all terms that are subsumed by t from the
    /// trie and adds them to subsumed. The set of I/O examples that t satisfies
    /// is given by (pol ? vals : !vals).
    pub fn addTerm(
        &mut self,
        t: &Node,
        vals: &[Node],
        pol: bool,
        subsumed: &mut Vec<Node>,
    ) -> Node {
        self.addTermInternal(t, vals, pol, subsumed, true, 0, 0, false, true)
    }
    /// Adds term c to the trie, without calculating/updating based on
    /// subsumption. This is useful for using this class to store conditionals
    /// in ITE strategies, where any conditional whose set of vals is unique
    /// (as opposed to not subsumed) is useful.
    pub fn addCond(&mut self, c: &Node, vals: &[Node], pol: bool) -> Node {
        let mut subsumed: Vec<Node> = Vec::new();
        self.addTermInternal(c, vals, pol, &mut subsumed, true, 0, 0, false, false)
    }
    /// Returns the set of terms that are subsumed by (pol ? vals : !vals).
    pub fn getSubsumed(&mut self, vals: &[Node], pol: bool, subsumed: &mut Vec<Node>) {
        self.addTermInternal(&Node::null(), vals, pol, subsumed, true, 0, 1, true, true);
    }
    /// Returns the set of terms that subsume (pol ? vals : !vals). This
    /// is for instance useful when determining whether there exists a term
    /// that satisfies all active examples in the decision tree learning
    /// algorithm.
    pub fn getSubsumedBy(&mut self, vals: &[Node], pol: bool, subsumed_by: &mut Vec<Node>) {
        // flip polarities
        self.addTermInternal(
            &Node::null(),
            vals,
            !pol,
            subsumed_by,
            false,
            0,
            1,
            true,
            true,
        );
    }
    /// Get the leaves of the trie, which we store in the map v. We consider their
    /// evaluation on points such that (pol ? vals : !vals) is true.
    ///
    /// v[-1] stores the children that always evaluate to !pol,
    /// v[1] stores the children that always evaluate to pol,
    /// v[0] stores the children that both evaluate to true and false for at least
    /// one example.
    pub fn getLeaves(&self, vals: &[Node], pol: bool, v: &mut BTreeMap<i32, Vec<Node>>) {
        self.getLeavesInternal(vals, pol, v, 0, -2);
    }
    /// is this trie empty?
    pub fn isEmpty(&self) -> bool {
        self.d_term.isNull() && self.d_children.is_empty()
    }
    /// clear this trie
    pub fn clear(&mut self) {
        self.d_term = Node::null();
        self.d_children.clear();
    }

    /// helper function for above functions
    // status : 0 : exact, -1 : vals is subset, 1 : vals is superset
    #[allow(clippy::too_many_arguments)]
    fn addTermInternal(
        &mut self,
        t: &Node,
        vals: &[Node],
        pol: bool,
        subsumed: &mut Vec<Node>,
        spol: bool,
        index: u32,
        status: i32,
        checkExistsOnly: bool,
        checkSubsume: bool,
    ) -> Node {
        if index as usize == vals.len() {
            if status == 0 {
                // set the term if checkExistsOnly = false
                if self.d_term.isNull() && !checkExistsOnly {
                    self.d_term = t.clone();
                }
            } else if status == 1 {
                Assert!(checkSubsume);
                // found a subsumed term
                if !self.d_term.isNull() {
                    subsumed.push(self.d_term.clone());
                    // If we are only interested in feasibility, we could set d_term to null
                    // here. However, d_term still could be useful, since it may be
                    // smaller than t and suffice as a solution under some condition.
                    // As a simple example, consider predicate synthesis and a case where we
                    // enumerate a C that is correct for all I/O points whose output is
                    // true. Then, C subsumes true. However, true may be preferred, e.g.
                    // to generate a solution ite( C, true, D ) instead of ite( C, C, D ),
                    // since true is conditionally correct under C, and is smaller than C.
                }
            } else {
                Assert!(!checkExistsOnly && checkSubsume);
            }
            return self.d_term.clone();
        }
        let vi = &vals[index as usize];
        // the current value
        Assert!(pol || (vi.isConst() && vi.getType(None).isBoolean()));
        let cv = if pol {
            vi.clone()
        } else {
            vi.getNodeManager().mkConst(&!*vi.getConst::<bool>())
        };
        // if checkExistsOnly = false, check if the current value is subsumed if
        // checkSubsume = true, if so, don't add
        if !checkExistsOnly && checkSubsume {
            Assert!(cv.isConst() && cv.getType(None).isBoolean());
            let mut check_subsumed_by: Vec<bool> = Vec::new();
            if status == 0 {
                if !*cv.getConst::<bool>() {
                    check_subsumed_by.push(spol);
                }
            } else if status == -1 {
                check_subsumed_by.push(spol);
                if !*cv.getConst::<bool>() {
                    check_subsumed_by.push(!spol);
                }
            }
            // check for subsumed nodes
            for &csbi in &check_subsumed_by {
                let csval = cv.getNodeManager().mkConst(&csbi);
                // check if subsumed
                if let Some(itc) = self.d_children.get_mut(&csval) {
                    let ret = itc.addTermInternal(
                        t,
                        vals,
                        pol,
                        subsumed,
                        spol,
                        index + 1,
                        -1,
                        checkExistsOnly,
                        checkSubsume,
                    );
                    // ret subsumes t
                    if !ret.isNull() {
                        return ret;
                    }
                }
            }
        }
        let mut ret = Node::null();
        let mut check_subsume: Vec<bool> = Vec::new();
        if status == 0 {
            if checkExistsOnly {
                if let Some(itc) = self.d_children.get_mut(&cv) {
                    ret = itc.addTermInternal(
                        t,
                        vals,
                        pol,
                        subsumed,
                        spol,
                        index + 1,
                        0,
                        checkExistsOnly,
                        checkSubsume,
                    );
                }
            } else {
                Assert!(spol);
                ret = self
                    .d_children
                    .entry(cv.clone())
                    .or_default()
                    .addTermInternal(
                        t,
                        vals,
                        pol,
                        subsumed,
                        spol,
                        index + 1,
                        0,
                        checkExistsOnly,
                        checkSubsume,
                    );
                if ret != *t {
                    // we were subsumed by ret, return
                    return ret;
                }
            }
            if checkSubsume {
                Assert!(cv.isConst() && cv.getType(None).isBoolean());
                // check for subsuming
                if *cv.getConst::<bool>() {
                    check_subsume.push(!spol);
                }
            }
        } else if status == 1 {
            Assert!(checkSubsume);
            Assert!(cv.isConst() && cv.getType(None).isBoolean());
            check_subsume.push(!spol);
            if *cv.getConst::<bool>() {
                check_subsume.push(spol);
            }
        }
        if checkSubsume {
            // check for subsumed terms
            for &cs in &check_subsume {
                let csval = cv.getNodeManager().mkConst(&cs);
                if let Some(itc) = self.d_children.get_mut(&csval) {
                    itc.addTermInternal(
                        t,
                        vals,
                        pol,
                        subsumed,
                        spol,
                        index + 1,
                        1,
                        checkExistsOnly,
                        checkSubsume,
                    );
                    // clean up
                    if itc.isEmpty() {
                        Assert!(!checkExistsOnly);
                        self.d_children.remove(&csval);
                    }
                }
            }
        }
        ret
    }

    /// helper function for above functions
    ///
    /// This adds to v[-1], v[0], v[1] the children of the trie that occur
    /// along paths that contain only false (v[-1]), a mix of true/false (v[0]),
    /// and only true (v[1]) values for respectively for relevant points.
    ///
    /// vals/pol is used to determine the relevant points, which impacts which
    /// paths of the trie to traverse on this call.
    /// In particular, all points such that (pol ? vals[index] : !vals[index])
    /// are relevant.
    ///
    /// Paths that contain an unknown value for any relevant point are not
    /// traversed. In the larger picture, this ensures that terms are not used in a
    /// way such that their unknown value is relevant to the overall behavior of
    /// a synthesis solution.
    ///
    /// status holds the current value of v (0,1,-1) that we will be adding to.
    fn getLeavesInternal(
        &self,
        vals: &[Node],
        pol: bool,
        v: &mut BTreeMap<i32, Vec<Node>>,
        index: u32,
        status: i32,
    ) {
        if index as usize == vals.len() {
            // by convention, if we did not test any points, then we consider the
            // evaluation along the current path to be always false.
            let rstatus = if status == -2 { -1 } else { status };
            Assert!(!self.d_term.isNull());
            let vr = v.entry(rstatus).or_default();
            Assert!(!vr.contains(&self.d_term));
            vr.push(self.d_term.clone());
        } else {
            let vi = &vals[index as usize];
            Assert!(vi.isConst() && vi.getType(None).isBoolean());
            let curr_val_true = *vi.getConst::<bool>() == pol;
            for (first, second) in &self.d_children {
                let mut new_status = status;
                let mut success = true;
                // If the current value is true, then this is a relevant point.
                // We must consider the value of this child.
                if curr_val_true {
                    if first.isNull() {
                        // The value of this child is unknown on this point, hence we
                        // do not recurse
                        success = false;
                    } else if status != 0 {
                        // if the status is not zero (indicating that we have a mix of T/F),
                        // then we must compute the new status.
                        Assert!(first.getType(None).isBoolean());
                        Assert!(first.isConst());
                        new_status = if *first.getConst::<bool>() { 1 } else { -1 };
                        if status != -2 && new_status != status {
                            new_status = 0;
                        }
                    }
                }
                if success {
                    second.getLeavesInternal(vals, pol, v, index + 1, new_status);
                }
            }
        }
    }
}

/// This class stores information regarding an enumerator, including:
/// a database of values that have been enumerated for this enumerator.
///
/// eikon: `SygusUnifIo::EnumCache`.
#[derive(Default)]
pub struct EnumCache {
    /// Values that have been enumerated for this enumerator
    pub d_enum_vals: Vec<Node>,
    /// This either stores the values of f( I ) for inputs
    /// or the value of f( I ) = O if d_role==enum_io
    pub d_enum_vals_res: Vec<Vec<Node>>,
    /// The set of values in d_enum_vals that have been "subsumed" by others
    /// (see SubsumeTrie for explanation of subsumed).
    pub d_enum_subsume: Vec<Node>,
    /// Map from values to their index in d_enum_vals.
    pub d_enum_val_to_index: BTreeMap<Node, u32>,
    /// A subsumption trie containing the values in d_enum_vals. Depending on the
    /// role of this enumerator, values may either be added to d_term_trie with
    /// subsumption (if role=enum_io), or without (if role=enum_ite_condition or
    /// enum_concat_term).
    pub d_term_trie: SubsumeTrie,
    /// Whether an enumerated value for this conjecture has solved the entire
    /// conjecture.
    d_enum_solved: Node,
}

impl EnumCache {
    /// Notify this class that the term v has been enumerated for this
    /// enumerator. Its evaluation under the set of examples in sui are stored in
    /// results.
    pub fn addEnumValue(&mut self, v: &Node, results: &[Node]) {
        // should not have been enumerated before
        Assert!(!self.d_enum_val_to_index.contains_key(v));
        self.d_enum_val_to_index
            .insert(v.clone(), self.d_enum_vals.len() as u32);
        self.d_enum_vals.push(v.clone());
        self.d_enum_vals_res.push(results.to_vec());
    }
    /// Notify this class that slv is the complete solution to the synthesis
    /// conjecture. This occurs rarely, for instance, when during an ITE strategy
    /// we find that a single enumerated term covers all examples.
    pub fn setSolved(&mut self, slv: &Node) {
        self.d_enum_solved = slv.clone();
    }
    /// Have we been notified that a complete solution exists?
    pub fn isSolved(&self) -> bool {
        !self.d_enum_solved.isNull()
    }
    /// Get the complete solution to the synthesis conjecture.
    pub fn getSolved(&self) -> Node {
        self.d_enum_solved.clone()
    }
}

/// Sygus unification I/O utility
///
/// This class implement synthesis-by-unification, where the specification is
/// I/O examples.
///
/// Since I/O specifications for multiple functions can be fully separated, we
/// assume that this class is used only for a single function to synthesize.
///
/// In addition to the base class which maintains a strategy tree, this class
/// maintains:
/// (1) A set of input/output examples that are the specification for f.
/// (2) A set of terms that have been enumerated for enumerators (d_ecache). This
/// can be updated via calls to notifyEnumeration.
pub struct SygusUnifIo {
    base: SygusUnif_data,
    /// The synthesis conjecture
    d_parent: Weak<SynthConjecture>,
    /// the function-to-synthesize
    d_candidate: RefCell<Node>,
    /// Whether we will try to construct solution on the next call to
    /// constructSolution. This flag is set to true when we successfully
    /// register a new value for an enumerator.
    d_check_sol: Cell<bool>,
    /// The number of values we have enumerated for all enumerators.
    d_cond_count: Cell<u32>,
    /// The solution for the function of this class, if one has been found
    d_solution: RefCell<Node>,
    /// the term size of the above solution
    d_sol_term_size: Cell<u32>,
    /// partial solutions
    ///
    /// Maps indices for I/O points to a list of solutions for that point, for each
    /// type. We may have more than one type for solutions, e.g. for grammar:
    ///   A -> ite( A, B, C ) | ...
    /// where terms of type B and C can both act as solutions.
    d_psolutions: RefCell<BTreeMap<usize, BTreeMap<TypeNode, HashSet<Node>>>>,
    /// This flag is set to true if the solution construction was
    /// non-deterministic with respect to failure/success.
    ///
    /// The solution construction for the string concatenation strategy is
    /// non-deterministic with respect to success/failure. That is, choosing
    /// a particular string may lead to being unsolvable in the recursive calls,
    /// whereas others may not. For example, if our pool of enumerated strings is:
    ///   { "A", x, "B" }
    /// and our I/O example is:
    ///   f( "AC" ) = "ACB"
    /// then choosing to consider a solution of the form ( "A" ++ _ ) leads
    /// to a recursive call where we are solving for f' in:
    ///   "A" ++ f'("AC") = "ACB"
    /// which is unsolvable since we cannot generate a term starting with "C"
    /// from the pool above. Whereas if we would have chosen ( x ++ _ ), this
    /// leads to a recursive call where we are solving for f' in:
    ///   "AC" ++ f'("AC") = "ACB"
    /// which can be closed with "B", giving us (x ++ "B") as a solution.
    d_sol_cons_nondet: Cell<bool>,
    /// Whether we are using information gain heuristic during solution
    /// construction.
    d_solConsUsingInfoGain: Cell<bool>,
    /// true and false nodes
    d_true: Node,
    d_false: Node,
    /// input of I/O examples
    d_examples: RefCell<Vec<Vec<Node>>>,
    /// output of I/O examples
    d_examples_out: RefCell<Vec<Node>>,
    /// maps enumerators to the information above
    d_ecache: RefCell<BTreeMap<Node, EnumCache>>,
    /// cache for the above function
    d_use_str_contains_eexc: RefCell<BTreeMap<Node, bool>>,
    /// cache for the above function, stores whether enumerators e are in
    /// a conditional context, e.g. used for enumerating the return values for
    /// leaves of ITE trees.
    d_use_str_contains_eexc_conditional: RefCell<BTreeMap<Node, bool>>,
    /// the unification context used within constructSolution
    d_context: RefCell<UnifContextIo>,
}

impl SygusUnifIo {
    pub fn new(env: &Rc<Env>, p: &Weak<SynthConjecture>) -> Self {
        let base = SygusUnif_data::new(env);
        let nm = base.base.nodeManager();
        SygusUnifIo {
            d_parent: p.clone(),
            d_candidate: RefCell::new(Node::null()),
            d_check_sol: Cell::new(false),
            d_cond_count: Cell::new(0),
            d_solution: RefCell::new(Node::null()),
            d_sol_term_size: Cell::new(0),
            d_psolutions: RefCell::new(BTreeMap::new()),
            d_sol_cons_nondet: Cell::new(false),
            d_solConsUsingInfoGain: Cell::new(false),
            d_true: nm.mkConst(&true),
            d_false: nm.mkConst(&false),
            d_examples: RefCell::new(Vec::new()),
            d_examples_out: RefCell::new(Vec::new()),
            d_ecache: RefCell::new(BTreeMap::new()),
            d_use_str_contains_eexc: RefCell::new(BTreeMap::new()),
            d_use_str_contains_eexc_conditional: RefCell::new(BTreeMap::new()),
            d_context: RefCell::new(UnifContextIo::new(&nm)),
            base,
        }
    }

    /// eikon: the information of enumerator e in the strategy of
    /// function-to-synthesize f, `d_strategy.at(f).getEnumInfo(e)`.
    fn getEnumInfo(&self, f: &Node, e: &Node) -> EnumInfo {
        let mut strategy = self.base.d_strategy.borrow_mut();
        let s = strategy.get_mut(f);
        Assert!(s.is_some());
        s.expect("a strategy for the function")
            .getEnumInfo(e)
            .clone()
    }

    /// Construct solution node
    ///
    /// This is called for the (single) function-to-synthesize during a call to
    /// constructSolution. If this returns a non-null node, then that term is a
    /// solution for the function-to-synthesize in the overall conjecture.
    fn constructSolutionNode(&self, lemmas: &mut Vec<Node>) -> Node {
        let c = self.d_candidate.borrow().clone();
        if !self.d_solution.borrow().isNull()
            && !self.base.base.options().borrow().quantifiers().sygusStream
        {
            // already has a solution
            return self.d_solution.borrow().clone();
        }
        // only check if an enumerator updated
        if self.d_check_sol.get() {
            self.d_check_sol.set(false);
            let mut newSolution = Node::null();
            self.d_solConsUsingInfoGain.set(false);
            // try multiple times if we have done multiple conditions, due to
            // non-determinism
            let mut i: u32 = 0;
            while i <= self.d_cond_count.get() {
                // initialize a call to construct solution
                self.initializeConstructSol();
                self.initializeConstructSolFor(&c);
                // call the virtual construct solution method
                let e = self
                    .base
                    .d_strategy
                    .borrow()
                    .get(&c)
                    .expect("a strategy for the function")
                    .getRootEnumerator();
                let vcc = self.constructSol(&c, &e, NodeRole::role_equal, 1, lemmas);
                // if we constructed the solution, and we either did not previously have
                // a solution, or the new solution is better (smaller).
                let solution_null = self.d_solution.borrow().isNull();
                if !vcc.isNull()
                    && (solution_null
                        || (!solution_null && getSygusTermSize(&vcc) < self.d_sol_term_size.get()))
                {
                    *self.d_solution.borrow_mut() = vcc.clone();
                    newSolution = vcc.clone();
                    self.d_sol_term_size.set(getSygusTermSize(&vcc));
                    // We've determined its feasible, now, enable information gain and
                    // retry. We do this since information gain comes with an overhead,
                    // and we want testing feasibility to be fast.
                    if !self.d_solConsUsingInfoGain.get() {
                        // we permanently enable information gain and minimality now
                        self.d_solConsUsingInfoGain.set(true);
                        self.base.d_enableMinimality.set(true);
                        i = 0;
                    }
                } else if !self.d_sol_cons_nondet.get() {
                    break;
                }
                i += 1;
            }
            if !newSolution.isNull() {
                return newSolution;
            }
        }
        Node::null()
    }

    /// domain-specific enumerator exclusion techniques
    ///
    /// Returns true if the value v for e can be excluded based on a
    /// domain-specific exclusion technique like the ones below.
    ///
    /// results : the values of v under the input examples,
    /// exp : if this function returns true, then exp contains a (possibly
    /// generalize) explanation for why v can be excluded.
    fn getExplanationForEnumeratorExclude(
        &self,
        e: &Node,
        v: &Node,
        results: &[Node],
        exp: &mut Vec<Node>,
    ) -> bool {
        let nm = self.base.base.nodeManager();
        if self.useStrContainsEnumeratorExclude(e) {
            // This check whether the example evaluates to something that is larger than
            // the output for some input/output pair. If so, then this term is never
            // useful. We generalize its explanation below.

            // if the enumerator is in a conditional context, then we are stricter
            // about when to exclude
            let isConditional = *self
                .d_use_str_contains_eexc_conditional
                .borrow_mut()
                .entry(e.clone())
                .or_default();
            // check if all examples had longer length that the output
            Assert!(self.d_examples_out.borrow().len() == results.len());
            let mut cmp_indices: Vec<u32> = Vec::new();
            for (i, ri) in results.iter().enumerate() {
                // If the result is not constant, then it is worthless. It does not
                // impact whether the term is excluded.
                if ri.isConst() {
                    let exo = self.d_examples_out.borrow()[i].clone();
                    Assert!(exo.isConst());
                    let cont = nm.mkNode(Kind::STRING_CONTAINS, (&exo, ri));
                    let contr = self.base.base.rewrite(&cont);
                    if contr == self.d_false {
                        cmp_indices.push(i as u32);
                    } else if isConditional {
                        return false;
                    }
                }
            }
            if !cmp_indices.is_empty() {
                // we check invariance with respect to a negative contains test
                let mut ncset =
                    NegContainsSygusInvarianceTest::new(self.base.base.env().getRewriter());
                if isConditional {
                    ncset.setUniversal();
                }
                ncset.init(
                    e,
                    &self.d_examples.borrow(),
                    &self.d_examples_out.borrow(),
                    &cmp_indices,
                );
                // construct the generalized explanation
                self.base
                    .d_tds()
                    .getExplain()
                    .getExplanationFor(e, v, exp, &mut ncset, None);
                return true;
            }
        }
        false
    }

    /// returns true if we can exlude values of e based on negative str.contains
    ///
    /// Values v for e may be excluded if we realize that the value of v under the
    /// substitution for some input example will never be contained in some output
    /// example. For details on this technique, see NegContainsSygusInvarianceTest
    /// in sygus_invariance.h.
    ///
    /// This function depends on whether e is being used to enumerate values
    /// for any node that is conditional in the strategy graph. For example,
    /// nodes that are children of ITE strategy nodes are conditional. If any node
    /// is conditional, then this function returns false.
    fn useStrContainsEnumeratorExclude(&self, e: &Node) -> bool {
        let xbt = self.base.d_tds().sygusToBuiltinType(&e.getType(None));
        if xbt.isStringLike() {
            if let Some(&itx) = self.d_use_str_contains_eexc.borrow().get(e) {
                return itx;
            }
            self.d_use_str_contains_eexc
                .borrow_mut()
                .insert(e.clone(), true);
            let c = self.d_candidate.borrow().clone();
            let ei = self.getEnumInfo(&c, e);
            for sn in &ei.d_enum_slave {
                let eis = self.getEnumInfo(&c, sn);
                let er = eis.getRole();
                if er != EnumRole::enum_io && er != EnumRole::enum_concat_term {
                    self.d_use_str_contains_eexc
                        .borrow_mut()
                        .insert(e.clone(), false);
                    return false;
                }
                self.d_use_str_contains_eexc_conditional
                    .borrow_mut()
                    .insert(e.clone(), false);
                if eis.isConditional() {
                    self.d_use_str_contains_eexc_conditional
                        .borrow_mut()
                        .insert(e.clone(), true);
                }
            }
            return self.d_use_str_contains_eexc.borrow()[e];
        }
        false
    }
}

impl SygusUnif for SygusUnifIo {
    fn SygusUnif_data(&self) -> &SygusUnif_data {
        &self.base
    }

    /// initialize
    ///
    /// This initializes this class for solving PBE conjectures for
    /// function-to-synthesize f.
    ///
    /// We only initialize for one function f, since I/O specifications across
    /// multiple functions can be separated.
    fn initializeCandidate(
        &self,
        tds: &Rc<TermDbSygus>,
        f: &Node,
        enums: &mut Vec<Node>,
        strategy_lemmas: &mut BTreeMap<Node, Vec<Node>>,
    ) {
        *self.d_candidate.borrow_mut() = f.clone();
        // copy the examples from the parent
        let parent = self.d_parent.get();
        let ei = parent.getExampleInfer();
        self.d_examples.borrow_mut().clear();
        self.d_examples_out.borrow_mut().clear();
        // copy the examples
        if ei.hasExamples(f) {
            for i in 0..ei.getNumExamples(f) {
                let mut input: Vec<Node> = Vec::new();
                ei.getExample(f, i, &mut input);
                let output = ei.getExampleOut(f, i);
                self.d_examples.borrow_mut().push(input);
                self.d_examples_out.borrow_mut().push(output);
            }
        }
        self.d_ecache.borrow_mut().clear();
        SygusUnif_initializeCandidate(self, tds, f, enums, strategy_lemmas);
        // learn redundant operators based on the strategy
        let mut strategy = self.base.d_strategy.borrow_mut();
        let s = strategy.get_mut(f);
        Assert!(s.is_some());
        s.expect("a strategy for the function")
            .staticLearnRedundantOps(strategy_lemmas, None);
    }

    /// Notify enumeration
    fn notifyEnumeration(&self, e: &Node, v: &Node, lemmas: &mut Vec<Node>) {
        let c = self.d_candidate.borrow().clone();
        Assert!(!self.d_examples.borrow().is_empty());
        Assert!(self.d_examples.borrow().len() == self.d_examples_out.borrow().len());

        let ei = self.getEnumInfo(&c, e);
        // The explanation for why the current value should be excluded in future
        // iterations.
        let mut exp_exc = Node::null();

        let mut base_results: Vec<Node> = Vec::new();
        let xtn = e.getType(None);
        let tds = self.base.d_tds();
        let mut bv = tds.sygusToBuiltin(v, &xtn);
        bv = self.base.base.extendedRewrite(&bv, None);
        // compte the results (should be cached)
        let eec = self.d_parent.get().getExampleEvalCache(e);
        Assert!(eec.is_some());
        let eec = eec.expect("an example evaluation cache for the enumerator");
        // Evaluate, which should be cached (assuming we have performed example-based
        // symmetry breaking on bv). Moreover don't cache the result in the case it
        // is not there already, since we won't need this evaluation anywhere outside
        // of this class.
        eec.evaluateVec(&bv, &mut base_results, None);
        // get the results for each slave enumerator
        let mut srmap: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
        for xs in &ei.d_enum_slave {
            Assert!(!srmap.contains_key(xs));
            let eiv = self.getEnumInfo(&c, xs);
            let templ = eiv.d_template.clone();
            if !templ.isNull() {
                // Substitute and evaluate, notice that the template skeleton may
                // involve the sygus variables e.g. (>= x _) where x is a sygus
                // variable, hence we must compute the substituted template before
                // calling the evaluator.
                let targ = TNode::from(&eiv.d_template_arg);
                let tbv = TNode::from(&bv);
                let stempl = templ.substitute(&targ, &tbv, None);
                let mut sresults: Vec<Node> = Vec::new();
                eec.evaluateVec(&stempl, &mut sresults, None);
                srmap.insert(xs.clone(), sresults);
            } else {
                srmap.insert(xs.clone(), base_results.clone());
            }
        }

        // is it excluded for domain-specific reason?
        let mut exp_exc_vec: Vec<Node> = Vec::new();
        Assert!(tds.isEnumerator(e));
        let isPassive = tds.isPassiveEnumerator(e);
        if self.getExplanationForEnumeratorExclude(e, v, &base_results, &mut exp_exc_vec) {
            if isPassive {
                Assert!(!exp_exc_vec.is_empty());
                exp_exc = if exp_exc_vec.len() == 1 {
                    exp_exc_vec[0].clone()
                } else {
                    self.base.base.nodeManager().mkNode(Kind::AND, &exp_exc_vec)
                };
            }
        } else {
            // notify all slaves
            Assert!(!ei.d_enum_slave.is_empty());
            // explanation for why this value should be excluded
            for xs in &ei.d_enum_slave {
                let eiv = self.getEnumInfo(&c, xs);
                // evaluate all input/output examples
                let mut results: Vec<Node> = Vec::new();
                let mut cond_vals: BTreeMap<Node, bool> = BTreeMap::new();
                let itsr = srmap.get(xs);
                Assert!(itsr.is_some());
                let itsr = itsr.expect("the results of the slave");
                for (j, res) in itsr.iter().enumerate() {
                    // The value of this term for this example, or the truth value of
                    // the I/O pair if the role of this enumerator is enum_io.
                    let mut resb = Node::null();
                    if eiv.getRole() == EnumRole::enum_io {
                        let out = self.d_examples_out.borrow()[j].clone();
                        Assert!(out.isConst());
                        // If the result is not constant, then we assume that it does
                        // not satisfy the example. This is a safe underapproximation
                        // of the good behavior of the current term, that is, we only
                        // produce solutions whose values are fully evaluatable on all input
                        // points. Notice that terms may be used as leaves of decision
                        // trees that are fully evaluatable on points in that branch, but
                        // are not evaluatable on others, e.g. (head x) in the solution:
                        //   (ite ((_ is cons) x) (head x) 5)
                        resb = if res.isConst() && *res == out {
                            self.d_true.clone()
                        } else {
                            self.d_false.clone()
                        };
                    } else {
                        // We only set resb if it is constant, otherwise it remains null.
                        // This indicates its value cannot be determined.
                        if res.isConst() {
                            resb = res.clone();
                        }
                    }
                    cond_vals.insert(resb.clone(), true);
                    results.push(resb);
                }
                let mut keep = false;
                let mut ecache = self.d_ecache.borrow_mut();
                let ecv = ecache.entry(xs.clone()).or_default();
                if eiv.getRole() == EnumRole::enum_io {
                    // latter is the degenerate case of no examples
                    if cond_vals.contains_key(&self.d_true) || cond_vals.is_empty() {
                        // check subsumbed/subsuming
                        let mut subsume: Vec<Node> = Vec::new();
                        if !cond_vals.contains_key(&self.d_false) {
                            Assert!(cond_vals.len() == 1);
                            // it is the entire solution, we are done
                            if !ecv.isSolved() {
                                ecv.setSolved(v);
                                // it subsumes everything
                                ecv.d_term_trie.clear();
                                ecv.d_term_trie.addTerm(v, &results, true, &mut subsume);
                            }
                            keep = true;
                        } else {
                            let val = ecv.d_term_trie.addTerm(v, &results, true, &mut subsume);
                            if val == *v {
                                if !subsume.is_empty() {
                                    ecv.d_enum_subsume.extend(subsume.iter().cloned());
                                }
                                keep = true;
                            } else {
                                Assert!(subsume.is_empty());
                            }
                        }
                    }
                } else {
                    // must be unique up to examples
                    let val = ecv.d_term_trie.addCond(v, &results, true);
                    if val == *v {
                        keep = true;
                    }
                }
                if keep {
                    // notify to retry the build of solution
                    self.d_check_sol.set(true);
                    self.d_cond_count.set(self.d_cond_count.get() + 1);
                    ecv.addEnumValue(v, &results);
                }
            }
        }

        if isPassive {
            // exclude this value on subsequent iterations
            if exp_exc.isNull() {
                // if we did not already explain why this should be excluded, use default
                exp_exc = tds.getExplain().getExplanationForEquality_node(e, v, None);
            }
            exp_exc = exp_exc.negate();
            lemmas.push(exp_exc);
        }
    }

    /// Construct solution
    fn constructSolution(&self, sols: &mut Vec<Node>, lemmas: &mut Vec<Node>) -> bool {
        let sol = self.constructSolutionNode(lemmas);
        if !sol.isNull() {
            sols.push(sol);
            return true;
        }
        false
    }

    /// initialize construct solution
    fn initializeConstructSol(&self) {
        self.d_context.borrow_mut().initialize(self);
        self.d_sol_cons_nondet.set(false);
    }

    /// initialize construct solution for
    fn initializeConstructSolFor(&self, f: &Node) {
        Assert!(*self.d_candidate.borrow() == *f);
    }

    /// construct solution
    #[allow(clippy::only_used_in_recursion)]
    fn constructSol(
        &self,
        f: &Node,
        e: &Node,
        nrole: NodeRole,
        ind: i32,
        lemmas: &mut Vec<Node>,
    ) -> Node {
        Assert!(*self.d_candidate.borrow() == *f);
        let x = &self.d_context;
        let etn = e.getType(None);

        // enumerator type info (eikon: what is read of it)
        let (tinfo_concat_term, tinfo_has_snode) = {
            let mut strategy = self.base.d_strategy.borrow_mut();
            let tinfo = strategy
                .get_mut(f)
                .expect("a strategy for the function")
                .getEnumTypeInfo(&etn);
            (
                tinfo.d_enum.get(&EnumRole::enum_concat_term).cloned(),
                tinfo.d_snodes.contains_key(&nrole),
            )
        };

        // get the enumerator information
        let einfo = self.getEnumInfo(f, e);

        self.d_ecache.borrow_mut().entry(e.clone()).or_default();

        let retValMod = x.borrow().isReturnValueModified();

        let mut ret_dt = Node::null();
        let mut cached_ret_dt = Node::null();
        if nrole == NodeRole::role_equal {
            if !retValMod {
                let solved = {
                    let ecache = self.d_ecache.borrow();
                    let ec = &ecache[e];
                    if ec.isSolved() {
                        Some(ec.getSolved())
                    } else {
                        None
                    }
                };
                if let Some(solved) = solved {
                    // this type has a complete solution
                    ret_dt = solved;
                    Assert!(!ret_dt.isNull());
                } else {
                    // could be conditionally solved
                    let mut subsumed_by: Vec<Node> = Vec::new();
                    {
                        let xb = x.borrow();
                        self.d_ecache
                            .borrow_mut()
                            .get_mut(e)
                            .expect("the cache of the enumerator")
                            .d_term_trie
                            .getSubsumedBy(&xb.d_vals, true, &mut subsumed_by);
                    }
                    if !subsumed_by.is_empty() {
                        ret_dt = self.constructBestSolvedTerm(e, &subsumed_by);
                    }
                }
            }
            if ret_dt.isNull()
                && self
                    .base
                    .d_tds()
                    .sygusToBuiltinType(&e.getType(None))
                    .isStringLike()
            {
                // check if a current value that closes all examples
                // get the term enumerator for this type
                if let Some(et) = &tinfo_concat_term {
                    self.d_ecache.borrow_mut().entry(et.clone()).or_default();
                    // get the current examples
                    let mut ex_vals: Vec<Node> = Vec::new();
                    x.borrow()
                        .getCurrentStrings(self, &self.d_examples_out.borrow(), &mut ex_vals);
                    let mut str_solved: Vec<Node> = Vec::new();
                    {
                        let ecache = self.d_ecache.borrow();
                        Assert!(ecache[e].d_enum_vals.len() == ecache[e].d_enum_vals_res.len());
                        let ecachet = &ecache[et];
                        // test each example in the term enumerator for the type
                        let xb = x.borrow();
                        for (i, val) in ecachet.d_enum_vals.iter().enumerate() {
                            if xb.isStringSolved(self, &ex_vals, &ecachet.d_enum_vals_res[i]) {
                                str_solved.push(val.clone());
                            }
                        }
                    }
                    if !str_solved.is_empty() {
                        ret_dt = self.constructBestSolvedTerm(e, &str_solved);
                    }
                }
            }

            // maybe we can find one in the cache
            if ret_dt.isNull() && !retValMod {
                let mut firstTime = true;
                let mut intersection: HashSet<Node> = HashSet::default();
                {
                    let xb = x.borrow();
                    let mut psolutions = self.d_psolutions.borrow_mut();
                    for (i, xv) in xb.d_vals.iter().enumerate() {
                        if *xv.getConst::<bool>() {
                            let pit = psolutions.entry(i).or_default().get(&etn);
                            let Some(pit) = pit else {
                                // no cached solution
                                intersection.clear();
                                break;
                            };
                            if firstTime {
                                intersection = pit.clone();
                                firstTime = false;
                            } else {
                                let mut rm: Vec<Node> = Vec::new();
                                for a in &intersection {
                                    if !pit.contains(a) {
                                        rm.push(a.clone());
                                    }
                                }
                                for a in &rm {
                                    intersection.remove(a);
                                }
                                if intersection.is_empty() {
                                    break;
                                }
                            }
                        }
                    }
                }
                if !intersection.is_empty() {
                    if self.base.d_enableMinimality.get() {
                        // if we are enabling minimality, the minimal cached solution may
                        // still not be the best solution, thus we remember it and keep it if
                        // we don't construct a better one below
                        let intervec: Vec<Node> = intersection.iter().cloned().collect();
                        cached_ret_dt = self.base.getMinimalTerm(&intervec);
                    } else {
                        ret_dt = intersection
                            .iter()
                            .next()
                            .expect("a cached solution")
                            .clone();
                    }
                }
            }
        } else if nrole == NodeRole::role_string_prefix || nrole == NodeRole::role_string_suffix {
            // check if each return value is a prefix/suffix of all open examples
            if !retValMod || x.borrow().getCurrentRole() == nrole {
                let mut incr: BTreeMap<Node, Vec<usize>> = BTreeMap::new();
                let isPrefix = nrole == NodeRole::role_string_prefix;
                let mut total_inc: BTreeMap<Node, usize> = BTreeMap::new();
                let mut inc_strs: Vec<Node> = Vec::new();
                // make the value of the examples
                let mut ex_vals: Vec<Node> = Vec::new();
                x.borrow()
                    .getCurrentStrings(self, &self.d_examples_out.borrow(), &mut ex_vals);

                // check if there is a value for which is a prefix/suffix of all active
                // examples
                {
                    let ecache = self.d_ecache.borrow();
                    let ec = &ecache[e];
                    Assert!(ec.d_enum_vals.len() == ec.d_enum_vals_res.len());
                    let xb = x.borrow();
                    for (i, val_t) in ec.d_enum_vals.iter().enumerate() {
                        Assert!(!incr.contains_key(val_t));
                        Assert!(ec.d_enum_vals_res[i].len() == self.d_examples_out.borrow().len());
                        let mut tot: usize = 0;
                        let mut inc: Vec<usize> = Vec::new();
                        let exsuccess = xb.getStringIncrement(
                            self,
                            isPrefix,
                            &ex_vals,
                            &ec.d_enum_vals_res[i],
                            &mut inc,
                            &mut tot,
                        );
                        if exsuccess {
                            incr.insert(val_t.clone(), inc);
                            total_inc.insert(val_t.clone(), tot);
                            inc_strs.push(val_t.clone());
                        }
                    }
                }
                if !incr.is_empty() {
                    // solution construction for strings concatenation is non-deterministic
                    // with respect to failure/success.
                    self.d_sol_cons_nondet.set(true);
                    ret_dt = self.constructBestStringToConcat(&inc_strs, &total_inc, &incr);
                    Assert!(!ret_dt.isNull());
                    // update the context
                    let ret = x
                        .borrow_mut()
                        .updateStringPosition(incr.entry(ret_dt.clone()).or_default(), nrole);
                    AlwaysAssert!(ret == (*total_inc.entry(ret_dt.clone()).or_default() > 0));
                }
            }
        }

        if !ret_dt.isNull() || einfo.isTemplated() {
            Assert!(ret_dt.isNull() || CVC5_EQUAL!(ret_dt.getType(None), e.getType(None)));
            return ret_dt;
        }

        // we will try a single strategy
        if !tinfo_has_snode {
            return ret_dt;
        }

        // strategy info
        {
            let mut xb = x.borrow_mut();
            let visit = xb.d_visit_role.entry(e.clone()).or_default();
            if visit.contains_key(&nrole) {
                // already visited and context not changed (notice d_visit_role is cleared
                // when the context changes).
                return ret_dt;
            }
            visit.insert(nrole, true);
        }
        // eikon: the strategies of the strategy node, `itsn->second`, on a
        // short borrow.
        let snode = || {
            RefMut::map(self.base.d_strategy.borrow_mut(), |strategy| {
                &mut strategy
                    .get_mut(f)
                    .expect("a strategy for the function")
                    .getEnumTypeInfo(&etn)
                    .getStrategyNode(nrole)
                    .d_strats
            })
        };
        let nstrats = snode().len();
        // try a random strategy
        if nstrats > 1 {
            shuffle(&mut snode(), &*Random::getRandom());
        }
        // ITE always first if we have not yet solved
        // the reasoning is that splitting on conditions only subdivides the problem
        // and cannot be the source of failure, whereas the wrong choice for a
        // concatenation term may lead to failure
        if self.d_solution.borrow().isNull() {
            let mut d_strats = snode();
            for i in 0..d_strats.len() {
                if d_strats[i].d_this == StrategyType::strat_ITE {
                    // flip the two
                    d_strats.swap(i, 0);
                    break;
                }
            }
        }

        // iterate over the strategies
        let mut sindex: usize = 0;
        let mut did_recurse = false;
        while ret_dt.isNull() && !did_recurse && sindex < nstrats {
            let etis_s = snode()[sindex].clone();
            let valid = etis_s.isValid(&*x.borrow());
            if valid {
                let etis = etis_s;
                let strat = etis.d_this;
                let mut dt_children_cons: Vec<Node> = Vec::new();
                let mut success = true;
                // for ITE
                let mut split_cond_enum = Node::null();
                let mut split_cond_res_index: u32 = 0;
                let mut set_split_cond_res_index = false;

                for sc in 0..etis.d_cenum.len() {
                    let mut rec_c = Node::null();
                    let cenum = &etis.d_cenum[sc];

                    // update the context
                    let mut prev: Vec<Node> = Vec::new();
                    if strat == StrategyType::strat_ITE && sc > 0 {
                        let ecache = self.d_ecache.borrow();
                        let ecache_cond = &ecache[&split_cond_enum];
                        Assert!(set_split_cond_res_index);
                        Assert!(
                            (split_cond_res_index as usize) < ecache_cond.d_enum_vals_res.len()
                        );
                        let mut xb = x.borrow_mut();
                        prev = xb.d_vals.clone();
                        xb.updateContext(
                            &ecache_cond.d_enum_vals_res[split_cond_res_index as usize],
                            sc == 1,
                        );
                        // return value of above call may be false in corner cases where we
                        // must choose a non-separating condition to traverse to another
                        // strategy node
                    }

                    // recurse
                    if strat == StrategyType::strat_ITE && sc == 0 {
                        let ce = cenum.0.clone();
                        self.d_ecache.borrow_mut().entry(ce.clone()).or_default();
                        // get the conditionals in the current context : they must be
                        // distinguishable
                        let mut possible_cond: BTreeMap<i32, Vec<Node>> = BTreeMap::new();
                        self.d_ecache.borrow()[&ce].d_term_trie.getLeaves(
                            &x.borrow().d_vals,
                            true,
                            &mut possible_cond,
                        );

                        if let Some(itpc) = possible_cond.get(&0) {
                            if rec_c.isNull() {
                                rec_c = self.constructBestConditional(&ce, itpc);
                                Assert!(!rec_c.isNull());
                            }
                        } else {
                            // if the branch types are different, it could still make a
                            // difference to recurse, for instance see issue #4790. We do this
                            // if either branch is a different type from the current type.
                            let branchType1 = etis.d_cenum[1].0.getType(None);
                            let branchType2 = etis.d_cenum[2].0.getType(None);
                            let childTypesEqual = branchType1 == etn && branchType2 == etn;
                            if !childTypesEqual {
                                let enum_vals = self.d_ecache.borrow()[&ce].d_enum_vals.clone();
                                if !enum_vals.is_empty() {
                                    // take arbitrary
                                    rec_c = self.constructBestConditional(&ce, &enum_vals);
                                }
                            }
                        }
                        if !rec_c.isNull() {
                            let ecache = self.d_ecache.borrow();
                            let ecache_child = &ecache[&ce];
                            let idx = ecache_child.d_enum_val_to_index.get(&rec_c);
                            Assert!(idx.is_some());
                            split_cond_res_index = idx.copied().unwrap_or(0);
                            set_split_cond_res_index = true;
                            split_cond_enum = ce.clone();
                            Assert!(
                                (split_cond_res_index as usize)
                                    < ecache_child.d_enum_vals_res.len()
                            );
                        }
                    } else {
                        did_recurse = true;
                        rec_c = self.constructSol(f, &cenum.0, cenum.1, ind + 2, lemmas);
                    }

                    // undo update the context
                    if strat == StrategyType::strat_ITE && sc > 0 {
                        x.borrow_mut().d_vals = prev;
                    }
                    if !rec_c.isNull() {
                        dt_children_cons.push(rec_c);
                    } else {
                        success = false;
                        break;
                    }
                }
                if success {
                    Assert!(dt_children_cons.len() == etis.d_sol_templ_args.len());
                    // ret_dt = nodeManager()->mkNode( APPLY_CONSTRUCTOR,
                    // dt_children );
                    ret_dt = etis.d_sol_templ.clone();
                    ret_dt =
                        ret_dt.substitute_iter(&etis.d_sol_templ_args, &dt_children_cons, None);
                }
            }
            // increment
            sindex += 1;
        }

        // if there was a cached solution, process it now
        if !cached_ret_dt.isNull() && cached_ret_dt != ret_dt {
            if ret_dt.isNull() {
                // take the cached one if it is the only one
                ret_dt = cached_ret_dt;
            } else if self.base.d_enableMinimality.get() {
                AssertEqual!(ret_dt.getType(None), cached_ret_dt.getType(None));
                // take the cached one if it is smaller
                let retDts: Vec<Node> = vec![cached_ret_dt, ret_dt];
                ret_dt = self.base.getMinimalTerm(&retDts);
            }
        }
        Assert!(ret_dt.isNull() || CVC5_EQUAL!(ret_dt.getType(None), e.getType(None)));
        // remember the solution
        if nrole == NodeRole::role_equal && !retValMod && !ret_dt.isNull() {
            let xb = x.borrow();
            let mut psolutions = self.d_psolutions.borrow_mut();
            for (i, xv) in xb.d_vals.iter().enumerate() {
                if *xv.getConst::<bool>() {
                    psolutions
                        .entry(i)
                        .or_default()
                        .entry(etn.clone())
                        .or_default()
                        .insert(ret_dt.clone());
                }
            }
        }

        ret_dt
    }

    /// construct best conditional
    ///
    /// This returns the condition in conds that maximizes information gain with
    /// respect to the current active points in d_context. For example, see
    /// Alur et al. TACAS 2017 for an example of information gain.
    fn constructBestConditional(&self, ce: &Node, conds: &[Node]) -> Node {
        if !self.d_solConsUsingInfoGain.get() {
            return SygusUnif_constructBestConditional(self, ce, conds);
        }
        let x = self.d_context.borrow();
        // use information gain heuristic
        // set of indices that are active in this branch, i.e. x.d_vals[i] is true
        // map (j,t,s) -> n, such that the j^th condition in the vector conds
        // evaluates to t (typically true/false) on n active I/O pairs with output s.
        let mut eval: BTreeMap<u32, BTreeMap<Node, BTreeMap<Node, u32>>> = BTreeMap::new();
        // map (j,t) -> m, such that the j^th condition in the vector conds
        // evaluates to t (typically true/false) for m active I/O pairs.
        let mut evalCount: BTreeMap<u32, BTreeMap<Node, u32>> = BTreeMap::new();
        let nconds = conds.len() as u32;
        let mut ecache_map = self.d_ecache.borrow_mut();
        let ecache = ecache_map.entry(ce.clone()).or_default();
        // Get the index of conds[j] in the enumerator cache, this is to look up
        // its evaluation on each point.
        let mut eindex: Vec<u32> = Vec::new();
        for cj in conds {
            eindex.push(*ecache.d_enum_val_to_index.entry(cj.clone()).or_default());
        }
        let mut activePoints: u32 = 0;
        for (i, xv) in x.d_vals.iter().enumerate() {
            if *xv.getConst::<bool>() {
                activePoints += 1;
                let eo = self.d_examples_out.borrow()[i].clone();
                for j in 0..nconds {
                    let resn = &ecache.d_enum_vals_res[eindex[j as usize] as usize][i];
                    Assert!(resn.isConst());
                    *eval
                        .entry(j)
                        .or_default()
                        .entry(resn.clone())
                        .or_default()
                        .entry(eo.clone())
                        .or_default() += 1;
                    *evalCount
                        .entry(j)
                        .or_default()
                        .entry(resn.clone())
                        .or_default() += 1;
                }
            }
        }
        AlwaysAssert!(activePoints > 0);
        // find the condition that leads to the lowest entropy
        // initially set minEntropy to > 1.0.
        let mut minEntropy: f64 = 2.0;
        let mut bestIndex: u32 = 0;
        let mut numEqual: i32 = 1;
        for j in 0..nconds {
            // To compute the entropy for a condition C, for pair of terms (s, t), let
            //   prob(t) be the probability C evaluates to t on an active point,
            //   prob(s|t) be the probability that an active point on which C
            //     evaluates to t has output s.
            // Then, the entropy of C is:
            //   sum{t}. prob(t)*( sum{s}. -prob(s|t)*log2(prob(s|t)) )
            // where notice this is always between 0 and 1.
            let mut entropySum: f64 = 0.0;
            for (ej_first, ej_second) in eval.entry(j).or_default().iter() {
                let ecount = *evalCount
                    .entry(j)
                    .or_default()
                    .entry(ej_first.clone())
                    .or_default();
                if ecount > 0 {
                    let probBranch = f64::from(ecount) / f64::from(activePoints);
                    for &eej_second in ej_second.values() {
                        if eej_second > 0 {
                            let probVal = f64::from(eej_second) / f64::from(ecount);
                            let factor = -probVal * probVal.log2();
                            entropySum += probBranch * factor;
                        }
                    }
                }
            }
            // either less, or equal and coin flip passes
            let mut doSet = false;
            if entropySum == minEntropy {
                numEqual += 1;
                if Random::getRandom().pickWithProb(1.0 / f64::from(numEqual)) {
                    doSet = true;
                }
            } else if entropySum < minEntropy {
                doSet = true;
                numEqual = 1;
            }
            if doSet {
                minEntropy = entropySum;
                bestIndex = j;
            }
        }

        Assert!(!conds.is_empty());
        conds[bestIndex as usize].clone()
    }
}
