//! Port of src/theory/strings/solver_state.{h,cpp}.
//!
//! The solver state of the theory of strings.
//!
//! SolverState derives from TheoryState, so it holds that class's members
//! (`base`) and implements its trait (docs/porting.md, "Inheritance and
//! virtual methods"). Its maps are behind `RefCell`s, as the methods take
//! `&self`; the equivalence class information is shared (`Rc`), as cvc5 hands
//! out pointers to it, and so is the pending conflict, which is copied in and
//! out as in cvc5. The model constructor, which cvc5 points to, is a `Weak`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::options::TheoryOfMode;
use crate::smt::env::Env;
use crate::theory::inference_id::InferenceId;
use crate::theory::strings::eqc_info::EqcInfo;
use crate::theory::strings::infer_info::InferInfo;
use crate::theory::strings::model_cons::ModelCons;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory_model::TheoryModel;
use crate::theory::theory_state::{TheoryState, TheoryState_data};
use crate::theory::valuation::Valuation;
use crate::{Assert, Kind, Rational};

type NodeList = CDList<Node>;

/// Solver state for strings.
///
/// The purpose of this class is track and provide query functions for the
/// state of the assertions for the theory of strings. This includes:
/// (1) Equality queries via the equality engine,
/// (2) Whether the set of assertions is in conflict.
/// (3) Equivalence class information as in the class above.
pub struct SolverState {
    pub(crate) base: TheoryState_data,
    /// Common constants
    d_zero: Node,
    d_false: Node,
    /// The (SAT-context-dependent) list of disequalities that have been
    /// asserted to the equality engine above.
    d_eeDisequalities: NodeList,
    /// The pending conflict if one exists
    d_pendingConflictSet: CDO<bool>,
    /// The pending conflict, valid if the above flag is true
    d_pendingConflict: RefCell<InferInfo>,
    /// Map from representatives to their equivalence class information
    d_eqcInfo: RefCell<BTreeMap<Node, Rc<EqcInfo>>>,
    /// The model constructor
    d_modelCons: RefCell<Option<Weak<dyn ModelCons>>>,
}

impl SolverState {
    pub fn new(env: &Rc<Env>, v: &Valuation) -> Self {
        let base = TheoryState_data::new(env, v);
        let context = base.base.context();
        let nm = base.base.nodeManager();
        Self {
            d_zero: nm.mkConstInt(&Rational::from(0)),
            d_false: nm.mkConst(&false),
            d_eeDisequalities: CDList::new(&context, None, None),
            d_pendingConflictSet: CDO::new(&context, Some(&false)),
            d_pendingConflict: RefCell::new(InferInfo::new(InferenceId::UNKNOWN)),
            d_eqcInfo: RefCell::new(BTreeMap::new()),
            d_modelCons: RefCell::new(None),
            base,
        }
    }

    //-------------------------------------- disequality information
    /// Get the list of disequalities that are currently asserted to the
    /// equality engine.
    pub fn getDisequalityList(&self) -> &CDList<Node> {
        &self.d_eeDisequalities
    }

    /// notify the state that disequality (not (= t1 t2)) holds in the current
    /// context. This will be included in the return of the above method.
    pub fn addDisequality(&self, t1: &TNode, t2: &TNode) {
        self.d_eeDisequalities.push_back(&t1.eqNode(t2));
    }
    //-------------------------------------- end disequality information

    /// Get the above information for equivalence class eqc. If doMake is
    /// true, we construct a new information class if one does not exist. The
    /// term eqc should currently be a representative of the equality engine
    /// of this class.
    pub fn getOrMakeEqcInfo(&self, eqc: &Node, doMake: Option<bool>) -> Option<Rc<EqcInfo>> {
        if let Some(ei) = self.d_eqcInfo.borrow().get(eqc) {
            return Some(ei.clone());
        }
        if doMake.unwrap_or(true) {
            let ei = Rc::new(EqcInfo::new(&self.base.base.context()));
            self.d_eqcInfo.borrow_mut().insert(eqc.clone(), ei.clone());
            return Some(ei);
        }
        None
    }

    /// Get pointer to the model object of the Valuation object
    pub fn getModel(&self) -> Option<Rc<dyn TheoryModel>> {
        self.base.d_valuation.getModel()
    }

    /// get length with explanation
    ///
    /// If possible, this returns an arithmetic term that exists in the current
    /// context that is equal to the length of te, or otherwise returns the
    /// length of t. This is typically the length term of the equivalence class
    /// of t.
    ///
    /// It adds to exp literals that hold in the current context that
    /// explain why that term is equal to the length of t. For example, if
    /// we have assertions:
    ///   len( x ) = 5 ^ z = x ^ x = y,
    /// then getLengthExp( z, exp, y ) returns len( x ) and adds { y = x } to
    /// exp. On the other hand, getLengthExp( z, exp, x ) returns len( x ) and
    /// adds nothing to exp.
    ///
    /// @param t The representative
    /// @param exp The explanation vector to add to
    /// @param te The explain target term
    /// @param minExp Whether we attempt to return the length of te directly
    pub fn getLengthExp(
        &self,
        t: &Node,
        exp: &mut Vec<Node>,
        te: &Node,
        minExp: Option<bool>,
    ) -> Node {
        Assert!(self.areEqual(&TNode::from(t), &TNode::from(te)));
        let nm = self.base.base.nodeManager();
        // if we are minimizing explanations
        if minExp.unwrap_or(true) {
            let mut lt = nm.mkNode(Kind::STRING_LENGTH, te);
            lt = self.base.base.rewrite(&lt);
            if self.hasTerm(&TNode::from(&lt)) {
                // use own length if it exists, leads to shorter explanation
                return lt;
            }
        }
        let ei = self.getOrMakeEqcInfo(t, Some(false));
        let mut lengthTerm = match &ei {
            Some(ei) => ei.d_lengthTerm.get().clone(),
            None => Node::null(),
        };
        if lengthTerm.isNull() {
            // typically shouldn't be necessary
            lengthTerm = te.clone();
        } else {
            lengthTerm = Node::from(&lengthTerm[0]);
        }
        if *te != lengthTerm {
            exp.push(te.eqNode(&lengthTerm));
        }
        self.base
            .base
            .rewrite(&nm.mkNode(Kind::STRING_LENGTH, &lengthTerm))
    }

    /// shorthand for getLengthExp(t, exp, t, minExp)
    pub fn getLength(&self, t: &Node, exp: &mut Vec<Node>, minExp: Option<bool>) -> Node {
        self.getLengthExp(t, exp, t, minExp)
    }

    /// explain non-empty
    ///
    /// This returns an explanation of why string-like term is non-empty in
    /// the current context, if such an explanation exists. Otherwise, this
    /// returns the null node.
    ///
    /// Note that an explanation is a (conjunction of) literals that currently
    /// hold in the equality engine.
    pub fn explainNonEmpty(&self, s: &Node) -> Node {
        Assert!(s.getType(None).isStringLike());
        let emp = Word::mkEmptyWord(&s.getType(None));
        if self.areDisequal(&TNode::from(s), &TNode::from(&emp)) {
            return s.eqNode(&emp).negate();
        }
        let nm = self.base.base.nodeManager();
        let mut sLen = nm.mkNode(Kind::STRING_LENGTH, s);
        sLen = self.base.base.rewrite(&sLen);
        if self.areDisequal(&TNode::from(&sLen), &TNode::from(&self.d_zero)) {
            return sLen.eqNode(&self.d_zero).negate();
        }
        Node::null()
    }

    /// Is equal empty word? Returns true if s is equal to the empty word (of
    /// its type). If this method returns true, it updates emps to be that
    /// word. This is an optimization so that the relevant empty word does not
    /// need to be constructed to check if s is equal to the empty word.
    pub fn isEqualEmptyWord(&self, s: &Node, emps: &mut Node) -> bool {
        let sr = self.getRepresentative(&TNode::from(s));
        if sr.isConst() && Word::getLength(&sr) == 0 {
            *emps = Node::from(&sr);
            return true;
        }
        false
    }

    //------------------------------------------ conflicts
    /// set pending merge conflict
    ///
    /// This is called when conf is a conjunction of literals
    /// that hold in the current context that are unsatisfiable. It is set as
    /// the "pending conflict" to be processed as a conflict lemma on the
    /// output channel of this class. It is not sent out immediately since it
    /// may require explanation from the equality engine, and may be called at
    /// any time, e.g. during a merge operation, when the equality engine is
    /// not in a state to provide explanations.
    pub fn setPendingMergeConflict(&self, conf: &Node, id: InferenceId, rev: Option<bool>) {
        if *self.d_pendingConflictSet.get() {
            // already set conflict
            return;
        }
        let mut iiPrefixConf = InferInfo::new(id);
        // remember whether this was a prefix/suffix, which is used when
        // looking if the explanation can be minimized
        iiPrefixConf.d_idRev = rev.unwrap_or(false);
        iiPrefixConf.d_conc = self.d_false.clone();
        utils::flattenOp(Kind::AND, conf, &mut iiPrefixConf.d_premises);
        self.setPendingConflict(&iiPrefixConf);
    }

    /// Set pending conflict, infer info version. Called when we are in
    /// conflict based on the inference ii. This generalizes the above method.
    pub fn setPendingConflict(&self, ii: &InferInfo) {
        if !*self.d_pendingConflictSet.get() {
            *self.d_pendingConflict.borrow_mut() = ii.clone();
            self.d_pendingConflictSet.set(&true);
        }
    }

    /// return true if we have a pending conflict
    pub fn hasPendingConflict(&self) -> bool {
        *self.d_pendingConflictSet.get()
    }

    /// get the pending conflict, or null if none exist
    pub fn getPendingConflict(&self, ii: &mut InferInfo) -> bool {
        if *self.d_pendingConflictSet.get() {
            *ii = self.d_pendingConflict.borrow().clone();
            return true;
        }
        false
    }
    //------------------------------------------ end conflicts

    /// Entailment check
    ///
    /// This calls entailmentCheck on the Valuation object of theory of
    /// strings.
    pub fn entailmentCheck(&self, mode: TheoryOfMode, lit: &TNode) -> (bool, Node) {
        self.base.d_valuation.entailmentCheck(mode, lit)
    }

    //------------------------------ for model construction
    /// Separate by length
    ///
    /// Separate the string representatives in argument n into a partition
    /// cols whose collections have equal length. The i^th vector in cols has
    /// length lts[i] for all elements in col. These vectors are furthmore
    /// separated by string-like type.
    pub fn separateByLengthTyped(
        &self,
        n: &[Node],
        cols: &mut BTreeMap<TypeNode, Vec<Vec<Node>>>,
        lts: &mut BTreeMap<TypeNode, Vec<Node>>,
    ) {
        // group terms by types
        let mut tvecs: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
        for eqc in n {
            tvecs
                .entry(eqc.getType(None))
                .or_default()
                .push(eqc.clone());
        }
        // separate for each type
        for (tn, v) in &tvecs {
            self.separateByLength(
                v,
                cols.entry(tn.clone()).or_default(),
                lts.entry(tn.clone()).or_default(),
            );
        }
    }

    /// Same as separateByLengthTyped, but with a fixed type
    pub fn separateByLength(&self, n: &[Node], cols: &mut Vec<Vec<Node>>, lts: &mut Vec<Node>) {
        let ee = self.base.ee();
        let mut leqc_counter: u32 = 0;
        // map (length, type) to an equivalence class identifier
        let mut eqc_to_leqc: BTreeMap<Node, u32> = BTreeMap::new();
        // backwards map
        let mut leqc_to_eqc: BTreeMap<u32, Node> = BTreeMap::new();
        // Collection of eqc for each identifier. Notice that some identifiers
        // may not have an associated length in the mappings above, if the
        // length of an equivalence class is unknown.
        let mut eqc_to_strings: BTreeMap<u32, Vec<Node>> = BTreeMap::new();
        for eqc in n {
            Assert!(ee.getRepresentative(&TNode::from(eqc)) == TNode::from(eqc));
            let ei = self.getOrMakeEqcInfo(eqc, Some(false));
            let lt = match &ei {
                Some(ei) => ei.d_lengthTerm.get().clone(),
                None => Node::null(),
            };
            if !lt.isNull() {
                let r = Node::from(&ee.getRepresentative(&TNode::from(&lt)));
                if !eqc_to_leqc.contains_key(&r) {
                    eqc_to_leqc.insert(r.clone(), leqc_counter);
                    leqc_to_eqc.insert(leqc_counter, r.clone());
                    leqc_counter += 1;
                }
                eqc_to_strings
                    .entry(eqc_to_leqc[&r])
                    .or_default()
                    .push(eqc.clone());
            } else {
                eqc_to_strings
                    .entry(leqc_counter)
                    .or_default()
                    .push(eqc.clone());
                leqc_counter += 1;
            }
        }
        for (p, strs) in &eqc_to_strings {
            Assert!(!strs.is_empty());
            cols.push(strs.clone());
            lts.push(leqc_to_eqc.entry(*p).or_default().clone());
        }
    }

    /// Set the model constructor
    pub fn setModelConstructor(&self, mc: &Rc<dyn ModelCons>) {
        *self.d_modelCons.borrow_mut() = Some(Rc::downgrade(mc));
    }

    /// Get the model constructor
    pub fn getModelConstructor(&self) -> Option<Rc<dyn ModelCons>> {
        self.d_modelCons.borrow().as_ref().map(Pointer::get)
    }
}

impl TheoryState for SolverState {
    fn TheoryState_data(&self) -> &TheoryState_data {
        &self.base
    }
}
