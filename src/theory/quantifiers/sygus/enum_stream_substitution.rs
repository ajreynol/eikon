//! Port of src/theory/quantifiers/sygus/enum_stream_substitution.{h,cpp}.
//!
//! Class for streaming concrete values (through substitutions) from
//! enumerated abstract ones.
//!
//! eikon: `EnumStreamConcrete` implements the trait `EnumValGenerator`, whose
//! methods take `&self`, so it keeps its `EnumStreamSubstitution` and its
//! current term in `RefCell`s; the two utilities it is made of take
//! `&mut self`. It does not hold the base `EnvObj` of `EnumValGenerator`,
//! which it does not use. The nested classes `PermutationState` and `CombinationState`
//! are defined beside the classes that hold them. The term database, which
//! these classes do not own, is a `Weak` (docs/porting.md, "Mutual
//! references"). Where cvc5 indexes a map with `operator[]`, which inserts a
//! default value, eikon does the same. Positions in lists are `usize`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::options::datatypes_options::SygusRewriterMode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::sygus::enum_val_generator::EnumValGenerator;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::util::hash::HashSet;

/// Streamer of different values according to variable permutations
///
/// Generates a new value (modulo rewriting) when queried in which its
/// variables are permuted (see EnumStreamSubstitution for more details).
pub struct EnumStreamPermutation {
    base: EnvObj,
    /// sygus term database of current quantifiers engine
    d_tds: Weak<TermDbSygus>,
    /// maps subclass ids to subset of d_vars with that subclass id
    d_var_classes: BTreeMap<u32, Vec<Node>>,
    /// maps variables to subfield types with constructors for
    /// the that variable, which are themselves associated with the respective
    /// constructors
    d_var_tn_cons: BTreeMap<Node, BTreeMap<TypeNode, Node>>,
    /// whether first query
    d_first: bool,
    /// value to which we are generating permutations
    d_value: Node,
    /// generated permutations (modulo rewriting)
    d_perm_values: HashSet<Node>,
    /// permutation state of each variable subclass
    d_perm_state_class: Vec<PermutationState>,
    /// current variable subclass being permuted
    d_curr_ind: usize,
}

impl EnumStreamPermutation {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tds: Rc::downgrade(tds),
            d_var_classes: BTreeMap::new(),
            d_var_tn_cons: BTreeMap::new(),
            d_first: true,
            d_value: Node::null(),
            d_perm_values: HashSet::default(),
            d_perm_state_class: Vec::new(),
            d_curr_ind: 0,
        }
    }

    /// resets utility
    ///
    /// for each subset of the variables in value (according to their
    /// subclasses_classes), a permutation utility is initialized
    pub fn reset(&mut self, value: &Node) {
        // clean state
        self.d_var_classes.clear();
        self.d_var_tn_cons.clear();
        self.d_first = true;
        self.d_perm_state_class.clear();
        self.d_perm_values.clear();
        self.d_value = value.clone();
        // get variables in value's type
        let tn = value.getType(None);
        let var_list = tn.getDType().getSygusVarList();
        let nm = self.base.nodeManager();
        // get subfield types in value's type
        let ti = self.d_tds.get().getTypeInfo(&tn);
        let mut sf_types: Vec<TypeNode> = Vec::new();
        ti.getSubfieldTypes(&mut sf_types);
        // associate variables with constructors in all subfield types
        let mut cons_var: BTreeMap<Node, Node> = BTreeMap::new();
        for v in &var_list {
            let v = Node::from(v);
            // collect constructors for variable in all subfield types
            for stn in &sf_types {
                let dt = stn.getDType();
                for i in 0..dt.getNumConstructors() {
                    let dti = dt.index(i);
                    if dti.getNumArgs() == 0 && dti.getSygusOp() == v {
                        let cons = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &[dti.getConstructor()]);
                        self.d_var_tn_cons
                            .entry(v.clone())
                            .or_default()
                            .insert(stn.clone(), cons.clone());
                        cons_var.insert(cons, v.clone());
                    }
                }
            }
        }
        // collect variables occurring in value
        let mut vars: Vec<Node> = Vec::new();
        let mut visited: HashSet<Node> = HashSet::default();
        self.collectVars(value, &mut vars, &mut visited);
        // partition permutation variables
        self.d_curr_ind = 0;
        let mut seen_vars: HashSet<Node> = HashSet::default();
        for v_cons in &vars {
            Assert!(cons_var.contains_key(v_cons));
            let var = cons_var.entry(v_cons.clone()).or_default().clone();
            if seen_vars.insert(var.clone()) {
                // do not add repeated vars
                self.d_var_classes
                    .entry(ti.getSubclassForVar(&var))
                    .or_default()
                    .push(var);
            }
        }
        for vs in self.d_var_classes.values() {
            self.d_perm_state_class.push(PermutationState::new(vs));
        }
    }

    /// computes next permutation, if any, of value
    ///
    /// a "next" permutation is determined by having at least one new
    /// permutation in one of the variable subclasses in the value.
    ///
    /// For example, if the variables of value (OP x1 x2 x3 x4) are partioned
    /// into {{x1, x4}, {x2, x3}} then the sequence of getNext() is
    ///
    /// (OP x4 x2 x3 x1)
    /// (OP x1 x3 x2 x4)
    /// (OP x4 x3 x2 x1)
    ///
    /// Moreover, new values are only considered if they are unique modulo
    /// rewriting. If for example OP were "+", then no next value would exist,
    /// while if OP were "-" the only next value would be: (- x4 x2 x3 x1)
    ///
    /// Since the same variable can occur in different subfield types (and
    /// therefore their datatype equivalents would have different types) a map
    /// from variables to sets of constructors (see var_cons) is used to build
    /// substitutions in a proper way when generating different combinations.
    pub fn getNext(&mut self) -> Node {
        let tds = self.d_tds.get();
        // initial value
        if self.d_first {
            self.d_first = false;
            let bultin_value = tds.sygusToBuiltin(&self.d_value, &self.d_value.getType(None));
            self.d_perm_values.insert(tds.rewriteNode(&bultin_value));
            return self.d_value.clone();
        }
        let n_classes = self.d_perm_state_class.len();
        let mut perm_value;
        loop {
            let mut new_perm = false;
            while !new_perm && self.d_curr_ind < n_classes {
                if self.d_perm_state_class[self.d_curr_ind].getNextPermutation() {
                    new_perm = true;
                    self.d_curr_ind = 0;
                } else {
                    self.d_perm_state_class[self.d_curr_ind].reset();
                    self.d_curr_ind += 1;
                }
            }
            // no new permutation
            if !new_perm {
                return Node::null();
            }
            // building substitution
            let mut domain_sub: Vec<Node> = Vec::new();
            let mut range_sub: Vec<Node> = Vec::new();
            for psc in &self.d_perm_state_class {
                let mut raw_sub: Vec<Node> = Vec::new();
                psc.getLastPerm(&mut raw_sub);
                // retrieve variables for substitution domain
                let domain_sub_class = psc.getVars();
                Assert!(domain_sub_class.len() == raw_sub.len());
                // build proper substitution based on variables types and
                // constructors
                for (dv, rv) in domain_sub_class.iter().zip(&raw_sub) {
                    let tn_cons = self.d_var_tn_cons.entry(dv.clone()).or_default().clone();
                    for (ptn, pcons) in &tn_cons {
                        // get constructor of type p.first from variable being permuted
                        domain_sub.push(pcons.clone());
                        // get constructor of type p.first from variable to be permuted for
                        range_sub.push(
                            self.d_var_tn_cons
                                .entry(rv.clone())
                                .or_default()
                                .entry(ptn.clone())
                                .or_default()
                                .clone(),
                        );
                    }
                }
            }
            perm_value = self.d_value.substitute_iter(&domain_sub, &range_sub, None);
            let mut bultin_perm_value = tds.sygusToBuiltin(&perm_value, &perm_value.getType(None));
            if self.base.options().borrow().datatypes().sygusRewriter != SygusRewriterMode::NONE {
                bultin_perm_value = tds.rewriteNode(&bultin_perm_value);
            }
            // if permuted value is equivalent modulo rewriting to a previous
            // one, look for another
            if self.d_perm_values.insert(bultin_perm_value) {
                break;
            }
        }
        perm_value
    }

    /// retrieve variables in class with given id
    pub fn getVarsClass(&self, id: u32) -> &Vec<Node> {
        Assert!(self.d_var_classes.contains_key(&id));
        &self.d_var_classes[&id]
    }

    /// retrieve number of variables being permuted from subclass with given id
    pub fn getVarClassSize(&self, id: u32) -> usize {
        match self.d_var_classes.get(&id) {
            None => 0,
            Some(it) => it.len(),
        }
    }

    /// retrieves variables occurring in value
    fn collectVars(&self, n: &Node, vars: &mut Vec<Node>, visited: &mut HashSet<Node>) {
        if visited.contains(n) {
            return;
        }
        visited.insert(n.clone());
        if n.getNumChildren() > 0 {
            for ni in n {
                self.collectVars(&Node::from(ni), vars, visited);
            }
            return;
        }
        if self
            .d_tds
            .get()
            .sygusToBuiltin(n, &n.getType(None))
            .getKind()
            == Kind::BOUND_VARIABLE
            && !vars.contains(n)
        {
            vars.push(n.clone());
        }
    }
}

/// Utility for stepwise application of Heap's algorithm for permutation
///
/// see https://en.wikipedia.org/wiki/Heap%27s_algorithm
struct PermutationState {
    /// variables being permuted
    d_vars: Vec<Node>,
    /// last computed permutation of variables
    d_last_perm: Vec<usize>,
    /// auxiliary position list for generating permutations
    d_seq: Vec<usize>,
    /// current index being permuted
    d_curr_ind: usize,
}

impl PermutationState {
    fn new(vars: &[Node]) -> Self {
        Self {
            d_vars: vars.to_vec(),
            d_curr_ind: 0,
            d_seq: vec![0; vars.len()],
            // initialize variable indices
            d_last_perm: (0..vars.len()).collect(),
        }
    }

    /// computes next permutation, i.e. execute one step of Heap's algorithm
    ///
    /// returns true if one exists, false otherwise
    ///
    /// when a new permutation is generated the the new variable arrangement
    /// is stored in d_last_perm (in terms of d_vars' indices)
    fn getNextPermutation(&mut self) -> bool {
        // exhausted permutations
        if self.d_curr_ind == self.d_vars.len() {
            return false;
        }
        if self.d_seq[self.d_curr_ind] >= self.d_curr_ind {
            self.d_seq[self.d_curr_ind] = 0;
            self.d_curr_ind += 1;
            return self.getNextPermutation();
        }
        if self.d_curr_ind.is_multiple_of(2) {
            // swap with first element
            self.d_last_perm.swap(0, self.d_curr_ind);
        } else {
            // swap with element in index in sequence of current index
            self.d_last_perm
                .swap(self.d_seq[self.d_curr_ind], self.d_curr_ind);
        }
        self.d_seq[self.d_curr_ind] += 1;
        self.d_curr_ind = 0;
        true
    }

    /// resets permutation state to initial variable ordering
    fn reset(&mut self) {
        self.d_curr_ind = 0;
        self.d_seq.fill(0);
        for (i, p) in self.d_last_perm.iter_mut().enumerate() {
            *p = i;
        }
    }

    /// retrieves last variable permutation
    ///
    /// vars is populated with the new variable arrangement
    fn getLastPerm(&self, vars: &mut Vec<Node>) {
        for &i in &self.d_last_perm {
            vars.push(self.d_vars[i].clone());
        }
    }

    /// retrieve variables being permuted
    fn getVars(&self) -> &Vec<Node> {
        &self.d_vars
    }
}

/// Streamer of concrete values for enumerator
///
/// When a given enumerator is "variable agnostic", only values in which
/// variables are ordered are chosen for it (see
/// TermDbSygus::registerEnumerator). If such values are seen as "abstract",
/// in the sense that each represent a set of values, this class can be used
/// to stream all the concrete values that correspond to them.
///
/// For example a variable agnostic enumerator that contains three variables,
/// x1, x2, x3, in which x1 < x2 < x3, for which an "abstract" value (OP x1
/// x2) is derived, will lead to the stream of "concrete" values
///
/// (OP x1 x2)
/// (OP x1 x3)
/// (OP x2 x3)
///
/// (OP x2 x1)
/// (OP x3 x1)
/// (OP x3 x2)
///
/// in which for each permutation of the variables in the abstract value ([x1,
/// x2] and [x2, x1] in the above) we generate all the substitutions through
/// ordered combinations of the variables of the enumerator ([x1, x2], [x1,
/// x3], and [x2, x3] in the above).
///
/// Moreover the permutations are generated modulo rewriting, s.t. if two
/// permutations are equivalent, only one is used.
///
/// It should be noted that the variables of a variable agnostic enumerator
/// are kept in independent "subclasses" (see TermDbSygus::getSubclassForVar).
/// Therefore when streaming concrete values, permutations and combinations
/// are generated by the product of the permutations and combinations of each
/// class.
pub struct EnumStreamSubstitution {
    base: EnvObj,
    /// sygus term database of current quantifiers engine
    d_tds: Weak<TermDbSygus>,
    /// type this utility has been initialized for
    d_tn: TypeNode,
    /// current value
    d_value: Node,
    /// maps subclass ids to d_tn's variables with that subclass id
    d_var_classes: BTreeMap<u32, Vec<Node>>,
    /// maps variables to subfield types with constructors for
    /// the that variable, which are themselves associated with the respective
    /// constructors
    d_var_tn_cons: BTreeMap<Node, BTreeMap<TypeNode, Node>>,
    /// last value generated after a combination
    ///
    /// If getNext() has been called, this is the return value of the most
    /// recent call to getNext(). Otherwise, this value is null.
    d_last: Node,
    /// generated combinations
    d_comb_values: HashSet<Node>,
    /// permutation utility
    d_stream_permutations: EnumStreamPermutation,
    /// combination state for each variable subclass
    d_comb_state_class: Vec<CombinationState>,
    /// current class being combined
    d_curr_ind: usize,
}

impl EnumStreamSubstitution {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tds: Rc::downgrade(tds),
            d_tn: TypeNode::null(),
            d_value: Node::null(),
            d_var_classes: BTreeMap::new(),
            d_var_tn_cons: BTreeMap::new(),
            d_last: Node::null(),
            d_comb_values: HashSet::default(),
            d_stream_permutations: EnumStreamPermutation::new(env, tds),
            d_comb_state_class: Vec::new(),
            d_curr_ind: 0,
        }
    }

    /// initializes utility
    ///
    /// the combinations are generated from a initial set of variables (for
    /// now all variables in given type).
    pub fn initialize(&mut self, tn: &TypeNode) {
        self.d_tn = tn.clone();
        // get variables in value's type
        let var_list = tn.getDType().getSygusVarList();
        // get subfield types in value's type
        let nm = self.base.nodeManager();
        let ti = self.d_tds.get().getTypeInfo(tn);
        let mut sf_types: Vec<TypeNode> = Vec::new();
        ti.getSubfieldTypes(&mut sf_types);
        // associate variables with constructors in all subfield types
        for v in &var_list {
            let v = Node::from(v);
            // collect constructors for variable in all subfield types
            for stn in &sf_types {
                let dt = stn.getDType();
                for i in 0..dt.getNumConstructors() {
                    let dti = dt.index(i);
                    if dti.getNumArgs() == 0 && dti.getSygusOp() == v {
                        self.d_var_tn_cons.entry(v.clone()).or_default().insert(
                            stn.clone(),
                            nm.mkNode(Kind::APPLY_CONSTRUCTOR, &[dti.getConstructor()]),
                        );
                    }
                }
            }
        }
        // split initial variables into classes
        for v in &var_list {
            let v = Node::from(v);
            Assert!(ti.getSubclassForVar(&v) > 0);
            self.d_var_classes
                .entry(ti.getSubclassForVar(&v))
                .or_default()
                .push(v);
        }
    }

    /// resets value for which substitutions will be generated through
    /// combinations
    ///
    /// For each variable subclass in this utility, a subset is chosen with as
    /// many variables as in the same variable subclass of value's variables.
    ///
    /// The combinations are performed modulo subclasses. For each subclass of
    /// the given variables, a combination utility is initialized.
    ///
    /// For example, if the initial variable set is partioned into
    ///
    /// {1 -> {x1, x4}, 2 -> {x2, x3, x6}, 3 -> {x5}}
    ///
    /// and value's variables into
    ///
    /// {1 -> {x1, x4}, 2 -> {x2}, 3 -> {}}
    ///
    /// then the combination utilities are initialized such that for class 1
    /// all ordered subsets with two variables are chosen; for class 2 all
    /// ordered subsets with one variable; and for class 3 no combination can
    /// be chosen.
    pub fn resetValue(&mut self, value: &Node) {
        self.d_last = Node::null();
        self.d_value = value.clone();
        // reset permutation util
        self.d_stream_permutations.reset(value);
        // reset combination utils
        self.d_curr_ind = 0;
        self.d_comb_state_class.clear();
        for (&id, vs) in &self.d_var_classes {
            // ignore classes without variables being permuted
            let perm_var_class_sz = self.d_stream_permutations.getVarClassSize(id);
            if perm_var_class_sz == 0 {
                continue;
            }
            self.d_comb_state_class.push(CombinationState::new(
                vs.len(),
                perm_var_class_sz,
                id,
                vs,
            ));
        }
    }

    /// computes next combination, if any, of value
    ///
    /// a "next" combination is determined by having at least one new
    /// combination in one of the variable subclasses in the initial set of
    /// variables. If no new combination exists, the cycle restarts with a new
    /// base value generated by EnumStreamPermutation::getNext() (see above).
    ///
    /// This layered approach (of deriving all combinations for each
    /// permutation) allows to consider only ordered combinations to generate
    /// all possible variations of the base value. See the example in
    /// EnumStreamSubstitution for further details.
    pub fn getNext(&mut self) -> Node {
        let n_classes = self.d_comb_state_class.len();
        // intial case
        if self.d_last.isNull() {
            self.d_last = self.d_stream_permutations.getNext();
        } else {
            let mut new_comb = false;
            while !new_comb && self.d_curr_ind < n_classes {
                if self.d_comb_state_class[self.d_curr_ind].getNextCombination() {
                    new_comb = true;
                    self.d_curr_ind = 0;
                } else {
                    self.d_comb_state_class[self.d_curr_ind].reset();
                    self.d_curr_ind += 1;
                }
            }
            // no new combination
            if !new_comb {
                self.d_last = self.d_stream_permutations.getNext();
                // exhausted permutations
                if self.d_last.isNull() {
                    return Node::null();
                }
                // reset combination classes for next permutation
                self.d_curr_ind = 0;
                for c in &mut self.d_comb_state_class {
                    c.reset();
                }
            }
        }
        // building substitution
        let mut domain_sub: Vec<Node> = Vec::new();
        let mut range_sub: Vec<Node> = Vec::new();
        for csc in &self.d_comb_state_class {
            let mut raw_sub: Vec<Node> = Vec::new();
            csc.getLastComb(&mut raw_sub);
            // retrieve variables for substitution domain
            let domain_sub_class = self.d_stream_permutations.getVarsClass(csc.getSubclassId());
            Assert!(domain_sub_class.len() == raw_sub.len());
            // build proper substitution based on variables types and
            // constructors
            for (dv, rv) in domain_sub_class.iter().zip(&raw_sub) {
                let tn_cons = self.d_var_tn_cons.entry(dv.clone()).or_default().clone();
                for (ptn, pcons) in &tn_cons {
                    // get constructor of type p.first from variable being permuted
                    domain_sub.push(pcons.clone());
                    // get constructor of type p.first from variable to be permuted for
                    range_sub.push(
                        self.d_var_tn_cons
                            .entry(rv.clone())
                            .or_default()
                            .entry(ptn.clone())
                            .or_default()
                            .clone(),
                    );
                }
            }
        }
        let comb_value = self.d_last.substitute_iter(&domain_sub, &range_sub, None);
        // the new combination value should be fresh, modulo rewriting, by
        // construction (unless it's equiv to a constant, e.g. true / false)
        let tds = self.d_tds.get();
        let mut builtin_comb_value = tds.sygusToBuiltin(&comb_value, &comb_value.getType(None));
        if self.base.options().borrow().datatypes().sygusRewriter != SygusRewriterMode::NONE {
            builtin_comb_value = tds.rewriteNode(&builtin_comb_value);
        }
        if !builtin_comb_value.isConst() && !self.d_comb_values.insert(builtin_comb_value) {
            return Node::null();
        }
        comb_value
    }
}

/// Utility for stepwise generation of ordered subsets of size k from n
/// variables
struct CombinationState {
    /// subclass id of variables being combined
    d_subclass_id: u32,
    /// number of variables
    d_n: usize,
    /// size of subset
    d_k: usize,
    /// last combination state
    d_last_comb: Vec<usize>,
    /// variables from which combination is extracted
    d_vars: Vec<Node>,
}

impl CombinationState {
    fn new(n: usize, k: usize, subclass_id: u32, vars: &[Node]) -> Self {
        Assert!(!vars.is_empty());
        Assert!(k <= n);
        Self {
            d_n: n,
            d_k: k,
            d_last_comb: (0..k).collect(),
            d_vars: vars.to_vec(),
            d_subclass_id: subclass_id,
        }
    }

    /// computes next combination
    ///
    /// returns true if one exists, false otherwise
    fn getNextCombination(&mut self) -> bool {
        // find what to increment
        let mut new_comb = false;
        for i in (0..self.d_k).rev() {
            if self.d_last_comb[i] < self.d_n - self.d_k + i {
                let mut j = self.d_last_comb[i] + 1;
                let mut i = i;
                while i < self.d_k {
                    self.d_last_comb[i] = j;
                    i += 1;
                    j += 1;
                }
                new_comb = true;
                break;
            }
        }
        new_comb
    }

    /// resets combination state to first k variables in vars
    fn reset(&mut self) {
        for (i, c) in self.d_last_comb.iter_mut().enumerate() {
            *c = i;
        }
    }

    /// retrieves last variable combination
    ///
    /// variables in new combination are stored in argument vars
    fn getLastComb(&self, vars: &mut Vec<Node>) {
        for &i in &self.d_last_comb {
            vars.push(self.d_vars[i].clone());
        }
    }

    /// retrieve subclass id
    fn getSubclassId(&self) -> u32 {
        self.d_subclass_id
    }
}

/// An enumerated value generator based on the above class. This is
/// SynthConjecture's interface to using the above utility.
pub struct EnumStreamConcrete {
    /// stream substitution utility
    d_ess: RefCell<EnumStreamSubstitution>,
    /// the current term generated by this class
    d_currTerm: RefCell<Node>,
}

impl EnumStreamConcrete {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        Self {
            d_ess: RefCell::new(EnumStreamSubstitution::new(env, tds)),
            d_currTerm: RefCell::new(Node::null()),
        }
    }
}

impl EnumValGenerator for EnumStreamConcrete {
    /// initialize this class with enumerator e
    fn initialize(&self, e: &Node) {
        self.d_ess.borrow_mut().initialize(&e.getType(None));
    }
    /// get that value v was enumerated
    fn addValue(&self, v: &Node) {
        let mut ess = self.d_ess.borrow_mut();
        ess.resetValue(v);
        *self.d_currTerm.borrow_mut() = ess.getNext();
    }
    /// increment
    fn increment(&self) -> bool {
        let n = self.d_ess.borrow_mut().getNext();
        *self.d_currTerm.borrow_mut() = n;
        !self.d_currTerm.borrow().isNull()
    }
    /// get the current value enumerated by this class
    fn getCurrent(&self) -> Node {
        self.d_currTerm.borrow().clone()
    }
}
