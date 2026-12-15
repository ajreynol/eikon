//! Port of src/theory/quantifiers/sygus/type_info.{h,cpp}.
//!
//! Sygus type info data structure.
//!
//! eikon: the term database owns each type's information in an `Rc`, which
//! `initialize` may be lent again through the database (a type is a subfield
//! type of itself when its grammar is recursive), so the members are in
//! `Cell`s and `RefCell`s and the methods take `&self`. `std::map` is a
//! `BTreeMap`. Left out, as nothing reaches them (docs/cvc5-changes.md, "Code
//! that nothing reaches"): `getMinTypeDepth`, which nothing calls, and the
//! cache `d_sel_weight`, which nothing reads or writes. The `Trace`
//! statements, and `getExpandedDefinitionForm`, which `initialize` calls only
//! to trace, are not ported.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

use crate::expr::metakind::MetaKind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::datatypes::sygus_datatype_utils::SygusVarNumAttribute;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::sygus::type_node_id_trie::TypeNodeIdTrie;
use crate::{AlwaysAssert, Assert, DebugUnhandled, Kind, NodeManager};

/// This data structure stores statically computed information regarding a
/// sygus datatype type.
///
/// To use an instance of this class x, call x.initialize(tn); where tn is a
/// sygus datatype type. Then, most of the query methods on x can be called.
/// As an exception, the variable subclass queries require that additionally
/// x.initializeVarSubclasses() is called.
pub struct SygusTypeInfo {
    /// The sygus type that this class is for
    d_this: RefCell<TypeNode>,
    /// The builtin type that this sygus type encodes
    d_btype: RefCell<TypeNode>,
    /// The variable list of the sygus type
    d_var_list: RefCell<Vec<Node>>,
    /// Maps constructor indices to the (builtin) Kind that they encode, if
    /// any.
    d_arg_kind: RefCell<BTreeMap<u32, Kind>>,
    /// Reverse of the above map
    d_kinds: RefCell<BTreeMap<Kind, u32>>,
    /// Whether this sygus type has a constructors whose sygus operator is ITE,
    /// or is a lambda whose body is ITE.
    d_hasIte: Cell<bool>,
    /// Whether this sygus type has a constructor whose sygus operator is a
    /// Boolean connective.
    d_hasBoolConnective: Cell<bool>,
    /// Maps constructor indices to the constant that they encode, if any.
    d_arg_const: RefCell<BTreeMap<u32, Node>>,
    /// Reverse of the above map
    d_consts: RefCell<BTreeMap<Node, u32>>,
    /// Maps constructor indices to the operator they encode.
    d_arg_ops: RefCell<BTreeMap<u32, Node>>,
    /// Reverse of the above map
    d_ops: RefCell<BTreeMap<Node, u32>>,
    /// This maps the subfield datatype types T to the smallest size of a term
    /// of this sygus type that includes T as a subterm. For example, for type
    /// A with grammar:
    ///   A -> B+B | 0 | B-D
    ///   B -> C+C
    ///   ...
    /// we have that d_min_type_depth = { A -> 0, B -> 1, C -> 2, D -> 1 }.
    d_min_type_depth: RefCell<BTreeMap<TypeNode, u32>>,
    /// The minimimum size term of this type
    d_min_term_size: Cell<u32>,
    /// Maps constructors to the minimum size term that is an application of
    /// that constructor.
    d_min_cons_term_size: RefCell<BTreeMap<u32, u32>>,
    /// For each sygus type, the index of the "any constant" constructor, if it
    /// has one, or -1 otherwise.
    d_sym_cons_any_constant: Cell<i32>,
    /// Whether any subterm of this type contains a symbolic constructor. This
    /// corresponds to whether sygus repair techniques will ever have any
    /// effect for this type.
    d_has_subterm_sym_cons: Cell<bool>,
    /// Map from sygus types and bound variables to their type subclass id.
    /// Note type class identifiers are computed for each type of registered
    /// sygus enumerators, but not all sygus types. For details, see
    /// getSubclassIdForVar.
    d_var_subclass_id: RefCell<BTreeMap<Node, u32>>,
    /// the list of variables with given subclass
    d_var_subclass_list: RefCell<BTreeMap<u32, Vec<Node>>>,
    /// the index of each variable in the above list
    d_var_subclass_list_index: RefCell<BTreeMap<Node, u32>>,
}

impl Default for SygusTypeInfo {
    fn default() -> Self {
        Self::new()
    }
}

impl SygusTypeInfo {
    pub fn new() -> Self {
        Self {
            d_this: RefCell::default(),
            d_btype: RefCell::default(),
            d_var_list: RefCell::default(),
            d_arg_kind: RefCell::default(),
            d_kinds: RefCell::default(),
            d_hasIte: Cell::new(false),
            d_hasBoolConnective: Cell::new(false),
            d_arg_const: RefCell::default(),
            d_consts: RefCell::default(),
            d_arg_ops: RefCell::default(),
            d_ops: RefCell::default(),
            d_min_type_depth: RefCell::default(),
            d_min_term_size: Cell::new(0),
            d_min_cons_term_size: RefCell::default(),
            d_sym_cons_any_constant: Cell::new(-1),
            d_has_subterm_sym_cons: Cell::new(false),
            d_var_subclass_id: RefCell::default(),
            d_var_subclass_list: RefCell::default(),
            d_var_subclass_list_index: RefCell::default(),
        }
    }

    //-------------------------------------------- initialize
    /// initialize this information for sygus datatype type tn
    pub fn initialize(&self, tds: &TermDbSygus, tn: &TypeNode) {
        *self.d_this.borrow_mut() = tn.clone();
        Assert!(tn.isDatatype());
        let dt = tn.getDType();
        Assert!(dt.isSygus());
        let btn = dt.getSygusType();
        *self.d_btype.borrow_mut() = btn.clone();
        Assert!(!btn.isNull());
        // get the sygus variable list
        let var_list = dt.getSygusVarList();
        if !var_list.isNull() {
            for j in 0..var_list.getNumChildren() {
                let sv = Node::from(&var_list[j]);
                sv.setAttribute(SygusVarNumAttribute, j as u64);
                self.d_var_list.borrow_mut().push(sv);
            }
        } else {
            // no arguments to synthesis functions
            self.d_var_list.borrow_mut().clear();
        }

        // compute min term size information: this must be computed before
        // registering subfield types
        self.d_min_term_size.set(1);
        for i in 0..dt.getNumConstructors() {
            if dt.index(i).getNumArgs() == 0 {
                self.d_min_term_size.set(0);
            }
        }

        // register connected types
        for i in 0..dt.getNumConstructors() {
            let c = dt.index(i);
            for j in 0..c.getNumArgs() {
                let ctn = c.getArgType(j);
                if tds.registerSygusType(&ctn) {
                    let stic = tds.getTypeInfo(&ctn);
                    // carry type attributes
                    if stic.d_has_subterm_sym_cons.get() {
                        self.d_has_subterm_sym_cons.set(true);
                    }
                }
            }
        }
        // iterate over constructors
        for i in 0..dt.getNumConstructors() {
            let c = dt.index(i);
            let iu = i as u32;
            let sop = c.getSygusOp();
            Assert!(!sop.isNull());
            let mut builtinKind = Kind::UNDEFINED_KIND;
            if sop.getKind() == Kind::BUILTIN {
                builtinKind = NodeManager::operatorToKind(&sop);
            } else if sop.isConst() && c.getNumArgs() == 0 {
                self.d_consts.borrow_mut().insert(sop.clone(), iu);
                self.d_arg_const.borrow_mut().insert(iu, sop.clone());
            } else if sop.getKind() == Kind::LAMBDA {
                // do type checking
                Assert!(sop[0].getNumChildren() == c.getNumArgs());
                for j in 0..c.getNumArgs() {
                    let ct = c.getArgType(j);
                    let cbt = tds.sygusToBuiltinType(&ct);
                    let lat = sop[0][j].getType(None);
                    AlwaysAssert!(
                        cbt == lat,
                        "In sygus datatype {}, argument to a lambda constructor is not {}",
                        dt.getName(),
                        lat.toString()
                    );
                }
                // See if it is a builtin kind, possible if the operator is of
                // the form: lambda x1 ... xn. f( x1, ..., xn ) and f is not a
                // parameterized kind (e.g. APPLY_UF is a parameterized kind).
                if sop[1].getMetaKind() != MetaKind::PARAMETERIZED {
                    let nchild = sop[0].getNumChildren();
                    if nchild == sop[1].getNumChildren() {
                        builtinKind = sop[1].getKind();
                        for j in 0..nchild {
                            if sop[0][j] != sop[1][j] {
                                // arguments not in order
                                builtinKind = Kind::UNDEFINED_KIND;
                                break;
                            }
                        }
                    }
                }
            }
            if builtinKind != Kind::UNDEFINED_KIND {
                self.d_kinds.borrow_mut().insert(builtinKind, iu);
                self.d_arg_kind.borrow_mut().insert(iu, builtinKind);
            }
            // symbolic constructors
            if c.isSygusAnyConstant() {
                self.d_sym_cons_any_constant.set(i as i32);
                self.d_has_subterm_sym_cons.set(true);
            }
            self.d_ops.borrow_mut().insert(sop.clone(), iu);
            self.d_arg_ops.borrow_mut().insert(iu, sop.clone());
            // We must properly catch type errors in sygus grammars for
            // arguments of builtin operators. The challenge is that we easily
            // ask for expected argument types of builtin operators e.g. ADD.
            // Hence we use a call to mkGeneric below. This ensures that terms
            // that this constructor encodes are of the type specified in the
            // datatype. This will fail if e.g. bitvector-and is a constructor
            // of an integer grammar. Our (version 2) SyGuS parser ensures that
            // sygus constructors are built from well-typed terms, so the term
            // created by mkGeneric will also be well-typed here.
            let g = tds.mkGeneric_simple(&dt, i as i32, None);
            let gtn = g.getType(None);
            AlwaysAssert!(
                gtn == btn,
                "Sygus datatype {} encodes terms that are not of type {}\nDue to {} of type {}",
                dt.getName(),
                btn.toString(),
                g.toString(),
                gtn.toString()
            );
            let gk = g.getKind();
            if gk == Kind::ITE {
                // mark that this type has an ITE
                self.d_hasIte.set(true);
                if g.getType(None).isBoolean() {
                    self.d_hasBoolConnective.set(true);
                }
            } else if gk == Kind::AND
                || gk == Kind::OR
                || gk == Kind::IMPLIES
                || gk == Kind::XOR
                || (gk == Kind::EQUAL && g[0].getType(None).isBoolean())
            {
                self.d_hasBoolConnective.set(true);
            }
        }
        // compute minimum type depth information
        self.computeMinTypeDepthInternal(tn, 0);
        // compute minimum term size information
        self.d_min_term_size.set(1);
        for i in 0..dt.getNumConstructors() {
            let c = dt.index(i);
            let mut csize = 0;
            if c.getNumArgs() > 0 {
                csize = 1;
                for j in 0..c.getNumArgs() {
                    let ct = c.getArgType(j);
                    if ct == *tn {
                        csize += self.d_min_term_size.get();
                    } else if tds.isRegistered(&ct) {
                        let stic = tds.getTypeInfo(&ct);
                        csize += stic.getMinTermSize();
                    } else {
                        Assert!(!ct.isDatatype() || !ct.getDType().isSygus());
                    }
                }
            }
            self.d_min_cons_term_size
                .borrow_mut()
                .insert(i as u32, csize);
        }
    }

    /// Initialize the variable subclass information for this class. Must have
    /// called initialize(...) prior to calling this method.
    pub fn initializeVarSubclasses(&self) {
        let var_list = self.d_var_list.borrow().clone();
        if var_list.is_empty() {
            // no variables
            return;
        }
        if !self.d_var_subclass_id.borrow().is_empty() {
            // already computed
            return;
        }
        // compute variable subclasses
        let mut sf_types: Vec<TypeNode> = Vec::new();
        self.getSubfieldTypes(&mut sf_types);
        // maps variables to the list of subfield types they occur in
        let mut type_occurs: BTreeMap<Node, Vec<TypeNode>> = BTreeMap::new();
        for v in &var_list {
            type_occurs.entry(v.clone()).or_default().clear();
        }
        // for each type of subfield type of this enumerator
        for stn in &sf_types {
            Assert!(stn.isDatatype());
            let dt = stn.getDType();
            for j in 0..dt.getNumConstructors() {
                let sopn = dt.index(j).getSygusOp();
                Assert!(!sopn.isNull());
                if let Some(occ) = type_occurs.get_mut(&sopn) {
                    // if it is a variable, store that it occurs in stn
                    occ.push(stn.clone());
                }
            }
        }
        let mut tnit = TypeNodeIdTrie::default();
        for (v, types) in &type_occurs {
            tnit.add(v, types);
        }
        // 0 is reserved for "no type class id"
        let mut typeIdCount = 1;
        tnit.assignIds(&mut self.d_var_subclass_id.borrow_mut(), &mut typeIdCount);
        // assign the list and reverse map to index
        let ids = self.d_var_subclass_id.borrow();
        let mut lists = self.d_var_subclass_list.borrow_mut();
        let mut index = self.d_var_subclass_list_index.borrow_mut();
        for v in type_occurs.keys() {
            let sc = ids[v];
            let list = lists.entry(sc).or_default();
            index.insert(v.clone(), list.len() as u32);
            list.push(v.clone());
        }
    }
    //-------------------------------------------- end initialize

    /// Get the builtin type that this sygus type encodes
    pub fn getBuiltinType(&self) -> TypeNode {
        self.d_btype.borrow().clone()
    }

    /// Get the variable list (formal argument list) for the sygus type
    pub fn getVarList(&self) -> std::cell::Ref<'_, Vec<Node>> {
        self.d_var_list.borrow()
    }

    /// computes the map d_min_type_depth
    fn computeMinTypeDepthInternal(&self, tn: &TypeNode, type_depth: u32) {
        if let Some(d) = self.d_min_type_depth.borrow().get(tn)
            && type_depth >= *d
        {
            // no new information
            return;
        }
        if !tn.isDatatype() {
            // do not recurse to non-datatype types
            return;
        }
        let dt = tn.getDType();
        if !dt.isSygus() {
            // do not recurse to non-sygus datatype types
            return;
        }
        self.d_min_type_depth
            .borrow_mut()
            .insert(tn.clone(), type_depth);
        // compute for connected types
        for i in 0..dt.getNumConstructors() {
            let c = dt.index(i);
            for j in 0..c.getNumArgs() {
                let at = c.getArgType(j);
                self.computeMinTypeDepthInternal(&at, type_depth + 1);
            }
        }
    }

    /// Get the minimum size for a term of this sygus type
    pub fn getMinTermSize(&self) -> u32 {
        self.d_min_term_size.get()
    }

    /// Get the minimum size for a term that is an application of a
    /// constructor of this type.
    pub fn getMinConsTermSize(&self, cindex: u32) -> u32 {
        if let Some(s) = self.d_min_cons_term_size.borrow().get(&cindex) {
            return *s;
        }
        DebugUnhandled!();
        0
    }

    /// get subfield types
    ///
    /// This adds all "subfield types" of tn to sf_types. A type tnc is a
    /// subfield type of tn if there exists a selector chain S1( ... Sn( x )...)
    /// that has type tnc, where x has type tn. In other words, tnc is the type
    /// of some subfield of terms of type tn, at any depth.
    pub fn getSubfieldTypes(&self, sf_types: &mut Vec<TypeNode>) {
        sf_types.extend(self.d_min_type_depth.borrow().keys().cloned());
    }

    /// Return the index of the constructor of this sygus type that encodes
    /// application of the builtin Kind k, or -1 if one does not exist.
    pub fn getKindConsNum(&self, k: Kind) -> i32 {
        match self.d_kinds.borrow().get(&k) {
            Some(i) => *i as i32,
            None => -1,
        }
    }

    /// Return the index of the constructor of this sygus type that encodes
    /// constant c, or -1 if one does not exist.
    pub fn getConstConsNum(&self, n: &Node) -> i32 {
        match self.d_consts.borrow().get(n) {
            Some(i) => *i as i32,
            None => -1,
        }
    }

    /// Return the index of the constructor of this sygus type whose builtin
    /// operator is n, or -1 if one does not exist.
    pub fn getOpConsNum(&self, n: &Node) -> i32 {
        match self.d_ops.borrow().get(n) {
            Some(i) => *i as i32,
            None => -1,
        }
    }

    /// Is there a constructor that encodes application of builtin Kind k?
    pub fn hasKind(&self, k: Kind) -> bool {
        self.getKindConsNum(k) != -1
    }

    /// Returns true if this sygus type has a constructor whose sygus operator
    /// is ITE, or is a lambda whose body is ITE.
    pub fn hasIte(&self) -> bool {
        self.d_hasIte.get()
    }

    /// Returns true if this sygus type has a constructor whose sygus operator
    /// is a Boolean connective.
    pub fn hasBoolConnective(&self) -> bool {
        self.d_hasBoolConnective.get()
    }

    /// Is there a constructor that encodes constant c?
    pub fn hasConst(&self, n: &Node) -> bool {
        self.getConstConsNum(n) != -1
    }

    /// Is there a constructor whose builtin operator is n?
    pub fn hasOp(&self, n: &Node) -> bool {
        self.getOpConsNum(n) != -1
    }

    /// Get the builtin operator of the i^th constructor of this sygus type
    pub fn getConsNumOp(&self, i: u32) -> Node {
        self.d_arg_ops.borrow().get(&i).cloned().unwrap_or_default()
    }

    /// Get the construct for the i^th constructor of this sygus type. If the
    /// i^th constructor does not encode a builtin constant, this method
    /// returns the null node.
    pub fn getConsNumConst(&self, i: u32) -> Node {
        self.d_arg_const
            .borrow()
            .get(&i)
            .cloned()
            .unwrap_or_default()
    }

    /// Get the builtin kind for the i^th constructor of this sygus type. If
    /// the i^th constructor does not encode an application of a builtin kind,
    /// this method returns UNDEFINED_KIND.
    pub fn getConsNumKind(&self, i: u32) -> Kind {
        self.d_arg_kind
            .borrow()
            .get(&i)
            .copied()
            .unwrap_or(Kind::UNDEFINED_KIND)
    }

    /// Returns true if the i^th constructor encodes application of a builtin
    /// Kind.
    pub fn isKindArg(&self, i: u32) -> bool {
        self.getConsNumKind(i) != Kind::UNDEFINED_KIND
    }

    /// Returns true if the i^th constructor encodes a builtin constant.
    pub fn isConstArg(&self, i: u32) -> bool {
        self.d_arg_const.borrow().contains_key(&i)
    }

    /// Get the index of the "any constant" constructor of type tn if it has
    /// one, or returns -1 otherwise.
    pub fn getAnyConstantConsNum(&self) -> i32 {
        self.d_sym_cons_any_constant.get()
    }

    /// has subterm symbolic constructor
    ///
    /// Returns true if any subterm of type tn can be a symbolic constructor.
    pub fn hasSubtermSymbolicCons(&self) -> bool {
        self.d_has_subterm_sym_cons.get()
    }

    //--------------------------------- variable subclasses
    /// Get subclass id for variable
    ///
    /// This returns the "subclass" identifier for variable v in sygus
    /// type tn. A subclass identifier groups variables based on the sygus
    /// types they occur in:
    ///   A -> A + B | C + C | x | y | z | w | u
    ///   B -> y | z
    ///   C -> u
    /// The variables in this grammar can be grouped according to the sygus
    /// types they appear in:
    ///   { x,w } occur in A
    ///   { y,z } occur in A,B
    ///   { u } occurs in A,C
    /// We say that e.g. x, w are in the same subclass.
    ///
    /// If this method returns 0, then v is not a variable in sygus type tn.
    /// Otherwise, this method returns a positive value n, such that
    /// getSubclassIdForVar[v1] = getSubclassIdForVar[v2] iff v1 and v2 are in
    /// the same subclass.
    ///
    /// The type tn should be the type of an enumerator registered to this
    /// database, where notice that we do not compute this information for the
    /// subfield types of the enumerator.
    pub fn getSubclassForVar(&self, n: &Node) -> u32 {
        if let Some(sc) = self.d_var_subclass_id.borrow().get(n) {
            return *sc;
        }
        DebugUnhandled!();
        0
    }

    /// Get the number of variable in the subclass with identifier sc for type
    /// tn.
    pub fn getNumSubclassVars(&self, sc: u32) -> u32 {
        if let Some(l) = self.d_var_subclass_list.borrow().get(&sc) {
            return l.len() as u32;
        }
        DebugUnhandled!();
        0
    }

    /// Get the i^th variable in the subclass with identifier sc for type tn
    pub fn getVarSubclassIndex(&self, sc: u32, i: u32) -> Node {
        match self.d_var_subclass_list.borrow().get(&sc) {
            Some(l) if (i as usize) < l.len() => l[i as usize].clone(),
            _ => {
                DebugUnhandled!();
                Node::null()
            }
        }
    }

    /// Get the a variable's index in its subclass list. This method returns
    /// true iff variable v has been assigned a subclass in tn. It updates
    /// index to be v's index iff the method returns true.
    pub fn getIndexInSubclassForVar(&self, v: &Node, index: &mut u32) -> bool {
        match self.d_var_subclass_list_index.borrow().get(v) {
            Some(i) => {
                *index = *i;
                true
            }
            None => false,
        }
    }

    /// Are the variable subclasses a trivial partition (each variable subclass
    /// has a single variable)?
    pub fn isSubclassVarTrivial(&self) -> bool {
        self.d_var_subclass_list
            .borrow()
            .values()
            .all(|l| l.len() <= 1)
    }
    //--------------------------------- end variable subclasses
}
