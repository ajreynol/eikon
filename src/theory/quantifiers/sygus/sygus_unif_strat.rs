//! Port of src/theory/quantifiers/sygus/sygus_unif_strat.{h,cpp}.
//!
//! sygus_unif_strat
//!
//! eikon: `UnifContext` is an abstract class, so it is a trait (docs/porting.md,
//! "Inheritance and virtual methods"). A strategy node owns its strategies
//! through raw pointers that it deletes, and lends them to the unification
//! utilities, which shuffle a node's list; they are `Rc<EnumTypeInfoStrat>`s,
//! built before they are added and not changed after (docs/porting.md,
//! "Conventions decided by an agent"). The strategy keeps the sygus term
//! database by a `Weak` (docs/porting.md, "Mutual references"); it is set
//! by `initialize`. Its methods take `&mut self`: it calls no object that
//! could call it back. The overloads of `staticLearnRedundantOps` are
//! `staticLearnRedundantOps`, whose restrictions are optional (cvc5 makes
//! default ones when they are not given), and the recursive
//! `staticLearnRedundantOps_enum`. The `Trace` statements, and the code under
//! `TraceIsOn` (`debugPrint` and `indent`), are not ported.
//!
//! Left out: the local `cop_to_cindex` of `buildStrategyGraph`, which
//! nothing uses, and its local `op`, which only a trace prints
//! (cvc5-changes.md, "Code that nothing reaches").

use std::collections::BTreeMap;
use std::fmt;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::util::hash::HashSet;
use crate::{Assert, CVC5_EQUAL, Kind};

/// roles for enumerators
///
/// This indicates the role of an enumerator that is allocated by approaches
/// for synthesis-by-unification (see details below).
///   io : the enumerator should enumerate values that are overall solutions
///        for the function-to-synthesize,
///   ite_condition : the enumerator should enumerate values that are useful
///                   in ite conditions in the ITE strategy,
///   concat_term : the enumerator should enumerate values that are used as
///                 components of string concatenation solutions.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EnumRole {
    enum_invalid,
    enum_io,
    enum_ite_condition,
    enum_concat_term,
}

impl fmt::Display for EnumRole {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EnumRole::enum_invalid => write!(os, "INVALID"),
            EnumRole::enum_io => write!(os, "IO"),
            EnumRole::enum_ite_condition => write!(os, "CONDITION"),
            EnumRole::enum_concat_term => write!(os, "CTERM"),
        }
    }
}

/// roles for strategy nodes
///
/// This indicates the role of a strategy node, which is a subprocedure of
/// SygusUnif::constructSolution (see details below).
///   equal : the node constructed must be equal to the overall solution for
///           the function-to-synthesize,
///   string_prefix/suffix : the node constructed must be a prefix/suffix
///                          of the function-to-synthesize,
///   ite_condition : the node constructed must be a condition that makes some
///                   active input examples true and some input examples false.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NodeRole {
    role_invalid,
    role_equal,
    role_string_prefix,
    role_string_suffix,
    role_ite_condition,
}

impl fmt::Display for NodeRole {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NodeRole::role_equal => write!(os, "equal"),
            NodeRole::role_string_prefix => write!(os, "string_prefix"),
            NodeRole::role_string_suffix => write!(os, "string_suffix"),
            NodeRole::role_ite_condition => write!(os, "ite_condition"),
            NodeRole::role_invalid => write!(os, "role_{}", *self as u32),
        }
    }
}

/// enumerator role for node role
pub fn getEnumeratorRoleForNodeRole(r: NodeRole) -> EnumRole {
    match r {
        NodeRole::role_equal => EnumRole::enum_io,
        NodeRole::role_string_prefix => EnumRole::enum_concat_term,
        NodeRole::role_string_suffix => EnumRole::enum_concat_term,
        NodeRole::role_ite_condition => EnumRole::enum_ite_condition,
        _ => EnumRole::enum_invalid,
    }
}

/// strategy types
///
/// This indicates a strategy for synthesis-by-unification (see details below).
///   ITE : strategy for constructing if-then-else solutions via decision
///         tree learning techniques,
///   CONCAT_PREFIX/SUFFIX : strategy for constructing string concatenation
///         solutions via a divide and conquer approach,
///   ID : identity strategy used for calling strategies on child type through
///        an identity function.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum StrategyType {
    strat_INVALID,
    strat_ITE,
    strat_CONCAT_PREFIX,
    strat_CONCAT_SUFFIX,
    strat_ID,
}

impl fmt::Display for StrategyType {
    fn fmt(&self, os: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StrategyType::strat_ITE => write!(os, "ITE"),
            StrategyType::strat_CONCAT_PREFIX => write!(os, "CONCAT_PREFIX"),
            StrategyType::strat_CONCAT_SUFFIX => write!(os, "CONCAT_SUFFIX"),
            StrategyType::strat_ID => write!(os, "ID"),
            StrategyType::strat_INVALID => write!(os, "strat_{}", *self as u32),
        }
    }
}

/// virtual base class for context in synthesis-by-unification approaches
pub trait UnifContext {
    /// Get the current role
    ///
    /// In a particular context when constructing solutions in synthesis by
    /// unification, we may be solving based on a modified role. For example,
    /// if we are currently synthesizing x in a solution ("a" ++ x), we are
    /// synthesizing the string suffix of the overall solution. In this case,
    /// this function returns role_string_suffix.
    fn getCurrentRole(&self) -> NodeRole;
    /// is return value modified?
    ///
    /// This returns true if we are currently in a state where the return value
    /// of the solution has been modified, e.g. by a previous node that solved
    /// for a string prefix.
    fn isReturnValueModified(&self) -> bool {
        self.getCurrentRole() != NodeRole::role_equal
    }
}

/// This class stores information regarding an enumerator, including
/// information regarding the role of this enumerator (see EnumRole), its
/// parent, whether it is templated, its slave enumerators, and so on.
///
/// We say an enumerator is a master enumerator if it is the variable that
/// we use to enumerate values for its sort. Master enumerators may have
/// (possibly multiple) slave enumerators, stored in d_enum_slave. When
/// constructing a sygus unifciation strategy, we make the first enumerator for
/// each type a master enumerator, and any additional ones slaves of it.
#[derive(Clone)]
pub struct EnumInfo {
    /// enumerator template
    ///
    /// If d_template non-null, enumerated values V are immediately transformed
    /// to d_template { d_template_arg -> V }.
    pub d_template: Node,
    pub d_template_arg: Node,
    /// Slave enumerators of this enumerator. These are other enumerators that
    /// have the same type, but a different role in the strategy tree. We
    /// generally
    /// only use one enumerator per type, and hence these slaves are notified
    /// when values are enumerated for this enumerator.
    pub d_enum_slave: Vec<Node>,
    /// the role of this enumerator (one of enum_* above).
    d_role: EnumRole,
    /// is this enumerator conditional
    d_is_conditional: bool,
}

impl Default for EnumInfo {
    fn default() -> Self {
        EnumInfo {
            d_template: Node::null(),
            d_template_arg: Node::null(),
            d_enum_slave: Vec::new(),
            d_role: EnumRole::enum_io,
            d_is_conditional: false,
        }
    }
}

impl EnumInfo {
    /// initialize this class
    ///
    /// role is the "role" the enumerator plays in the high-level strategy,
    ///   which is one of enum_* above.
    pub fn initialize(&mut self, role: EnumRole) {
        self.d_role = role;
    }
    /// is this enumerator associated with a template?
    pub fn isTemplated(&self) -> bool {
        !self.d_template.isNull()
    }
    /// set conditional
    ///
    /// This flag is set to true if this enumerator may not apply to all
    /// input/output examples. For example, if this enumerator is used
    /// as an output value beneath a conditional in an instance of strat_ITE,
    /// then this enumerator is conditional.
    pub fn setConditional(&mut self) {
        self.d_is_conditional = true;
    }
    /// returns if this enumerator is conditional
    pub fn isConditional(&self) -> bool {
        self.d_is_conditional
    }
    /// get the role of this enumerator
    pub fn getRole(&self) -> EnumRole {
        self.d_role
    }
}

/// represents a node in the strategy graph
///
/// It contains a list of possible strategies which are tried during calls
/// to constructSolution.
#[derive(Default)]
pub struct StrategyNode {
    /// the set of strategies to try at this node in the strategy graph
    pub d_strats: Vec<Rc<EnumTypeInfoStrat>>,
}

/// Stores all enumerators and strategies for a SyGuS datatype type.
#[derive(Default)]
pub struct EnumTypeInfo {
    /// the type that this information is for
    pub d_this_type: TypeNode,
    /// map from enum roles to enumerators for this type
    pub d_enum: BTreeMap<EnumRole, Node>,
    /// map from node roles to strategy nodes
    pub d_snodes: BTreeMap<NodeRole, StrategyNode>,
}

impl EnumTypeInfo {
    /// get strategy node for node role
    pub fn getStrategyNode(&mut self, nrole: NodeRole) -> &mut StrategyNode {
        let it = self.d_snodes.get_mut(&nrole);
        Assert!(it.is_some());
        it.expect("a strategy node for the role")
    }
}

/// represents a strategy for a SyGuS datatype type
///
/// This represents a possible strategy to apply when processing a strategy
/// node in constructSolution. When applying the strategy represented by this
/// class, we may make recursive calls to the children of the strategy,
/// given in d_cenum. If all recursive calls to constructSolution for these
/// children are successful, say:
///   constructSolution( d_cenum[1], ... ) = t1,
///    ...,
///   constructSolution( d_cenum[n], ... ) = tn,
/// Then, the solution returned by this strategy is
///   d_sol_templ * { d_sol_templ_args -> (t1,...,tn) }
/// where * is application of substitution.
pub struct EnumTypeInfoStrat {
    /// the type of strategy this represents
    pub d_this: StrategyType,
    /// the sygus datatype constructor that induced this strategy
    ///
    /// For example, this may be a sygus datatype whose sygus operator is ITE,
    /// if the strategy type above is strat_ITE.
    pub d_cons: Node,
    /// children of this strategy
    pub d_cenum: Vec<(Node, NodeRole)>,
    /// the arguments for the (templated) solution
    pub d_sol_templ_args: Vec<Node>,
    /// the template for the solution
    pub d_sol_templ: Node,
}

impl EnumTypeInfoStrat {
    /// Returns true if argument is valid strategy in unification context x
    pub fn isValid(&self, x: &dyn UnifContext) -> bool {
        !((x.getCurrentRole() == NodeRole::role_string_prefix
            && self.d_this == StrategyType::strat_CONCAT_SUFFIX)
            || (x.getCurrentRole() == NodeRole::role_string_suffix
                && self.d_this == StrategyType::strat_CONCAT_PREFIX))
    }
}

/// flags for extra restrictions to be inferred during redundant operators
/// learning
pub struct StrategyRestrictions {
    /// if this flag is true then staticLearnRedundantOps will also try to make
    /// the return value of boolean ITEs to be restricted to constants
    pub d_iteReturnBoolConst: bool,
    /// if this flag is true then staticLearnRedundantOps will also try to make
    /// the condition values of ITEs to be restricted to atoms
    pub d_iteCondOnlyAtoms: bool,
    /// A list of unused strategies. This maps strategy points to the indices
    /// in StrategyNode::d_strats that are not used by the caller of
    /// staticLearnRedundantOps, and hence should not be taken into account
    /// when doing redundant operator learning.
    pub d_unused_strategies: BTreeMap<Node, HashSet<u32>>,
}

impl Default for StrategyRestrictions {
    fn default() -> Self {
        StrategyRestrictions {
            d_iteReturnBoolConst: false,
            d_iteCondOnlyAtoms: true,
            d_unused_strategies: BTreeMap::new(),
        }
    }
}

/// Stores strategy and enumeration information for a function-to-synthesize.
///
/// When this class is initialized, we construct a "strategy tree" based on
/// the grammar of the function to synthesize f. This tree is represented by
/// the above classes.
pub struct SygusUnifStrategy {
    base: EnvObj,
    /// pointer to the term database sygus
    d_tds: Weak<TermDbSygus>,
    /// The candidate variable this strategy is for
    d_candidate: Node,
    /// maps enumerators to relevant information
    d_einfo: BTreeMap<Node, EnumInfo>,
    /// list of all enumerators for the function-to-synthesize
    d_esym_list: Vec<Node>,
    /// Info for sygus datatype type occurring in a field of d_root
    d_tinfo: BTreeMap<TypeNode, EnumTypeInfo>,
    /// The root sygus datatype for the function-to-synthesize,
    /// which encodes the overall syntactic restrictions on the space
    /// of solutions.
    d_root: TypeNode,
    /// Maps sygus datatypes to their master enumerator. This is the (single)
    /// enumerator of that type that we enumerate values for.
    d_master_enum: BTreeMap<TypeNode, Node>,
}

impl SygusUnifStrategy {
    pub fn new(env: &Rc<Env>) -> Self {
        SygusUnifStrategy {
            base: EnvObj::new(env),
            d_tds: Weak::new(),
            d_candidate: Node::null(),
            d_einfo: BTreeMap::new(),
            d_esym_list: Vec::new(),
            d_tinfo: BTreeMap::new(),
            d_root: TypeNode::null(),
            d_master_enum: BTreeMap::new(),
        }
    }

    /// initialize
    ///
    /// This initializes this class with function-to-synthesize f. We also call
    /// f the candidate variable.
    ///
    /// This call constructs a set of enumerators for the relevant subfields of
    /// the grammar of f and adds them to enums.
    pub fn initialize(&mut self, tds: &Rc<TermDbSygus>, f: &Node, enums: &mut Vec<Node>) {
        Assert!(self.d_candidate.isNull());
        self.d_candidate = f.clone();
        self.d_root = f.getType(None);
        self.d_tds = Rc::downgrade(tds);

        // collect the enumerator types and form the strategy
        let root = self.d_root.clone();
        self.buildStrategyGraph(&root, NodeRole::role_equal);
        // add the enumerators
        enums.extend(self.d_esym_list.iter().cloned());
        // finish the initialization of the strategy
        // this computes if each node is conditional
        let mut visited: BTreeMap<Node, BTreeMap<NodeRole, bool>> = BTreeMap::new();
        let re = self.getRootEnumerator();
        self.finishInit(&re, NodeRole::role_equal, &mut visited, false);
    }

    /// Get the root enumerator for this class
    pub fn getRootEnumerator(&self) -> Node {
        let itt = self.d_tinfo.get(&self.d_root);
        Assert!(itt.is_some());
        let itt = itt.expect("type information for the root");
        let it = itt.d_enum.get(&EnumRole::enum_io);
        Assert!(it.is_some());
        it.expect("an io enumerator for the root").clone()
    }

    /// Get the enumerator info for enumerator e, where e must be an enumerator
    /// initialized by this class (in enums after a call to initialize).
    pub fn getEnumInfo(&mut self, e: &Node) -> &mut EnumInfo {
        let it = self.d_einfo.get_mut(e);
        Assert!(it.is_some());
        it.expect("information for the enumerator")
    }

    /// Get the enumerator type info for sygus type t, where t must be the type
    /// of some enumerator initialized by this class
    pub fn getEnumTypeInfo(&mut self, tn: &TypeNode) -> &mut EnumTypeInfo {
        let it = self.d_tinfo.get_mut(tn);
        Assert!(it.is_some());
        it.expect("information for the type")
    }

    /// static learn redundant operators
    ///
    /// This learns static lemmas for pruning enumerative space based on the
    /// strategy for the function-to-synthesize of this class, and stores these
    /// into strategy_lemmas.
    ///
    /// These may correspond to static symmetry breaking predicates (for
    /// example, those that exclude ITE from enumerators whose role is enum_io
    /// when the strategy is ITE_strat).
    ///
    /// then the module may also try to apply the given pruning restrictions
    /// (see StrategyRestrictions for more details)
    ///
    /// eikon: the overload without restrictions, which creates the default
    /// restrictions, is this function with `None`.
    pub fn staticLearnRedundantOps(
        &mut self,
        strategy_lemmas: &mut BTreeMap<Node, Vec<Node>>,
        restrictions: Option<&mut StrategyRestrictions>,
    ) {
        let mut default_restrictions = StrategyRestrictions::default();
        let restrictions = restrictions.unwrap_or(&mut default_restrictions);
        for e in &self.d_esym_list {
            let itn = self.d_einfo.get(e);
            Assert!(itn.is_some());
            // see if there is anything we can eliminate
            if let Some(itn) = itn {
                for es in &itn.d_enum_slave {
                    Assert!(self.d_einfo.contains_key(es));
                }
            }
        }
        let mut visited: BTreeMap<Node, BTreeMap<NodeRole, bool>> = BTreeMap::new();
        let mut needs_cons: BTreeMap<Node, BTreeMap<u32, bool>> = BTreeMap::new();
        let re = self.getRootEnumerator();
        self.staticLearnRedundantOps_enum(
            &re,
            NodeRole::role_equal,
            &mut visited,
            &mut needs_cons,
            restrictions,
        );
        // now, check the needs_cons map
        for (em, nce) in &needs_cons {
            let dt = em.getType(None).getDType();
            let mut lemmas: Vec<Node> = Vec::new();
            for (&nc_first, &nc_second) in nce {
                Assert!((nc_first as usize) < dt.getNumConstructors());
                if !nc_second {
                    let tst = dt_utils::mkTester(em, nc_first as i32, &dt).negate();

                    if !lemmas.contains(&tst) {
                        lemmas.push(tst);
                    }
                }
            }
            if !lemmas.is_empty() {
                strategy_lemmas.insert(em.clone(), lemmas);
            }
        }
    }

    /// Initialize necessary information for (sygus) type tn
    fn initializeType(&mut self, tn: &TypeNode) {
        self.d_tinfo.entry(tn.clone()).or_default().d_this_type = tn.clone();
    }

    //------------------------------ strategy registration
    /// build strategy graph
    ///
    /// This builds the strategy for enumerated values of type tn for the given
    /// role of nrole, for solutions to function-to-synthesize of this class.
    fn buildStrategyGraph(&mut self, tn: &TypeNode, nrole: NodeRole) {
        let nm = self.base.nodeManager();
        if !self.d_tinfo.contains_key(tn) {
            // register type
            self.initializeType(tn);
        }
        let eti = self.d_tinfo.entry(tn.clone()).or_default();
        if eti.d_snodes.contains_key(&nrole) {
            // already initialized
            return;
        }
        eti.d_snodes.entry(nrole).or_default();

        // get the enumerator for this
        let erole = getEnumeratorRoleForNodeRole(nrole);

        let ee: Node = match eti.d_enum.get(&erole) {
            None => {
                let ee = NodeManager::mkDummySkolem("ee", tn, None);
                eti.d_enum.insert(erole, ee.clone());
                ee
            }
            Some(iten) => iten.clone(),
        };

        // roles that we do not recurse on
        if nrole == NodeRole::role_ite_condition {
            self.registerStrategyPoint(&ee, tn, erole, true);
            return;
        }

        // look at information on how we will construct solutions for this type
        // we know this is a sygus datatype since it is either the top-level
        // type in the strategy graph, or was recursed by a strategy we
        // inferred.
        Assert!(tn.isDatatype());
        let dt = tn.getDType();
        Assert!(dt.isSygus());

        let mut cop_to_strat: BTreeMap<Node, Vec<StrategyType>> = BTreeMap::new();
        let mut cop_to_child_templ: BTreeMap<Node, BTreeMap<u32, Node>> = BTreeMap::new();
        let mut cop_to_child_templ_arg: BTreeMap<Node, BTreeMap<u32, Node>> = BTreeMap::new();
        let mut cop_to_carg_list: BTreeMap<Node, Vec<u32>> = BTreeMap::new();
        let mut cop_to_child_types: BTreeMap<Node, Vec<TypeNode>> = BTreeMap::new();
        let mut cop_to_sks: BTreeMap<Node, Vec<Node>> = BTreeMap::new();

        // whether we will enumerate the current type
        let mut search_this = false;
        let tds = self.d_tds.get();
        for j in 0..dt.getNumConstructors() {
            let dtj = dt.index(j);
            let cop = dtj.getConstructor();

            // expand the evaluation to see if this constuctor induces a
            // strategy
            let mut utchildren: Vec<Node> = vec![cop.clone()];
            let mut sks: Vec<Node> = Vec::new();
            let mut sktns: Vec<TypeNode> = Vec::new();
            for k in 0..dtj.getNumArgs() {
                let ttn = dtj.index(k).getRangeType();
                let kv = NodeManager::mkDummySkolem("ut", &ttn, None);
                sks.push(kv.clone());
                cop_to_sks.entry(cop.clone()).or_default().push(kv.clone());
                sktns.push(ttn);
                utchildren.push(kv);
            }
            let ut = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &utchildren);
            let mut echildren: Vec<Node> = vec![ut];
            let sbvl = dt.getSygusVarList();
            for sbv in sbvl.begin() {
                echildren.push(Node::from(sbv));
            }
            let mut eut = nm.mkNode(Kind::DT_SYGUS_EVAL, &echildren);
            eut = tds.rewriteNode(&eut);

            // candidate strategy
            if eut.getKind() == Kind::ITE {
                cop_to_strat
                    .entry(cop.clone())
                    .or_default()
                    .push(StrategyType::strat_ITE);
            } else if eut.getKind() == Kind::STRING_CONCAT {
                if nrole != NodeRole::role_string_suffix {
                    cop_to_strat
                        .entry(cop.clone())
                        .or_default()
                        .push(StrategyType::strat_CONCAT_PREFIX);
                }
                if nrole != NodeRole::role_string_prefix {
                    cop_to_strat
                        .entry(cop.clone())
                        .or_default()
                        .push(StrategyType::strat_CONCAT_SUFFIX);
                }
            } else if dtj.isSygusIdFunc() {
                cop_to_strat
                    .entry(cop.clone())
                    .or_default()
                    .push(StrategyType::strat_ID);
            }

            // the kinds for which there is a strategy
            if cop_to_strat.contains_key(&cop) {
                // infer an injection from the arguments of the datatype
                let mut templ_injection: BTreeMap<u32, u32> = BTreeMap::new();
                let mut vs: Vec<Node> = Vec::new();
                let mut ss: Vec<Node> = Vec::new();
                let mut templ_var_index: BTreeMap<Node, u32> = BTreeMap::new();
                for (k, sk) in sks.iter().enumerate() {
                    Assert!(sk.getType(None).isDatatype());
                    echildren[0] = sk.clone();
                    let esk = nm.mkNode(Kind::DT_SYGUS_EVAL, &echildren);
                    vs.push(esk.clone());
                    let tvar = NodeManager::mkDummySkolem("templ", &esk.getType(None), None);
                    templ_var_index.insert(tvar.clone(), k as u32);
                    ss.push(tvar);
                }
                eut = eut.substitute_iter(&vs, &ss, None);
                let mut test_args: BTreeMap<u32, Node> = BTreeMap::new();
                if dtj.isSygusIdFunc() {
                    test_args.insert(0, eut.clone());
                } else {
                    for k in 0..eut.getNumChildren() {
                        test_args.insert(k as u32, Node::from(&eut[k]));
                    }
                }

                // TODO : prefix grouping prefix/suffix
                let isAssoc = TermUtil::isAssoc(eut.getKind(), None);
                let mut assoc_combine: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
                let mut assoc_waiting: Vec<u32> = Vec::new();
                let mut assoc_last_valid_index: i32 = -1;
                for (&k, eut_c) in &test_args {
                    // success if we can find a injection from args to sygus
                    // args
                    if !self.inferTemplate(k, eut_c, &templ_var_index, &mut templ_injection) {
                        cop_to_strat.remove(&cop);
                        break;
                    }
                    if let Some(&itti) = templ_injection.get(&k) {
                        // if associative, combine arguments if it is the same
                        // variable
                        if isAssoc
                            && assoc_last_valid_index >= 0
                            && Some(&itti) == templ_injection.get(&(assoc_last_valid_index as u32))
                        {
                            templ_injection.remove(&k);
                            assoc_combine
                                .entry(assoc_last_valid_index as u32)
                                .or_default()
                                .push(k);
                        } else {
                            assoc_last_valid_index = k as i32;
                            if !assoc_waiting.is_empty() {
                                assoc_combine
                                    .entry(k)
                                    .or_default()
                                    .extend(assoc_waiting.iter().cloned());
                                assoc_waiting.clear();
                            }
                            assoc_combine.entry(k).or_default().push(k);
                        }
                    } else {
                        // a ground argument
                        if !isAssoc {
                            cop_to_strat.remove(&cop);
                            break;
                        } else if assoc_last_valid_index >= 0 {
                            assoc_combine
                                .entry(assoc_last_valid_index as u32)
                                .or_default()
                                .push(k);
                        } else {
                            assoc_waiting.push(k);
                        }
                    }
                }
                if cop_to_strat.contains_key(&cop) {
                    // construct the templates
                    if !assoc_waiting.is_empty() {
                        // could not find a way to fit some arguments into
                        // injection
                        cop_to_strat.remove(&cop);
                    } else {
                        for (&k, ta_second) in &test_args {
                            if let Some(&sk_index) = templ_injection.get(&k) {
                                let carg_list = cop_to_carg_list.entry(cop.clone()).or_default();
                                if !carg_list.contains(&sk_index) {
                                    carg_list.push(sk_index);
                                } else {
                                    cop_to_strat.remove(&cop);
                                    break;
                                }
                                // also store the template information, if
                                // necessary
                                let teut: Node = if isAssoc {
                                    let ac = assoc_combine.entry(k).or_default();
                                    Assert!(!ac.is_empty());
                                    let mut children: Vec<Node> = Vec::new();
                                    for &ack in ac.iter() {
                                        children.push(Node::from(&eut[ack as usize]));
                                    }
                                    let teut = if children.len() == 1 {
                                        children[0].clone()
                                    } else {
                                        nm.mkNode(eut.getKind(), &children)
                                    };
                                    self.base.rewrite(&teut)
                                } else {
                                    ta_second.clone()
                                };

                                if !teut.isVar() {
                                    cop_to_child_templ
                                        .entry(cop.clone())
                                        .or_default()
                                        .insert(k, teut);
                                    cop_to_child_templ_arg
                                        .entry(cop.clone())
                                        .or_default()
                                        .insert(k, ss[sk_index as usize].clone());
                                } else {
                                    Assert!(teut == ss[sk_index as usize]);
                                }
                            } else {
                                Assert!(isAssoc);
                            }
                        }
                    }
                }
            }

            if cop_to_strat.contains_key(&cop) {
                // collect children types
                let carg_list = cop_to_carg_list.entry(cop.clone()).or_default().clone();
                for &ck in &carg_list {
                    let ctn = sktns[ck as usize].clone();
                    cop_to_child_types.entry(cop.clone()).or_default().push(ctn);
                }
                // if there are checks on the consistency of child types wrt
                // strategies, these should be enforced here. We currently have
                // none.
            }
            if !cop_to_strat.contains_key(&cop) {
                search_this = true;
            }
        }

        // check whether we should also enumerate the current type
        self.registerStrategyPoint(&ee, tn, erole, search_this);

        if cop_to_strat.is_empty() {
            // basic type
        } else {
            for (cop, cstr_second) in &cop_to_strat {
                for &strat in cstr_second {
                    Assert!(cop_to_child_types.contains_key(cop));
                    let childTypes = cop_to_child_types.entry(cop.clone()).or_default().clone();
                    Assert!(cop_to_carg_list.contains_key(cop));
                    let cargList = cop_to_carg_list.entry(cop.clone()).or_default().clone();
                    let cop_sks = cop_to_sks.entry(cop.clone()).or_default().clone();

                    let mut cons_strat = EnumTypeInfoStrat {
                        d_this: strat,
                        d_cons: cop.clone(),
                        d_cenum: Vec::new(),
                        d_sol_templ_args: Vec::new(),
                        d_sol_templ: Node::null(),
                    };

                    let mut sol_templ_children: Vec<Node> = vec![Node::null(); cop_sks.len()];

                    for j in 0..childTypes.len() {
                        // calculate if we should allocate a new enumerator :
                        // should be true if we have a new role
                        let mut nrole_c = nrole;
                        if strat == StrategyType::strat_ITE {
                            if j == 0 {
                                nrole_c = NodeRole::role_ite_condition;
                            }
                        } else if strat == StrategyType::strat_CONCAT_PREFIX {
                            if (j + 1) < childTypes.len() {
                                nrole_c = NodeRole::role_string_prefix;
                            }
                        } else if strat == StrategyType::strat_CONCAT_SUFFIX && j > 0 {
                            nrole_c = NodeRole::role_string_suffix;
                        }
                        // in all other cases, role is same as parent

                        // register the child type
                        let ct = childTypes[j].clone();
                        let csk = cop_sks[cargList[j] as usize].clone();
                        cons_strat.d_sol_templ_args.push(csk.clone());
                        sol_templ_children[cargList[j] as usize] = csk;

                        let erole_c = getEnumeratorRoleForNodeRole(nrole_c);
                        // make the enumerator
                        let et: Node;
                        // Build the strategy recursively, regardless of whether
                        // the enumerator is templated.
                        self.buildStrategyGraph(&ct, nrole_c);
                        let templ = cop_to_child_templ
                            .entry(cop.clone())
                            .or_default()
                            .get(&(j as u32))
                            .cloned();
                        if let Some(templ) = templ {
                            // it is templated, allocate a fresh variable
                            et = NodeManager::mkDummySkolem("et", &ct, None);
                            self.registerStrategyPoint(&et, &ct, erole_c, true);
                            let templ_arg = cop_to_child_templ_arg
                                .entry(cop.clone())
                                .or_default()
                                .entry(j as u32)
                                .or_default()
                                .clone();
                            let ei = self.d_einfo.entry(et.clone()).or_default();
                            ei.d_template = templ;
                            ei.d_template_arg = templ_arg;
                            Assert!(!ei.d_template.isNull());
                            Assert!(!ei.d_template_arg.isNull());
                        } else {
                            // otherwise use the previous
                            let ctinfo = self.d_tinfo.entry(ct.clone()).or_default();
                            Assert!(ctinfo.d_enum.contains_key(&erole_c));
                            et = ctinfo.d_enum.entry(erole_c).or_default().clone();
                        }
                        Assert!(!et.isNull());
                        cons_strat.d_cenum.push((et, nrole_c));
                    }
                    // children that are unused in the strategy can be arbitrary
                    for j in 0..sol_templ_children.len() {
                        if sol_templ_children[j].isNull() {
                            sol_templ_children[j] =
                                NodeManager::mkGroundTerm(&cop_sks[j].getType(None));
                        }
                    }
                    sol_templ_children.insert(0, cop.clone());
                    cons_strat.d_sol_templ =
                        nm.mkNode(Kind::APPLY_CONSTRUCTOR, &sol_templ_children);
                    if strat == StrategyType::strat_CONCAT_SUFFIX {
                        cons_strat.d_cenum.reverse();
                        cons_strat.d_sol_templ_args.reverse();
                    }
                    // make the strategy
                    self.d_tinfo
                        .entry(tn.clone())
                        .or_default()
                        .getStrategyNode(nrole)
                        .d_strats
                        .push(Rc::new(cons_strat));
                }
            }
        }
    }

    /// register enumerator
    ///
    /// This registers that et is an enumerator of type tn, having enumerator
    /// role enum_role.
    ///
    /// inSearch is whether we will enumerate values based on this enumerator.
    /// A strategy node is represented by a (enumerator, node role) pair.
    /// Hence, we may use enumerators for which this flag is false to represent
    /// strategy nodes that have child strategies.
    fn registerStrategyPoint(
        &mut self,
        et: &Node,
        tn: &TypeNode,
        enum_role: EnumRole,
        inSearch: bool,
    ) {
        if !self.d_einfo.contains_key(et) {
            self.d_einfo
                .entry(et.clone())
                .or_default()
                .initialize(enum_role);
            // if we are actually enumerating this (could be a compound node in
            // the strategy)
            if inSearch {
                match self.d_master_enum.get(tn).cloned() {
                    None => {
                        // use this for the search
                        self.d_master_enum.insert(tn.clone(), et.clone());
                        self.d_esym_list.push(et.clone());
                        self.d_einfo
                            .entry(et.clone())
                            .or_default()
                            .d_enum_slave
                            .push(et.clone());
                    }
                    Some(itn) => {
                        self.d_einfo
                            .entry(itn)
                            .or_default()
                            .d_enum_slave
                            .push(et.clone());
                    }
                }
            }
        }
    }

    /// infer template
    fn inferTemplate(
        &self,
        k: u32,
        n: &Node,
        templ_var_index: &BTreeMap<Node, u32>,
        templ_injection: &mut BTreeMap<u32, u32>,
    ) -> bool {
        if n.getNumChildren() == 0 {
            if let Some(&kk) = templ_var_index.get(n) {
                match templ_injection.get(&k) {
                    None => {
                        templ_injection.insert(k, kk);
                    }
                    Some(&itti) => {
                        if itti != kk {
                            // two distinct variables in this term, we fail
                            return false;
                        }
                    }
                }
            }
            return true;
        } else {
            for i in 0..n.getNumChildren() {
                if !self.inferTemplate(k, &Node::from(&n[i]), templ_var_index, templ_injection) {
                    return false;
                }
            }
        }
        true
    }

    /// helper for static learn redundant operators
    ///
    /// (e, nrole) specify the strategy node in the graph we are currently
    /// analyzing, visited stores the nodes we have already visited.
    ///
    /// This method builds the mapping needs_cons, which maps (master)
    /// enumerators to a map from the constructors that it needs.
    fn staticLearnRedundantOps_enum(
        &mut self,
        e: &Node,
        nrole: NodeRole,
        visited: &mut BTreeMap<Node, BTreeMap<NodeRole, bool>>,
        needs_cons: &mut BTreeMap<Node, BTreeMap<u32, bool>>,
        restrictions: &mut StrategyRestrictions,
    ) {
        if visited.entry(e.clone()).or_default().contains_key(&nrole) {
            return;
        }
        visited.entry(e.clone()).or_default().insert(nrole, true);
        if self.getEnumInfo(e).isTemplated() {
            return;
        }
        let etn = e.getType(None);
        let strats: Vec<Rc<EnumTypeInfoStrat>> = self
            .getEnumTypeInfo(&etn)
            .getStrategyNode(nrole)
            .d_strats
            .clone();
        // the constructors of the current strategy point we need
        let mut needs_cons_curr: BTreeMap<u32, bool> = BTreeMap::new();
        // get the unused strategies
        let mut unused_strats: HashSet<u32> = HashSet::default();
        if let Some(itus) = restrictions.d_unused_strategies.get(e) {
            unused_strats.extend(itus.iter().cloned());
        }
        for (j, etis) in strats.iter().enumerate() {
            // if we are not using this strategy, there is nothing to do
            if unused_strats.contains(&(j as u32)) {
                continue;
            }
            let cindex = dt_utils::indexOf(&etis.d_cons) as u32;
            // constructors that correspond to strategies are not needed
            // the intuition is that the strategy itself is responsible for
            // constructing all terms that use the given constructor
            needs_cons_curr.insert(cindex, false);
            // try to eliminate from etn's datatype all operators except
            // TRUE/FALSE if arguments of ITE are the same BOOL type
            if restrictions.d_iteReturnBoolConst {
                let dt = etn.getDType();
                let dtc = dt.index(cindex as usize);
                let op = dtc.getSygusOp();
                let sygus_tn = dt.getSygusType();
                if op.getKind() == Kind::BUILTIN
                    && NodeManager::operatorToKind(&TNode::from(&op)) == Kind::ITE
                    && sygus_tn.isBoolean()
                    && CVC5_EQUAL!(dtc.getArgType(1), dtc.getArgType(2))
                {
                    let ncons = dt.getNumConstructors() as u32;
                    let mut indexT = ncons;
                    let mut indexF = ncons;
                    for k in 0..ncons {
                        let dtk = dt.index(k as usize);
                        let op_arg = dtk.getSygusOp();
                        if dtk.getNumArgs() > 0 || !op_arg.isConst() {
                            continue;
                        }
                        if *op_arg.getConst::<bool>() {
                            indexT = k;
                        } else {
                            indexF = k;
                        }
                    }
                    if indexT < ncons && indexF < ncons {
                        for k in 0..ncons {
                            needs_cons_curr.insert(k, false);
                        }
                        needs_cons_curr.insert(indexT, true);
                        needs_cons_curr.insert(indexF, true);
                    }
                }
            }
            for cec in &etis.d_cenum {
                self.staticLearnRedundantOps_enum(&cec.0, cec.1, visited, needs_cons, restrictions);
            }
        }
        // get the current datatype
        let dt = etn.getDType();
        // do not use recursive Boolean connectives for conditions of ITEs
        if nrole == NodeRole::role_ite_condition && restrictions.d_iteCondOnlyAtoms {
            for j in 0..dt.getNumConstructors() {
                let dtj = dt.index(j);
                let op = dtj.getSygusOp();
                if op.isConst() && dtj.getNumArgs() == 0 {
                    needs_cons_curr.insert(j as u32, false);
                    continue;
                }
                if op.getKind() == Kind::BUILTIN {
                    let kind = NodeManager::operatorToKind(&TNode::from(&op));
                    if kind == Kind::NOT
                        || kind == Kind::OR
                        || kind == Kind::AND
                        || kind == Kind::ITE
                    {
                        // can eliminate if their argument types are simple
                        // loops to this type
                        let mut type_ok = true;
                        for k in 0..dtj.getNumArgs() {
                            let tn = dtj.getArgType(k);
                            if tn != etn {
                                type_ok = false;
                                break;
                            }
                        }
                        if type_ok {
                            needs_cons_curr.insert(j as u32, false);
                        }
                    }
                }
            }
        }
        // all other constructors are needed
        for j in 0..dt.getNumConstructors() as u32 {
            needs_cons_curr.entry(j).or_insert(true);
        }
        // update the constructors that the master enumerator needs
        if !needs_cons.contains_key(e) {
            needs_cons.insert(e.clone(), needs_cons_curr);
        } else {
            let nce = needs_cons.entry(e.clone()).or_default();
            for j in 0..dt.getNumConstructors() as u32 {
                let curr = *needs_cons_curr.entry(j).or_insert(false);
                let v = nce.entry(j).or_insert(false);
                *v = *v || curr;
            }
        }
    }

    /// finish initialization of the strategy tree
    ///
    /// (e, nrole) specify the strategy node in the graph we are currently
    /// analyzing, visited stores the nodes we have already visited.
    ///
    /// isCond is whether the current enumerator is conditional (beneath a
    /// conditional of an strat_ITE strategy).
    fn finishInit(
        &mut self,
        e: &Node,
        nrole: NodeRole,
        visited: &mut BTreeMap<Node, BTreeMap<NodeRole, bool>>,
        isCond: bool,
    ) {
        let isConditional = self.getEnumInfo(e).isConditional();
        if visited.entry(e.clone()).or_default().contains_key(&nrole) && (!isCond || isConditional)
        {
            return;
        }
        visited.entry(e.clone()).or_default().insert(nrole, true);
        // set conditional
        if isCond {
            self.getEnumInfo(e).setConditional();
        }
        if self.getEnumInfo(e).isTemplated() {
            return;
        }
        let etn = e.getType(None);
        let strats: Vec<Rc<EnumTypeInfoStrat>> = self
            .getEnumTypeInfo(&etn)
            .getStrategyNode(nrole)
            .d_strats
            .clone();
        for etis in &strats {
            let strat = etis.d_this;
            let newIsCond = isCond || strat == StrategyType::strat_ITE;
            for cec in &etis.d_cenum {
                self.finishInit(&cec.0, cec.1, visited, newIsCond);
            }
        }
    }
    //------------------------------ end strategy registration
}
