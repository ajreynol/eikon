//! Port of src/theory/quantifiers/sygus/sygus_grammar_norm.{h,cpp}.
//!
//! Class for simplifying SyGuS grammars after they are encoded into datatypes.
//!
//! eikon: what only `--sygus-grammar-norm` reaches is left out. The option is
//! expert, so it is false in safe mode, and cvc5 never sets it: then
//! `inferTransf` infers no chain transformation, so the class `TransfChain`
//! (with `isChainable`, `isId`, `d_chain_ops` and `d_chain_op_id`) is left
//! out, and with it `getIdOp` and `d_tn_to_id`, which only `TransfChain`
//! uses; and `OpPosTrie::getOrMakeType` never includes the operator
//! positions in the name of the type it makes, so its parameter
//! `useIndexedName` is gone. `OpPosTrie::clear`, which nothing calls, is
//! left out, and so is `TypeObject::d_tn`, the original type, which only
//! `TransfChain` reads. The nested classes `TypeObject`, `Transf` and `TransfDrop` are
//! defined beside `SygusGrammarNorm`; `Transf`, which declares a virtual
//! method, is a trait (docs/porting.md, "Inheritance and virtual methods").
//! The two `normalizeSygusRec` differ by trailing parameters, so they are one
//! function whose trailing parameters are an `Option`. The term database,
//! which the class does not own, is a `Weak` (docs/porting.md, "Mutual
//! references"). Operator positions are `u32`, as cvc5's `unsigned`.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::Assert;
use crate::base::pointer::Pointer;
use crate::expr::dtype::DType;
use crate::expr::dtype_cons::DTypeConstructor;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::expr::sygus_datatype::SygusDatatype;
use crate::expr::type_node::TypeNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::cegqi::ceg_instantiator::CegInstantiator;
use crate::theory::quantifiers::cegqi::ceg_utils::CEG_HANDLED;
use crate::theory::quantifiers::sygus::sygus_grammar_cons::SygusGrammarCons;
use crate::theory::quantifiers::sygus::sygus_grammar_red::SygusRedundantCons;
use crate::theory::quantifiers::sygus::term_database_sygus::TermDbSygus;

/// Operator position trie class
///
/// This data structure stores an unresolved type corresponding to the
/// normalization of a type. This unresolved type is indexed by the positions
/// of the construtors of the datatype associated with the original type. The
/// list of positions represent the operators, associated with the respective
/// considered constructors, that were used for building the unresolved type.
///
/// Example:
///
/// Let A be a type defined by the grammar "A -> x | 0 | 1 | A + A". In its
/// datatype representation the operator for "x" is in position 0, for "0" in
/// position "1" and so on. Consider entries (T, [op_1, ..., op_n]) -> T' to
/// represent that a type T is normalized with operators [op_1, ..., op_n]
/// into the type T'. For entries
///
/// (A, [x, 0, 1, +]) -> A1
/// (A, [x, 1, +]) -> A2
/// (A, [1, +]) -> A3
/// (A, [0]) -> AZ
/// (A, [x]) -> AX
/// (A, [1]) -> AO
///
/// the OpPosTrie T we build for this type is :
///
/// T[A] :
///      T[A].d_children[0] : AX
///        T[A].d_children[0].d_children[1] :
///          T[A].d_children[0].d_children[1].d_children[2] :
///            T[A].d_children[0].d_children[1].d_children[2].d_children[3] : A1
///        T[A].d_children[0].d_children[2] :
///          T[A].d_children[0].d_children[2].d_children[3] : A2
///      T[A].d_children[1] : AZ
///      T[A].d_children[2] : AO
///        T[A].d_children[2].d_children[4] : A3
///
/// Nodes store the types built for the path of positions up to that point, if
/// any.
#[derive(Default)]
pub struct OpPosTrie {
    /// the data (only set for the final node of an inserted path)
    d_unres_tn: TypeNode,
    /// the children of the trie node
    d_children: BTreeMap<u32, OpPosTrie>,
}

impl OpPosTrie {
    /// type retrieval/addition
    ///
    /// if type indexed by the given operator positions is already in the trie
    /// then unres_t becomes the indexed type and true is returned. Otherwise a
    /// new type is created, indexed by the given positions, and assigned to
    /// unres_t, with false being returned.
    pub fn getOrMakeType(
        &mut self,
        nm: &NodeManager,
        tn: &TypeNode,
        unres_tn: &mut TypeNode,
        op_pos: &[u32],
        ind: Option<usize>,
    ) -> bool {
        let ind = ind.unwrap_or(0);
        if ind == op_pos.len() {
            // Found type
            if !self.d_unres_tn.isNull() {
                *unres_tn = self.d_unres_tn.clone();
                return true;
            }
            // Creating unresolved type
            self.d_unres_tn = nm.mkUnresolvedDatatypeSort(&tn.toString(), None);
            *unres_tn = self.d_unres_tn.clone();
            return false;
        }
        // Go to next node
        self.d_children
            .entry(op_pos[ind])
            .or_default()
            .getOrMakeType(nm, tn, unres_tn, op_pos, Some(ind + 1))
    }
}

/// Utility for normalizing SyGuS grammars to avoid spurious enumerations
///
/// Uses the datatype representation of a SyGuS grammar to identify entries
/// that can normalized in order to have less possible enumerations. An
/// example is with integer types, e.g.:
///
/// Int -> x | y | Int + Int | 0 | 1 | ite(Bool, Int, Int)
///
/// becomes
///
/// Int0 -> IntZ | Int1
/// IntZ -> 0
/// Int1 -> IntX | IntX + Int1 | Int2
/// IntX -> x
/// Int2 -> IntY | IntY + Int2 | Int3
/// IntY -> y
/// Int3 -> IntO | IntO + Int3 | Int4
/// IntO -> 1
/// Int4 -> IntITE | IntITE + Int4
/// IntITE -> ite(Bool, Int0, Int0)
///
/// TODO: #1304 normalize more complex grammars
///
/// This class also performs more straightforward normalizations, such as
/// expanding definitions of functions declared with a "define-fun" command.
/// These lighweight transformations are always applied, independently of the
/// normalization option being enabled.
pub struct SygusGrammarNorm {
    base: EnvObj,
    /// sygus term database associated with this utility
    d_tds: Weak<TermDbSygus>,
    /// List of variable inputs of function-to-synthesize.
    ///
    /// This information is needed in the construction of each datatype
    /// representation of type nodes contained in the type node being
    /// normalized
    d_sygus_vars: TNode,
    /// Datatypes to be resolved
    d_dt_all: Vec<DType>,
    /// Types to be resolved
    d_unres_t_all: BTreeSet<TypeNode>,
    /// Associates type nodes with OpPosTries
    d_tries: BTreeMap<TypeNode, OpPosTrie>,
}

impl SygusGrammarNorm {
    pub fn new(env: &Rc<Env>, tds: &Rc<TermDbSygus>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_tds: Rc::downgrade(tds),
            d_sygus_vars: TNode::default(),
            d_dt_all: Vec::new(),
            d_unres_t_all: BTreeSet::new(),
            d_tries: BTreeMap::new(),
        }
    }
}

/// Keeps the necessary information for bulding a normalized type:
///
/// the original typenode, from which the datatype representation can be
/// extracted
///
/// the operators, names, print callbacks and list of argument types for each
/// constructor
///
/// the unresolved type node used as placeholder for references of the yet to
/// be built normalized type
///
/// A (SyGuS) datatype to represent the structure of the type node for the
/// normalized type.
struct TypeObject {
    //---------- information to build normalized type node
    /// Unresolved type node placeholder
    d_unres_tn: TypeNode,
    /// A sygus datatype
    d_sdt: SygusDatatype,
}

impl TypeObject {
    /// Stores the unresolved placeholder. The datatype for the latter is
    /// created with the respective name.
    fn new(unres_tn: &TypeNode) -> Self {
        Self {
            d_unres_tn: unres_tn.clone(),
            d_sdt: SygusDatatype::new(&unres_tn.getName()),
        }
    }

    /// adds information in "cons" (operator, name, print callback, argument
    /// types) as it is into "to"
    ///
    /// A side effect of this procedure is to expand the definitions in the
    /// sygus operator of "cons"
    ///
    /// The types of the arguments of "cons" are recursively normalized
    fn addConsInfo(&mut self, sygus_norm: &mut SygusGrammarNorm, cons: &DTypeConstructor) {
        // Recover the sygus operator to not lose reference to the original
        // operator (NOT, ITE, etc)
        let sygus_op = cons.getSygusOp();

        let mut consTypes: Vec<TypeNode> = Vec::new();
        let args = cons.getArgs().clone();
        for arg in &args {
            // Collect unresolved type nodes corresponding to the typenode of
            // the arguments.
            let mut atype = arg.getRangeType();
            // normalize it recursively
            atype = sygus_norm.normalizeSygusRec(&atype, None);
            consTypes.push(atype);
        }

        self.d_sdt.addConstructor(
            &sygus_op,
            cons.getName(),
            &consTypes,
            Some(cons.getWeight() as i32),
        );
    }

    /// initializes a datatype with the information in the type object
    ///
    /// "dt" is the datatype of the original typenode. It is necessary for
    /// retrieving ancillary information during the datatype building, such as
    /// its sygus type (e.g. Int)
    ///
    /// The initialized datatype and its unresolved type are saved in the
    /// global accumulators of "sygus_norm"
    fn initializeDatatype(&mut self, sygus_norm: &mut SygusGrammarNorm, dt: &DType) {
        // Use the sygus type to not lose reference to the original types
        // (Bool, Int, etc)
        let sygusType = dt.getSygusType();
        self.d_sdt.initializeDatatype(
            &sygusType,
            &Node::from(&sygus_norm.d_sygus_vars),
            dt.getSygusAllowConst(),
            dt.getSygusAllowAll(),
        );
        // Add to global accumulators
        sygus_norm.d_dt_all.push(self.d_sdt.getDatatype().clone());
        sygus_norm.d_unres_t_all.insert(self.d_unres_tn.clone());
    }
}

/// Transformation abstract class
///
/// Classes extending this one will define specif transformationst for
/// building normalized types based on applications of specific operators
trait Transf {
    /// abstract function for building normalized types
    ///
    /// Builds normalized types for the operators specifed by the positions in
    /// op_pos of constructors from dt. The built types are associated with
    /// the given type object and accumulated in the sygus_norm object, whose
    /// utilities for any extra necessary normalization.
    fn buildType(
        &self,
        sygus_norm: &mut SygusGrammarNorm,
        to: &mut TypeObject,
        dt: &DType,
        op_pos: &mut Vec<u32>,
    );
}

/// Drop transformation class
///
/// This class builds a type by dropping a set of redundant constructors,
/// whose indices are given as input to the constructor of this class.
struct TransfDrop {
    d_drop_indices: Vec<u32>,
}

impl TransfDrop {
    fn new(indices: &[u32]) -> Self {
        Self {
            d_drop_indices: indices.to_vec(),
        }
    }
}

impl Transf for TransfDrop {
    /// build type
    fn buildType(
        &self,
        _sygus_norm: &mut SygusGrammarNorm,
        _to: &mut TypeObject,
        _dt: &DType,
        op_pos: &mut Vec<u32>,
    ) {
        // std::set_difference: both lists are sorted, and hold no position
        // twice
        let difference: Vec<u32> = op_pos
            .iter()
            .filter(|p| !self.d_drop_indices.contains(p))
            .copied()
            .collect();
        *op_pos = difference;
    }
}

impl SygusGrammarNorm {
    /// infers a transformation for normalizing dt when allowed to use the
    /// operators in the positions op_pos.
    ///
    /// TODO: #1304: Infer more complex transformations
    fn inferTransf(&self, tn: &TypeNode, dt: &DType, op_pos: &[u32]) -> Option<Box<dyn Transf>> {
        // look for redundant constructors to drop
        if self.base.options().borrow().quantifiers().sygusMinGrammar
            && dt.getNumConstructors() == op_pos.len()
        {
            let mut src = SygusRedundantCons::new(&self.base.env());
            src.initialize(&self.d_tds.get(), tn);
            let mut rindices: Vec<u32> = Vec::new();
            src.getRedundant(&mut rindices);
            if !rindices.is_empty() {
                Assert!(rindices.len() < op_pos.len());
                return Some(Box::new(TransfDrop::new(&rindices)));
            }
        }

        // if normalization option is not enabled, we do not infer the
        // transformations below
        //
        // eikon: the option, `--sygus-grammar-norm`, is expert, so it is
        // never enabled in safe mode; the chain transformation that cvc5
        // infers here when it is is left out.
        None
    }

    /// recursively traverses a typenode normalizing all of its elements
    ///
    /// "tn" is the typenode to be normalized
    /// "dt" is its datatype representation
    /// "op_pos" is the list of positions of construtors of dt that are being
    /// considered for the normalization
    ///
    /// The result of normalizing tn with the respective constructors is
    /// cached with an OpPosTrie. New types and datatypes created during
    /// normalization are accumulated grobally to be later resolved.
    ///
    /// The normalization occurs following some inferred transformation based
    /// on the sygus type (e.g. Int) of tn, and the operators being considered.
    ///
    /// Example: Let A be the type node encoding the grammar
    ///
    /// Int -> x | y | Int + Int | 0 | 1 | ite(Bool, Int, Int)
    ///
    /// and assume all its datatype constructors are being used for
    /// normalization. The inferred normalization transformation will consider
    /// the non-zero elements {x, y, 1, ite(...)} and the operator {+} to build
    /// a chain of monomials, as seen above. The operator for "0" is rebuilt as
    /// is (the default behaviour of operators not selected for
    /// transformations).
    ///
    /// recursion depth is limited by the height of the types, which is small
    ///
    /// Without "dt" and "op_pos" (the wrapper in cvc5), this is invoked when
    /// all operators of "tn" are to be considered for normalization.
    fn normalizeSygusRec(
        &mut self,
        tn: &TypeNode,
        dt_op_pos: Option<(&DType, &mut Vec<u32>)>,
    ) -> TypeNode {
        let Some((dt, op_pos)) = dt_op_pos else {
            if !tn.isDatatype() {
                // Might not be a sygus datatype, e.g. if the input grammar
                // had the any constant constructor.
                return tn.clone();
            }
            // Collect all operators for normalization
            let dt = tn.getDType();
            if !dt.isSygus() {
                // datatype but not sygus datatype case
                return tn.clone();
            }
            let mut op_pos: Vec<u32> = (0..dt.getNumConstructors() as u32).collect();
            return self.normalizeSygusRec(tn, Some((&dt, &mut op_pos)));
        };
        Assert!(tn.isDatatype());
        // Corresponding type node to tn with the given operator positions. To
        // be retrieved (if cached) or defined (otherwise)
        let mut unres_tn = TypeNode::null();
        // Checks if unresolved type already created (and returns) or creates
        // it (and then proceeds to definition)
        op_pos.sort();
        // only need to include indices if we are normalizing the grammar,
        // otherwise we will not get name clashes since the constructed
        // datatypes are 1-1 with the original.
        let nm = self.base.nodeManager();
        if self.d_tries.entry(tn.clone()).or_default().getOrMakeType(
            &nm,
            tn,
            &mut unres_tn,
            op_pos,
            Some(0),
        ) {
            return unres_tn;
        }
        // Creates type object for normalization
        let mut to = TypeObject::new(&unres_tn);

        if dt.getSygusAllowConst() {
            let sygus_type = dt.getSygusType();
            // must be handled by counterexample-guided instantiation
            // don't do it for Boolean (not worth the trouble, since it has
            // only minimal gain (1 any constant vs 2 constructors for
            // true/false), and we need to do a lot of special symmetry
            // breaking, e.g. for ensuring any constant constructors are not
            // the 1st children of ITEs.
            if CegInstantiator::isCbqiSort(&sygus_type) >= CEG_HANDLED && !sygus_type.isBoolean() {
                let dtn = dt.getSygusType();
                // we add this constructor first since we use left associative
                // chains and our symmetry breaking should group any constants
                // together beneath the same application
                // we set its weight to zero since it should be considered at
                // the same level as constants.
                to.d_sdt.addAnyConstantConstructor(&dtn);
            } else {
                // add default constant constructors
                let mut ops: Vec<Node> = Vec::new();
                SygusGrammarCons::mkSygusConstantsForType(&self.base.env(), &sygus_type, &mut ops);
                for op in &ops {
                    let ctypes: Vec<TypeNode> = Vec::new();
                    to.d_sdt.addConstructor(op, &op.toString(), &ctypes, None);
                }
            }
        }

        // Determine normalization transformation based on sygus type and
        // given operators
        let transformation = self.inferTransf(tn, dt, op_pos);
        // If a transformation was selected, apply it
        if let Some(transformation) = transformation {
            transformation.buildType(self, &mut to, dt, op_pos);
        }

        // Remaining operators are rebuilt as they are.
        // Notice that we must extract the Datatype here to get the
        // (Expr-layer) sygus print callback.
        for &oi in op_pos.iter() {
            Assert!((oi as usize) < dt.getNumConstructors());
            to.addConsInfo(self, &dt.index(oi as usize));
        }
        // Build normalize datatype
        to.initializeDatatype(self, dt);
        unres_tn
    }

    /// creates a normalized typenode from a given one.
    ///
    /// In a normalized typenode all typenodes it contains are normalized.
    /// Normalized typenodes can be structurally identicial to their original
    /// counterparts.
    ///
    /// sygus_vars are the input variables for the function to be synthesized,
    /// which are used as input for the built datatypes.
    ///
    /// This is the function that will resolve all types and datatypes built
    /// during normalization. This operation can only be performed after all
    /// types contained in "tn" have been normalized, since the resolution of
    /// datatypes depends on all types involved being defined.
    pub fn normalizeSygusType(&mut self, tn: &TypeNode, sygus_vars: &Node) -> TypeNode {
        // Normalize all types in tn
        self.d_sygus_vars = TNode::from(sygus_vars);
        self.normalizeSygusRec(tn, None);
        // Resolve created types
        Assert!(!self.d_dt_all.is_empty() && !self.d_unres_t_all.is_empty());
        Assert!(self.d_dt_all.len() == self.d_unres_t_all.len());
        let types = self
            .base
            .nodeManager()
            .mkMutualDatatypeTypes(&self.d_dt_all);
        Assert!(types.len() == self.d_dt_all.len());
        // Clear accumulators
        self.d_dt_all.clear();
        self.d_unres_t_all.clear();
        // By construction the normalized type node will be the last one
        // considered
        types.last().expect("a type was made").clone()
    }
}
