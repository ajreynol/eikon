//! Port of src/expr/sygus_datatype.{h,cpp}.
//!
//! A class for constructing SyGuS datatypes.
//!
//! eikon: the overload of `addConstructor` that takes a kind is
//! `addConstructor_kind`; their `weight`, whose default is -1, is an
//! `Option`. `getDatatype` returns a reference to the DType, which the
//! caller copies where cvc5's does. The `Trace` statement of
//! `initializeDatatype` is not ported, as the safe build has no tracing
//! (docs/porting.md, "Safe mode decides the scope").

use crate::Assert;
use crate::expr::dtype::DType;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::kind::{Kind, kindToString};
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;

/// Information necessary to specify a sygus constructor. Further detail on these
/// fields can be found in SygusDatatype below.
#[derive(Clone, Default)]
pub struct SygusDatatypeConstructor {
    /// The operator that the constructor encodes.
    pub d_op: Node,
    /// Name of the constructor.
    pub d_name: String,
    /// List of argument types.
    pub d_argTypes: Vec<TypeNode>,
    /// Weight of the constructor.
    pub d_weight: i32,
}

/// Keeps the necessary information for initializing a sygus datatype, which
/// includes the operators, names, print callbacks and list of argument types
/// for each constructor.
///
/// It also maintains a datatype to represent the structure of the type node.
///
/// Notice that this class is only responsible for setting SyGuS-related
/// information regarding the datatype. It is still required that the user
/// of this class construct the datatype type corresponding to the datatype
/// e.g. via a call to ExprManager::mkMutualDatatypeTypes().
pub struct SygusDatatype {
    /// Information for each constructor.
    d_cons: Vec<SygusDatatypeConstructor>,
    /// Datatype to represent type's structure
    d_dt: DType,
}

impl SygusDatatype {
    /// constructor
    pub fn new(name: &str) -> SygusDatatype {
        SygusDatatype {
            d_cons: Vec::new(),
            d_dt: DType::new(name),
        }
    }

    /// get the name of this datatype
    pub fn getName(&self) -> String {
        self.d_dt.getName()
    }

    /// Add constructor that encodes an application of builtin operator op.
    ///
    /// op: the builtin operator,
    /// name: the name of the constructor,
    /// argTypes: the argument types of the constructor (typically other sygus
    /// datatype types).
    /// spc: the print callback (for custom printing of this node),
    /// weight: the weight of this constructor.
    ///
    /// It should be the case that argTypes are sygus datatype types (possibly
    /// unresolved) that encode the arguments of the builtin operator. That is,
    /// if op is the builtin ADD operator, then argTypes could contain 2+
    /// sygus datatype types that encode integer.
    pub fn addConstructor(
        &mut self,
        op: &Node,
        name: &str,
        argTypes: &[TypeNode],
        weight: Option<i32>,
    ) {
        self.d_cons.push(SygusDatatypeConstructor::default());
        let back = self.d_cons.last_mut().expect("the constructor just added");
        back.d_op = op.clone();
        back.d_name = name.to_string();
        back.d_argTypes = argTypes.to_vec();
        back.d_weight = weight.unwrap_or(-1);
    }

    /// Add constructor that encodes an application of builtin kind k. Like above,
    /// the arguments argTypes should correspond to sygus datatypes that encode
    /// the types of the arguments of the kind.
    pub fn addConstructor_kind(
        &mut self,
        nm: &NodeManager,
        k: Kind,
        argTypes: &[TypeNode],
        weight: Option<i32>,
    ) {
        self.addConstructor(
            &Node::from(&nm.operatorOf(k)),
            &kindToString(k),
            argTypes,
            weight,
        );
    }

    /// This adds a constructor that corresponds to the any constant constructor
    /// for the given (builtin) type tn.
    pub fn addAnyConstantConstructor(&mut self, tn: &TypeNode) {
        let nm = tn.getNodeManager();
        let sm = nm.getSkolemManager();
        // add an "any constant" proxy variable
        let av = sm.mkInternalSkolemFunction(InternalSkolemId::SYGUS_ANY_CONSTANT, tn, None);
        let cname = format!("{}_any_constant", self.getName());
        let builtinArg: Vec<TypeNode> = vec![tn.clone()];
        self.addConstructor(&av, &cname, &builtinArg, Some(0));
    }

    /// Get the number of constructors added to this class so far
    pub fn getNumConstructors(&self) -> usize {
        self.d_cons.len()
    }

    /// Get constructor at index i
    pub fn getConstructor(&self, i: u32) -> &SygusDatatypeConstructor {
        Assert!((i as usize) < self.d_cons.len());
        &self.d_cons[i as usize]
    }

    /// builds a datatype with the information in the type object
    ///
    /// sygusType: the builtin type that this datatype encodes,
    /// sygusVars: the formal argument list of the function-to-synthesize,
    /// allowConst: whether the grammar corresponding to this datatype allows
    /// any constant,
    /// allowAll: whether the grammar corresponding to this datatype allows
    /// any term.
    pub fn initializeDatatype(
        &mut self,
        sygusType: &TypeNode,
        sygusVars: &Node,
        allowConst: bool,
        allowAll: bool,
    ) {
        // should not have initialized (set sygus) yet
        Assert!(!self.isInitialized());
        // should have added a constructor
        Assert!(allowAll || allowConst || !self.d_cons.is_empty());
        // Use the sygus type to not lose reference to the original types (Bool,
        // Int, etc)
        self.d_dt
            .setSygus(sygusType, sygusVars, allowConst, allowAll);
        for c in &self.d_cons {
            // add (sygus) constructor
            self.d_dt
                .addSygusConstructor(&c.d_op, &c.d_name, &c.d_argTypes, Some(c.d_weight));
        }
    }

    /// Get the sygus datatype initialized by this class
    pub fn getDatatype(&self) -> &DType {
        // should have initialized by this point
        Assert!(self.isInitialized());
        &self.d_dt
    }

    /// is initialized
    pub fn isInitialized(&self) -> bool {
        self.d_dt.isSygus()
    }
}
