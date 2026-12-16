//! Port of src/theory/quantifiers/sygus/sygus_abduct.{h,cpp}.
//!
//! Sygus abduction utility, which transforms an arbitrary input into an
//! abduction problem.
//!
//! eikon: `SygusAbduct` has only a static method and an empty constructor,
//! so it is a unit struct. The `Trace` statements are not ported. The free
//! symbols of the assertions are collected in a hash set, which eikon
//! iterates in its own order (docs/porting.md, "Hash tables iterate in their
//! own order"); that order is the order of the arguments of the
//! abduct-to-synthesize.

use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::theory::datatypes::sygus_datatype_utils as dt_sygus_utils;
use crate::theory::quantifiers::quantifiers_attributes::{
    SygusSideConditionAttribute, SygusVarToTermAttribute,
};
use crate::theory::quantifiers::sygus::sygus_utils::SygusUtils;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, stream};

/// SygusAbduct
///
/// A utility that turns a set of quantifier-free assertions into
/// a sygus conjecture that encodes an abduction problem. In detail, if our
/// input formula is F( x ) for free symbols x, then we construct the sygus
/// conjecture:
///
/// exists A. forall x. ( A( x ) => ~F( x ) )
///
/// where A( x ) is a predicate over the free symbols of our input. In other
/// words, A( x ) is a sufficient condition for showing ~F( x ).
///
/// Another way to view this is A( x ) is any condition such that A( x ) ^ F( x )
/// is unsatisfiable.
///
/// A common use case is to find the weakest such A that meets the above
/// specification. We do this by streaming solutions (sygus-stream) for A
/// while filtering stronger solutions (sygus-filter-sol=strong). These
/// options are enabled by default when this preprocessing class is used
/// (sygus-abduct).
///
/// If the input F( x ) is partitioned into axioms Fa and negated conjecture Fc
/// Fa( x ) ^ Fc( x ), then the sygus conjecture we construct is:
///
/// exists A. ( exists y. A( y ) ^ Fa( y ) ) ^ forall x. ( A( x ) => ~F( x ) )
///
/// In other words, A( y ) must be consistent with our axioms Fa and imply
/// ~F( x ). We encode this conjecture using SygusSideConditionAttribute.
pub struct SygusAbduct;

impl SygusAbduct {
    /// Returns the sygus conjecture corresponding to the abduction problem for
    /// input problem (F above) given by asserts, and axioms (Fa above) given
    /// by axioms. Note that axioms is expected to be a subset of asserts.
    ///
    /// The argument name is the name for the abduct-to-synthesize.
    ///
    /// The type abdGType (if non-null) is a sygus datatype type that encodes
    /// the grammar that should be used for solutions of the abduction
    /// conjecture.
    ///
    /// The relationship between the free variables of asserts and the formal
    /// argument list of the abduct-to-synthesize are tracked by the attribute
    /// SygusVarToTermAttribute.
    ///
    /// In particular, solutions to the synthesis conjecture will be in the
    /// form of a closed term (lambda varlist. t). The intended solution, which
    /// is a term whose free variables are a subset of asserts, is the term
    /// t * { varlist -> SygusVarToTermAttribute(varlist) }.
    pub fn mkAbductionConjecture(
        nm: &NodeManager,
        name: &str,
        asserts: &[Node],
        axioms: &[Node],
        abdGType: &TypeNode,
    ) -> Node {
        let mut symset: HashSet<Node> = HashSet::default();
        for a in asserts {
            expr::getSymbols(&TNode::from(a), &mut symset);
        }

        let mut syms: Vec<Node> = Vec::new();
        let mut vars: Vec<Node> = Vec::new();
        let mut varlist: Vec<Node> = Vec::new();
        let mut varlistTypes: Vec<TypeNode> = Vec::new();
        for s in &symset {
            let tn = s.getType(None);
            if tn.isDatatypeConstructor()
                || tn.isDatatypeSelector()
                || tn.isDatatypeTester()
                || tn.isDatatypeUpdater()
            {
                // datatype symbols should be considered interpreted symbols
                // here, not (higher-order) variables.
                continue;
            }
            // Notice that we allow for non-first class (e.g. function)
            // variables here. This is applicable to the case where we are
            // doing get-abduct in a logic with UF.
            let mut ss = crate::base::ostream::stringstream::new();
            stream!(&mut ss, s);
            let var = NodeManager::mkBoundVar_type(&tn);
            syms.push(s.clone());
            vars.push(var);
            let vlv = NodeManager::mkBoundVar(&ss.str(), &tn);
            varlist.push(vlv.clone());
            varlistTypes.push(tn);
            // set that this variable encodes the term s
            vlv.setAttribute(SygusVarToTermAttribute, s.clone());
        }

        // make the abduction predicate to synthesize
        let abdType = if varlistTypes.is_empty() {
            nm.booleanType()
        } else {
            nm.mkPredicateType(&varlistTypes)
        };
        let abd = NodeManager::mkBoundVar(name, &abdType);

        // the sygus variable list
        let mut abvl = Node::null();
        // if provided, we will associate the provide sygus datatype type with
        // the function-to-synthesize. However, we must convert it so that its
        // free symbols are universally quantified.
        if !abdGType.isNull() {
            Assert!(abdGType.isDatatype() && abdGType.getDType().isSygus());

            // substitute the free symbols of the grammar with variables
            // corresponding to the formal argument list of the new sygus
            // datatype type.
            let abdGTypeS =
                dt_sygus_utils::substituteAndGeneralizeSygusType(abdGType, &syms, &varlist);

            Assert!(abdGTypeS.isDatatype() && abdGTypeS.getDType().isSygus());

            // Set the sygus grammar attribute to indicate that abdGTypeS
            // encodes the grammar for abd.
            SygusUtils::setSygusType(&abd, &abdGTypeS);

            // use the bound variable list from the new substituted grammar
            // type
            let agtsd = abdGTypeS.getDType();
            abvl = agtsd.getSygusVarList();
            Assert!(!abvl.isNull() && abvl.getKind() == Kind::BOUND_VAR_LIST);
        } else if !varlist.is_empty() {
            // the bound variable list of the abduct-to-synthesize is
            // determined by the variable list above
            abvl = nm.mkNode(Kind::BOUND_VAR_LIST, &varlist);
            // We do not set a grammar type for abd
            // (SygusSynthGrammarAttribute). Its grammar will be constructed
            // internally in the default way
        }

        let mut achildren: Vec<Node> = vec![abd.clone()];
        achildren.extend(vars.iter().cloned());
        let abdApp = if vars.is_empty() {
            abd.clone()
        } else {
            nm.mkNode(Kind::APPLY_UF, &achildren)
        };

        // set the sygus bound variable list
        SygusUtils::setSygusArgumentList(&abd, &abvl);

        let mut input = if asserts.len() == 1 {
            asserts[0].clone()
        } else {
            nm.mkNode(Kind::AND, asserts)
        };
        input = input.substitute_iter(&syms, &vars, None);
        // A(x) => ~input( x )
        input = nm.mkNode(Kind::OR, vec![abdApp.negate(), input.negate()]);

        let mut res = input.negate();
        if !vars.is_empty() {
            let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &vars);
            // exists x. ~( A( x ) => ~input( x ) )
            res = nm.mkNode(Kind::EXISTS, vec![bvl, res]);
        }
        // sygus attribute
        let mut aconj = if axioms.is_empty() {
            nm.mkConst(&true)
        } else if axioms.len() == 1 {
            axioms[0].clone()
        } else {
            nm.mkNode(Kind::AND, axioms)
        };
        aconj = aconj.substitute_iter(&syms, &vars, None);
        let mut sc = nm.mkNode(Kind::AND, vec![aconj, abdApp]);
        if !vars.is_empty() {
            let vbvl = nm.mkNode(Kind::BOUND_VAR_LIST, &vars);
            sc = nm.mkNode(Kind::EXISTS, vec![vbvl, sc]);
        }
        let sygusScVar = NodeManager::mkDummySkolem("sygus_sc", &nm.booleanType(), None);
        sygusScVar.setAttribute(SygusSideConditionAttribute, sc);
        let instAttr = nm.mkNode(Kind::INST_ATTRIBUTE, vec![sygusScVar]);
        // build in the side condition
        //   exists x. A( x ) ^ input_axioms( x )
        // as an additional annotation on the sygus conjecture. In other
        // words, the abducts A we procedure must be consistent with our
        // axioms.

        // forall A. exists x. ~( A( x ) => ~input( x ) )
        SygusUtils::mkSygusConjecture(nm, &[abd], &res, &[instAttr])
    }
}
