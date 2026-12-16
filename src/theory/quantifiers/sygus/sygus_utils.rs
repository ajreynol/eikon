//! Port of src/theory/quantifiers/sygus/sygus_utils.{h,cpp}.
//!
//! Generic sygus utilities.
//!
//! eikon: the overloads of `mkSygusConjecture` are `mkSygusConjecture`
//! (with instantiation attributes), `mkSygusConjecture_noattr` and
//! `mkSygusConjecture_solved`; those of `getOrMkSygusArgumentList` are
//! `getOrMkSygusArgumentList` and `getOrMkSygusArgumentList_vec`.

use crate::base::ostream::stringstream;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm as expr;
use crate::expr::node_manager::NodeManager;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::theory::datatypes::sygus_datatype_utils as dutils;
use crate::theory::quantifiers::quantifiers_attributes::SygusAttribute;
use crate::{Assert, Kind, attribute, stream};

/// Attribute for specifying a solution for a function-to-synthesize. This is
/// used for marking certain functions that we have solved for, e.g. during
/// preprocessing.
struct SygusSolutionAttributeId;
attribute!(SygusSolutionAttribute = Attribute<SygusSolutionAttributeId, Node>);

/// Attribute for associating a function-to-synthesize with a first order
/// variable whose type is a sygus datatype type that encodes its grammar.
struct SygusSynthGrammarAttributeId;
attribute!(SygusSynthGrammarAttribute = Attribute<SygusSynthGrammarAttributeId, Node>);

/// Attribute for associating a function-to-synthesize with its formal
/// argument list.
struct SygusSynthFunVarListAttributeId;
attribute!(SygusSynthFunVarListAttribute = Attribute<SygusSynthFunVarListAttributeId, Node>);

pub struct SygusUtils;

impl SygusUtils {
    /// Make (negated) sygus conjecture of the form
    ///   forall fs. conj
    /// with instantiation attributes in iattrs. Notice that the marker for
    /// sygus conjecture is automatically prepended to this list.
    ///
    /// @param fs The functions
    /// @param conj The (negated) conjecture body
    /// @param iattrs The attributes of the conjecture. Notice this does not
    /// require the "sygus attribute" marker, which is automatically generated
    /// by this method.
    pub fn mkSygusConjecture(nm: &NodeManager, fs: &[Node], conj: &Node, iattrs: &[Node]) -> Node {
        Assert!(!fs.is_empty());
        let sygusVar = NodeManager::mkDummySkolem("sygus", &conj.getType(None), None);
        sygusVar.setAttribute(SygusAttribute, true);
        let mut ipls: Vec<Node> = vec![nm.mkNode(Kind::INST_ATTRIBUTE, (&sygusVar,))];
        // insert the remaining instantiation attributes
        ipls.extend(iattrs.iter().cloned());
        let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, &ipls);
        let bvl = nm.mkNode(Kind::BOUND_VAR_LIST, fs);
        nm.mkNode(Kind::FORALL, (&bvl, conj, &ipl))
    }

    /// Same as above, without auxiliary instantiation attributes
    pub fn mkSygusConjecture_noattr(nm: &NodeManager, fs: &[Node], conj: &Node) -> Node {
        let iattrs: Vec<Node> = Vec::new();
        Self::mkSygusConjecture(nm, fs, conj, &iattrs)
    }

    /// Make conjecture, with a set of solved functions. In particular,
    /// solvedf is a substitution of the form { f1 -> t1, ... fn -> tn } where
    /// each f1 ... fn are in fs.
    ///
    /// In the implementation, solutions for solved functions are stored
    /// in the instantiation attribute list of the returned conjecture.
    pub fn mkSygusConjecture_solved(
        nm: &NodeManager,
        fs: &[Node],
        conj: &Node,
        solvedf: &Subs,
    ) -> Node {
        Assert!(!fs.is_empty());
        Assert!(conj.getType(None).isBoolean());
        let mut iattrs: Vec<Node> = Vec::new();
        // take existing properties, without the previous solves
        let btn = nm.booleanType();
        // add the current solves, which should be a superset of the previous
        // ones
        for i in 0..solvedf.size() {
            let eq = solvedf.getEquality(i);
            let var = NodeManager::mkDummySkolem("solved", &btn, None);
            var.setAttribute(SygusSolutionAttribute, eq);
            let ipv = nm.mkNode(Kind::INST_ATTRIBUTE, (&var,));
            iattrs.push(ipv);
        }
        Self::mkSygusConjecture(nm, fs, conj, &iattrs)
    }

    /// Decompose (negated) sygus conjecture.
    ///
    /// @param q The (negated) sygus conjecture to decompose, of kind FORALL
    /// @param fs The functions-to-synthesize
    /// @param unsf The functions that have not been marked as solved.
    /// @param solvedf The substitution corresponding to the solved functions.
    ///
    /// The vector unsf and the domain of solved are a parition of fs.
    pub fn decomposeSygusConjecture(
        q: &Node,
        fs: &mut Vec<Node>,
        unsf: &mut Vec<Node>,
        solvedf: &Subs,
    ) {
        Assert!(q.getKind() == Kind::FORALL);
        Assert!(q.getNumChildren() == 3);
        let ipl = Node::from(&q[2]);
        Assert!(ipl.getKind() == Kind::INST_PATTERN_LIST);
        fs.extend(q[0].begin().map(Node::from));
        for ip in ipl.begin() {
            if ip.getKind() == Kind::INST_ATTRIBUTE {
                let ipv = Node::from(&ip[0]);
                // does it specify a sygus solution?
                if ipv.hasAttribute(SygusSolutionAttribute) {
                    let eq = ipv.getAttribute(SygusSolutionAttribute);
                    Assert!(fs.contains(&Node::from(&eq[0])));
                    solvedf.addEquality(&eq);
                }
            }
        }
        // add to unsolved functions
        for f in fs.iter() {
            if !solvedf.contains(f) {
                unsf.push(f.clone());
            }
        }
    }

    /// Decompose the negated body. This takes as input the body of the
    /// negated sygus conjecture, which is of the form (NOT (FORALL V G)) or
    /// quantifier-free formula G. It returns the conjecture without quantified
    /// variables (G), and adds the quantified variables (V) to vs.
    pub fn decomposeSygusBody(conj: &Node, vs: &mut Vec<Node>) -> Node {
        if conj.getKind() == Kind::NOT && conj[0].getKind() == Kind::FORALL {
            vs.extend(conj[0][0].begin().map(Node::from));
            return conj[0][1].negate();
        }
        conj.clone()
    }

    /// Set the formal argument list for a function-to-synthesize.
    pub fn setSygusArgumentList(f: &Node, bvl: &Node) {
        if !bvl.isNull() {
            // use an attribute to mark its bound variable list
            f.setAttribute(SygusSynthFunVarListAttribute, bvl.clone());
        }
    }

    /// Get the formal argument list for a function-to-synthesize. This
    /// returns a node of kind BOUND_VAR_LIST that corresponds to the formal
    /// argument list of the function to synthesize.
    ///
    /// Note that if f is constant, then this returns null, since f has no
    /// arguments in this case.
    pub fn getOrMkSygusArgumentList(f: &Node) -> Node {
        let nm = f.getNodeManager();
        let mut sfvl = f.getAttribute(SygusSynthFunVarListAttribute);
        if sfvl.isNull() && f.getType(None).isFunction() {
            let argTypes = f.getType(None).getArgTypes();
            // make default variable list if none was specified by input
            let mut bvs: Vec<Node> = Vec::new();
            for (j, at) in argTypes.iter().enumerate() {
                let mut ss = stringstream::new();
                stream!(&mut ss, "arg", j);
                bvs.push(NodeManager::mkBoundVar(&ss.str(), at));
            }
            sfvl = nm.mkNode(Kind::BOUND_VAR_LIST, &bvs);
            f.setAttribute(SygusSynthFunVarListAttribute, sfvl.clone());
        }
        sfvl
    }

    /// Same as above, but adds the variables to formals.
    pub fn getOrMkSygusArgumentList_vec(f: &Node, formals: &mut Vec<Node>) {
        let sfvl = Self::getOrMkSygusArgumentList(f);
        if !sfvl.isNull() {
            formals.extend(sfvl.begin().map(Node::from));
        }
    }

    /// Wrap a solution sol for f in the proper lambda, return the lambda
    /// expression. Notice the returned expression is sol itself if f has no
    /// formal arguments.
    pub fn wrapSolution(f: &Node, sol: &Node) -> Node {
        let mut sol = sol.clone();
        let al = Self::getOrMkSygusArgumentList(f);
        if !al.isNull() {
            sol = sol.getNodeManager().mkNode(Kind::LAMBDA, (&al, &sol));
        }
        Assert!(!expr::hasFreeVar(&TNode::from(&sol)));
        sol
    }

    /// Set the sygus datatype type that encodes the syntax restrictions for
    /// function-to-synthesize f.
    pub fn setSygusType(f: &Node, tn: &TypeNode) {
        Assert!(!tn.isNull());
        Assert!(Self::getSygusType(f).isNull());
        let sym = NodeManager::mkBoundVar("sfproxy", tn);
        // use an attribute to mark its grammar
        f.setAttribute(SygusSynthGrammarAttribute, sym);
    }

    /// Get the sygus datatype type that encodes the syntax restrictions for
    /// function-to-synthesize f.
    pub fn getSygusType(f: &Node) -> TypeNode {
        let gv = f.getAttribute(SygusSynthGrammarAttribute);
        if !gv.isNull() {
            return gv.getType(None);
        }
        TypeNode::null()
    }

    /// Makes an arbitrary term as a solution for f, possibly using its sygus
    /// type if it has one.
    pub fn mkSygusTermFor(f: &Node) -> Node {
        let tn = Self::getSygusType(f);
        let bvl = Self::getOrMkSygusArgumentList(f);
        let nm = f.getNodeManager();
        if tn.isNull() {
            let mut ret;
            if f.getType(None).isFunction() {
                Assert!(!bvl.isNull());
                ret = NodeManager::mkGroundValue(&f.getType(None).getRangeType());
                // give the appropriate variable list
                ret = nm.mkNode(Kind::LAMBDA, (&bvl, &ret));
            } else {
                ret = NodeManager::mkGroundValue(&f.getType(None));
            }
            return ret;
        }
        let mut ret = NodeManager::mkGroundValue(&tn);
        // use external=true
        ret = dutils::sygusToBuiltin(&ret, Some(true));
        if !bvl.isNull() {
            ret = nm.mkNode(Kind::LAMBDA, (&bvl, &ret));
        }
        ret
    }
}
