//! Port of src/rewriter/rewrite_db_term_process.{h,cpp}.
//!
//! RewriteDb term processor.
//!
//! The pointers that RewriteDbNodeConverter keeps to the proof generator and
//! the proof of its caller are `Weak`s, and ProofRewriteDbNodeConverter
//! holds its term context, generator and proof in `Rc`s (docs/porting.md,
//! "Ownership is cvc5's").

use std::rc::{Rc, Weak};

use crate::expr::aci_norm::getACINormalForm;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::expr::term_context::{TermContext, WithinKindTermContext};
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::builtin::generic_op::GenericOp;
use crate::theory::bv::utils as bv_utils;
use crate::theory::datatypes::theory_datatypes_utils as dt_utils;
use crate::theory::strings::theory_strings_utils::utils as strings_utils;
use crate::theory::uf::function_const::FunctionConst;
use crate::theory::uf::theory_uf_rewriter::TheoryUfRewriter;
use crate::util::bitvector::BitVector;
use crate::util::string::String;
use crate::{Assert, ProofRule, Rational, attribute};

/// The desired AST of terms in our DSL rewrite rule proof reconstruction can be
/// different than the default representation of terms in cvc5. These
/// differences include:
/// (1) cvc5 has (word) string literals; the DSL assumes these are
/// concatenations of constants, e.g. "ABC" is the term (str.++ "A" "B" "C").
/// (2) Constant bitvectors are lifted to CONST_BITVECTOR_SYMBOLIC.
/// (3) Indexed operators are lifted to APPLY_INDEXED_SYMBOLIC.
/// (4) Quantifier patterns are dropped.
/// (5) APPLY_UF is converted to HO_APPLY chains.
/// (6) Function constants are converted to lambdas.
/// (7) Annotations are applied to parametric datatype constructors.
/// (8) NONLINEAR_MULT is reverted to MULT.
///
/// This node converter converts from the default representation of cvc5 terms
/// to the representation of terms required by the DSL proof reconstruction
/// algorithm.
///
/// Note that (3) is applied only when liftIndexed is true, which is the case
/// for the internal search of the DSL proof reconstruction algorithm, where it
/// is required for matching against the left hand side of RARE rules. It is
/// *not* applied when this class is used to define the semantics of
/// ProofRule::ENCODE_EQ_INTRO, since APPLY_INDEXED_SYMBOLIC has no counterpart
/// in external proof formats. Instead, applications of APPLY_INDEXED_SYMBOLIC
/// are folded back to their concrete representation (see
/// IndexedOpFoldNodeConverter) when the proof is constructed.
///
/// Notice that this converter is independent of the end target proof checker,
/// and thus we do not do any target-specific processing (e.g. converting to
/// curried form).
pub struct RewriteDbNodeConverter {
    pub base: NodeConverter_data,
    /// Whether we lift indexed operators to APPLY_INDEXED_SYMBOLIC
    d_liftIndexed: bool,
    /// A pointer to a TConvProofGenerator, if proof producing
    d_tpg: Option<Weak<TConvProofGenerator>>,
    /// A CDProof, if proof producing
    d_proof: Option<Weak<CDProof>>,
}

impl RewriteDbNodeConverter {
    /// @param nm The node manager.
    /// @param liftIndexed Whether indexed operators are lifted to
    /// APPLY_INDEXED_SYMBOLIC, see (3) above.
    /// @param tpg The proof generator, if proof producing.
    /// @param p The proof, if proof producing.
    ///
    /// The latter two arguments are used internally if we are proof producing
    /// via ProofRewriteDbNodeConverter.
    pub fn new(
        nm: &NodeManager,
        liftIndexed: Option<bool>,
        tpg: Option<&Rc<TConvProofGenerator>>,
        p: Option<&Rc<CDProof>>,
    ) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
            d_liftIndexed: liftIndexed.unwrap_or(false),
            d_tpg: tpg.map(Rc::downgrade),
            d_proof: p.map(Rc::downgrade),
        }
    }

    /// Record that n ---> ret, justifiable by proof rule r.
    fn recordProofStep(&self, n: &Node, ret: &Node, r: ProofRule) {
        let Some(tpg) = &self.d_tpg else {
            return;
        };
        if n == ret {
            return;
        }
        let tpg = tpg.upgrade().expect("the proof generator is gone");
        Assert!(self.d_proof.is_some());
        match r {
            ProofRule::ACI_NORM => {
                tpg.addRewriteStep_rule(n, ret, r, &[], &[n.eqNode(&TNode::from(ret))], None, None);
            }
            ProofRule::EVALUATE => {
                // Evaluate step in reverse, using d_proof as an intermediate step.
                // For instance, we require proving "ABC" = (str.++ "A" "B" "C").
                // We prove this by
                // ---------------------------- EVALUATE
                // (str.++ "A" "B" "C") = "ABC"
                // ----------------------------- SYMM
                // "ABC" = (str.++ "A" "B" "C")
                let proof = self
                    .d_proof
                    .as_ref()
                    .unwrap()
                    .upgrade()
                    .expect("the proof is gone");
                let eq = ret.eqNode(&TNode::from(n));
                proof.addStep(
                    &eq,
                    ProofRule::EVALUATE,
                    &[],
                    std::slice::from_ref(ret),
                    false,
                    crate::proof::proof_generator::CDPOverwrite::ASSUME_ONLY,
                );
                let pg: Rc<dyn ProofGenerator> = proof;
                tpg.addRewriteStep(n, ret, Some(&pg), None, None, None, None);
            }
            ProofRule::ENCODE_EQ_INTRO => {
                tpg.addRewriteStep_rule(n, ret, r, &[], std::slice::from_ref(n), None, None);
            }
            _ => {}
        }
    }
}

impl NodeConverter for RewriteDbNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }

    /// This converts the node n to the internal shape that it should be in
    /// for the DSL proof reconstruction algorithm.
    fn postConvert(&self, n: &Node) -> Node {
        let nm = &self.base.d_nm;
        let k = n.getKind();
        if k == Kind::CONST_STRING {
            // "ABC" is (str.++ "A" "B" "C")
            let vec = n.getConst::<String>().getVec().clone();
            if vec.len() <= 1 {
                return n.clone();
            }
            let children: Vec<Node> = vec
                .iter()
                .map(|c| nm.mkConst(&String::new(vec![*c])))
                .collect();
            let ret = nm.mkNode(Kind::STRING_CONCAT, &children);
            self.recordProofStep(n, &ret, ProofRule::EVALUATE);
            return ret;
        } else if k == Kind::CONST_SEQUENCE {
            let ret = strings_utils::mkConcatForConstSequence(n);
            self.recordProofStep(n, &ret, ProofRule::ENCODE_EQ_INTRO);
            return ret;
        } else if k == Kind::NONLINEAR_MULT {
            // NONLINEAR_MULT and MULT are the same
            let children: Vec<Node> = n.begin().map(Node::from).collect();
            let ret = nm.mkNode(Kind::MULT, &children);
            self.recordProofStep(n, &ret, ProofRule::ENCODE_EQ_INTRO);
            return ret;
        } else if k == Kind::CONST_BITVECTOR {
            // (_ bv N M) is (bv N M)
            let children = vec![
                nm.mkConstInt(&Rational::from(n.getConst::<BitVector>().toInteger())),
                nm.mkConstInt(&Rational::from(bv_utils::getSize(&TNode::from(n)))),
            ];
            let ret = nm.mkNode(Kind::CONST_BITVECTOR_SYMBOLIC, &children);
            self.recordProofStep(n, &ret, ProofRule::EVALUATE);
            return ret;
        } else if k == Kind::FUNCTION_ARRAY_CONST {
            let ret = FunctionConst::toLambda(&TNode::from(n));
            self.recordProofStep(n, &ret, ProofRule::ENCODE_EQ_INTRO);
            return ret;
        } else if k == Kind::FORALL {
            // ignore annotation
            if n.getNumChildren() == 3 {
                let ret = nm.mkNode(Kind::FORALL, (&n[0], &n[1]));
                self.recordProofStep(n, &ret, ProofRule::ENCODE_EQ_INTRO);
                return ret;
            }
        } else if k == Kind::APPLY_UF {
            let ret = TheoryUfRewriter::getHoApplyForApplyUf(&TNode::from(n));
            self.recordProofStep(n, &ret, ProofRule::ENCODE_EQ_INTRO);
            return ret;
        } else if k == Kind::APPLY_CONSTRUCTOR {
            // We apply annotations to parametric datatype constructors, which is
            // a no-op based on our proof signature.
            let tn = n.getType(None);
            if tn.isParametricDatatype() && n.getOperator().getKind() != Kind::APPLY_TYPE_ASCRIPTION
            {
                let op = n.getOperator();
                let index = dt_utils::indexOf(&op);
                // get the constructor object
                let dtc = dt_utils::datatypeOf(&op).index(index);
                // create ascribed constructor type
                let op_new = dtc.getInstantiatedConstructor(&tn);
                // make new node
                let mut children = vec![op_new];
                children.extend(n.begin().map(Node::from));
                let inr = nm.mkNode(Kind::APPLY_CONSTRUCTOR, &children);
                self.recordProofStep(n, &inr, ProofRule::ENCODE_EQ_INTRO);
                return inr;
            }
        }
        // convert indexed operators to symbolic, if applicable. An operator with no
        // indices, e.g. the one of (table.project A), has nothing to make symbolic.
        if self.d_liftIndexed && GenericOp::isNumeralIndexedOperatorKind(k) {
            let mut indices = GenericOp::getIndicesForOperator(k, &n.getOperator());
            if !indices.is_empty() {
                indices.insert(0, nm.mkConst(&GenericOp::new(k)));
                indices.extend(n.begin().map(Node::from));
                let ret = nm.mkNode(Kind::APPLY_INDEXED_SYMBOLIC, &indices);
                self.recordProofStep(n, &ret, ProofRule::ENCODE_EQ_INTRO);
                return ret;
            }
        }
        // since string constants are converted to concatenation terms, we ensure
        // these are flattened using ACI_NORM. This ensures (str.++ "AB" x) is
        // handled as (str.++ "A" "B" x), not (str.++ (str.++ "A" "B") x).
        if k == Kind::STRING_CONCAT {
            let nacc = getACINormalForm(n);
            self.recordProofStep(n, &nacc, ProofRule::ACI_NORM);
            return nacc;
        }
        n.clone()
    }

    /// Should we traverse n?
    fn shouldTraverse(&self, n: &Node) -> bool {
        n.getKind() != Kind::INST_PATTERN_LIST
    }
}

struct HasIndexedSymbolicTag;
struct HasIndexedSymbolicComputedTag;
// Attribute true for terms containing APPLY_INDEXED_SYMBOLIC
attribute!(HasIndexedSymbolicAttr = Attribute<HasIndexedSymbolicTag, bool>);
attribute!(HasIndexedSymbolicComputedAttr = Attribute<HasIndexedSymbolicComputedTag, bool>);

/// Folds applications of indexed operators whose indices are given as explicit
/// arguments (APPLY_INDEXED_SYMBOLIC) to their concrete representation, e.g.
///   (APPLY_INDEXED_SYMBOLIC (extract) 3 0 x)
/// is converted to
///   ((_ extract 3 0) x).
/// This is the inverse of the lifting performed by RewriteDbNodeConverter, see
/// (3) in its documentation above. Subterms whose indices do not evaluate to
/// numeral constants are left unchanged.
///
/// This class is used to map the terms occurring in the internal search of the
/// DSL proof reconstruction algorithm back to their concrete representation,
/// which is the representation used in proofs. It is also used to define the
/// semantics of ProofRule::DSL_REWRITE.
pub struct IndexedOpFoldNodeConverter {
    pub base: NodeConverter_data,
}

impl IndexedOpFoldNodeConverter {
    pub fn new(nm: &NodeManager) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
        }
    }

    /// Convenience method, folds n using a fresh converter. Should be used only
    /// when a persistent instance of this class is not available, since it does
    /// not benefit from caching across calls.
    pub fn fold(nm: &NodeManager, n: &Node) -> Node {
        // check first, to avoid allocating the caches of the converter in the
        // (common) case where there is nothing to fold
        if !Self::hasIndexedSymbolic(&TNode::from(n)) {
            return n.clone();
        }
        let c = IndexedOpFoldNodeConverter::new(nm);
        c.convert(n, None)
    }

    /// Does n contain a subterm of kind APPLY_INDEXED_SYMBOLIC, i.e. is there
    /// anything to fold in n? The result of this method is cached as an attribute
    /// on n, since it is queried often on the same terms during DSL proof
    /// reconstruction.
    pub fn hasIndexedSymbolic(n: &TNode) -> bool {
        let mut visit: Vec<TNode> = vec![n.clone()];
        loop {
            let cur = visit.last().unwrap().clone();
            if cur.getAttribute(HasIndexedSymbolicComputedAttr) {
                visit.pop();
            } else if cur.getKind() == Kind::APPLY_INDEXED_SYMBOLIC {
                visit.pop();
                cur.setAttribute(HasIndexedSymbolicAttr, true);
                cur.setAttribute(HasIndexedSymbolicComputedAttr, true);
            } else {
                // otherwise, compute based on the operator and children, which we visit
                // if they have not been computed yet
                let mut computed = true;
                let mut hasIs = false;
                if cur.hasOperator() {
                    let op = cur.getOperator();
                    if op.getAttribute(HasIndexedSymbolicComputedAttr) {
                        hasIs = op.getAttribute(HasIndexedSymbolicAttr);
                    } else {
                        computed = false;
                        visit.push(TNode::from(&op));
                    }
                }
                for cn in cur.begin() {
                    if cn.getAttribute(HasIndexedSymbolicComputedAttr) {
                        hasIs = hasIs || cn.getAttribute(HasIndexedSymbolicAttr);
                    } else {
                        computed = false;
                        visit.push(cn.clone());
                    }
                }
                if computed {
                    visit.pop();
                    cur.setAttribute(HasIndexedSymbolicAttr, hasIs);
                    cur.setAttribute(HasIndexedSymbolicComputedAttr, true);
                }
            }
            if visit.is_empty() {
                break;
            }
        }
        n.getAttribute(HasIndexedSymbolicAttr)
    }
}

impl NodeConverter for IndexedOpFoldNodeConverter {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }

    /// Fold n, see class documentation above.
    fn postConvert(&self, n: &Node) -> Node {
        if n.getKind() == Kind::APPLY_INDEXED_SYMBOLIC {
            // note this returns n itself if the indices are not numeral constants
            return GenericOp::getConcreteApp(n);
        }
        n.clone()
    }
}

/// A proof producing version of the above class
pub struct ProofRewriteDbNodeConverter {
    base: EnvObj,
    /// Term context matching the policy for the converter above
    ///
    /// eikon: read only through the `Weak` that d_tpg keeps.
    #[allow(dead_code)]
    d_wktc: Rc<dyn TermContext>,
    /// A pointer to a TConvProofGenerator, if proof producing
    d_tpg: Rc<TConvProofGenerator>,
    /// A CDProof
    d_proof: Rc<CDProof>,
}

impl ProofRewriteDbNodeConverter {
    pub fn new(env: &Rc<Env>) -> Self {
        let d_wktc: Rc<dyn TermContext> =
            Rc::new(WithinKindTermContext::new(Kind::INST_PATTERN_LIST));
        // must rewrite within operators
        let d_tpg = Rc::new(TConvProofGenerator::new(
            env,
            None,
            Some(TConvPolicy::FIXPOINT),
            Some(TConvCachePolicy::NEVER),
            Some("ProofRewriteDb"),
            Some(&d_wktc),
            Some(true),
        ));
        let pnm = env
            .getProofNodeManager()
            .expect("ProofRewriteDbNodeConverter needs proofs");
        let d_proof = Rc::new(CDProof::new(&pnm, None, "CDProof", true));
        Self {
            base: EnvObj::new(env),
            d_wktc,
            d_tpg,
            d_proof,
        }
    }

    /// Return the proof of the conversion of n based on the above class.
    /// Specifically, this returns a proof of
    ///   n = RewriteDbNodeConverter::convert(n).
    /// The returned proof is a term conversion proof whose small steps are
    /// EVALUATE, ACI_NORM and ENCODE_EQ_INTRO.
    pub fn convert(&self, n: &Node) -> Option<Pf> {
        let rdnc = RewriteDbNodeConverter::new(
            &self.base.nodeManager(),
            Some(false),
            Some(&self.d_tpg),
            Some(&self.d_proof),
        );
        let nr = rdnc.convert(n, None);
        let equiv = n.eqNode(&TNode::from(&nr));
        self.d_tpg.getProofFor(&equiv)
    }
}
