//! Port of src/expr/elim_witness_converter.{h,cpp}.
//!
//! Implementation of witness elimination node conversion
//!
//! eikon: `getNormalFormFor` is virtual, `postConvert` calls it, and the one
//! class derived from this one, PreprocessElimWitnessNodeConverter (in
//! theory/quantifiers/cegqi/ceg_instantiator), overrides it. So
//! ElimWitnessNodeConverter is a trait over NodeConverter, with its members
//! in `ElimWitnessNodeConverter_data`, and its override of `postConvert` is
//! the function `ElimWitnessNodeConverter_postConvert` (docs/porting.md,
//! "Conventions decided by an agent"). The axioms are in a `RefCell`, as the
//! converter's callbacks take `&self`. Left out, as nothing reads it
//! (docs/cvc5-changes.md, "Code that nothing reaches"): the local `pats` of
//! `postConvert`.

use std::cell::{Ref, RefCell};
use std::rc::Rc;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::include::cvc5::cvc5_proof_rule::ProofRule;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::proof::valid_witness_proof_generator::ValidWitnessProofGenerator;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::quantifiers_attributes::QuantAttributes;
use crate::util::rational::Rational;

/// The members of ElimWitnessNodeConverter.
pub struct ElimWitnessNodeConverter_data {
    pub base: EnvObj,
    pub nc: NodeConverter_data,
    /// The list of axioms introduced by eliminating witness
    d_axioms: RefCell<Vec<Node>>,
}

impl ElimWitnessNodeConverter_data {
    /// Eliminate witness terms.
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let nc = NodeConverter_data::new(&base.nodeManager(), None);
        Self {
            base,
            nc,
            d_axioms: RefCell::default(),
        }
    }
}

/// Node converter to eliminate all terms of kind WITNESS. Each term replaced
/// in this way is captured by a skolem that witnesses the axiom for that
/// witness.
///
/// Witness terms are required to track their justification as part of their
/// AST. In particular, it is required that all terms of kind WITNESS are
/// given an instantiation attribute of the form:
///   (INST_ATTRIBUTE "witness" (SEXPR r a1 ... an))
/// where r is the (integer value of) a proof rule and a1...an are arguments
/// to that proof rule. This instantiation attribute is always constructed
/// assuming that ValidWitnessProofGenerator
/// (proof/valid_witness_proof_generator.h) is used to construct the witness
/// terms. These annotations are expected to be robust to rewriting and
/// substitution, e.g. rewriting (SEXPR r a1 ... an) does not change whether
/// it is a valid input to the definition of a proof rule. (Note this is not
/// the case for ProofRule::EXISTS_INV_CONDITION, which is why
/// ProofRule::MACRO_EXISTS_INV_CONDITION is used internally).
///
/// For each witness of this form, we replace the witness by its
/// corresponding skolem and collect its corresponding axiom, defining what
/// lemma we can assume about it, which can be retrieved via ::getAxioms in
/// this class.
///
/// Note that we use WITNESS terms for two reasons:
/// (1) (witness x (= x t)) can naturally rewrite to t, which we wish to
/// infer when applicable by substitution + rewriting.
/// (2) witness terms trigger this class to recognize when axioms should be
/// added as lemmas. In other words, at the moment witness terms are
/// eliminated, we ensure their axiom is recorded as well.
///
/// eikon: cvc5 at the pin has neither of the two rules named above.
pub trait ElimWitnessNodeConverter: NodeConverter {
    fn ElimWitnessNodeConverter_data(&self) -> &ElimWitnessNodeConverter_data;

    /// Get the axioms
    fn getAxioms(&self) -> Ref<'_, Vec<Node>> {
        self.ElimWitnessNodeConverter_data().d_axioms.borrow()
    }

    /// Get the normal form of a quantified formula for which we are
    /// introducing a skolem variable based on eliminating a witness term.
    fn getNormalFormFor(&self, q: &Node) -> Node {
        q.clone()
    }
}

/// ElimWitnessNodeConverter's override of NodeConverter's `postConvert`:
/// convert node n as described above during post-order traversal.
pub fn ElimWitnessNodeConverter_postConvert<T: ElimWitnessNodeConverter + ?Sized>(
    this: &T,
    n: &Node,
) -> Node {
    if n.getKind() == Kind::WITNESS {
        let data = this.ElimWitnessNodeConverter_data();
        let nm = data.base.nodeManager();
        let mut k = Node::null();
        if n.getNumChildren() == 3 {
            // see if it has a proof specification marking, in which case we
            // can introduce a skolem and axiom in the proper way
            Assert!(n[2].getKind() == Kind::INST_PATTERN_LIST);
            let mut r = ProofRule::UNKNOWN;
            let mut args: Vec<Node> = Vec::new();
            if ValidWitnessProofGenerator::getProofSpec(&Node::from(&n[2][0]), &mut r, &mut args) {
                k = ValidWitnessProofGenerator::mkSkolem(&nm, r, &args);
                let ax = ValidWitnessProofGenerator::mkAxiom(&nm, &k, r, &args);
                Assert!(!ax.isNull());
                if !ax.isNull() {
                    data.d_axioms.borrow_mut().push(ax);
                }
            }
        }
        if k.isNull() {
            let skm = nm.getSkolemManager();
            let mut nchildren: Vec<Node> = n.begin().map(Node::from).collect();
            nchildren[1] = nchildren[1].notNode();
            // must mark that the quantified formula cannot be eliminated by
            // rewriting, so that the form of the quantified formula is
            // preserved for the introduction below.
            let psan = QuantAttributes::mkAttrPreserveStructure(&nm);
            let ipl = nm.mkNode(Kind::INST_PATTERN_LIST, (&psan,));
            nchildren.push(ipl);
            // make the quantified formula
            let q = nm.mkNode(Kind::FORALL, &nchildren);
            let qn = this.getNormalFormFor(&q);
            // should still be a FORALL due to above
            Assert!(qn.getKind() == Kind::FORALL);
            k = skm.mkSkolemFunction_cacheVals(
                SkolemId::QUANTIFIERS_SKOLEMIZE,
                &[qn.clone(), nm.mkConstInt(&Rational::from(0))],
            );
            // save the non-normalized version, which makes it easier to e.g.
            // track proofs
            data.d_axioms.borrow_mut().push(q.notNode());
        }
        return k;
    }
    n.clone()
}
