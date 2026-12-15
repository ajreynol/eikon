//! Port of src/theory/bv/bv_pp_assert.{h,cpp}.
//!
//! Method for handling cases of TheoryBv::ppAssert.
//!
//! BvPpAssert is a proof generator for the substitutions it adds, so it is
//! made in an `Rc` and keeps a `Weak` to itself (`d_this`), which it lends as
//! the generator (docs/porting.md, "Ownership").

use std::rc::{Rc, Weak};

use crate::context::cdhashmap::CDHashMap;
use crate::expr::node::{Node, TNode};
use crate::expr::skolem_manager::SkolemManager;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_generator::ProofGenerator;
use crate::proof::proof_node::Pf;
use crate::proof::trust_id::TrustId;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::bv::utils;
use crate::theory::trust_substitutions::TrustSubstitutionMap;
use crate::theory::valuation::Valuation;
use crate::{Assert, AssertEqual, DebugUnhandled, Kind, ProofRule};

/// A class for implementing TheoryBv::ppAssert along with its proof tracking.
pub struct BvPpAssert {
    base: EnvObj,
    /// The valuation proxy.
    d_valuation: Valuation,
    /// Mapping from solved equalities we gave to the substitution map and the
    /// trust node they were derived from.
    d_ppsolves: CDHashMap<Node, TrustNode>,
    /// Maps terms introduced by ppAssert to their original form that can be
    /// used in justification, e.g.
    /// (concat purifyX31 #b0) --> (concat (extract 3 1 x) #b0).
    d_origForm: CDHashMap<Node, Node>,
    /// eikon: this object, as the proof generator it gives.
    d_this: Weak<BvPpAssert>,
}

impl BvPpAssert {
    /// Constructor
    pub fn new(env: &Rc<Env>, val: &Valuation) -> Rc<Self> {
        Rc::new_cyclic(|this| {
            let base = EnvObj::new(env);
            let d_ppsolves = CDHashMap::new(&base.userContext());
            let d_origForm = CDHashMap::new(&base.userContext());
            Self {
                base,
                d_valuation: val.clone(),
                d_ppsolves,
                d_origForm,
                d_this: this.clone(),
            }
        })
    }

    /// Handles specific cases of ppAssert for theory of bit-vectors.
    /// Currently this is limited to solving based on extract applied to
    /// variables e.g.:
    /// (= (extract 3 1 x) #b00) becomes the substitution
    /// x -> (concat (extract 7 4 x) #b00 (extract 0 0 x))
    ///
    /// @param tin The incoming literal with its proof.
    /// @param outSubstitutions The substitutions to add to.
    /// @return true if we added a substitution to outSubstitutions
    pub fn ppAssert(&self, tin: &TrustNode, outSubstitutions: &TrustSubstitutionMap) -> bool {
        // Eliminate extract over bit-vector variables.
        //
        // Given x[h:l] = c, where c is a constant and x is a variable.
        //
        // We rewrite to:
        //
        // x = sk1::c       if l == 0, where bw(sk1) = bw(x)-1-h
        // x = c::sk2       if h == bw(x)-1, where bw(sk2) = l
        // x = sk1::c::sk2  otherwise, where bw(sk1) = bw(x)-1-h and bw(sk2) = l
        let node = self.base.rewrite(&tin.getNode());
        if (node[0].getKind() == Kind::BITVECTOR_EXTRACT && node[1].isConst())
            || (node[1].getKind() == Kind::BITVECTOR_EXTRACT && node[0].isConst())
        {
            let extract = if node[0].isConst() {
                Node::from(&node[1])
            } else {
                Node::from(&node[0])
            };
            if extract[0].isVar() {
                let c = if node[0].isConst() {
                    Node::from(&node[0])
                } else {
                    Node::from(&node[1])
                };

                let high = utils::getExtractHigh(&extract);
                let low = utils::getExtractLow(&extract);
                let var_bw = utils::getSize(&extract[0]);
                let mut children: Vec<Node> = Vec::new();
                let mut ochildren: Vec<Node> = Vec::new();

                // create sk1 with size bw(x)-1-h
                if low == 0 || high != var_bw - 1 {
                    Assert!(high != var_bw - 1);
                    let ext = utils::mkExtract(&extract[0], var_bw - 1, high + 1);
                    let skolem = SkolemManager::mkPurifySkolem(&ext);
                    children.push(skolem);
                    ochildren.push(ext);
                }

                children.push(c.clone());
                ochildren.push(c);

                // create sk2 with size l
                if high == var_bw - 1 || low != 0 {
                    Assert!(low != 0);
                    let ext = utils::mkExtract(&extract[0], low - 1, 0);
                    let skolem = SkolemManager::mkPurifySkolem(&ext);
                    children.push(skolem);
                    ochildren.push(ext);
                }

                let concat = utils::mkConcat(&children);
                AssertEqual!(utils::getSize(&concat), utils::getSize(&extract[0]));
                if self
                    .d_valuation
                    .isLegalElimination(&extract[0], &TNode::from(&concat))
                {
                    if self.base.env().isProofProducing() {
                        let oconcat = utils::mkConcat(&ochildren);
                        self.d_origForm.insert(&concat, &oconcat);
                    }
                    self.addSubstitution(outSubstitutions, &Node::from(&extract[0]), &concat, tin);
                    return true;
                }
            }
        }
        false
    }

    /// Add substitution x -> t which is justified based on the input equality
    /// tin. This bookkeeps the connection to tin if proofs are enabled.
    fn addSubstitution(
        &self,
        outSubstitutions: &TrustSubstitutionMap,
        x: &Node,
        t: &Node,
        tin: &TrustNode,
    ) {
        if self.base.env().isProofProducing() {
            let eq = x.eqNode(t);
            self.d_ppsolves.insert(&eq, tin);
            // we will provide the proof of (= x t)
            let pg: Rc<dyn ProofGenerator> = self.d_this.upgrade().expect("BvPpAssert is alive");
            let tnew = TrustNode::mkTrustLemma(&eq, Some(&pg));
            outSubstitutions.addSubstitutionSolved(x, t, &tnew);
        } else {
            outSubstitutions.addSubstitutionSolved(x, t, tin);
        }
    }
}

impl ProofGenerator for BvPpAssert {
    /// Get proof for fact, where fact is expected to be of the form (= x t)
    /// where x -> t was a substitution added to outSubstitutions.
    ///
    /// Proofs are of the form:
    ///
    /// ... from input
    /// ---------------------     -------------------------------- BV_PP_ASSERT
    /// (= (extract n m x) y)     (= (extract n m x) y) (= x t_o))
    /// ---------------------------------------------------------- EQ_RESOLVE
    /// (= x t_o)
    /// --------- MACRO_SR_PRED_TRANSFORM.
    /// (= x t)
    ///
    /// where e.g. t_o is (concat (extract 7 4 x) #b00 (extract 0 0 x)) and
    /// t is (concat purifyX74 #b00 purifyX00). The (trust) step BV_PP_ASSERT
    /// can be justified by RARE rules bv-eq-extract-elim{1,2,3}
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        Assert!(fact.getKind() == Kind::EQUAL);
        let Some(it) = self.d_ppsolves.find(fact) else {
            DebugUnhandled!(
                "BvPpAssert::getProofFor: Failed to find source for {}",
                fact.toString()
            );
            return None;
        };
        let tin = it.get().clone();
        let assump = tin.getProven();
        Assert!(assump.getKind() == Kind::EQUAL);
        let oconcat = self
            .d_origForm
            .find(&Node::from(&fact[1]))
            .expect("the original form of the solved term")
            .get()
            .clone();
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof without a proof node manager");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        let eqo = fact[0].eqNode(&oconcat);
        let equiv = assump.eqNode(&eqo);
        if let Some(pfa) = tin.toProofNode() {
            cdp.addProof(&pfa, CDPOverwrite::ASSUME_ONLY, false);
        }
        // This step should be justifiable by a RARE rule bv-eq-extract-elim{1,2,3}
        cdp.addTrustedStep(
            &equiv,
            TrustId::BV_PP_ASSERT,
            &[],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        cdp.addStep(
            &eqo,
            ProofRule::EQ_RESOLVE,
            &[assump, equiv],
            &[],
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // Justify the usage of purification skolems
        cdp.addStep(
            fact,
            ProofRule::MACRO_SR_PRED_TRANSFORM,
            std::slice::from_ref(&eqo),
            std::slice::from_ref(fact),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        "BvPpAssert".to_owned()
    }
}
