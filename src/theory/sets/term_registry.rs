//! Port of src/theory/sets/term_registry.{h,cpp}.
//!
//! Its inference manager and skolem cache, which the theory owns, are
//! `Weak`s.
//!
//! Left out, as safe mode never reaches them (docs/porting.md, "Safe mode
//! decides the scope"): the cases of `getProxy` for the universe set and
//! `set.map`, which safe mode excludes; `getEmptySet` with `d_emptyset`, and
//! `getUnivSet` with `d_univset`, which only the cardinality solver and the
//! universe set call; and `debugPrintSet`, which prints to trace tags, with
//! `d_proxy_to_term`, which only it reads. Trace output is omitted, as in the
//! safe build.

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::expr::node::{Node, TNode};
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::sets::inference_manager::InferenceManager;
use crate::theory::sets::skolem_cache::{SkolemCache, SkolemId};
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::{Kind, ProofRule};

type NodeMap = CDHashMap<Node, Node>;

/// Term registry, the purpose of this class is to maintain a database of
/// commonly used terms, and mappings from sets to their "proxy variables".
pub struct TermRegistry {
    base: EnvObj,
    /// The inference manager
    d_im: Weak<InferenceManager>,
    /// Reference to the skolem cache
    d_skCache: Weak<SkolemCache>,
    /// Map from set terms to their proxy variables
    d_proxy: NodeMap,
    /// Eager proof generator for purification lemmas
    d_epg: Option<Rc<EagerProofGenerator>>,
}

impl TermRegistry {
    pub fn new(env: &Rc<Env>, im: &Weak<InferenceManager>, skc: &Weak<SkolemCache>) -> Self {
        let base = EnvObj::new(env);
        let d_proxy = CDHashMap::new(&base.userContext());
        let d_epg = if env.isTheoryProofProducing() {
            let pnm = env
                .getProofNodeManager()
                .expect("proofs without a proof node manager");
            Some(Rc::new(EagerProofGenerator::new(
                &pnm,
                None,
                "sets::TermRegistry::epg",
            )))
        } else {
            None
        };
        Self {
            base,
            d_im: im.clone(),
            d_skCache: skc.clone(),
            d_proxy,
            d_epg,
        }
    }

    /// get the proxy variable for set n
    ///
    /// Proxy variables are used to communicate information that otherwise
    /// would not be possible due to rewriting. For example, the literal
    ///   card( singleton( 0 ) ) = 1
    /// is rewritten to true. Instead, to communicate this fact (e.g. to other
    /// theories), we require introducing a proxy variable x for singleton( 0 ).
    /// Then:
    ///   card( x ) = 1 ^ x = singleton( 0 )
    /// communicates the equivalent of the above literal.
    pub fn getProxy(&self, n: &Node) -> Node {
        let nk = n.getKind();
        if nk != Kind::SET_EMPTY
            && nk != Kind::SET_SINGLETON
            && nk != Kind::SET_INTER
            && nk != Kind::SET_MINUS
            && nk != Kind::SET_UNION
        {
            return n.clone();
        }
        if let Some(it) = self.d_proxy.find(n) {
            return it.get().clone();
        }
        let nm = self.base.nodeManager();
        let k = self.d_skCache.get().mkTypedSkolemCached(
            &n.getType(None),
            n,
            SkolemId::SK_PURIFY,
            "sp",
        );

        self.d_proxy.insert(n, &k);
        let eq = k.eqNode(n);
        self.sendSimpleLemmaInternal(&eq, InferenceId::SETS_PROXY);
        if nk == Kind::SET_SINGLETON {
            let slem = nm.mkNode(Kind::SET_MEMBER, (&n[0], &k));
            self.sendSimpleLemmaInternal(&slem, InferenceId::SETS_PROXY_SINGLETON);
        }
        k
    }

    /// Send simple lemma internal
    fn sendSimpleLemmaInternal(&self, n: &Node, id: InferenceId) {
        let im = self.d_im.get();
        if let Some(epg) = &self.d_epg {
            let teq = epg.mkTrustNode_step(
                n,
                ProofRule::MACRO_SR_PRED_INTRO,
                &[],
                std::slice::from_ref(n),
                false,
            );
            im.trustedLemma(&teq, id, None);
        } else {
            im.lemma(&TNode::from(n), id, None);
        }
    }
}
