//! Port of src/proof/proof_node_converter.{h,cpp}.
//!
//! A callback is lent to the converter, as to the proof node updater, and
//! its methods take `&mut self`; `convert` is lent the CDProof it fills.
//! Tracing is omitted.

use std::rc::Rc;

use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node::{Pf, ProofNodeKey};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::HashMap;
use crate::{Assert, Node, ProofRule, Unhandled};

/// A virtual callback class for converting ProofNode. An example use case of
/// this class is to transform a proof so that it does not use mixed arithmetic.
///
/// We convert proofs in a bottom-up manner using an overloaded method convert.
pub trait ProofNodeConverterCallback {
    /// Should proof pn be converted?
    ///
    /// Proofs are converted in a bottom-up manner (i.e. at post-traversal).
    /// This method is used as an optimization to see if the proof node requires
    /// any conversion. This method is called on proof nodes whose premises were
    /// *not* modified already by this converter. We always call convert for proof
    /// nodes whose premises were modified.
    ///
    /// @param pn the proof node that maybe should be converted
    /// @return whether we should run the convert method on pn
    fn shouldConvert(&mut self, _pn: &Pf) -> bool {
        false
    }
    /// Convert the proof rule application, store steps in cdp. Return a non-null
    /// formula if successful, which should be given a closed proof in cdp. It can
    /// be assumed that cdp contains proofs of each fact in children.
    ///
    /// @param res The original conclusion of the proof node,
    /// @param id The original id of the proof node,
    /// @param children The *converted* conclusions of the children of the proof
    /// node. Note these may have different conclusions than they had in the
    /// original proof.
    /// @param arg The original arguments of the proof node,
    /// @param cdp The proof to add to
    /// @return a fomula F such that cdp has a closed proof of F, or null if we
    /// fail to convert.
    fn convert(
        &mut self,
        res: &Node,
        id: ProofRule,
        children: &[Node],
        args: &[Node],
        cdp: &CDProof,
    ) -> Node;
}

/// A generic class for converting ProofNode. It is parameterized by a callback
/// class. Its process method runs this callback on all subproofs of a provided
/// ProofNode application and reconstructs a proof based on the results of the
/// callback. This class uses local CDProof objects that should be filled in the
/// callback for each ProofNode to create for the conversion. This update
/// process is applied in a *post-order* traversal, where the converted children
/// are provided to the callback. It returns nullptr if the conversion failed,
/// i.e. if the callback returned Node::null() for any proof step.
pub struct ProofNodeConverter<'a> {
    base: EnvObj,
    /// The callback
    d_cb: &'a mut dyn ProofNodeConverterCallback,
}

impl<'a> ProofNodeConverter<'a> {
    /// @param env Reference to the environment
    /// @param cb The callback to apply to each node
    /// @param autoSym Whether intermediate CDProof objects passed to updater
    /// callbacks automatically introduce SYMM steps.
    ///
    /// eikon: as in cvc5, autoSym is not used.
    pub fn new(
        env: &Rc<Env>,
        cb: &'a mut dyn ProofNodeConverterCallback,
        _autoSym: Option<bool>,
    ) -> Self {
        Self {
            base: EnvObj::new(env),
            d_cb: cb,
        }
    }

    /// Process, which performs the main conversion technique described
    /// above.
    pub fn process(&mut self, pf: &Pf) -> Option<Pf> {
        // The list of proof nodes we are currently traversing beneath. This is used
        // for checking for cycles in the overall proof.
        let mut traversing: Vec<Pf> = Vec::new();
        // eikon: keyed by identity, as cvc5's shared pointers are; the proof
        // keeps its nodes alive while it is processed.
        let mut visited: HashMap<ProofNodeKey, Option<Pf>> = HashMap::default();
        let mut visit: Vec<Pf> = vec![pf.clone()];
        loop {
            let cur = visit.last().expect("a proof to visit").clone();
            let key = Rc::as_ptr(&cur);
            let Some(it) = visited.get(&key).cloned() else {
                visited.insert(key, None);
                traversing.push(cur.clone());
                let ccp = cur.getChildren();
                // now, process children
                for cp in ccp {
                    if traversing.iter().any(|t| Rc::ptr_eq(t, &cp)) {
                        Unhandled!(
                            "ProofNodeConverter::processInternal: cyclic proof! (use \
                             --proof-check=eager)"
                        );
                    }
                    visit.push(cp);
                }
                continue;
            };
            visit.pop();
            if it.is_none() {
                Assert!(!traversing.is_empty());
                traversing.pop();
                let ccp = cur.getChildren();
                let mut pchildren: Vec<Pf> = Vec::new();
                let mut childChanged = false;
                for cp in &ccp {
                    let it = visited.get(&Rc::as_ptr(cp));
                    Assert!(it.is_some());
                    let converted = it
                        .cloned()
                        .flatten()
                        .expect("a converted child of a converted proof");
                    childChanged = childChanged || !Rc::ptr_eq(cp, &converted);
                    pchildren.push(converted);
                }
                let ret = if !childChanged && !self.d_cb.shouldConvert(&cur) {
                    // callback does not need to convert and we did not convert a child,
                    // just take as is.
                    Some(cur.clone())
                } else {
                    self.processInternal(&cur, &pchildren)
                };
                let ret = ret?;
                visited.insert(key, Some(ret));
            }
            if visit.is_empty() {
                break;
            }
        }
        visited.get(&Rc::as_ptr(pf)).cloned().flatten()
    }

    /// Helper method for process.
    ///
    /// @param pf The proof to process
    /// @param pchildren The converted children of pf, which may have different
    /// conclusions from the children of pf.
    fn processInternal(&mut self, pf: &Pf, pchildren: &[Pf]) -> Option<Pf> {
        let id = pf.getRule();
        // use CDProof to open a scope for which the callback converts
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("proof conversion produces proofs");
        let cpf = CDProof::new(&pnm, None, "ProofNodeConverter::CDProof", false);
        let res = pf.getResult();
        let mut children: Vec<Node> = Vec::new();
        for cp in pchildren {
            children.push(cp.getResult());
            cpf.addProof(cp, CDPOverwrite::ASSUME_ONLY, false);
        }
        let args = pf.getArguments();
        let newRes = self.d_cb.convert(&res, id, &children, &args, &cpf);
        if newRes.isNull() {
            return None;
        }
        Some(cpf.getProofFor(&newRes))
    }
}
