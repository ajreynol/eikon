//! Port of src/proof/proof_node_to_sexpr.{h,cpp}.
//!
//! Convert a proof DAG to an s-expression. A single cache keyed by the
//! format and the argument node replaces the separate maps for identifiers.
//! The proof pointer map lives only for the traversal of its root.

use std::rc::Rc;

use crate::proof::annotation_id::getAnnotationId;
use crate::proof::method_id::getMethodId;
use crate::proof::proof_node::{Pf, ProofNodeKey};
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_id::{TrustId, getTrustId};
use crate::rewriter::rewrites::getRewriteRule;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::theory::inference_id::getInferenceId;
use crate::theory::theory_id::THEORY_BUILTIN;
use crate::util::hash::HashMap;
use crate::{
    AnnotationId, DebugUnhandled, Kind, Node, NodeManager, ProofRewriteRule, ProofRule, Unhandled,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ArgFormat {
    DEFAULT,
    KIND,
    THEORY_ID,
    METHOD_ID,
    TRUST_ID,
    ANNOTATION_ID,
    INFERENCE_ID,
    DSL_REWRITE_ID,
    NODE_VAR,
}

pub struct ProofNodeToSExpr<'a> {
    d_nm: &'a NodeManager,
    d_conclusionMarker: Node,
    d_argsMarker: Node,
    d_pfrMap: HashMap<ProofRule, Node>,
    d_argMap: HashMap<(ArgFormat, Node), Node>,
}

impl<'a> ProofNodeToSExpr<'a> {
    pub fn new(nm: &'a NodeManager) -> Self {
        let typ = nm.sExprType();
        Self {
            d_nm: nm,
            d_conclusionMarker: NodeManager::mkRawSymbol(":conclusion", &typ),
            d_argsMarker: NodeManager::mkRawSymbol(":args", &typ),
            d_pfrMap: HashMap::default(),
            d_argMap: HashMap::default(),
        }
    }

    pub fn convertToSExpr(&mut self, pn: &Pf, printConclusion: bool) -> Node {
        let mut pnMap: HashMap<ProofNodeKey, Node> = HashMap::default();
        let mut visit = vec![pn.clone()];
        while let Some(cur) = visit.pop() {
            let key = Rc::as_ptr(&cur);
            let Some(prev) = pnMap.get(&key) else {
                pnMap.insert(key, Node::null());
                let children = cur.getChildren();
                visit.push(cur);
                for cp in children {
                    // A null entry is an ancestor still being traversed.
                    if pnMap.get(&Rc::as_ptr(&cp)).is_some_and(|n| n.isNull()) {
                        Unhandled!(
                            "ProofNodeToSExpr::convertToSExpr: cyclic proof! (use --proof-check=eager)"
                        );
                    }
                    visit.push(cp);
                }
                continue;
            };
            if !prev.isNull() {
                continue;
            }
            let r = cur.getRule();
            let rule = self
                .d_pfrMap
                .entry(r)
                .or_insert_with(|| NodeManager::mkBoundVar(r.toString(), &self.d_nm.sExprType()));
            let mut children = vec![rule.clone()];
            if printConclusion {
                children.push(self.d_conclusionMarker.clone());
                children.push(cur.getResult());
            }
            for cp in cur.getChildren() {
                children.push(pnMap[&Rc::as_ptr(&cp)].clone());
            }
            let args = cur.getArguments();
            if !args.is_empty() {
                children.push(self.d_argsMarker.clone());
                let mut argsPrint = Vec::new();
                for (i, arg) in args.iter().enumerate() {
                    let f = Self::getArgumentFormat(r, &args, i);
                    argsPrint.push(self.getArgument(arg, f));
                }
                children.push(self.d_nm.mkNode(Kind::SEXPR, argsPrint));
            }
            pnMap.insert(key, self.d_nm.mkNode(Kind::SEXPR, children));
        }
        pnMap.remove(&Rc::as_ptr(pn)).unwrap()
    }

    /// Return a variable named after a decoded argument, or the argument
    /// itself for ordinary terms.
    pub fn getArgument(&mut self, arg: &Node, f: ArgFormat) -> Node {
        if f == ArgFormat::DEFAULT {
            return arg.clone();
        }
        let key = (f, arg.clone());
        if let Some(var) = self.d_argMap.get(&key) {
            return var.clone();
        }
        let name = match f {
            ArgFormat::KIND => {
                let mut k = Kind::UNDEFINED_KIND;
                <dyn ProofRuleChecker>::getKind(arg, &mut k).then(|| k.toString().to_owned())
            }
            ArgFormat::THEORY_ID => {
                let mut tid = THEORY_BUILTIN;
                BuiltinProofRuleChecker::getTheoryId(arg, &mut tid).then(|| tid.to_string())
            }
            ArgFormat::METHOD_ID => getMethodId(arg).map(|id| id.to_string()),
            ArgFormat::TRUST_ID => {
                let mut tid = TrustId::NONE;
                getTrustId(arg, &mut tid).then(|| tid.to_string())
            }
            ArgFormat::ANNOTATION_ID => getAnnotationId(arg).map(|id| id.to_string()),
            ArgFormat::INFERENCE_ID => getInferenceId(arg).map(|id| id.to_string()),
            ArgFormat::DSL_REWRITE_ID => {
                let mut rid = ProofRewriteRule::NONE;
                getRewriteRule(arg, &mut rid).then(|| rid.to_string())
            }
            ArgFormat::NODE_VAR => Some(arg.toString()),
            ArgFormat::DEFAULT => return arg.clone(),
        };
        let Some(name) = name else {
            DebugUnhandled!("Expected {f:?} node, got {}", arg.toString());
            return arg.clone();
        };
        let var = NodeManager::mkBoundVar(&name, &self.d_nm.sExprType());
        self.d_argMap.insert(key, var.clone());
        var
    }

    /// Take the rule and one snapshot of its arguments so printing a step
    /// with many arguments needs only one copy of that vector.
    pub fn getArgumentFormat(r: ProofRule, args: &[Node], i: usize) -> ArgFormat {
        match r {
            ProofRule::SUBS
            | ProofRule::MACRO_REWRITE
            | ProofRule::MACRO_SR_EQ_INTRO
            | ProofRule::MACRO_SR_PRED_INTRO
            | ProofRule::MACRO_SR_PRED_TRANSFORM
                if i > 0 =>
            {
                ArgFormat::METHOD_ID
            }
            ProofRule::MACRO_SR_PRED_ELIM => ArgFormat::METHOD_ID,
            ProofRule::TRUST_THEORY_REWRITE if i == 1 => ArgFormat::THEORY_ID,
            ProofRule::TRUST_THEORY_REWRITE if i == 2 => ArgFormat::METHOD_ID,
            ProofRule::DSL_REWRITE | ProofRule::THEORY_REWRITE if i == 0 => {
                ArgFormat::DSL_REWRITE_ID
            }
            ProofRule::INSTANTIATE if i == 1 => ArgFormat::INFERENCE_ID,
            ProofRule::TRUST if i == 0 => ArgFormat::TRUST_ID,
            ProofRule::TRUST if i == 2 => {
                let mut tid = TrustId::NONE;
                if getTrustId(&args[0], &mut tid) && tid == TrustId::THEORY_LEMMA {
                    return ArgFormat::THEORY_ID;
                }
                ArgFormat::DEFAULT
            }
            ProofRule::ANNOTATE if i == 0 => ArgFormat::ANNOTATION_ID,
            ProofRule::ANNOTATE
                if i == 1 && getAnnotationId(&args[0]) == Some(AnnotationId::THEORY_LEMMA) =>
            {
                ArgFormat::THEORY_ID
            }
            _ => ArgFormat::DEFAULT,
        }
    }
}
