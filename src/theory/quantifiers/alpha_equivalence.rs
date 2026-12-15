//! Port of src/theory/quantifiers/alpha_equivalence.{h,cpp}.
//!
//! Alpha equivalence checking.
//!
//! The term canonizer, which AlphaEquivalence owns and its database points
//! to, is in an `Rc<RefCell<..>>`, since canonizing updates it; the database
//! keeps a `Weak` to it. The tries and the database are updated in place, so
//! AlphaEquivalence keeps its database in a `RefCell`. The `verbose(1)`
//! message about annotated quantified formulas is written as cvc5 writes it.
//! Trace output is omitted, as in the safe build.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::hasSubterm_nodes;
use crate::expr::node_manager::NodeManager;
use crate::expr::term_canonize::TermCanonize;
use crate::expr::type_node::TypeNode;
use crate::proof::eager_proof_generator::EagerProofGenerator;
use crate::proof::method_id::{MethodId, addMethodIds};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node_algorithm::proveEqualityWithRewriteSteps;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, ProofRule, stream};

/// This trie stores a trie for each multi-set of types. For each term t
/// registered to this node, we store t in the appropriate
/// AlphaEquivalenceTypeNode trie. For example, if t contains 2 free variables
/// of type T1 and 3 free variables of type T2, then it is stored at
/// d_children[T1][2].d_children[T2][3].
pub struct AlphaEquivalenceTypeNode {
    /// children of this node
    pub d_children: BTreeMap<(TypeNode, usize), Box<AlphaEquivalenceTypeNode>>,
    /// map from canonized quantifier bodies to a quantified formula whose
    /// canonized body is that term.
    pub d_quant: CDHashMap<Node, Node>,
}

impl AlphaEquivalenceTypeNode {
    pub fn new(c: &Context) -> Self {
        Self {
            d_children: BTreeMap::new(),
            d_quant: CDHashMap::new(c),
        }
    }

    /// register node
    ///
    /// This registers term q to this trie. The term t is the canonical form of
    /// q, typs/typCount represent a multi-set of types of free variables in t.
    pub fn registerNode(
        &mut self,
        c: &Context,
        q: &Node,
        t: &Node,
        typs: &[TypeNode],
        typCount: &BTreeMap<TypeNode, usize>,
    ) -> Node {
        let mut aetn: &mut AlphaEquivalenceTypeNode = self;
        for curr in typs {
            Assert!(typCount.contains_key(curr));
            let key = (curr.clone(), typCount[curr]);
            aetn = aetn
                .d_children
                .entry(key)
                .or_insert_with(|| Box::new(AlphaEquivalenceTypeNode::new(c)));
        }
        if let Some(it) = aetn.d_quant.find(t)
            && !it.get().isNull()
        {
            return it.get().clone();
        }
        aetn.d_quant.insert(t, q);
        q.clone()
    }
}

/// Stores a database of quantified formulas, which computes alpha-equivalence.
pub struct AlphaEquivalenceDb {
    /// The context we depend on
    d_context: Rc<Context>,
    /// a trie per # of variables per type
    d_ae_typ_trie: AlphaEquivalenceTypeNode,
    /// pointer to the term canonize utility
    d_tc: Weak<RefCell<TermCanonize>>,
    /// whether to sort children of commutative operators during canonization.
    d_sortCommutativeOpChildren: bool,
    /// Maps quantified formulas to variables map, used for tracking substitutions
    /// in addTermWithSubstitution. The range in d_bvmap[q] contains the mapping
    /// from canonical free variables to variables in q.
    d_bvmap: BTreeMap<Node, BTreeMap<Node, TNode>>,
}

impl AlphaEquivalenceDb {
    pub fn new(c: &Rc<Context>, tc: &Weak<RefCell<TermCanonize>>, sortCommChildren: bool) -> Self {
        Self {
            d_context: c.clone(),
            d_ae_typ_trie: AlphaEquivalenceTypeNode::new(c),
            d_tc: tc.clone(),
            d_sortCommutativeOpChildren: sortCommChildren,
            d_bvmap: BTreeMap::new(),
        }
    }

    /// adds quantified formula q to this database
    ///
    /// This function returns a quantified formula q' that is alpha-equivalent to
    /// q. If q' != q, then q' was previously added to this database via a call
    /// to addTerm.
    pub fn addTerm(&mut self, q: &Node) -> Node {
        Assert!(q.getKind() == Kind::FORALL);
        // construct canonical quantified formula
        let t = self.d_tc.get().borrow_mut().getCanonicalTerm(
            &q[1],
            Some(self.d_sortCommutativeOpChildren),
            None,
        );
        self.addTermToTypeTrie(&t, q)
    }

    /// Add term with substitution, which additionally finds a set of terms such
    /// that q' * subs is alpha-equivalent (possibly modulo rewriting) to q, where
    /// q' is the return quantified formula.
    pub fn addTermWithSubstitution(
        &mut self,
        q: &Node,
        vars: &mut Vec<Node>,
        subs: &mut Vec<Node>,
    ) -> Node {
        // construct canonical quantified formula with visited cache
        let mut visited: BTreeMap<TNode, Node> = BTreeMap::new();
        let t = self.d_tc.get().borrow_mut().getCanonicalTerm_visited(
            &q[1],
            &mut visited,
            Some(self.d_sortCommutativeOpChildren),
            None,
        );
        // only need to store BOUND_VARIABLE in substitution
        let bm = self.d_bvmap.entry(q.clone()).or_default();
        for (first, second) in &visited {
            if first.getKind() == Kind::BOUND_VARIABLE {
                Assert!(second.getKind() == Kind::BOUND_VARIABLE);
                bm.insert(second.clone(), first.clone());
            }
        }
        let qret = self.addTermToTypeTrie(&t, q);
        if qret != *q {
            Assert!(self.d_bvmap.contains_key(&qret));
            let bm = &self.d_bvmap[q];
            let bmr = &self.d_bvmap[&qret];
            for (first, second) in bmr {
                let Some(itb) = bm.get(first) else {
                    // didn't use the same variables, fail
                    vars.clear();
                    subs.clear();
                    break;
                };
                // otherwise, we map the variable in the returned quantified formula
                // to the variable that used the same canonical variable
                vars.push(Node::from(second));
                subs.push(Node::from(itb));
            }
        }
        qret
    }

    /// Add term to the trie, where t is the canonized form of the body of
    /// quantified formula q. Returns the quantified formula, if any, that already
    /// had been added to this class, or q otherwise.
    fn addTermToTypeTrie(&mut self, t: &Node, q: &Node) -> Node {
        // compute variable type counts
        let mut typCount: BTreeMap<TypeNode, usize> = BTreeMap::new();
        let mut typs: Vec<TypeNode> = Vec::new();
        for v in q[0].begin() {
            let tn = v.getType(None);
            *typCount.entry(tn.clone()).or_insert(0) += 1;
            if !typs.contains(&tn) {
                typs.push(tn);
            }
        }
        typs.sort();
        self.d_ae_typ_trie
            .registerNode(&self.d_context, q, t, &typs, &typCount)
    }
}

/// A quantifiers module that computes reductions based on alpha-equivalence,
/// using the above utilities.
pub struct AlphaEquivalence {
    base: EnvObj,
    /// a term canonizer
    d_termCanon: Rc<RefCell<TermCanonize>>,
    /// the database of quantified formulas registered to this class
    d_aedb: RefCell<AlphaEquivalenceDb>,
    /// An eager proof generator storing alpha equivalence proofs.
    d_pfAlpha: Option<Rc<EagerProofGenerator>>,
}

impl AlphaEquivalence {
    pub fn new(env: &Rc<Env>) -> Self {
        let base = EnvObj::new(env);
        let d_termCanon = Rc::new(RefCell::new(TermCanonize::new(None)));
        let d_aedb = RefCell::new(AlphaEquivalenceDb::new(
            &base.userContext(),
            &Rc::downgrade(&d_termCanon),
            true,
        ));
        let d_pfAlpha = if env.isTheoryProofProducing() {
            let pnm = env
                .getProofNodeManager()
                .expect("a theory proof producing environment has proofs");
            Some(Rc::new(EagerProofGenerator::new(
                &pnm,
                None,
                "EagerProofGenerator",
            )))
        } else {
            None
        };
        Self {
            base,
            d_termCanon,
            d_aedb,
            d_pfAlpha,
        }
    }

    /// reduce quantifier
    ///
    /// If non-null, its return value is a trust node containing the lemma
    /// justifying why q is reducible. This lemma is of the form ( q' = q ) where
    /// q' is a quantified formula that was previously registered to this class via
    /// a call to reduceQuantifier. Their equivalence may involve renaming bound
    /// variables, reordering the universally quantified variable list, and
    /// reordering arguments of commutative operators in their bodies. Annotations
    /// such as patterns and names are ignored when comparing the formulas.
    ///
    /// When proofs are enabled, we attempt to justify the equality by removing
    /// annotations, renaming variables, reordering the variable list, and then
    /// recursively applying normalization and congruence to the bodies, with
    /// extended rewriting as a fallback. If no matching formula was previously
    /// registered, this method registers q and returns a null trust node.
    pub fn reduceQuantifier(&self, q: &Node) -> TrustNode {
        Assert!(q.getKind() == Kind::FORALL);
        let mut q = q.clone();
        let mut vars: Vec<Node> = Vec::new();
        let mut subs: Vec<Node> = Vec::new();
        let mut ret = if self.isProofEnabled() {
            self.d_aedb
                .borrow_mut()
                .addTermWithSubstitution(&q, &mut vars, &mut subs)
        } else {
            self.d_aedb.borrow_mut().addTerm(&q)
        };
        if ret == q {
            return TrustNode::null();
        }
        let mut pg: Option<Rc<dyn ProofGenerator>> = None;
        // lemma ( q <=> d_quant )
        // Notice that we infer this equivalence regardless of whether q or ret
        // have annotations (e.g. user patterns, names, etc.).
        let lem = ret.eqNode(&TNode::from(&q));
        if q.getNumChildren() == 3 {
            let out = self.base.verbose(1);
            stream!(
                &mut *out.borrow_mut(),
                "Ignoring annotated quantified formula based on alpha equivalence: ",
                &q,
                crate::base::ostream::endl
            );
        }
        // if successfully computed the substitution above
        if self.isProofEnabled() && !vars.is_empty() {
            let nm = self.base.nodeManager();
            let env = self.base.env();
            let pnm = env.getProofNodeManager().expect("proofs are enabled");
            let mut proveLem = lem.clone();
            let cdp = CDProof::new(&pnm, None, "CDProof", true);
            let add = |eq: &Node, r: ProofRule, children: &[Node], args: &[Node]| -> bool {
                cdp.addStep(eq, r, children, args, false, CDPOverwrite::ASSUME_ONLY)
            };
            // remove patterns from both sides
            if q.getNumChildren() == 3 {
                let qo = q.clone();
                q = BuiltinProofRuleChecker::getEncodeEqIntro(&nm, &q);
                if q != qo {
                    let eqq = qo.eqNode(&TNode::from(&q));
                    add(
                        &eqq,
                        ProofRule::ENCODE_EQ_INTRO,
                        &[],
                        std::slice::from_ref(&qo),
                    );
                    let eqqs = q.eqNode(&TNode::from(&qo));
                    add(&eqqs, ProofRule::SYMM, std::slice::from_ref(&eqq), &[]);
                    let eqq2 = ret.eqNode(&TNode::from(&q));
                    add(&proveLem, ProofRule::TRANS, &[eqq2.clone(), eqqs], &[]);
                    proveLem = eqq2;
                }
            }
            if ret.getNumChildren() == 3 {
                let reto = ret.clone();
                ret = BuiltinProofRuleChecker::getEncodeEqIntro(&nm, &ret);
                if ret != reto {
                    let eqq = reto.eqNode(&TNode::from(&ret));
                    add(
                        &eqq,
                        ProofRule::ENCODE_EQ_INTRO,
                        &[],
                        std::slice::from_ref(&reto),
                    );
                    let eqq2 = ret.eqNode(&TNode::from(&q));
                    add(&proveLem, ProofRule::TRANS, &[eqq, eqq2.clone()], &[]);
                    proveLem = eqq2;
                }
            }
            if cfg!(feature = "assertions") {
                // all variables should be unique since we are processing rewritten
                // quantified formulas
                let vset: HashSet<&Node> = vars.iter().collect();
                Assert!(vset.len() == vars.len());
                let sset: HashSet<&Node> = subs.iter().collect();
                Assert!(sset.len() == subs.len());
            }
            let mut transEq: Vec<Node> = Vec::new();
            // if there is variable shadowing, we do an intermediate step with fresh
            // variables
            if hasSubterm_nodes(&TNode::from(&ret), &subs, None) {
                let isubs: Vec<Node> = subs
                    .iter()
                    .map(|v| NodeManager::mkBoundVar_type(&v.getType(None)))
                    .collect();
                // ---------- ALPHA_EQUIV
                // ret = iret
                let ieq = self.addAlphaEquivStep(&cdp, &ret, &vars, &isubs);
                transEq.push(ieq.clone());
                ret = Node::from(&ieq[1]);
                vars = isubs;
            }
            // ---------- ALPHA_EQUIV
            // ret = sret
            let eq = self.addAlphaEquivStep(&cdp, &ret, &vars, &subs);
            Assert!(eq.getKind() == Kind::EQUAL);
            let mut sret = Node::from(&eq[1]);
            transEq.push(eq);
            Assert!(sret.getKind() == Kind::FORALL);
            if sret[0] != q[0] {
                // variable reorder?
                let mut children = vec![Node::from(&q[0]), Node::from(&sret[1])];
                if sret.getNumChildren() == 3 {
                    children.push(Node::from(&sret[2]));
                }
                let sreorder = nm.mkNode(Kind::FORALL, children);
                let eqqr = sret.eqNode(&TNode::from(&sreorder));
                if add(
                    &eqqr,
                    ProofRule::QUANT_VAR_REORDERING,
                    &[],
                    std::slice::from_ref(&eqqr),
                ) {
                    transEq.push(eqqr);
                    sret = sreorder;
                }
                // if var reordering did not apply, we likely will not succeed below
            }
            // Prove the remaining equality after variable renaming and reordering.
            let mut success = false;
            if sret == q {
                success = true;
            } else {
                let eq2 = sret.eqNode(&TNode::from(&q));
                transEq.push(eq2.clone());
                // Try to transform sret into q by recursively normalizing associative,
                // commutative, and idempotent operators and applying congruence. Order
                // commutative children by their canonical forms to align corresponding
                // subterms. The proof utility also tries arithmetic and bit-vector
                // polynomial normalization and rewriting; if it fails, we fall back to
                // extended rewriting of the equality below.
                let canonCache: RefCell<BTreeMap<Node, Node>> = RefCell::new(BTreeMap::new());
                let getCanon = |n: &Node| -> Node {
                    if let Some(cn) = canonCache.borrow().get(n) {
                        return cn.clone();
                    }
                    let cn = self.d_termCanon.borrow_mut().getCanonicalTerm(
                        &TNode::from(n),
                        Some(true),
                        None,
                    );
                    canonCache.borrow_mut().insert(n.clone(), cn.clone());
                    cn
                };
                let orderChildren = |a: &Node, b: &Node| -> bool {
                    let ac = getCanon(a);
                    let bc = getCanon(b);
                    if ac == bc {
                        a < b
                    } else {
                        self.d_termCanon.borrow().getTermOrder(&ac, &bc)
                    }
                };
                if proveEqualityWithRewriteSteps(
                    &env,
                    &cdp,
                    &sret,
                    &q,
                    Some(true),
                    Some(&orderChildren),
                ) {
                    success = true;
                } else {
                    let eq2r = self.base.extendedRewrite(&TNode::from(&eq2), Some(false));
                    if eq2r.isConst() && *eq2r.getConst::<bool>() {
                        let mut pfArgs2 = vec![eq2.clone()];
                        addMethodIds(
                            &nm,
                            &mut pfArgs2,
                            MethodId::SB_DEFAULT,
                            MethodId::SBA_SEQUENTIAL,
                            MethodId::RW_EXT_REWRITE,
                        );
                        add(&eq2, ProofRule::MACRO_SR_PRED_INTRO, &[], &pfArgs2);
                        success = true;
                    }
                }
            }
            // if successful, store the proof and remember the proof generator
            if success {
                if transEq.len() > 1 {
                    // TRANS of ALPHA_EQ and MACRO_SR_PRED_INTRO steps from above
                    add(&proveLem, ProofRule::TRANS, &transEq, &[]);
                }
                let pn = cdp.getProofFor(&lem);
                let pfAlpha = self.d_pfAlpha.as_ref().expect("proofs are enabled");
                pfAlpha.setProofFor(&lem, &pn);
                pg = Some(pfAlpha.clone() as Rc<dyn ProofGenerator>);
            }
        }
        TrustNode::mkTrustLemma(&lem, pg.as_ref())
    }

    /// Add the alpha equivalence step f = f { vars -> subs } to cdp, where we
    /// ensure that f does not contain vars. Return the conclusion of this step.
    fn addAlphaEquivStep(&self, cdp: &CDProof, f: &Node, vars: &[Node], subs: &[Node]) -> Node {
        let nm = self.base.nodeManager();
        let pfArgs = [
            f.clone(),
            nm.mkNode(Kind::SEXPR, vars),
            nm.mkNode(Kind::SEXPR, subs),
        ];
        let sf = f.substitute_iter(vars, subs, None);
        let eq = f.eqNode(&TNode::from(&sf));
        cdp.addStep(
            &eq,
            ProofRule::ALPHA_EQUIV,
            &[],
            &pfArgs,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        // if not syntactically equal, maybe it can be transform
        eq
    }

    /// Are proofs enabled for this object?
    fn isProofEnabled(&self) -> bool {
        self.d_pfAlpha.is_some()
    }
}
