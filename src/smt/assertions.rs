//! Port of src/smt/assertions.{h,cpp}.
//! Safe mode uses first-order logic and quantified proofs of definitions.
//! Recursive definitions are excluded and tracing is omitted, and so is the
//! check of a function definition with a free variable at the end of
//! `addFormula`, which only a definition that is not processed as a
//! substitution (a recursive one) reaches.

use std::rc::Rc;

use crate::base::modal_exception::ModalException;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::expr::elim_shadow_converter::ElimShadowNodeConverter;
use crate::expr::node::TypeCheckingExceptionPrivate;
use crate::expr::node_algorithm::{hasFreeVar, hasSubterm};
use crate::options::language::language;
use crate::proof::lazy_proof::LazyCDProof;
use crate::proof::method_id::{MethodId, mkMethodId};
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node_algorithm::getCongRule;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::THEORY_QUANTIFIERS;
use crate::theory::builtin::proof_checker::BuiltinProofRuleChecker;
use crate::util::hash::HashSet;
use crate::{Assert, Kind, Node, ProofRule, throw};

/// The original assertions, assumptions, and function definitions of a solver.
pub struct Assertions {
    base: EnvObj,
    d_assertionListDefs: CDList<Node>,
    d_assertionList: CDList<Node>,
    d_globalDefineFunLemmas: Vec<Node>,
    d_globalDefineFunLemmasIndex: CDO<usize>,
    d_assumptions: Vec<Node>,
    d_defFunRewPf: Option<Rc<LazyCDProof>>,
    d_defQuant: CDHashMap<Node, Node>,
}

impl Assertions {
    pub fn new(env: &Rc<Env>) -> Self {
        let user = env.getUserContext();
        Self {
            base: EnvObj::new(env),
            d_assertionList: CDList::new(&user, None, None),
            d_assertionListDefs: CDList::new(&user, None, None),
            d_globalDefineFunLemmas: Vec::new(),
            d_globalDefineFunLemmasIndex: CDO::new(&user, Some(&0)),
            d_assumptions: Vec::new(),
            d_defFunRewPf: None,
            d_defQuant: CDHashMap::new(&user),
        }
    }

    /// Reassert global definitions when preprocessing starts on a new scope.
    pub fn refresh(&mut self) {
        let numGlobalDefs = self.d_globalDefineFunLemmas.len();
        let start = *self.d_globalDefineFunLemmasIndex.get();
        for i in start..numGlobalDefs {
            let lemma = self.d_globalDefineFunLemmas[i].clone();
            self.addFormula(&lemma, true, false);
        }
        self.d_globalDefineFunLemmasIndex.set(&numGlobalDefs);
    }

    pub fn setAssumptions(&mut self, assumptions: &[Node]) {
        while self.d_assumptions.pop().is_some() {}
        self.d_assumptions.extend_from_slice(assumptions);
        for i in 0..self.d_assumptions.len() {
            let n = self.d_assumptions[i].clone();
            self.ensureBoolean(&n);
            self.addFormula(&n, false, false);
        }
    }

    pub fn assertFormula(&mut self, n: &Node) {
        self.ensureBoolean(n);
        let maybeHasFv = language::isLangSygus(self.base.options().borrow().base().inputLanguage);
        self.addFormula(n, false, maybeHasFv);
    }

    pub fn getAssumptions(&mut self) -> &mut Vec<Node> {
        &mut self.d_assumptions
    }

    pub fn getAssertionList(&self) -> &CDList<Node> {
        &self.d_assertionList
    }

    pub fn getAssertionListDefinitions(&self) -> &CDList<Node> {
        &self.d_assertionListDefs
    }

    pub fn getDefinitionQuant(&self, def: &Node) -> Node {
        self.d_defQuant
            .find(def)
            .map_or_else(Node::null, |e| e.get().clone())
    }

    pub fn getCurrentAssertionListDefitions(&self) -> HashSet<Node> {
        self.d_assertionListDefs
            .begin()
            .map(|def| def.clone())
            .collect()
    }

    fn addFormula(&mut self, n: &Node, isFunDef: bool, maybeHasFv: bool) {
        // Ensure that an assertion does not contain free variables. We check
        // this before the assertion is added, and before the case below where
        // an equality may be processed as a definition, which returns early.
        // Function definitions are checked at the end of this method instead.
        if maybeHasFv && !isFunDef {
            // Note that API users and the smt2 parser may generate assertions
            // with shadowed variables, which are resolved during rewriting.
            // Hence we do not check for this here.
            // We check the assertion after expanding the definitions it uses,
            // since the body of a definition may refer to variables declared
            // by declare-var, see below.
            let ns = self.base.env().getTopLevelSubstitutions().apply(n, None);
            if hasFreeVar(&ns) {
                let mut se = String::from("Cannot process assertion with free variable.");
                if language::isLangSygus(self.base.options().borrow().base().inputLanguage) {
                    // Common misuse of SyGuS is to use top-level assert instead
                    // of constraint when defining the synthesis conjecture.
                    se.push_str(" Perhaps you meant `constraint` instead of `assert`?");
                }
                throw!(ModalException::new(se));
            }
        }
        // add to assertion list
        self.d_assertionList.push_back(n);
        if n.getKind() == Kind::CONST_BOOLEAN && *n.getConst::<bool>() {
            return;
        }
        let env = self.base.env();
        let incremental = env.getOptions().borrow().base().incrementalSolving;
        if (!incremental || isFunDef) && n.getKind() == Kind::EQUAL && n[0].isVar() {
            let nm = env.getNodeManager();
            let tsm = env.getTopLevelSubstitutions();
            let isLambda = n[1].getKind() == Kind::LAMBDA;
            if !isFunDef && (tsm.get().hasSubstitution(&n[0]) || !isLambda) {
                return;
            }

            // Rewrite the body only. Keep lambda binders and avoid rewriting
            // definitions without parameters, which can be used as global lets.
            let defRewBody = if isLambda {
                tsm.applyTrusted(&Node::from(&n[1][1]), Some(&env.getRewriter()))
            } else {
                TrustNode::null()
            };
            let mut defRew = if defRewBody.isNull() {
                Node::from(&n[1])
            } else {
                nm.mkNode(Kind::LAMBDA, (&n[1][0], &defRewBody.getNode()))
            };
            if hasSubterm(&defRew, &n[0], None) {
                return;
            }

            if let Some(pnm) = env.getProofNodeManager() {
                let pf = self.d_defFunRewPf.get_or_insert_with(|| {
                    Rc::new(LazyCDProof::new(
                        &pnm,
                        None,
                        None,
                        "LazyCDProof",
                        true,
                        true,
                    ))
                });
                pf.addStep(
                    n,
                    ProofRule::ASSUME,
                    &[],
                    std::slice::from_ref(n),
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                if isFunDef && isLambda {
                    let q = self.addDefinitionQuant(n, &defRew, &defRewBody);
                    let pg = self
                        .d_defFunRewPf
                        .clone()
                        .map(|g| g as Rc<dyn ProofGenerator>);
                    tsm.addDefinition(&n[0], &q, pg.as_ref());
                } else if isFunDef {
                    // Expand definitions inside the right-hand side before
                    // storing the substitution for a constant definition.
                    let (t, expansion) = tsm.expandDefinitions(&defRew, true);
                    if let Some(expansion) = expansion {
                        let eq = expansion.getResult();
                        pf.addProof(&expansion, CDPOverwrite::ASSUME_ONLY, false);
                        pf.addStep(
                            &n[0].eqNode(&t),
                            ProofRule::TRANS,
                            &[n.clone(), eq],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                        defRew = t;
                    }
                } else if !defRewBody.isNull() {
                    let eqBody = defRewBody.getProven();
                    let pg = defRewBody.getGenerator().expect("proofs are enabled");
                    pf.addLazyStep(&eqBody, &pg, false, "LazyCDProof::addLazyStep", false);
                    let eqRew = n[1].eqNode(&defRew);
                    let mut args = Vec::new();
                    let cr = getCongRule(&Node::from(&n[1]), &mut args);
                    pf.addStep(
                        &eqRew,
                        cr,
                        &[eqBody],
                        &args,
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    pf.addStep(
                        &n[0].eqNode(&defRew),
                        ProofRule::TRANS,
                        &[n.clone(), eqRew],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                }
            }
            self.d_assertionListDefs.push_back(n);
            let pg = self
                .d_defFunRewPf
                .clone()
                .map(|g| g as Rc<dyn ProofGenerator>);
            tsm.addSubstitution(&n[0], &defRew, pg.as_ref());
            return;
        }

        // eikon: cvc5 ends with a check that a function definition that is
        // not processed as a substitution above, e.g. a recursive function
        // definition, does not contain free variables. Only a recursive
        // definition, which safe mode excludes, reaches it.
    }

    /// Build and justify the quantified form used when expanding an application.
    fn addDefinitionQuant(&self, n: &Node, defRew: &Node, defRewBody: &TrustNode) -> Node {
        let pf = self.d_defFunRewPf.as_ref().expect("proofs are enabled");
        let nm = self.base.nodeManager();
        let mut fxc = vec![Node::from(&n[0])];
        fxc.extend(n[1][0].begin().map(Node::from));
        let fx = nm.mkNode(Kind::APPLY_UF, &fxc[..]);
        let q = nm.mkNode(Kind::FORALL, (&n[1][0], &fx.eqNode(&n[1][1])));
        pf.addStep(
            &q,
            ProofRule::ASSUME,
            &[],
            std::slice::from_ref(&q),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        self.d_defQuant.insert(n, &q);

        let mut qr = q.clone();
        if !defRewBody.isNull() {
            let eqBody = defRewBody.getProven();
            let pg = defRewBody.getGenerator().expect("proofs are enabled");
            pf.addLazyStep(&eqBody, &pg, false, "LazyCDProof::addLazyStep", false);
            let eqFx = fx.eqNode(&fx);
            pf.addStep(
                &eqFx,
                ProofRule::REFL,
                &[],
                std::slice::from_ref(&fx),
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            let fxr = fx.eqNode(&defRew[1]);
            let mut args = Vec::new();
            let cr = getCongRule(&Node::from(&q[1]), &mut args);
            let eqEq = q[1].eqNode(&fxr);
            pf.addStep(
                &eqEq,
                cr,
                &[eqFx, eqBody],
                &args,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            qr = nm.mkNode(Kind::FORALL, (&q[0], &fxr));
            args.clear();
            let cr = getCongRule(&q, &mut args);
            let eqQ = q.eqNode(&qr);
            pf.addStep(&eqQ, cr, &[eqEq], &args, false, CDPOverwrite::ASSUME_ONLY);
            pf.addStep(
                &qr,
                ProofRule::EQ_RESOLVE,
                &[q, eqQ],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }

        let qs = ElimShadowNodeConverter::eliminateShadow(&qr);
        if qs != qr {
            let eqS = qr.eqNode(&qs);
            let tid = BuiltinProofRuleChecker::mkTheoryIdNode(&nm, THEORY_QUANTIFIERS);
            let mid = mkMethodId(&nm, MethodId::RW_REWRITE_THEORY_POST);
            // This theory rewrite is elaborated to ALPHA_EQUIV.
            pf.addStep(
                &eqS,
                ProofRule::TRUST_THEORY_REWRITE,
                &[],
                &[eqS.clone(), tid, mid],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
            pf.addStep(
                &qs,
                ProofRule::EQ_RESOLVE,
                &[qr, eqS],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        qs
    }

    pub fn addDefineFunDefinition(&mut self, n: Node, global: bool) {
        let isSygus = language::isLangSygus(self.base.options().borrow().base().inputLanguage);
        if global {
            Assert!(!isSygus);
            self.d_globalDefineFunLemmas.push(n);
        } else {
            self.addFormula(&n, true, isSygus);
        }
    }

    fn ensureBoolean(&self, n: &Node) {
        // eikon: --type-checking is expert, and true.
        let check = true;
        let r#type = n.getType(Some(check));
        if !r#type.isBoolean() {
            throw!(TypeCheckingExceptionPrivate::new(
                n,
                format!(
                    "Expected Boolean type\nThe assertion : {}\nIts type      : {}",
                    n.toString(),
                    r#type.toString()
                ),
            ));
        }
    }
}

impl Drop for Assertions {
    fn drop(&mut self) {
        self.d_defQuant.clear();
        drop(self.d_defFunRewPf.take());
        while self.d_assumptions.pop().is_some() {}
        while self.d_globalDefineFunLemmas.pop().is_some() {}
    }
}
