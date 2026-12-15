//! Port of src/theory/datatypes/infer_proof_cons.{h,cpp}.
//!
//! Datatypes inference to proof conversion.
//!
//! Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::{getCongRule, proveCong};
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::datatypes::inference::DatatypesInference;
use crate::theory::datatypes::utils;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory_inference::TheoryInference;
use crate::util::rational::Rational;
use crate::{AlwaysAssert, Assert, Kind, ProofRewriteRule, ProofRule};

/// eikon: cvc5's `std::shared_ptr` values, which may be null, are
/// `Option`s, as a map's values need a default.
type NodeDatatypesInferenceMap = CDHashMap<Node, Option<Rc<DatatypesInference>>>;

/// Converts between the datatype-specific (untrustworthy) DatatypesInference
/// class and information about how to construct a trustworthy proof step
/// (ProofRule, children, args). It acts as a (lazy) proof generator where the
/// former is registered via notifyFact and the latter is asked for in
/// getProofFor, typically by the proof equality engine.
///
/// The main (private) method of this class is convert below, which is
/// called when we need to construct a proof node from an InferInfo.
pub struct InferProofCons {
    base: EnvObj,
    /// A dummy context used by this class if none is provided
    #[allow(dead_code)]
    d_context: Rc<Context>,
    /// The lazy fact map
    d_lazyFactMap: NodeDatatypesInferenceMap,
}

/// The steps of a CDProof with cvc5's default arguments.
fn addStep(cdp: &CDProof, expected: &Node, id: ProofRule, children: &[Node], args: &[Node]) {
    cdp.addStep(
        expected,
        id,
        children,
        args,
        false,
        CDPOverwrite::ASSUME_ONLY,
    );
}

fn addTrustedStep(cdp: &CDProof, expected: &Node, id: TrustId, children: &[Node]) {
    cdp.addTrustedStep(
        expected,
        id,
        children,
        &[],
        false,
        CDPOverwrite::ASSUME_ONLY,
    );
}

fn addTheoryRewriteStep(cdp: &CDProof, expected: &Node, id: ProofRewriteRule) {
    cdp.addTheoryRewriteStep(expected, id, false, CDPOverwrite::ASSUME_ONLY);
}

impl InferProofCons {
    pub fn new(env: &Rc<Env>, c: Option<&Context>) -> Self {
        let d_context = Context::new();
        let d_lazyFactMap = CDHashMap::new(c.unwrap_or(&d_context));
        Self {
            base: EnvObj::new(env),
            d_context,
            d_lazyFactMap,
        }
    }

    /// This is called to notify that di is an inference that may need a
    /// proof in the future.
    ///
    /// In detail, this class should be prepared to respond to a call to:
    ///   getProofFor(di.d_conc)
    /// in the remainder of the SAT context. This method copies di and stores
    /// it in the context-dependent map d_lazyFactMap below.
    ///
    /// This is used for lazy proof construction, where proofs are constructed
    /// only for facts that are explained.
    pub fn notifyFact(&self, di: &Rc<DatatypesInference>) {
        let fact = &di.base.d_conc;
        if self.d_lazyFactMap.find(fact).is_some() {
            return;
        }
        let symFact = CDProof::getSymmFact(&TNode::from(fact));
        if !symFact.isNull() && self.d_lazyFactMap.find(&symFact).is_some() {
            return;
        }
        self.d_lazyFactMap.insert(fact, &Some(di.clone()));
    }

    /// convert
    ///
    /// This method is called when the theory of strings makes an inference
    /// described by an InferInfo, whose fields are given by the first four
    /// arguments of this method.
    ///
    /// This method converts this call to instructions on what the proof rule
    /// step(s) are for concluding the conclusion of the inference. This
    /// information is stored in cdp.
    fn convert(&self, infer: InferenceId, conc: &Node, exp: &Node, cdp: &CDProof) {
        // split into vector
        let mut expv: Vec<Node> = Vec::new();
        if !exp.isNull() && !exp.isConst() {
            if exp.getKind() == Kind::AND {
                expv.extend(exp.begin().map(Node::from));
            } else {
                expv.push(exp.clone());
            }
        }
        let env = self.base.env();
        let nm = self.base.nodeManager();
        let mut success = false;
        match infer {
            InferenceId::DATATYPES_UNIF => {
                Assert!(expv.len() == 1);
                Assert!(
                    exp.getKind() == Kind::EQUAL
                        && exp[0].getKind() == Kind::APPLY_CONSTRUCTOR
                        && exp[1].getKind() == Kind::APPLY_CONSTRUCTOR
                        && exp[0].getOperator() == exp[1].getOperator()
                );
                Assert!(conc.getKind() == Kind::EQUAL);
                let mut narg = Node::null();
                let mut unifConc = conc.clone();
                for i in 0..exp[0].getNumChildren() {
                    let mut argSuccess = false;
                    if exp[0][i] == conc[0] && exp[1][i] == conc[1] {
                        argSuccess = true;
                    } else if exp[0][i] == conc[1] && exp[1][i] == conc[0] {
                        // it is for the symmetric fact
                        argSuccess = true;
                        unifConc = conc[1].eqNode(&conc[0]);
                    }
                    if argSuccess {
                        narg = nm.mkConstInt(&Rational::from(i as i64));
                        break;
                    }
                }
                if !narg.isNull() {
                    self.addDtUnif(cdp, &unifConc, exp, &narg);
                    success = true;
                }
            }
            InferenceId::DATATYPES_INST => {
                Assert!(conc.getKind() == Kind::EQUAL);
                let mut tst = Node::null();
                if expv.is_empty() {
                    // Tuples have no explanation (see
                    // TheoryDatatypes::instantiate). We use the tuple form of
                    // DT_INST, followed by SYMM and TRUE_ELIM.
                    let truen = nm.mkConst(&true);
                    let eq = utils::mkDtInst(&truen, &Node::from(&conc[0]));
                    if !eq.isNull() && eq[1] == *conc {
                        addStep(cdp, &eq, ProofRule::DT_INST, &[], std::slice::from_ref(&eq));
                        let eqs = conc.eqNode(&truen);
                        addStep(cdp, &eqs, ProofRule::SYMM, std::slice::from_ref(&eq), &[]);
                        addStep(
                            cdp,
                            conc,
                            ProofRule::TRUE_ELIM,
                            std::slice::from_ref(&eqs),
                            &[],
                        );
                        success = true;
                    } else if conc[0].getKind() == Kind::APPLY_CONSTRUCTOR {
                        // In rare cases, this rule is applied to a
                        // constructor without an explanation and introduces
                        // purification variables. In this case, it can be
                        // shown by MACRO_SR_PRED_INTRO. An example of this
                        // would be:
                        //   C(a) = C(s(@purify(C(a))))
                        // which requires converting to original form and
                        // rewriting.
                        let pc = env
                            .getProofNodeManager()
                            .expect("a proof node manager")
                            .getChecker();
                        let concc = pc.checkDebug(
                            ProofRule::MACRO_SR_PRED_INTRO,
                            &[],
                            std::slice::from_ref(conc),
                            conc,
                        );
                        if concc == *conc {
                            addStep(
                                cdp,
                                conc,
                                ProofRule::MACRO_SR_PRED_INTRO,
                                &[],
                                std::slice::from_ref(conc),
                            );
                            success = true;
                        }
                    }
                    // Otherwise (e.g. tuples with shared selectors), we use
                    // a trusted step below.
                } else if expv.len() == 1 {
                    tst = exp.clone();
                }
                if !tst.isNull() {
                    let n = utils::isTester_node(&tst);
                    if n >= 0 {
                        let eq = tst.eqNode(conc);
                        if utils::mkDtInst(&tst, &Node::from(&tst[0])) == eq {
                            addStep(cdp, &eq, ProofRule::DT_INST, &[], std::slice::from_ref(&eq));
                        } else {
                            addTrustedStep(cdp, &eq, TrustId::THEORY_INFERENCE_DATATYPES, &[]);
                        }
                        addStep(cdp, conc, ProofRule::EQ_RESOLVE, &[tst, eq], &[]);
                        success = true;
                    }
                }
            }
            InferenceId::DATATYPES_SPLIT => {
                Assert!(expv.is_empty());
                let t = if conc.getKind() == Kind::OR {
                    Node::from(&conc[0][0])
                } else {
                    Node::from(&conc[0])
                };
                addStep(cdp, conc, ProofRule::DT_SPLIT, &[], &[t]);
                success = true;
            }
            InferenceId::DATATYPES_COLLAPSE_SEL => {
                Assert!(exp.getKind() == Kind::EQUAL);
                let mut concEq = conc.clone();
                // might be a Boolean conclusion
                if conc.getKind() != Kind::EQUAL {
                    let concPol = conc.getKind() != Kind::NOT;
                    let concAtom = if concPol {
                        conc.clone()
                    } else {
                        Node::from(&conc[0])
                    };
                    concEq = concAtom.eqNode(&nm.mkConst(&concPol));
                }
                if concEq[0].getKind() != Kind::APPLY_SELECTOR {
                    // can happen for Boolean term variables, which are not
                    // currently supported.
                    success = false;
                } else {
                    Assert!(exp[0].getType(None).isDatatype());
                    let sop = concEq[0].getOperator();
                    let sl = nm.mkNode(Kind::APPLY_SELECTOR, (&sop, &exp[0]));
                    let sr = nm.mkNode(Kind::APPLY_SELECTOR, (&sop, &exp[1]));
                    // exp[0] = exp[1]
                    // --------------------- CONG        ----------------- DT_COLLAPSE
                    // s(exp[0]) = s(exp[1])             s(exp[1]) = r
                    // --------------------------------------------------- TRANS
                    // s(exp[0]) = r
                    let seq = sl.eqNode(&sr);
                    let mut cargs: Vec<Node> = Vec::new();
                    let cr = getCongRule(&sl, &mut cargs);
                    addStep(cdp, &seq, cr, std::slice::from_ref(exp), &cargs);
                    let sceq = sr.eqNode(&concEq[1]);
                    self.tryRewriteRule(
                        &sr,
                        &Node::from(&concEq[1]),
                        ProofRewriteRule::DT_COLLAPSE_SELECTOR,
                        cdp,
                    );
                    addStep(
                        cdp,
                        &sl.eqNode(&concEq[1]),
                        ProofRule::TRANS,
                        &[seq, sceq],
                        &[],
                    );
                    if conc.getKind() != Kind::EQUAL {
                        let eid = if conc.getKind() == Kind::NOT {
                            ProofRule::FALSE_ELIM
                        } else {
                            ProofRule::TRUE_ELIM
                        };
                        addStep(cdp, conc, eid, &[concEq], &[]);
                    }
                    success = true;
                }
            }
            InferenceId::DATATYPES_CLASH_CONFLICT => {
                addStep(
                    cdp,
                    conc,
                    ProofRule::MACRO_SR_PRED_ELIM,
                    std::slice::from_ref(exp),
                    &[],
                );
                success = true;
            }
            InferenceId::DATATYPES_TESTER_CONFLICT => {
                // rewrites to false under substitution
                let fn_ = nm.mkConst(&false);
                addStep(cdp, &fn_, ProofRule::MACRO_SR_PRED_ELIM, &expv, &[]);
                success = true;
            }
            InferenceId::DATATYPES_TESTER_MERGE_CONFLICT => {
                Assert!(2 <= expv.len() && expv.len() <= 3);
                let mut tester1 = expv[0].clone();
                let mut lit2 = expv[1].clone();
                // We assume below that tester1 is a positive tester is-C1(x),
                // which provides the argument x. The two tester literals may
                // however be given in either order, e.g. the conflict
                // ~is-C(a) ^ is-C(b) ^ a=b may have the negated tester first.
                // In that case, swap so that the positive tester takes the
                // tester1 role.
                if tester1.getKind() == Kind::NOT && lit2.getKind() == Kind::APPLY_TESTER {
                    std::mem::swap(&mut tester1, &mut lit2);
                }
                let pol = lit2.getKind() != Kind::NOT;
                let tester2 = if pol {
                    lit2.clone()
                } else {
                    Node::from(&lit2[0])
                };
                if tester1.getKind() == Kind::APPLY_TESTER
                    && tester2.getKind() == Kind::APPLY_TESTER
                {
                    let mut tester1c =
                        nm.mkNode(Kind::APPLY_TESTER, (&tester2.getOperator(), &tester1[0]));
                    tester1c = if pol { tester1c } else { tester1c.notNode() };
                    if tester1c != lit2 {
                        let mut targs: Vec<Node> = vec![lit2.clone()];
                        if expv.len() == 3 {
                            targs.push(expv[2].clone());
                        }
                        addStep(
                            cdp,
                            &tester1c,
                            ProofRule::MACRO_SR_PRED_TRANSFORM,
                            &targs,
                            std::slice::from_ref(&tester1c),
                        );
                    }
                    let fn_ = nm.mkConst(&false);
                    // if pol is true, it is a conflict is-C1(x) ^ is-C2(x)
                    // if pol is false, it is a conflict is-C1(x) ^ ~is-C1(x)
                    // In the former case, the proof may be of the form:
                    //            is-C2(y)  y = x
                    //            ----------------- MACRO_SR_PRED_TRANSFORM
                    // is-C1(x)   is-C2(x)
                    // -------------------
                    // false
                    // in the latter, case we prove this by DT_INST +
                    // rewriting below.
                    if !pol {
                        addStep(cdp, &fn_, ProofRule::CONTRA, &[tester1, tester1c], &[]);
                    } else {
                        // is-C1(x)
                        // ----------- DT_INST + EQ_RESOLVE
                        // x = C1(...)   is-C2(x)
                        // -----------   ----------- DT_INST + EQ_RESOLVE
                        // C1(...) = x   x = C2(...)
                        // ------------------------- TRANS
                        // C1(...) = C2(...)
                        // ----------------- DT_CONS_EQ_CLASH + EQ_RESOLVE
                        // false
                        // Note that C1 and C2 are always distinct constructors
                        // here, since this is a conflict between testers
                        // is-C1(x) and is-C2(x). Hence the equality
                        // C1(...) = C2(...) rewrites to false by the
                        // (non-macro) DT_CONS_EQ_CLASH rule.
                        let mut insts: Vec<Node> = Vec::new();
                        for i in 0..2 {
                            let t = if i == 0 {
                                tester1.clone()
                            } else {
                                tester1c.clone()
                            };
                            let eq = utils::mkDtInst(&t, &Node::from(&t[0]));
                            Assert!(!eq.isNull());
                            let mut inst = Node::from(&eq[1]);
                            addStep(cdp, &eq, ProofRule::DT_INST, &[], std::slice::from_ref(&eq));
                            addStep(
                                cdp,
                                &inst,
                                ProofRule::EQ_RESOLVE,
                                &[t.clone(), eq.clone()],
                                &[],
                            );
                            if i == 0 {
                                let instsym = inst[1].eqNode(&inst[0]);
                                addStep(
                                    cdp,
                                    &instsym,
                                    ProofRule::SYMM,
                                    std::slice::from_ref(&inst),
                                    &[],
                                );
                                inst = instsym;
                            }
                            insts.push(inst);
                        }
                        let ceq = insts[0][0].eqNode(&insts[1][1]);
                        addStep(cdp, &ceq, ProofRule::TRANS, &insts, &[]);
                        // C1 and C2 are always distinct constructors here, so
                        // that ceq rewrites to false by the (non-macro)
                        // DT_CONS_EQ_CLASH rule.
                        Assert!(insts[0][0].getOperator() != insts[1][1].getOperator());
                        self.tryRewriteRule(&ceq, &fn_, ProofRewriteRule::DT_CONS_EQ_CLASH, cdp);
                        let ceqf = ceq.eqNode(&fn_);
                        addStep(cdp, &fn_, ProofRule::EQ_RESOLVE, &[ceq, ceqf], &[]);
                    }
                    success = true;
                }
            }
            InferenceId::DATATYPES_PURIFY => {
                addStep(
                    cdp,
                    conc,
                    ProofRule::MACRO_SR_PRED_INTRO,
                    &[],
                    std::slice::from_ref(conc),
                );
                success = true;
            }
            InferenceId::DATATYPES_LABEL_EXH => {
                success = self.convertLabelExh(conc, &expv, cdp);
            }
            InferenceId::DATATYPES_CYCLE => {
                // the conflict is of the form
                // (and (= x (C1 ... x1 ...))
                //      (= x1 (C2 ... x2 ...)) ....
                //      (= x{n-1} (Cn ... xn ...))
                //      (= xn (C{n+1} ... x ...)))
                // We take the first n-1 equalities as a substitution and
                // apply it to the right hand side of the last equality, and
                // use DT_CYCLE to derive a conflict.
                Assert!(!expv.is_empty());
                let lastEq = expv[expv.len() - 1].clone();
                Assert!(lastEq.getKind() == Kind::EQUAL);
                let subs: Vec<Node> = expv[..expv.len() - 1].to_vec();
                let pc = env
                    .getProofNodeManager()
                    .expect("a proof node manager")
                    .getChecker();
                let eq = if !subs.is_empty() {
                    let lhs = Node::from(&lastEq[1]);
                    let eq = pc.checkDebug(
                        ProofRule::SUBS,
                        &subs,
                        std::slice::from_ref(&lhs),
                        &Node::null(),
                    );
                    Assert!(!eq.isNull());
                    addStep(cdp, &eq, ProofRule::SUBS, &subs, &[lhs]);
                    eq
                } else {
                    lastEq[1].eqNode(&lastEq[1])
                };
                let eq1 = lastEq[0].eqNode(&eq[1]);
                let falsen = env
                    .getRewriter()
                    .rewriteViaRule(ProofRewriteRule::DT_CYCLE, &eq1);
                if !falsen.isNull() {
                    // If eq1 is already one of the premises modulo symmetry,
                    // let CDProof use that premise directly. Adding a TRANS
                    // proof for it would make the premise's assumption depend
                    // on itself via automatic symmetry.
                    let cycleEqIsPremise = expv
                        .iter()
                        .any(|e| CDProof::isSame(&TNode::from(e), &TNode::from(&eq1)));
                    let eqq = eq1.eqNode(&falsen);
                    addTheoryRewriteStep(cdp, &eqq, ProofRewriteRule::DT_CYCLE);
                    addStep(
                        cdp,
                        &falsen,
                        ProofRule::EQ_RESOLVE,
                        &[eq1.clone(), eqq],
                        &[],
                    );
                    if eq1 != lastEq && !cycleEqIsPremise {
                        addStep(cdp, &eq1, ProofRule::TRANS, &[lastEq, eq], &[]);
                    }
                    success = true;
                }
            }
            // inferences currently not supported
            _ => {}
        }

        if !success {
            // failed to reconstruct, add trust
            addTrustedStep(cdp, conc, TrustId::THEORY_INFERENCE_DATATYPES, &expv);
        }
    }

    /// cvc5's case DATATYPES_LABEL_EXH of `convert`, which returns whether it
    /// succeeded (cvc5's `success`).
    fn convertLabelExh(&self, conc: &Node, expv: &[Node], cdp: &CDProof) -> bool {
        let env = self.base.env();
        let nm = self.base.nodeManager();
        // partition to substitution / testers
        // placeholder for MACRO_SR_PRED_TRANSFORM below.
        let mut expvs: Vec<Node> = vec![Node::null()];
        let mut expvt: Vec<Node> = Vec::new();
        let mut tmap: BTreeMap<Node, Node> = BTreeMap::new();
        for e in expv {
            if e.getKind() == Kind::NOT && e[0].getKind() == Kind::APPLY_TESTER {
                expvt.push(e.clone());
                tmap.insert(e[0].getOperator(), e.clone());
            } else if e.getKind() == Kind::EQUAL {
                expvs.push(e.clone());
            }
        }

        // Exhausted labels. For example, this proves ~is-cons(x) => is-nil(x)
        // We prove this by:
        // ------------------------ DT_SPLIT
        // is-cons(x) or is-nil(x)            ~is-cons(x)
        // ---------------------------------------------- CHAIN_RESOLUTION
        // is-nil(x)
        // The elaboration may be complicated by the fact that the testers are
        // considered modulo equality of their argument.
        // For instance, x=y ^ ~is-cons(x) => is-nil(y) would be another
        // valid input to this elaboration. this is handled below.
        Assert!(conc.getKind() == Kind::APPLY_TESTER);
        let t = Node::from(&conc[0]);
        let pc = env
            .getProofNodeManager()
            .expect("a proof node manager")
            .getChecker();
        let sconc = pc.checkDebug(
            ProofRule::DT_SPLIT,
            &[],
            std::slice::from_ref(&t),
            &Node::null(),
        );
        if sconc.isNull() {
            return false;
        }
        addStep(cdp, &sconc, ProofRule::DT_SPLIT, &[], &[t]);
        let truen = nm.mkConst(&true);
        let mut curr = sconc.clone();
        let mut premises: Vec<Node> = vec![sconc.clone()];
        let mut pols: Vec<Node> = Vec::new();
        let mut lits: Vec<Node> = Vec::new();
        for e in sconc.begin() {
            if *e == *conc {
                continue;
            }
            let en = e.notNode();
            premises.push(en.clone());
            pols.push(truen.clone());
            lits.push(Node::from(e));
            // must ensure we have a proof of en
            Assert!(e.getKind() == Kind::APPLY_TESTER);
            let mut successLit = false;
            if let Some(itt) = tmap.get(&e.getOperator()) {
                if *itt == en {
                    successLit = true;
                } else {
                    // Otherwise it is provable modulo equality, to handle e.g.
                    // (and (not (is-cons x)) (= x y)) => (is-nil y).
                    // The explanation has the equality of the argument of
                    // each tester with the argument of the conclusion, from
                    // which we prove it by congruence.
                    successLit = self.proveTesterModuloEq(itt, &en, &expvs, cdp);
                    if !successLit {
                        // otherwise, by substitution
                        expvs[0] = itt.clone();
                        let res = pc.checkDebug(
                            ProofRule::MACRO_SR_PRED_TRANSFORM,
                            &expvs,
                            std::slice::from_ref(&en),
                            &Node::null(),
                        );
                        if res == en {
                            addStep(
                                cdp,
                                &res,
                                ProofRule::MACRO_SR_PRED_TRANSFORM,
                                &expvs,
                                std::slice::from_ref(&en),
                            );
                            successLit = true;
                        }
                    }
                }
            }
            if !successLit {
                curr = Node::null();
                break;
            }
        }
        if !curr.isNull() {
            let args = vec![nm.mkNode(Kind::SEXPR, &pols), nm.mkNode(Kind::SEXPR, &lits)];
            curr = pc.checkDebug(ProofRule::CHAIN_RESOLUTION, &premises, &args, &Node::null());
            if !curr.isNull() {
                addStep(cdp, &curr, ProofRule::CHAIN_RESOLUTION, &premises, &args);
            }
        }
        let success = curr == *conc;
        Assert!(success);
        success
    }

    /// Prove the negated tester target (not (is-C t)) from the negated tester
    /// lit (not (is-C s)) and the equality of s and t among the equalities
    /// eqs, by congruence, adding the steps to cdp. Returns true if
    /// successful.
    fn proveTesterModuloEq(&self, lit: &Node, target: &Node, eqs: &[Node], cdp: &CDProof) -> bool {
        Assert!(lit.getKind() == Kind::NOT && lit[0].getKind() == Kind::APPLY_TESTER);
        Assert!(target.getKind() == Kind::NOT && target[0].getKind() == Kind::APPLY_TESTER);
        let s = &lit[0][0];
        let t = &target[0][0];
        let eqst = s.eqNode(t);
        let eqts = t.eqNode(s);
        for eq in eqs {
            if *eq != eqst && *eq != eqts {
                continue;
            }
            if *eq == eqts {
                addStep(cdp, &eqst, ProofRule::SYMM, std::slice::from_ref(eq), &[]);
            }
            //  (= s t)
            // --------------------------------- CONG
            // (= (is-C s) (is-C t))
            // --------------------------------- CONG
            // (= (not (is-C s)) (not (is-C t)))    (not (is-C s))
            // --------------------------------------------------- EQ_RESOLVE
            // (not (is-C t))
            let env = self.base.env();
            let teq = proveCong(&env, cdp, &Node::from(&lit[0]), &[eqst]);
            let neq = proveCong(&env, cdp, lit, &[teq]);
            Assert!(neq == lit.eqNode(target));
            addStep(cdp, target, ProofRule::EQ_RESOLVE, &[lit.clone(), neq], &[]);
            return true;
        }
        false
    }

    /// Add a step a=b to cdp using ProofRewriteRule rule r if possible, or a
    /// trust step otherwise.
    fn tryRewriteRule(&self, a: &Node, b: &Node, r: ProofRewriteRule, cdp: &CDProof) {
        let eq = a.eqNode(b);
        let ar = self.base.env().getRewriter().rewriteViaRule(r, a);
        if ar == *b {
            addTheoryRewriteStep(cdp, &eq, r);
        } else {
            addTrustedStep(cdp, &eq, TrustId::THEORY_INFERENCE_DATATYPES, &[]);
        }
    }

    /// Adds a step concluding t_i = s_i from C(t_1 ... t_n) = C(s_1 ... s_n),
    /// where i is stored in the node narg.
    fn addDtUnif(&self, cdp: &CDProof, conc: &Node, exp: &Node, narg: &Node) {
        //                         ---------------------------------------- DT_CONS_EQ
        // C(t1...tn) = C(s1...sn) (C(t1..tn) = C(s1..sn)) = (and t1 = s1 ... tn = sn)
        // ---------------------------------------------------------------- EQ_RESOLVE
        // (and t1 = s1 ... tn = sn)
        // ------------------------ AND_ELIM
        // ti = si
        let consEq = self
            .base
            .env()
            .getRewriter()
            .rewriteViaRule(ProofRewriteRule::DT_CONS_EQ, exp);
        Assert!(!consEq.isNull());
        let ceq = exp.eqNode(&consEq);
        addTheoryRewriteStep(cdp, &ceq, ProofRewriteRule::DT_CONS_EQ);
        addStep(
            cdp,
            &consEq,
            ProofRule::EQ_RESOLVE,
            &[exp.clone(), ceq],
            &[],
        );
        if consEq.getKind() == Kind::AND {
            addStep(
                cdp,
                conc,
                ProofRule::AND_ELIM,
                std::slice::from_ref(&consEq),
                std::slice::from_ref(narg),
            );
        } else {
            AlwaysAssert!(consEq == *conc);
        }
    }
}

impl ProofGenerator for InferProofCons {
    /// This returns the proof for fact. This is required for using this class
    /// as a lazy proof generator.
    ///
    /// It should be the case that a call was made to notifyFact(di) where
    /// di.d_conc is fact in this SAT context.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        // temporary proof
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof node manager");
        let pf = CDProof::new(&pnm, None, "CDProof", true);
        // get the inference
        let mut it = self.d_lazyFactMap.find(fact);
        if it.is_none() {
            let factSym = CDProof::getSymmFact(&TNode::from(fact));
            if !factSym.isNull() {
                // Use the symmetric fact. There is no need to explictly make
                // a SYMM proof, as this is handled by CDProof::getProofFor
                // below.
                it = self.d_lazyFactMap.find(&factSym);
            }
        }
        AlwaysAssert!(it.is_some());
        // now go back and convert it to proof steps and add to proof
        let di = it
            .expect("an inference for the fact")
            .get()
            .clone()
            .expect("an inference for the fact");
        // run the conversion
        self.convert(di.getId(), &di.base.d_conc, &di.base.d_exp, &pf);
        Some(pf.getProofFor(fact))
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "datatypes::InferProofCons".to_owned()
    }
}
