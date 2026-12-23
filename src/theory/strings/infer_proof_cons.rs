//! Port of src/theory/strings/infer_proof_cons.{h,cpp}.
//!
//! Implementation of inference to proof conversion.
//!
//! `convert` and its helpers are static, as in cvc5; the proof they add to
//! is an `Rc<CDProof>`, since `convertCoreSubs` hands it to a term
//! conversion proof generator as the generator of the substitution's
//! equalities, as cvc5 does. The steps of a case of `convert` that cvc5
//! leaves with `break` leave a labelled block. Trace output is omitted, as in
//! the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::context::cdhashmap::CDHashMap;
use crate::context::context::Context;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::getConversionConditions;
use crate::expr::node_manager::NodeManager;
use crate::expr::skolem_manager::SkolemManager;
use crate::expr::term_context::TermContext;
use crate::proof::conv_proof_generator::{TConvCachePolicy, TConvPolicy, TConvProofGenerator};
use crate::proof::method_id::{MethodId, addMethodIds};
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_node_algorithm::{getCongRule, proveCong};
use crate::proof::proof_step_buffer::ProofStep;
use crate::proof::theory_proof_step_buffer::TheoryProofStepBuffer;
use crate::proof::trust_id::{TrustId, mkTrustId};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::{InferenceId, getInferenceId, mkInferenceIdNode};
use crate::theory::strings::infer_info::InferInfo;
use crate::theory::strings::regexp_operation::RegExpOpr;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::theory::theory_inference::TheoryInference;
use crate::util::hash::HashSet;
use crate::{AlwaysAssert, Assert, DebugUnhandled, Kind, ProofRule, Rational};

/// Counts the number of times we traverse beneath a "non-core" operator.
/// This is used to reason about substitutions that assume reasoning about
/// concatentation and (dis)equalities only.
struct StringCoreTermContext;

impl TermContext for StringCoreTermContext {
    /// The initial value: not nested.
    fn initialValue(&self) -> u32 {
        0
    }
    /// Compute the value of the index^th child of t whose hash is tval
    fn computeValue(&self, t: &TNode, tval: u32, _index: usize) -> u32 {
        if tval < 2 {
            let k = t.getKind();
            // kinds we wish to substitute beneath
            if k == Kind::NOT || k == Kind::EQUAL || k == Kind::STRING_CONCAT {
                return tval;
            }
            return tval + 1;
        }
        2
    }
}

/// cvc5 maps to a `std::shared_ptr<InferInfo>`, which may be null.
type NodeInferInfoMap = CDHashMap<Node, Option<Rc<InferInfo>>>;

/// Converts between the strings-specific (untrustworthy) InferInfo class and
/// information about how to construct a trustworthy proof step
/// (ProofRule, children, args). It acts as a (lazy) proof generator where the
/// former is registered via notifyFact and the latter is asked for in
/// getProofFor, typically by the proof equality engine.
///
/// The main (private) method of this class is convert below, which is
/// called when we need to construct a proof node from an InferInfo.
///
/// This class uses lazy proof reconstruction. Namely, the getProofFor method
/// returns applications of the rule MACRO_STRING_INFERENCE, which store the
/// arguments to the proof conversion routine "convert" below.
pub struct InferProofCons {
    base: EnvObj,
    /// The lazy fact map
    d_lazyFactMap: NodeInferInfoMap,
}

impl InferProofCons {
    pub fn new(env: &Rc<Env>, c: &Context) -> Self {
        Self {
            base: EnvObj::new(env),
            d_lazyFactMap: CDHashMap::new(c),
        }
    }

    /// This is called to notify that ii is an inference that may need a
    /// proof in the future.
    ///
    /// In detail, this class should be prepared to respond to a call to:
    ///   getProofFor(ii.d_conc)
    /// in the remainder of the SAT context. This method copies ii and stores
    /// it in the context-dependent map d_lazyFactMap below.
    ///
    /// This is used for lazy proof construction, where proofs are
    /// constructed only for facts that are explained.
    pub fn notifyFact(&self, ii: &InferInfo) {
        let fact = &ii.d_conc;
        if self.d_lazyFactMap.find(fact).is_some() {
            return;
        }
        let symFact = CDProof::getSymmFact(fact);
        if !symFact.isNull() && self.d_lazyFactMap.find(&symFact).is_some() {
            return;
        }
        let iic = Rc::new(ii.clone());
        self.d_lazyFactMap.insert(&ii.d_conc, &Some(iic));
    }

    /// Same as above, but always overwrites. This is used for lemmas and
    /// conflicts, which do not necessarily have unique conclusions.
    pub fn notifyLemma(&self, ii: &InferInfo) {
        self.d_lazyFactMap
            .insert(&ii.d_conc, &Some(Rc::new(ii.clone())));
    }

    /// Pack arguments of a MACRO_STRING_INFERENCE rule application in args.
    /// This proof rule stores the arguments to the convert method of this
    /// class below.
    pub fn packArgs(
        conc: &Node,
        infer: InferenceId,
        isRev: bool,
        exp: &[Node],
        args: &mut Vec<Node>,
    ) {
        let nm = conc.getNodeManager();
        args.push(conc.clone());
        args.push(mkInferenceIdNode(&nm, infer));
        args.push(nm.mkConst(&isRev));
        // The vector exp is stored as arguments; its flatten form are
        // premises. We need both since the grouping of exp is important, e.g.
        // { (and a b), c } is different from { a, b, c } in the convert
        // routine, since positions of formulas in exp have special meaning.
        args.extend_from_slice(exp);
    }

    /// Inverse of the above method, which recovers the arguments that were
    /// packed into the vector args.
    pub fn unpackArgs(
        args: &[Node],
        conc: &mut Node,
        infer: &mut InferenceId,
        isRev: &mut bool,
        exp: &mut Vec<Node>,
    ) -> bool {
        Assert!(args.len() >= 3);
        *conc = args[0].clone();
        match getInferenceId(&args[1]) {
            Some(i) => *infer = i,
            None => return false,
        }
        *isRev = *args[2].getConst::<bool>();
        exp.extend_from_slice(&args[3..]);
        true
    }

    /// convert
    ///
    /// Add proof of running convert on the given arguments to CDProof pf.
    /// This is called lazily during proof post-processing.
    ///
    /// This method is called when the theory of strings makes an inference
    /// described by an InferInfo, whose fields are given by the first four
    /// arguments of this method.
    ///
    /// This method converts this call to instructions on what the proof rule
    /// step(s) are for concluding the conclusion of the inference. This
    /// information is either:
    ///
    /// (A) stored in the argument ps, which consists of:
    /// - A proof rule identifier (ProofStep::d_rule).
    /// - The premises of the proof step (ProofStep::d_children).
    /// - Arguments to the proof step (ProofStep::d_args).
    ///
    /// (B) If the proof for the inference cannot be captured by a single
    /// step, then the d_rule field of ps is not set, and useBuffer is set to
    /// true. In this case, the argument psb is updated to contain (possibly
    /// multiple) proof steps for how to construct a proof for the given
    /// inference. In particular, psb will contain a set of steps that form a
    /// proof whose conclusion is conc and whose free assumptions are exp.
    ///
    /// @param env Reference to the environment.
    /// @param infer The inference id.
    /// @param isRev Whether this was the reverse form of the inference id.
    /// @param conc The conclusion of the inference.
    /// @param exp The explanation of the inference.
    /// @param pf The proof to add to.
    /// @return true if we successfully added a proof of conc to pf, whose
    /// free assumptions are a subset of exp.
    #[allow(clippy::if_same_then_else)]
    pub fn convert(
        env: &Rc<Env>,
        infer: InferenceId,
        isRev: bool,
        conc: &Node,
        exp: &[Node],
        pf: &Rc<CDProof>,
    ) -> bool {
        // now go back and convert it to proof steps and add to proof
        let mut useBuffer = false;
        let mut ps = ProofStep::new();
        // ensure proof steps are unique
        let pc = pf.getManager().getChecker();
        let psb = TheoryProofStepBuffer::new(Some(&pc), Some(true), None);
        // Must flatten children with respect to AND to be ready to explain.
        // We store the index where each flattened vector begins, since some
        // explanations are grouped together using AND.
        let mut startExpIndex: Vec<usize> = Vec::new();
        for ec in exp {
            // store the index in the flattened vector
            startExpIndex.push(ps.d_children.len());
            utils::flattenOp(Kind::AND, ec, &mut ps.d_children);
        }
        // try to find a set of proof steps to incorporate into the buffer
        psb.clear();
        // explicitly add ASSUME steps to the proof step buffer for premises
        // of the inference, so that they will not be overwritten in the
        // reconstruction below
        for ec in &ps.d_children {
            psb.addStep(ProofRule::ASSUME, &[], std::slice::from_ref(ec), ec);
        }
        let nm = conc.getNodeManager();
        let nodeIsRev = nm.mkConst(&isRev);
        let null = Node::null();
        match infer {
            // ========================== equal by substitution+rewriting
            InferenceId::STRINGS_EXTF
            | InferenceId::STRINGS_EXTF_N
            | InferenceId::STRINGS_I_NORM_S
            | InferenceId::STRINGS_I_CONST_MERGE
            | InferenceId::STRINGS_I_NORM
            | InferenceId::STRINGS_LEN_NORM
            | InferenceId::STRINGS_NORMAL_FORM
            | InferenceId::STRINGS_EXTF_REW_SAME
            | InferenceId::STRINGS_I_CYCLE_CONFLICT => {
                let mut idMax = 0;
                // These inferences assume the substitution is applied to the
                // *arguments* of extended functions and the length function,
                // so we will allow the substitutions to fire in term context
                // value one.
                if infer == InferenceId::STRINGS_EXTF
                    || infer == InferenceId::STRINGS_EXTF_N
                    || infer == InferenceId::STRINGS_LEN_NORM
                    || infer == InferenceId::STRINGS_EXTF_REW_SAME
                {
                    idMax = 1;
                }
                // apply the substitution to conclude conc = conc', where
                // conc' is the result of applying the substitution to conc'.
                // This method further concludes conc from conc'. It then
                // remains to prove conc' below.
                let concr =
                    Self::convertCoreSubs(env, pf, &psb, conc, &ps.d_children, 0, idMax, true);
                if psb.applyPredIntro(
                    &concr,
                    &[],
                    Some(MethodId::SB_DEFAULT),
                    Some(MethodId::SBA_SEQUENTIAL),
                    Some(MethodId::RW_EXT_REWRITE),
                    None,
                ) {
                    // maybe extended rewrite
                    useBuffer = true;
                }
            }
            // ========================== substitution + rewriting
            InferenceId::STRINGS_RE_NF_CONFLICT
            | InferenceId::STRINGS_EXTF_D
            | InferenceId::STRINGS_EXTF_D_N
            | InferenceId::STRINGS_I_CONST_CONFLICT
            | InferenceId::STRINGS_UNIT_CONST_CONFLICT
            | InferenceId::STRINGS_ARITH_BOUND_CONFLICT => {
                if !ps.d_children.is_empty() {
                    let nc = ps.d_children.len();
                    let exps: Vec<Node> = ps.d_children[..nc - 1].to_vec();
                    let psrc = ps.d_children[nc - 1].clone();
                    // we apply the substitution on the purified form to get
                    // the original conclusion
                    if psb.applyPredTransform(&psrc, conc, &exps, None, None, None, None) {
                        useBuffer = true;
                    } else {
                        // More aggressive: lift to original form and use
                        // extended rewriting. A common case that this covers
                        // is arithmetic bound conflicts like
                        // (= (str.len @purifyN) 5) where @purifyN is the
                        // purification skolem for (str.++ "ABCDEF" x).
                        let psrco = SkolemManager::getOriginalForm(&psrc);
                        if psb.applyPredTransform(
                            &psrco,
                            conc,
                            &exps,
                            Some(MethodId::SB_DEFAULT),
                            Some(MethodId::SBA_SEQUENTIAL),
                            Some(MethodId::RW_EXT_REWRITE),
                            None,
                        ) {
                            useBuffer =
                                psb.applyPredTransform(&psrc, &psrco, &[], None, None, None, None);
                        }
                    }
                    // Maybe involves AND_ELIM?
                    if !useBuffer {
                        let res = psb.applyPredElim(&psrc, &exps, None, None, None);
                        useBuffer = Self::convertAndElim(&nm, &res, conc, &psb);
                    }
                } else {
                    // use the predicate version?
                    ps.d_args.push(conc.clone());
                    ps.d_rule = ProofRule::MACRO_SR_PRED_INTRO;
                }
            }
            // ========================== rewrite pred
            InferenceId::STRINGS_EXTF_EQ_REW => 'c: {
                // Use the last premise before flattening. The same equality
                // may already occur in the explanation of the arguments, in
                // which case flattenOp removes its final occurrence.
                let src = exp[exp.len() - 1].clone();
                // apply the substitution using the proper contextual
                // information using the utility method
                // A repeated equality can also be a substitution for a
                // subterm. A repeated Boolean predicate (e.g. str.in_re)
                // cannot.
                let mut expe: Vec<Node> = Vec::new();
                for e in &ps.d_children[..startExpIndex[startExpIndex.len() - 1]] {
                    if *e != src || e.getKind() == Kind::EQUAL {
                        expe.push(e.clone());
                    }
                }
                let mut mainEqSRew = Self::convertCoreSubs(env, pf, &psb, &src, &expe, 1, 1, false);
                mainEqSRew = psb.applyPredElim(&mainEqSRew, &[], None, None, None);
                if mainEqSRew == *conc {
                    useBuffer = true;
                    break 'c;
                } else if mainEqSRew.getKind() != Kind::EQUAL {
                    // Note this can happen in rare cases where
                    // substitution+rewriting is more powerful than
                    // congruence+rewriting. We fail to reconstruct the proof
                    // in this case.
                    break 'c;
                }
                // may need the "extended equality rewrite"
                let mainEqSRew2 = psb.applyPredElim(
                    &mainEqSRew,
                    &[],
                    Some(MethodId::SB_DEFAULT),
                    Some(MethodId::SBA_SEQUENTIAL),
                    Some(MethodId::RW_REWRITE_EQ_EXT),
                );
                // it may have rewritten to an AND, in which case we get the
                // conjunct
                if Self::convertAndElim(&nm, &mainEqSRew2, conc, &psb) {
                    useBuffer = true;
                    break 'c;
                }
                // rewrite again with default rewriter
                let mainEqSRew3 = psb.applyPredElim(&mainEqSRew2, &[], None, None, None);
                useBuffer = mainEqSRew3 == *conc;
            }
            // ========================== extensionality
            InferenceId::STRINGS_DEQ_EXTENSIONALITY => {
                ps.d_rule = ProofRule::STRING_EXT;
            }
            // ========================== substitution+rewriting, CONCAT_EQ, ...
            InferenceId::STRINGS_F_CONST
            | InferenceId::STRINGS_F_UNIFY
            | InferenceId::STRINGS_F_ENDPOINT_EMP
            | InferenceId::STRINGS_F_ENDPOINT_EQ
            | InferenceId::STRINGS_F_NCTN
            | InferenceId::STRINGS_N_EQ_CONF
            | InferenceId::STRINGS_N_CONST
            | InferenceId::STRINGS_N_UNIFY
            | InferenceId::STRINGS_N_ENDPOINT_EMP
            | InferenceId::STRINGS_N_ENDPOINT_EQ
            | InferenceId::STRINGS_N_NCTN
            | InferenceId::STRINGS_SSPLIT_CST_PROP
            | InferenceId::STRINGS_SSPLIT_VAR_PROP
            | InferenceId::STRINGS_SSPLIT_CST
            | InferenceId::STRINGS_SSPLIT_VAR => 'c: {
                // All of the above inferences have the form:
                //   (explanation for why t and s have the same prefix/suffix) ^
                //   t = s ^
                //   (length constraint)?
                // We call t=s the "main equality" below. The length
                // constraint is optional, which we split on below.
                let nchild = ps.d_children.len();
                let mut mainEqIndex = 0;
                let mut mainEqIndexSet = false;
                // the length constraint
                let mut lenConstraint: Vec<Node> = Vec::new();
                // these inferences have a length constraint as the last
                // explain
                if infer == InferenceId::STRINGS_N_UNIFY
                    || infer == InferenceId::STRINGS_F_UNIFY
                    || infer == InferenceId::STRINGS_SSPLIT_CST
                    || infer == InferenceId::STRINGS_SSPLIT_VAR
                    || infer == InferenceId::STRINGS_SSPLIT_VAR_PROP
                    || infer == InferenceId::STRINGS_SSPLIT_CST_PROP
                {
                    if exp.len() >= 2 {
                        Assert!(exp.len() <= startExpIndex.len());
                        // The index of the "main" equality is the last
                        // equality before the length explanation.
                        mainEqIndex = startExpIndex[exp.len() - 1] - 1;
                        mainEqIndexSet = true;
                        // the remainder is the length constraint
                        lenConstraint.extend_from_slice(&ps.d_children[mainEqIndex + 1..]);
                    }
                } else if nchild >= 1 {
                    // The index of the main equality is the last child.
                    mainEqIndex = nchild - 1;
                    mainEqIndexSet = true;
                }
                let mut mainEq = Node::null();
                if mainEqIndexSet {
                    mainEq = ps.d_children[mainEqIndex].clone();
                }
                if mainEq.isNull() || mainEq.getKind() != Kind::EQUAL {
                    break 'c;
                }
                let mut pmainEq = mainEq.clone();
                // Use the explanation preceding the main equality to align its
                // sides.
                if mainEqIndex > 0 {
                    let rexp: Vec<Node> = ps.d_children[..mainEqIndex].to_vec();
                    if infer == InferenceId::STRINGS_F_CONST
                        || infer == InferenceId::STRINGS_F_UNIFY
                        || infer == InferenceId::STRINGS_F_ENDPOINT_EMP
                        || infer == InferenceId::STRINGS_F_ENDPOINT_EQ
                    {
                        // The explanation of these inferences relates
                        // occurrences of components and is not a substitution.
                        pmainEq = Self::convertFlatForm(
                            env,
                            pf,
                            &psb,
                            &mainEq,
                            &rexp,
                            isRev,
                            infer == InferenceId::STRINGS_F_CONST,
                        );
                    } else {
                        // Normal form inferences are processed as
                        // substitutions in the core solver. Apply them using
                        // the utility method below.
                        pmainEq = Self::convertCoreSubs(env, pf, &psb, &mainEq, &rexp, 0, 0, false);
                    }
                }
                // now, conclude the proper equality
                let mut mainEqSRew = psb.applyPredElim(&pmainEq, &[], None, None, None);
                if mainEqSRew == *conc {
                    useBuffer = true;
                    break 'c;
                }
                // may need to splice constants
                mainEqSRew =
                    Self::spliceConstants(ProofRule::CONCAT_EQ, &psb, &mainEqSRew, conc, isRev);
                // now, apply CONCAT_EQ to get the remainder
                let childrenCeq = vec![mainEqSRew.clone()];
                let argsCeq = vec![nodeIsRev.clone()];
                let mut mainEqCeq =
                    psb.tryStep(ProofRule::CONCAT_EQ, &childrenCeq, &argsCeq, &null);
                if mainEqCeq.isNull() || mainEqCeq.getKind() != Kind::EQUAL {
                    // fail
                    break 'c;
                }
                // get the heads of the equality
                let mut tvec: Vec<Node> = Vec::new();
                let mut svec: Vec<Node> = Vec::new();
                utils::getConcat(&mainEqCeq[0], &mut tvec);
                utils::getConcat(&mainEqCeq[1], &mut svec);
                let mut t0 = tvec[if isRev { tvec.len() - 1 } else { 0 }].clone();
                let mut s0 = svec[if isRev { svec.len() - 1 } else { 0 }].clone();
                // Now, mainEqCeq is an equality t ++ ... == s ++ ... where the
                // inference involved t and s.
                if infer == InferenceId::STRINGS_N_ENDPOINT_EQ
                    || infer == InferenceId::STRINGS_N_ENDPOINT_EMP
                    || infer == InferenceId::STRINGS_F_ENDPOINT_EQ
                    || infer == InferenceId::STRINGS_F_ENDPOINT_EMP
                {
                    // Should be equal to conclusion already, or rewrite to it.
                    // Notice that this step is necessary to handle the
                    // "rproc" optimization in processSimpleNEq. We first try
                    // CONCAT_EQ with !isRev, which strips the common
                    // components from the opposite end. This is required if
                    // the conclusion and the remainder of the equality are not
                    // equivalent modulo (extended) rewriting.
                    let cexp: Vec<Node> = Vec::new();
                    let mainEqCeqRev = psb.tryStep(
                        ProofRule::CONCAT_EQ,
                        &[mainEqCeq.clone()],
                        &[nm.mkConst(&!isRev)],
                        &null,
                    );
                    if !mainEqCeqRev.isNull()
                        && (mainEqCeqRev == *conc
                            || (conc.getKind() == Kind::EQUAL
                                && mainEqCeqRev == conc[1].eqNode(&conc[0])))
                    {
                        if mainEqCeqRev != *conc {
                            psb.tryStep(
                                ProofRule::SYMM,
                                std::slice::from_ref(&mainEqCeqRev),
                                &[],
                                &null,
                            );
                        }
                        useBuffer = true;
                    } else if psb.applyPredTransform(
                        &mainEqCeq,
                        conc,
                        &cexp,
                        Some(MethodId::SB_DEFAULT),
                        Some(MethodId::SBA_SEQUENTIAL),
                        Some(MethodId::RW_REWRITE_EQ_EXT),
                        None,
                    ) {
                        // success
                        useBuffer = true;
                    }
                    // Otherwise, note that EMP rules conclude ti = "" where
                    // t1 ++ ... ++ tn == "". However, these are very rarely
                    // applied, let alone for 2+ children. This case is
                    // intentionally unhandled here.
                } else if infer == InferenceId::STRINGS_F_NCTN
                    || infer == InferenceId::STRINGS_N_NCTN
                {
                    // May require extended equality rewrite, applied after the
                    // rewrite above. Notice we need both in sequence since ext
                    // equality rewriting is not recursive.
                    let mut argsERew: Vec<Node> = Vec::new();
                    addMethodIds(
                        &nm,
                        &mut argsERew,
                        MethodId::SB_DEFAULT,
                        MethodId::SBA_SEQUENTIAL,
                        MethodId::RW_REWRITE_EQ_EXT,
                    );
                    let mainEqERew = psb.tryStep(
                        ProofRule::MACRO_SR_PRED_ELIM,
                        &[mainEqCeq.clone()],
                        &argsERew,
                        &null,
                    );
                    if mainEqERew == *conc {
                        useBuffer = true;
                    }
                } else {
                    // may need to apply symmetry
                    if (infer == InferenceId::STRINGS_SSPLIT_CST
                        || infer == InferenceId::STRINGS_SSPLIT_CST_PROP)
                        && t0.isConst()
                    {
                        Assert!(!s0.isConst());
                        mainEqCeq = psb.tryStep(ProofRule::SYMM, &[mainEqCeq.clone()], &[], &null);
                        std::mem::swap(&mut t0, &mut s0);
                    }
                    if infer == InferenceId::STRINGS_N_UNIFY
                        || infer == InferenceId::STRINGS_F_UNIFY
                    {
                        if conc.getKind() != Kind::EQUAL {
                            break 'c;
                        }
                        // one side should match, the other side could be a
                        // split constant
                        if conc[0] != *t0 && conc[1] != *s0 {
                            mainEqCeq =
                                psb.tryStep(ProofRule::SYMM, &[mainEqCeq.clone()], &[], &null);
                            std::mem::swap(&mut t0, &mut s0);
                        }
                        Assert!(conc[0].isConst() == t0.isConst());
                        Assert!(conc[1].isConst() == s0.isConst());
                    }
                    let mut rule = ProofRule::UNKNOWN;
                    // the form of the required length constraint expected by
                    // the proof
                    let mut lenReq = Node::null();
                    let mut lenSuccess = false;
                    if infer == InferenceId::STRINGS_N_UNIFY
                        || infer == InferenceId::STRINGS_F_UNIFY
                    {
                        // first, splice if necessary
                        mainEqCeq = Self::spliceConstants(
                            ProofRule::CONCAT_UNIFY,
                            &psb,
                            &mainEqCeq,
                            conc,
                            isRev,
                        );
                        // the required premise for unify is always
                        // len(x) = len(y), however the explanation may not be
                        // literally this. Thus, we need to reconstruct a proof
                        // from the given explanation. it should be the case
                        // that lenConstraint => lenReq. We use terms in the
                        // conclusion equality, not t0, s0 here.
                        lenReq = nm
                            .mkNode(Kind::STRING_LENGTH, &conc[0])
                            .eqNode(&nm.mkNode(Kind::STRING_LENGTH, &conc[1]));
                        lenSuccess = Self::convertLengthPf(&lenReq, &lenConstraint, &psb);
                        rule = ProofRule::CONCAT_UNIFY;
                    } else if infer == InferenceId::STRINGS_SSPLIT_VAR {
                        // may have to flip
                        Assert!(
                            conc.getKind() == Kind::AND
                                && conc[0].getKind() == Kind::OR
                                && conc[0][0].getKind() == Kind::EQUAL
                        );
                        if conc[0][0][0] != *t0 {
                            mainEqCeq =
                                psb.tryStep(ProofRule::SYMM, &[mainEqCeq.clone()], &[], &null);
                            std::mem::swap(&mut t0, &mut s0);
                        }
                        // it should be the case that lenConstraint => lenReq
                        lenReq = nm
                            .mkNode(Kind::STRING_LENGTH, &t0)
                            .eqNode(&nm.mkNode(Kind::STRING_LENGTH, &s0))
                            .notNode();
                        lenSuccess = Self::convertLengthPf(&lenReq, &lenConstraint, &psb);
                        rule = ProofRule::CONCAT_SPLIT;
                    } else if infer == InferenceId::STRINGS_SSPLIT_CST {
                        // first, splice if necessary
                        mainEqCeq = Self::spliceConstants(
                            ProofRule::CONCAT_CSPLIT,
                            &psb,
                            &mainEqCeq,
                            conc,
                            isRev,
                        );
                        // it should be the case that lenConstraint => lenReq
                        lenReq = nm
                            .mkNode(Kind::STRING_LENGTH, &t0)
                            .eqNode(&nm.mkConstInt(&Rational::from(0)))
                            .notNode();
                        lenSuccess = Self::convertLengthPf(&lenReq, &lenConstraint, &psb);
                        rule = ProofRule::CONCAT_CSPLIT;
                    } else if infer == InferenceId::STRINGS_SSPLIT_VAR_PROP {
                        // it should be the case that lenConstraint => lenReq
                        for r in 0..2 {
                            lenReq = nm.mkNode(
                                Kind::GT,
                                (
                                    &nm.mkNode(Kind::STRING_LENGTH, &t0),
                                    &nm.mkNode(Kind::STRING_LENGTH, &s0),
                                ),
                            );
                            if Self::convertLengthPf(&lenReq, &lenConstraint, &psb) {
                                lenSuccess = true;
                                break;
                            }
                            if r == 0 {
                                // may be the other direction
                                mainEqCeq =
                                    psb.tryStep(ProofRule::SYMM, &[mainEqCeq.clone()], &[], &null);
                                std::mem::swap(&mut t0, &mut s0);
                            }
                        }
                        rule = ProofRule::CONCAT_LPROP;
                    } else if infer == InferenceId::STRINGS_SSPLIT_CST_PROP {
                        // it should be the case that lenConstraint => lenReq
                        lenReq = nm
                            .mkNode(Kind::STRING_LENGTH, &t0)
                            .eqNode(&nm.mkConstInt(&Rational::from(0)))
                            .notNode();
                        lenSuccess = Self::convertLengthPf(&lenReq, &lenConstraint, &psb);
                        rule = ProofRule::CONCAT_CPROP;
                    } else if infer == InferenceId::STRINGS_N_CONST
                        || infer == InferenceId::STRINGS_F_CONST
                        || infer == InferenceId::STRINGS_N_EQ_CONF
                    {
                        // first, splice if necessary
                        mainEqCeq = Self::spliceConstants(
                            ProofRule::CONCAT_UNIFY,
                            &psb,
                            &mainEqCeq,
                            conc,
                            isRev,
                        );
                        // Should be a constant conflict. We use CONCAT_UNIFY
                        // to infer an equality between string or sequence
                        // values, which will rewrite to false below, justifed
                        // by EVALUATE or DISTINCT_VALUES after elaboration.
                        rule = ProofRule::CONCAT_UNIFY;
                        let mut tvecs: Vec<Node> = Vec::new();
                        let mut svecs: Vec<Node> = Vec::new();
                        utils::getConcat(&mainEqCeq[0], &mut tvecs);
                        utils::getConcat(&mainEqCeq[1], &mut svecs);
                        t0 = tvecs[if isRev { tvecs.len() - 1 } else { 0 }].clone();
                        s0 = svecs[if isRev { svecs.len() - 1 } else { 0 }].clone();
                        // add length requirement, which due to the splicing
                        // above should hold
                        lenReq = nm
                            .mkNode(Kind::STRING_LENGTH, &t0)
                            .eqNode(&nm.mkNode(Kind::STRING_LENGTH, &s0));
                        // should be shown by evaluation
                        lenSuccess = psb.applyPredIntro(&lenReq, &[], None, None, None, None);
                        // will conclude an equality between string/sequence
                        // values, which will rewrite to false.
                    }
                    if !lenSuccess {
                        break 'c;
                    }
                    if rule != ProofRule::UNKNOWN {
                        // apply the given rule
                        let childrenMain = vec![mainEqCeq.clone(), lenReq.clone()];
                        let argsMain = vec![nodeIsRev.clone()];
                        let mainEqMain = psb.tryStep(rule, &childrenMain, &argsMain, &null);
                        // either equal or rewrites to it
                        if Self::applyPredTransformConversion(&mainEqMain, conc, &psb) {
                            // requires that length success is also true
                            useBuffer = true;
                        }
                    } else {
                        // should always have given a rule to try above
                        DebugUnhandled!("No reconstruction rule given for {:?}", infer);
                    }
                }
            }
            // ========================== Disequalities
            InferenceId::STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT
            | InferenceId::STRINGS_DEQ_DISL_STRINGS_SPLIT => {
                if conc.getKind() != Kind::AND
                    || conc.getNumChildren() != 2
                    || conc[0].getKind() != Kind::EQUAL
                    || !conc[0][0].getType(None).isStringLike()
                    || conc[1].getKind() != Kind::EQUAL
                    || conc[1][0].getKind() != Kind::STRING_LENGTH
                {
                    DebugUnhandled!("unexpected conclusion {:?} for {:?}", conc, infer);
                } else {
                    let lenReq = nm.mkNode(
                        Kind::GEQ,
                        (&nm.mkNode(Kind::STRING_LENGTH, &conc[0][0]), &conc[1][1]),
                    );
                    if Self::convertLengthPf(&lenReq, &ps.d_children, &psb) {
                        let nPos =
                            nm.mkNode(Kind::GEQ, (&conc[1][1], &nm.mkConstInt(&Rational::from(0))));
                        psb.applyPredIntro(
                            &nPos,
                            &[],
                            Some(MethodId::SB_DEFAULT),
                            Some(MethodId::SBA_SEQUENTIAL),
                            Some(MethodId::RW_EXT_REWRITE),
                            None,
                        );
                        // make the proof
                        let childrenMain = vec![nPos, lenReq];
                        let argsMain = vec![nodeIsRev.clone()];
                        let mainConc = psb.tryStep(
                            ProofRule::STRING_DECOMPOSE,
                            &childrenMain,
                            &argsMain,
                            &null,
                        );
                        useBuffer = mainConc == *conc;
                        if !useBuffer {
                            // Should be made equal by transformation. This
                            // step is necessary if rewriting was used to
                            // change the skolem introduced in the conclusion.
                            useBuffer = psb.applyPredTransform(
                                &mainConc,
                                conc,
                                &[],
                                None,
                                None,
                                None,
                                None,
                            );
                        }
                    } else {
                        DebugUnhandled!("Failed to convert length {:?}", lenReq);
                    }
                }
            }
            // ========================== Boolean split
            InferenceId::STRINGS_CARD_SP
            | InferenceId::STRINGS_LEN_SPLIT
            | InferenceId::STRINGS_LEN_SPLIT_EMP
            | InferenceId::STRINGS_DEQ_DISL_EMP_SPLIT
            | InferenceId::STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT
            | InferenceId::STRINGS_DEQ_STRINGS_EQ
            | InferenceId::STRINGS_DEQ_LENS_EQ
            | InferenceId::STRINGS_DEQ_LENGTH_SP
            | InferenceId::STRINGS_UNIT_SPLIT => {
                if conc.getKind() != Kind::OR {
                    // This should never happen. If it does, we resort to using
                    // THEORY_INFERENCE_STRINGS below (in production mode).
                    DebugUnhandled!("Expected OR conclusion for {:?}", infer);
                } else {
                    ps.d_rule = ProofRule::SPLIT;
                    Assert!(ps.d_children.is_empty());
                    ps.d_args.push(Node::from(&conc[0]));
                }
            }
            // ========================== Regular expression unfolding
            InferenceId::STRINGS_RE_UNFOLD_POS | InferenceId::STRINGS_RE_UNFOLD_NEG => {
                Assert!(!ps.d_children.is_empty());
                let nchild = ps.d_children.len();
                let mut mem = ps.d_children[nchild - 1].clone();
                if nchild > 1 {
                    // if more than one, apply MACRO_SR_PRED_ELIM
                    let tcs: Vec<Node> = ps.d_children[..nchild - 1].to_vec();
                    mem = psb.applyPredElim(&mem, &tcs, None, None, None);
                    useBuffer = true;
                }
                let mut r = ProofRule::UNKNOWN;
                let mut args: Vec<Node> = Vec::new();
                if mem.isNull() {
                    // failed to eliminate above
                    DebugUnhandled!("Failed to apply MACRO_SR_PRED_ELIM for RE unfold");
                    useBuffer = false;
                } else if infer == InferenceId::STRINGS_RE_UNFOLD_POS {
                    r = ProofRule::RE_UNFOLD_POS;
                } else {
                    r = ProofRule::RE_UNFOLD_NEG;
                    // it may be an optimized form of concat simplification
                    Assert!(
                        mem.getKind() == Kind::NOT && mem[0].getKind() == Kind::STRING_IN_REGEXP
                    );
                    if mem[0][1].getKind() == Kind::REGEXP_CONCAT {
                        let mut isCRev = false;
                        let reLen =
                            RegExpOpr::getRegExpConcatFixed(&Node::from(&mem[0][1]), &mut isCRev);
                        // if we can find a fixed length for a component, use
                        // the optimized version
                        if !reLen.isNull() {
                            r = ProofRule::RE_UNFOLD_NEG_CONCAT_FIXED;
                            args.push(nm.mkConst(&isCRev));
                        }
                    }
                }
                if useBuffer {
                    mem = psb.tryStep(r, &[mem.clone()], &args, &null);
                    // should match the conclusion
                    useBuffer = mem == *conc;
                } else {
                    ps.d_rule = r;
                    ps.d_args = args;
                }
            }
            // ========================== Reduction
            InferenceId::STRINGS_CTN_POS | InferenceId::STRINGS_CTN_NEG_EQUAL => 'c: {
                if ps.d_children.len() != 1 {
                    break 'c;
                }
                let polarity = ps.d_children[0].getKind() != Kind::NOT;
                let atom = if polarity {
                    ps.d_children[0].clone()
                } else {
                    Node::from(&ps.d_children[0][0])
                };
                let args = vec![atom];
                let res = psb.tryStep(ProofRule::STRING_EAGER_REDUCTION, &[], &args, &null);
                if res.isNull() {
                    break 'c;
                }
                // ite( contains(x,t), x = k1 ++ t ++ k2, x != t )
                let tiChildren = vec![ps.d_children[0].clone()];
                let ctnt = psb.tryStep(
                    if polarity {
                        ProofRule::TRUE_INTRO
                    } else {
                        ProofRule::FALSE_INTRO
                    },
                    &tiChildren,
                    &[],
                    &null,
                );
                if ctnt.isNull() || ctnt.getKind() != Kind::EQUAL {
                    break 'c;
                }
                let tchildren = vec![ctnt];
                // apply substitution { contains(x,t) -> true|false } and
                // rewrite to get conclusion x = k1 ++ t ++ k2 or x != t.
                if psb.applyPredTransform(&res, conc, &tchildren, None, None, None, None) {
                    useBuffer = true;
                }
            }
            InferenceId::STRINGS_REDUCTION => 'c: {
                let nchild = conc.getNumChildren();
                let mut mainEq = Node::null();
                if conc.getKind() == Kind::EQUAL {
                    mainEq = conc.clone();
                } else if conc.getKind() == Kind::AND && conc[nchild - 1].getKind() == Kind::EQUAL {
                    mainEq = Node::from(&conc[nchild - 1]);
                }
                if mainEq.isNull() {
                    DebugUnhandled!("Unexpected reduction {:?}", conc);
                    break 'c;
                }
                // the left hand side of the last conjunct is the term we are
                // reducing
                let argsRed = vec![Node::from(&mainEq[0])];
                let red = psb.tryStep(ProofRule::STRING_REDUCTION, &[], &argsRed, &null);
                if !red.isNull() {
                    if red == *conc {
                        useBuffer = true;
                    } else if Self::applyPredTransformConversion(&red, conc, &psb) {
                        useBuffer = true;
                    }
                }
            }
            // ========================== code injectivity
            InferenceId::STRINGS_CODE_INJ => {
                ps.d_rule = ProofRule::STRING_CODE_INJ;
                Assert!(
                    conc.getKind() == Kind::OR
                        && conc.getNumChildren() == 3
                        && conc[2].getKind() == Kind::EQUAL
                );
                ps.d_args.push(Node::from(&conc[2][0]));
                ps.d_args.push(Node::from(&conc[2][1]));
            }
            // ========================== unit injectivity
            InferenceId::STRINGS_UNIT_INJ => {
                Assert!(conc.getKind() == Kind::EQUAL);
                Assert!(ps.d_children.len() == 1 && ps.d_children[0].getKind() == Kind::EQUAL);
                let concS = psb.tryStep(ProofRule::STRING_SEQ_UNIT_INJ, &ps.d_children, &[], &null);
                if !concS.isNull() {
                    // may need to apply symmetry
                    if concS != *conc {
                        let ss = psb.tryStep(ProofRule::SYMM, &[concS], &[], &null);
                        useBuffer = ss == *conc;
                    } else {
                        useBuffer = true;
                    }
                }
            }
            // ========================== prefix conflict
            InferenceId::STRINGS_PREFIX_CONFLICT | InferenceId::STRINGS_PREFIX_CONFLICT_MIN => 'c: {
                let mut eqs: Vec<Node> = Vec::new();
                for e in &ps.d_children {
                    let ek = e.getKind();
                    if ek == Kind::EQUAL {
                        eqs.push(e.clone());
                    } else if ek == Kind::STRING_IN_REGEXP {
                        // unfold it and extract the equality
                        let children = vec![e.clone()];
                        let args: Vec<Node> = Vec::new();
                        let eunf = psb.tryStep(ProofRule::RE_UNFOLD_POS, &children, &args, &null);
                        if eunf.isNull() {
                            continue;
                        } else if eunf.getKind() == Kind::AND {
                            // equality is the first conjunct
                            let childrenAE = vec![eunf.clone()];
                            let argsAE = vec![nm.mkConstInt(&Rational::from(0))];
                            let eunfAE =
                                psb.tryStep(ProofRule::AND_ELIM, &childrenAE, &argsAE, &null);
                            if eunfAE.isNull() || eunfAE.getKind() != Kind::EQUAL {
                                DebugUnhandled!(
                                    "Unexpected unfolded premise {:?} for {:?}",
                                    eunf,
                                    infer
                                );
                                continue;
                            }
                            eqs.push(eunfAE);
                        } else if eunf.getKind() == Kind::EQUAL {
                            eqs.push(eunf);
                        }
                    } else {
                        // not sure how to use this assumption
                        DebugUnhandled!("Unexpected premise {:?} for {:?}", e, infer);
                    }
                }
                if eqs.is_empty() {
                    break 'c;
                }
                // connect via transitivity
                let mut curr = eqs[0].clone();
                let mut subs: Vec<Node> = Vec::new();
                for eqi in eqs.iter().skip(1) {
                    let prev = curr.clone();
                    curr = Self::convertTrans(&curr, eqi, &psb);
                    // if it is not a transitive step, it corresponds to a
                    // substitution
                    if curr.isNull() {
                        curr = prev;
                        // This is an equality between a variable and a
                        // concatention or constant term (for example see
                        // below).
                        // orient the substitution properly
                        if !eqi[1].isConst() && eqi[1].getKind() != Kind::STRING_CONCAT {
                            subs.push(eqi[1].eqNode(&eqi[0]));
                        } else {
                            subs.push(eqi.clone());
                        }
                        continue;
                    }
                }
                if curr.isNull() {
                    break 'c;
                }
                // Substitution is applied in reverse order
                // An example of this inference that uses a substituion is the
                // conflict:
                //  (str.in_re w (re.++ (re.* re.allchar) (str.to_re "ABC")))
                //  (= w (str.++ z y x))
                //  (= x "D")
                // where we apply w -> (str.++ z y x), then x -> "D" to the
                // first predicate to obtain a conflict by rewriting (predicate
                // elim).
                subs.reverse();
                let concE = psb.applyPredElim(
                    &curr,
                    &subs,
                    Some(MethodId::SB_DEFAULT),
                    Some(MethodId::SBA_SEQUENTIAL),
                    Some(MethodId::RW_EXT_REWRITE),
                );
                if concE == *conc {
                    useBuffer = true;
                }
            }
            // ========================== regular expressions
            InferenceId::STRINGS_RE_INTER_INCLUDE
            | InferenceId::STRINGS_RE_INTER_CONF
            | InferenceId::STRINGS_RE_INTER_INFER => 'c: {
                let mut reiExp: Vec<Node> = Vec::new();
                let mut reiChildren: Vec<Node> = Vec::new();
                let mut reiChildrenOrig: Vec<Node> = Vec::new();
                let mut x = Node::null();
                // make the regular expression intersection that summarizes all
                // memberships in the explanation
                for c in &ps.d_children {
                    let polarity = c.getKind() != Kind::NOT;
                    let catom = if polarity {
                        c.clone()
                    } else {
                        Node::from(&c[0])
                    };
                    if catom.getKind() != Kind::STRING_IN_REGEXP {
                        Assert!(c.getKind() == Kind::EQUAL);
                        if c.getKind() == Kind::EQUAL {
                            reiExp.push(c.clone());
                        }
                        continue;
                    }
                    if x.isNull() {
                        // just take the first LHS; others should be equated to
                        // it by exp
                        x = Node::from(&catom[0]);
                    }
                    let rcurr = if polarity {
                        Node::from(&catom[1])
                    } else {
                        nm.mkNode(Kind::REGEXP_COMPLEMENT, &catom[1])
                    };
                    let mem = nm.mkNode(Kind::STRING_IN_REGEXP, (&catom[0], &rcurr));
                    reiChildren.push(mem);
                    reiChildrenOrig.push(c.clone());
                }
                // go back and justify each premise
                let mut successChildren = true;
                for i in 0..reiChildren.len() {
                    if !psb.applyPredTransform(
                        &reiChildrenOrig[i],
                        &reiChildren[i],
                        &reiExp,
                        None,
                        None,
                        None,
                        None,
                    ) {
                        successChildren = false;
                        break;
                    }
                }
                if !successChildren {
                    break 'c;
                }
                let mem = psb.tryStep(ProofRule::RE_INTER, &reiChildren, &[], &null);
                // the conclusion is rewritable to the premises via rewriting?
                if psb.applyPredTransform(&mem, conc, &[], None, None, None, None) {
                    useBuffer = true;
                }
            }
            InferenceId::STRINGS_I_CYCLE_E => {
                Assert!(ps.d_children.len() == 1);
                let concE = psb.applyPredElim(
                    &ps.d_children[0],
                    &[],
                    Some(MethodId::SB_DEFAULT),
                    Some(MethodId::SBA_SEQUENTIAL),
                    Some(MethodId::RW_EXT_REWRITE),
                );
                if concE.isConst() && !*concE.getConst::<bool>() {
                    // A non-empty constant component makes the premise
                    // contradictory. Discharge the negation of the requested
                    // component equality.
                    let neg = conc.notNode();
                    psb.addStep(
                        ProofRule::SCOPE,
                        std::slice::from_ref(&concE),
                        std::slice::from_ref(&neg),
                        &neg.notNode(),
                    );
                    psb.addStep(ProofRule::NOT_NOT_ELIM, &[neg.notNode()], &[], conc);
                    useBuffer = true;
                } else if concE != *conc {
                    if concE.getKind() == Kind::AND {
                        for i in 0..concE.getNumChildren() {
                            if concE[i] == **conc {
                                let ni = nm.mkConstInt(&Rational::from(i as i64));
                                psb.addStep(
                                    ProofRule::AND_ELIM,
                                    std::slice::from_ref(&concE),
                                    &[ni],
                                    conc,
                                );
                                useBuffer = true;
                                break;
                            }
                        }
                    }
                } else {
                    useBuffer = true;
                }
            }
            InferenceId::STRINGS_CTN_DECOMPOSE => 'c: {
                if ps.d_children.len() != 2 {
                    break 'c;
                }
                let ctn = ps.d_children[0].clone();
                if ctn.getKind() != Kind::STRING_CONTAINS {
                    break 'c;
                }
                let pconc = psb.tryStep(
                    ProofRule::STRING_EAGER_REDUCTION,
                    &[],
                    std::slice::from_ref(&ctn),
                    &null,
                );
                let pelim =
                    psb.applyPredElim(&pconc, &[ctn], Some(MethodId::SB_LITERAL), None, None);
                if pelim.getKind() != Kind::EQUAL {
                    break 'c;
                }
                let tgt = ps.d_children[1].clone();
                let pelim2 = psb.applyPredElim(&tgt, &[pelim], None, None, None);
                if pelim2 == *conc {
                    useBuffer = true;
                }
            }
            InferenceId::STRINGS_CTN_TRANS => 'c: {
                // The conclusion is (not (str.contains y z)), and the premises
                // are an explanation of (str.contains x y) and
                // (not (str.contains x z)), where each includes the equalities
                // used to normalize their arguments.
                if conc.getKind() != Kind::NOT || conc[0].getKind() != Kind::STRING_CONTAINS {
                    break 'c;
                }
                let ctnYZ = Node::from(&conc[0]);
                let mut pos: Vec<Node> = Vec::new();
                let mut neg: Vec<Node> = Vec::new();
                let mut eqs: Vec<Node> = Vec::new();
                for c in &ps.d_children {
                    if c.getKind() == Kind::STRING_CONTAINS {
                        pos.push(c.clone());
                    } else if c.getKind() == Kind::NOT && c[0].getKind() == Kind::STRING_CONTAINS {
                        neg.push(c.clone());
                    } else {
                        eqs.push(c.clone());
                    }
                }
                // find (str.contains x y)
                let mut ctnXY = Node::null();
                for p in &pos {
                    let pr = psb.applyPredElim(p, &eqs, None, None, None);
                    if pr.getKind() == Kind::STRING_CONTAINS && pr[1] == ctnYZ[0] {
                        ctnXY = pr;
                        break;
                    }
                }
                if ctnXY.isNull() {
                    break 'c;
                }
                // find (not (str.contains x z))
                let mut nctnXZ = Node::null();
                for n in &neg {
                    let nr = psb.applyPredElim(n, &eqs, None, None, None);
                    if nr.getKind() == Kind::NOT
                        && nr[0].getKind() == Kind::STRING_CONTAINS
                        && nr[0][0] == ctnXY[0]
                        && nr[0][1] == ctnYZ[1]
                    {
                        nctnXZ = nr;
                        break;
                    }
                }
                if nctnXZ.isNull() {
                    break 'c;
                }
                // Assuming (str.contains y z), we have by eager reduction that
                // x = k1 ++ y ++ k2 and y = k3 ++ z ++ k4. We use these to show
                // that x = k1 ++ k3 ++ z ++ k4 ++ k2, and thus
                // (str.contains x z) holds by congruence and rewriting,
                // contradicting (not (str.contains x z)). We conclude
                // (not (str.contains y z)) by SCOPE. Note we only apply these
                // equalities to the first argument of (str.contains x z), since
                // x or y may occur in z.
                let mut subs: Vec<Node> = Vec::new();
                for ctn in [&ctnXY, &ctnYZ] {
                    let red = psb.tryStep(
                        ProofRule::STRING_EAGER_REDUCTION,
                        &[],
                        std::slice::from_ref(ctn),
                        &null,
                    );
                    if red.isNull() {
                        break;
                    }
                    let mut eq = psb.applyPredElim(
                        &red,
                        std::slice::from_ref(ctn),
                        Some(MethodId::SB_LITERAL),
                        None,
                        None,
                    );
                    if eq.getKind() != Kind::EQUAL {
                        break;
                    }
                    if eq[0] != ctn[0] && eq[1] == ctn[0] {
                        eq = psb.tryStep(ProofRule::SYMM, &[eq.clone()], &[], &null);
                    }
                    if eq.isNull() || eq[0] != ctn[0] {
                        break;
                    }
                    subs.push(eq);
                }
                if subs.len() != 2 {
                    break 'c;
                }
                // x = k1 ++ y ++ k2 = k1 ++ (k3 ++ z ++ k4) ++ k2, where the
                // latter is rewritten.
                let eqy = psb.tryStep(
                    ProofRule::MACRO_SR_EQ_INTRO,
                    &[subs[1].clone()],
                    &[Node::from(&subs[0][1])],
                    &null,
                );
                if eqy.isNull() {
                    break 'c;
                }
                let eqx = psb.tryStep(ProofRule::TRANS, &[subs[0].clone(), eqy], &[], &null);
                if eqx.isNull() {
                    break 'c;
                }
                // (str.contains x z) = (str.contains (k1 ++ k3 ++ z ++ k4 ++ k2) z)
                let ctnXZ = Node::from(&nctnXZ[0]);
                let zrefl = psb.tryStep(ProofRule::REFL, &[], &[Node::from(&ctnXZ[1])], &null);
                let mut cargs: Vec<Node> = Vec::new();
                let cr = getCongRule(&ctnXZ, &mut cargs);
                let ceq = psb.tryStep(cr, &[eqx, zrefl], &cargs, &null);
                if ceq.isNull() {
                    break 'c;
                }
                // (str.contains (k1 ++ k3 ++ z ++ k4 ++ k2) z) = true
                let ceqt = psb.tryStep(
                    ProofRule::MACRO_SR_EQ_INTRO,
                    &[],
                    &[Node::from(&ceq[1])],
                    &null,
                );
                if ceqt.isNull() || ceqt[1] != *nm.mkConst(&true) {
                    break 'c;
                }
                let ceqTrue = psb.tryStep(ProofRule::TRANS, &[ceq, ceqt], &[], &null);
                let ctnXZr = psb.tryStep(ProofRule::TRUE_ELIM, &[ceqTrue], &[], &null);
                let res = psb.tryStep(ProofRule::CONTRA, &[ctnXZr, nctnXZ.clone()], &[], &null);
                if !res.isNull() && res == nm.mkConst(&false) {
                    psb.addStep(ProofRule::SCOPE, &[res], &[ctnYZ], conc);
                    useBuffer = true;
                }
            }
            // ========================== cycles
            InferenceId::STRINGS_I_CYCLE => 'c: {
                // checkCycles records pairs (= component next-representative),
                // (= representative concatenation), from the end of the cycle
                // back to its start. The last equality is the main equality.
                // Expand just the component on each edge using congruence and
                // transitivity, obtaining
                // (= representative (... representative ...)) without
                // substitutions.
                let nexps = ps.d_children.len();
                if nexps == 0 || !nexps.is_multiple_of(2) {
                    break 'c;
                }
                let mut expanded = Node::null();
                for i in (0..nexps).step_by(2) {
                    let mut component = ps.d_children[i].clone();
                    let mainEq = ps.d_children[i + 1].clone();
                    Assert!(component.getKind() == Kind::EQUAL);
                    Assert!(mainEq.getKind() == Kind::EQUAL);
                    Assert!(mainEq[1].getKind() == Kind::STRING_CONCAT);
                    if !expanded.isNull() {
                        Assert!(component[1] == expanded[0]);
                        if component[1] != expanded[1] {
                            let next = component[0].eqNode(&expanded[1]);
                            pf.addStep(
                                &next,
                                ProofRule::TRANS,
                                &[component.clone(), expanded.clone()],
                                &[],
                                false,
                                CDPOverwrite::ASSUME_ONLY,
                            );
                            component = next;
                        }
                    }
                    let mut premises: Vec<Node> = vec![Node::null(); mainEq[1].getNumChildren()];
                    for (j, premise) in premises.iter_mut().enumerate() {
                        if mainEq[1][j] == component[0] {
                            *premise = component.clone();
                            // One occurrence suffices to expose the cycle.
                            // Expanding repeated occurrences would duplicate
                            // the rest of the cycle.
                            break;
                        }
                    }
                    let cong = proveCong(env, pf, &Node::from(&mainEq[1]), &premises);
                    expanded = mainEq[0].eqNode(&cong[1]);
                    if expanded != mainEq {
                        pf.addStep(
                            &expanded,
                            ProofRule::TRANS,
                            &[mainEq.clone(), cong.clone()],
                            &[],
                            false,
                            CDPOverwrite::ASSUME_ONLY,
                        );
                    }
                }
                // Mark the proof already constructed in pf, as in
                // convertCoreSubs.
                psb.addStep(
                    ProofRule::ASSUME,
                    &[],
                    std::slice::from_ref(&expanded),
                    &expanded,
                );
                // Flatten the nested concatenations before extended equality
                // rewriting.
                let mut concE = psb.applyPredElim(&expanded, &[], None, None, None);
                // Extended equality rewriting is not recursive: stripping the
                // repeated component may leave (= (str.++ t1 ... tn) ""),
                // which takes a second step to turn into a conjunction of
                // empty-component equalities.
                let mut i = 0;
                while i < 2 && concE.getKind() == Kind::EQUAL {
                    if CDProof::isSame(&concE, conc) {
                        break;
                    }
                    let next = psb.applyPredElim(
                        &concE,
                        &[],
                        Some(MethodId::SB_DEFAULT),
                        Some(MethodId::SBA_SEQUENTIAL),
                        Some(MethodId::RW_REWRITE_EQ_EXT),
                    );
                    if next == concE {
                        break;
                    }
                    concE = next;
                    i += 1;
                }
                useBuffer = Self::convertAndElim(&nm, &concE, conc, &psb)
                    || psb.applyPredTransform(&concE, conc, &[], None, None, None, None);
            }
            // ========================== unknown and currently unsupported
            // STRINGS_CARDINALITY, STRINGS_INFER_EMP, STRINGS_RE_DELTA,
            // STRINGS_RE_DELTA_CONF, STRINGS_RE_DERIVE, STRINGS_FLOOP,
            // STRINGS_FLOOP_CONFLICT, STRINGS_DEQ_NORM_EMP
            _ => {
                // do nothing, these will be converted to
                // THEORY_INFERENCE_STRINGS below since the rule is unknown.
            }
        }

        // now see if we would succeed with the checker-to-try
        let mut success = false;
        if ps.d_rule != ProofRule::UNKNOWN {
            Assert!(ps.d_rule != ProofRule::UNKNOWN);
            let pconc = psb.tryStep(ps.d_rule, &ps.d_children, &ps.d_args, &null);
            if pconc.isNull() || pconc != *conc {
                ps.d_rule = ProofRule::UNKNOWN;
            } else {
                // successfully set up a single step proof in ps
                success = true;
            }
        } else if useBuffer {
            // successfully set up a multi step proof in psb
            success = true;
        }
        if !success {
            //  untrustworthy conversion, the argument of
            //  THEORY_INFERENCE_STRINGS is its conclusion
            ps.d_args.clear();
            ps.d_args
                .push(mkTrustId(&nm, TrustId::THEORY_INFERENCE_STRINGS));
            ps.d_args.push(conc.clone());
            // use the trust rule
            ps.d_rule = ProofRule::TRUST;
        }
        // make the proof based on the step or the buffer
        if useBuffer {
            if !pf.addSteps(&psb, false, CDPOverwrite::ASSUME_ONLY) {
                return false;
            }
        } else if !pf.addStep_step(conc, &ps, false, CDPOverwrite::ASSUME_ONLY) {
            return false;
        }
        true
    }

    /// Convert length proof. If this method returns true, it adds proof
    /// step(s) to the buffer psb that conclude lenReq from premises lenExp.
    fn convertLengthPf(lenReq: &Node, lenExp: &[Node], psb: &TheoryProofStepBuffer) -> bool {
        for le in lenExp {
            if lenReq == le {
                return true;
            }
        }
        for le in lenExp {
            // probably rewrites to it?
            let exp: Vec<Node> = Vec::new();
            if psb.applyPredTransform(le, lenReq, &exp, None, None, None, None) {
                return true;
            }
            // maybe x != "" => len(x) != 0
            let children = vec![le.clone()];
            let args: Vec<Node> = Vec::new();
            let res = psb.tryStep(
                ProofRule::STRING_LENGTH_NON_EMPTY,
                &children,
                &args,
                &Node::null(),
            );
            if res == *lenReq {
                return true;
            }
        }
        false
    }

    /// Helper method, adds the proof of (TRANS eqa eqb) into the proof step
    /// buffer psb, where eqa and eqb are flipped as needed. Returns the
    /// conclusion, or null if we were not able to construct a TRANS step.
    fn convertTrans(eqa: &Node, eqb: &Node, psb: &TheoryProofStepBuffer) -> Node {
        if eqa.getKind() != Kind::EQUAL || eqb.getKind() != Kind::EQUAL {
            return Node::null();
        }
        for i in 0..2 {
            let eqaSym = if i == 0 {
                eqa[1].eqNode(&eqa[0])
            } else {
                eqa.clone()
            };
            for j in 0..2 {
                let eqbSym = if j == 0 {
                    eqb.clone()
                } else {
                    eqb[1].eqNode(&eqb[0])
                };
                if eqa[i] == eqb[j] {
                    let children = vec![eqaSym, eqbSym];
                    return psb.tryStep(ProofRule::TRANS, &children, &[], &Node::null());
                }
            }
        }
        Node::null()
    }

    /// Helper method for convert. Concludes tgt from src, using AND_ELIM
    /// if necessary.
    /// @param nm Pointer to the node manager.
    /// @param src The source predicate, assumed to have a proof in psb.
    /// @param tgt The target predicate.
    /// @param psb The proof step buffer.
    /// @return true if we guarantee psb has a proof of tgt.
    fn convertAndElim(
        nm: &NodeManager,
        src: &Node,
        tgt: &Node,
        psb: &TheoryProofStepBuffer,
    ) -> bool {
        if src == tgt {
            return true;
        }
        let mut stgt = Node::null();
        if src.getKind() == Kind::NOT && src[0].getKind() == Kind::OR {
            // handles case of ~(L1 or ... or Ln) where tgt is ~Li.
            for i in 0..src[0].getNumChildren() {
                let sn = src[0][i].negate();
                if CDProof::isSame(&sn, tgt) {
                    let snn = src[0][i].notNode();
                    let ni = nm.mkConstInt(&Rational::from(i as i64));
                    psb.addStep(
                        ProofRule::NOT_OR_ELIM,
                        std::slice::from_ref(src),
                        &[ni],
                        &snn,
                    );
                    // double negation elimination if necessary
                    if snn != sn {
                        psb.addStep(ProofRule::NOT_NOT_ELIM, &[snn], &[], &sn);
                    }
                    stgt = sn;
                    break;
                }
            }
        } else if src.getKind() == Kind::AND {
            // otherwise check case of (L1 and ... and Ln) => Li
            for i in 0..src.getNumChildren() {
                if CDProof::isSame(&src[i], tgt) {
                    let ni = nm.mkConstInt(&Rational::from(i as i64));
                    psb.addStep(
                        ProofRule::AND_ELIM,
                        std::slice::from_ref(src),
                        &[ni],
                        &Node::from(&src[i]),
                    );
                    stgt = Node::from(&src[i]);
                    break;
                }
            }
        }
        if !stgt.isNull() {
            Assert!(CDProof::isSame(&stgt, tgt));
            if stgt != *tgt {
                psb.addStep(ProofRule::SYMM, &[stgt], &[], tgt);
            }
            return true;
        }
        false
    }

    /// Helper method for convert.
    /// Convert core substitution. This is used to apply a
    /// substitution given by exp to src. The indices determine
    /// which contexts to apply the substitution to apply, based
    /// on the definition of StringCoreTermContext.
    /// We add a proof of src = src' to pf, where src' is the result
    /// of applying the substitution to src'.
    /// If proveSrc is false, we add a proof of src' given free
    /// assumption src to psb. Otherwise we add a proof of src given
    /// free assumption src' to psb.
    /// @param env Reference to the environment
    /// @param pf Pointer to proof.
    /// @param psb Reference to proof step buffer.
    /// @param src The predicate to apply the substitution to.
    /// @param exp A list of equalities defining the substitution.
    /// @param minIndex The minimum term context value to consider.
    /// @param maxIndex The maximum term context value to consider.
    /// @param proveSrc Whether we prove src from src' or vice versa.
    /// @return The result of applying the substituion to src.
    #[allow(clippy::too_many_arguments)]
    fn convertCoreSubs(
        env: &Rc<Env>,
        pf: &Rc<CDProof>,
        psb: &TheoryProofStepBuffer,
        src: &Node,
        exp: &[Node],
        minIndex: usize,
        maxIndex: usize,
        proveSrc: bool,
    ) -> Node {
        // set up the conversion proof generator with string core term context
        let sctc: Rc<dyn TermContext> = Rc::new(StringCoreTermContext);
        let tconv = TConvProofGenerator::new(
            env,
            None,
            Some(TConvPolicy::FIXPOINT),
            Some(TConvCachePolicy::NEVER),
            Some("StrTConv"),
            Some(&sctc),
            None,
        );
        let pg: Rc<dyn ProofGenerator> = pf.clone();
        // add the rewrites for nested contexts up to idMax.
        for i in minIndex..=maxIndex {
            for s in exp {
                Assert!(s.getKind() == Kind::EQUAL);
                tconv.addRewriteStep(
                    &Node::from(&s[0]),
                    &Node::from(&s[1]),
                    Some(&pg),
                    Some(false),
                    Some(TrustId::NONE),
                    Some(false),
                    Some(i as u32),
                );
            }
        }
        let pfn = tconv.getProofForRewriting(src);
        let res = pfn.getResult();
        Assert!(res.getKind() == Kind::EQUAL);
        if res[0] != res[1] {
            Assert!(res[0] == **src);
            pf.addProof(&pfn, CDPOverwrite::ASSUME_ONLY, false);
            // The proof step buffer is tracking unique conclusions, we (dummy)
            // mark that we have a proof of res via the proof above to ensure
            // we do not reprove it.
            psb.addStep(ProofRule::ASSUME, &[], std::slice::from_ref(&res), &res);
            let res1 = Node::from(&res[1]);
            if proveSrc {
                psb.addStep(
                    ProofRule::EQ_RESOLVE,
                    &[res1.clone(), res1.eqNode(src)],
                    &[],
                    src,
                );
            } else {
                psb.addStep(
                    ProofRule::EQ_RESOLVE,
                    &[src.clone(), res.clone()],
                    &[],
                    &res1,
                );
            }
            return res1;
        }
        src.clone()
    }

    /// Helper method for convert, for flat form inferences. The premise src
    /// is an equality between concatenations. We rewrite its components by
    /// matching them pairwise using the equalities in exp, up to the point of
    /// the inference. In contrast to convertCoreSubs, this does not treat exp
    /// as a substitution, since it may equate the same term to multiple
    /// others, one per occurrence.
    /// @param isRev Whether components are matched from the end.
    /// @param isConstConflict Whether the components at the point of the
    /// inference are explained to be equal to constants by exp.
    /// @return The result of rewriting src.
    fn convertFlatForm(
        env: &Rc<Env>,
        pf: &Rc<CDProof>,
        psb: &TheoryProofStepBuffer,
        src: &Node,
        exp: &[Node],
        isRev: bool,
        isConstConflict: bool,
    ) -> Node {
        Assert!(src.getKind() == Kind::EQUAL);
        let expSet: HashSet<Node> = exp.iter().cloned().collect();
        // get the equality (= a b) if it or its symmetric form is in exp
        let explain = |a: &Node, b: &Node| -> Node {
            let eq = a.eqNode(b);
            if expSet.contains(&eq) {
                return eq;
            }
            let eqs = b.eqNode(a);
            if expSet.contains(&eqs) {
                pf.addStep(
                    &eq,
                    ProofRule::SYMM,
                    &[eqs],
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
                return eq;
            }
            Node::null()
        };
        let emp = Word::mkEmptyWord(&src[0].getType(None));
        // the proofs of equality for the components of each side
        let mut premises: [Vec<Node>; 2] = [Vec::new(), Vec::new()];
        // the indices of the components not explained to be empty, in scan
        // order
        let mut indices: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
        for s in 0..2 {
            if src[s].getKind() != Kind::STRING_CONCAT {
                return src.clone();
            }
            let nchild = src[s].getNumChildren();
            premises[s].resize(nchild, Node::null());
            for i in 0..nchild {
                let ii = if isRev { nchild - 1 - i } else { i };
                let c = Node::from(&src[s][ii]);
                premises[s][ii] = explain(&c, &emp);
                if premises[s][ii].isNull() && c != emp {
                    indices[s].push(ii);
                }
            }
        }
        // match the components pairwise until we find the point of the
        // inference
        let n = std::cmp::min(indices[0].len(), indices[1].len());
        let mut index = 0;
        while index < n {
            let t = Node::from(&src[0][indices[0][index]]);
            let s = Node::from(&src[1][indices[1][index]]);
            if t != s {
                let eq = explain(&t, &s);
                if eq.isNull() {
                    break;
                }
                premises[0][indices[0][index]] = eq;
            }
            index += 1;
        }
        if isConstConflict && index < n {
            // explainConstantEqc lists the explanations for a concatenation's
            // components before the equality to that concatenation.
            // Reconstruct these constant equalities in order, using
            // congruence and evaluation. Equalities between non-constant
            // components explain matching occurrences above; they must not be
            // used as rewrite rules.
            let mut constants: BTreeMap<Node, Node> = BTreeMap::new();
            for e in exp {
                let e0 = Node::from(&e[0]);
                if constants.contains_key(&e0) {
                    continue;
                }
                if e[1].isConst() {
                    constants.insert(e0, e.clone());
                } else if e[1].getKind() == Kind::STRING_CONCAT {
                    let mut cpremises: Vec<Node> = Vec::new();
                    let mut complete = true;
                    for c in e[1].begin() {
                        let c = Node::from(c);
                        let it = constants.get(&c);
                        if !c.isConst() && it.is_none() {
                            complete = false;
                            break;
                        }
                        cpremises.push(if c.isConst() {
                            Node::null()
                        } else {
                            it.unwrap().clone()
                        });
                    }
                    if !complete {
                        continue;
                    }
                    let ceq = proveCong(env, pf, &Node::from(&e[1]), &cpremises);
                    let ceq1 = Node::from(&ceq[1]);
                    let value = env.getRewriter().rewrite(&ceq1);
                    Assert!(value.isConst());
                    let eval = ceq1.eqNode(&value);
                    pf.addStep(
                        &eval,
                        ProofRule::MACRO_SR_EQ_INTRO,
                        &[],
                        std::slice::from_ref(&ceq1),
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    let eq = e0.eqNode(&value);
                    pf.addStep(
                        &eq,
                        ProofRule::TRANS,
                        &[e.clone(), ceq.clone(), eval],
                        &[],
                        false,
                        CDPOverwrite::ASSUME_ONLY,
                    );
                    constants.insert(e0, eq);
                }
            }
            for s in 0..2 {
                let ii = indices[s][index];
                if let Some(it) = constants.get(&Node::from(&src[s][ii])) {
                    premises[s][ii] = it.clone();
                }
            }
        }
        let mut eqs: Vec<Node> = Vec::new();
        for s in 0..2 {
            eqs.push(proveCong(env, pf, &Node::from(&src[s]), &premises[s]));
        }
        let res = proveCong(env, pf, src, &eqs);
        if res.isNull() || res[0] == res[1] {
            return src.clone();
        }
        // dummy mark that we have a proof of res, similar to convertCoreSubs
        psb.addStep(ProofRule::ASSUME, &[], std::slice::from_ref(&res), &res);
        let res1 = Node::from(&res[1]);
        psb.addStep(
            ProofRule::EQ_RESOLVE,
            &[src.clone(), res.clone()],
            &[],
            &res1,
        );
        res1
    }

    /// This method ensures that constants in eq have been spliced to match
    /// the requirements of the given proof rule (possibly in its reverse
    /// form). If necessary, we rewrite eq to a new equality eqr and add a
    /// proof of eqr from eq as a step to psb and return eqr. Otherwise, eq is
    /// returned.
    /// @param psb Reference to proof step buffer.
    /// @param rule The rule whose premise is eq.
    /// @param eq The equality to ensure constants are spliced in.
    /// @param conc The target conclusion of the rule, used if rule is
    /// CONCAT_UNIFY.
    /// @param isRev Whether rule is being applied in the reverse direction.
    /// @return The result of splicing the appropriate constants (if any) in
    /// eq.
    fn spliceConstants(
        rule: ProofRule,
        psb: &TheoryProofStepBuffer,
        eq: &Node,
        conc: &Node,
        isRev: bool,
    ) -> Node {
        Assert!(eq.getKind() == Kind::EQUAL);
        let mut tvec: Vec<Node> = Vec::new();
        let mut svec: Vec<Node> = Vec::new();
        utils::getConcat(&eq[0], &mut tvec);
        utils::getConcat(&eq[1], &mut svec);
        let nts = tvec.len();
        let nss = svec.len();
        let n = if nts > nss { nss } else { nts };
        for i in 0..n {
            let ti = if isRev { nts - i - 1 } else { i };
            let si = if isRev { nss - i - 1 } else { i };
            let currT = tvec[ti].clone();
            let currS = svec[si].clone();
            if currT == currS {
                continue;
            }
            if rule == ProofRule::CONCAT_EQ {
                if !currT.isConst() || !currS.isConst() {
                    // no need to splice
                    return eq.clone();
                }
                // remove the common prefix
                // get the equal prefix/suffix, strip and add the remainders
                let mut sindex = 0;
                let currR = Word::splitConstant(&currT, &currS, &mut sindex, isRev);
                if currR.isNull() {
                    // no need to splice
                    return eq.clone();
                }
                let index = if sindex == 1 { si } else { ti };
                let vec = if sindex == 1 { &mut svec } else { &mut tvec };
                let o = if sindex == 1 { currT } else { currS };
                vec[index] = o;
                vec.insert(index + if isRev { 0 } else { 1 }, currR);
            } else if rule == ProofRule::CONCAT_UNIFY
                && !conc.isNull()
                && conc.getKind() == Kind::EQUAL
            {
                for j in 0..2 {
                    let src = if j == 0 { &currT } else { &currS };
                    let tgt = Node::from(if j == 0 { &conc[0] } else { &conc[1] });
                    if *src == tgt {
                        continue;
                    }
                    if !src.isConst() || !tgt.isConst() {
                        DebugUnhandled!("Non-constant for unify");
                        return eq.clone();
                    }
                    let index = if j == 0 { ti } else { si };
                    let vec = if j == 0 { &mut tvec } else { &mut svec };
                    let lentgt = Word::getLength(&tgt);
                    let len = Word::getLength(src);
                    if len <= lentgt {
                        DebugUnhandled!("Smaller source for unify");
                        return eq.clone();
                    }
                    if isRev {
                        vec[index] = Word::suffix(src, lentgt);
                        vec.insert(index, Word::prefix(src, len - lentgt));
                    } else {
                        vec[index] = Word::prefix(src, lentgt);
                        vec.insert(index + 1, Word::suffix(src, len - lentgt));
                    }
                }
            } else if rule == ProofRule::CONCAT_CSPLIT {
                if !currS.isConst() {
                    DebugUnhandled!("Non-constant for csplit");
                    return eq.clone();
                }
                // split the first character
                let len = Word::getLength(&currS);
                if len == 1 {
                    // not needed
                    return eq.clone();
                }
                if isRev {
                    svec[si] = Word::suffix(&currS, 1);
                    svec.insert(si, Word::prefix(&currS, len - 1));
                } else {
                    svec[si] = Word::prefix(&currS, 1);
                    svec.insert(si + 1, Word::suffix(&currS, len - 1));
                }
            } else if rule == ProofRule::CONCAT_UNIFY && conc.isConst() && !*conc.getConst::<bool>()
            {
                if !currT.isConst() || !currS.isConst() {
                    DebugUnhandled!("Non-constants for concat conflict");
                    return eq.clone();
                }
                // isolate a disequal prefix by taking maximal prefix/suffix
                let lens = Word::getLength(&currS);
                let lent = Word::getLength(&currT);
                if lens == lent {
                    // no need
                    return eq.clone();
                }
                let vec = if lens > lent { &mut svec } else { &mut tvec };
                let curr = if lens > lent { &currS } else { &currT };
                let index = if lens > lent { si } else { ti };
                let smallLen = if lens > lent { lent } else { lens };
                let diffLen = lens.abs_diff(lent);
                vec[index] = if isRev {
                    Word::suffix(curr, smallLen)
                } else {
                    Word::prefix(curr, smallLen)
                };
                vec.insert(
                    index + if isRev { 0 } else { 1 },
                    if isRev {
                        Word::prefix(curr, diffLen)
                    } else {
                        Word::suffix(curr, diffLen)
                    },
                );
            } else {
                DebugUnhandled!("Unknown rule to splice {:?}", rule);
                return eq.clone();
            }
            let stype = eq[0].getType(None);
            let tr = utils::mkConcat(&tvec, &stype);
            let sr = utils::mkConcat(&svec, &stype);
            let eqr = tr.eqNode(&sr);
            let cexp: Vec<Node> = Vec::new();
            if !psb.applyPredTransform(eq, &eqr, &cexp, None, None, None, None) {
                DebugUnhandled!("Failed to show {:?} spliced from {:?}", eqr, eq);
                return eq.clone();
            }
            return eqr;
        }
        // no change
        eq.clone()
    }

    /// Prove b assuming a, return true if successful.
    /// This method relies on applying MACRO_SR_PRED_TRANSFORM to prove a
    /// rewrites to b. To make things more robust, we additionally look for
    /// subterms where a and b differ, and prove these separately. This often
    /// corresponds to showing the equivalence between two skolems, e.g.
    /// where b contains a skolem for an unrewritten term and a contains a
    /// skolem for a rewritten term.
    /// @param a The first predicate.
    /// @param b The second predicate.
    /// @param psb Reference to proof step buffer.
    /// @return true if we successfully add a step proving b via
    /// MACRO_SR_PRED_TRANSFORM from a.
    fn applyPredTransformConversion(a: &Node, b: &Node, psb: &TheoryProofStepBuffer) -> bool {
        let mut cexp: Vec<Node> = Vec::new();
        // get the equalities where the reduction is different
        let mut matchConds: Vec<Node> = Vec::new();
        getConversionConditions(a, b, &mut matchConds, false);
        // To simplify the proof transformation step below, we manually
        // unpurify skolems from the concluded reduction. This
        // make it more likely the applyPredTransform step does not have to
        // resort to original forms. In particular, the strings rewriter
        // currently does not respect the property that if
        // t ---> c for constant c, then getOriginalForm(t) ---> c. This
        // means we should attempt to replay the term which was used by the
        // strings skolem cache to justify k = c, which is its unpurified
        // form t, not its original form.
        for mc in &matchConds {
            let mc0 = Node::from(&mc[0]);
            let mcu = SkolemManager::getUnpurifiedForm(&mc0);
            if mcu != mc0 {
                let mceq = mc0.eqNode(&mcu);
                psb.addStep(ProofRule::SKOLEM_INTRO, &[], &[mc0], &mceq);
                cexp.push(mceq);
            }
        }
        // either equal or rewrites to it
        psb.applyPredTransform(a, b, &cexp, None, None, None, None)
    }
}

impl ProofGenerator for InferProofCons {
    /// This returns the proof for fact. This is required for using this class
    /// as a lazy proof generator.
    ///
    /// It should be the case that a call was made to notifyFact(ii) where
    /// ii.d_conc is fact in this SAT context.
    ///
    /// This returns the appropriate application of MACRO_STRING_INFERENCE so
    /// that it can be reconstructed if necessary during proof
    /// post-processing.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        // get the inference
        let mut it = self.d_lazyFactMap.find(fact);
        if it.is_none() {
            let factSym = CDProof::getSymmFact(fact);
            if !factSym.isNull() {
                // Use the symmetric fact. There is no need to explictly make
                // a SYMM proof, as this is handled by CDProof::getProofFor
                // below.
                it = self.d_lazyFactMap.find(&factSym);
            }
        }
        AlwaysAssert!(it.is_some());
        let ii: Rc<InferInfo> = it
            .expect("an inference for the fact")
            .get()
            .clone()
            .expect("a stored inference");
        Assert!(ii.d_conc == *fact);
        // make a placeholder proof using STRINGS_INFERENCE, which is
        // reconstructed during post-process
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("a proof node manager");
        let pf = CDProof::new(&pnm, None, "CDProof", true);
        let mut args: Vec<Node> = Vec::new();
        Self::packArgs(
            &ii.d_conc,
            ii.getId(),
            ii.d_idRev,
            &ii.d_premises,
            &mut args,
        );
        // must flatten
        let mut exp: Vec<Node> = Vec::new();
        for ec in &ii.d_premises {
            utils::flattenOp(Kind::AND, ec, &mut exp);
        }
        pf.addStep(
            fact,
            ProofRule::MACRO_STRING_INFERENCE,
            &exp,
            &args,
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        Some(pf.getProofFor(fact))
    }

    /// Identify this generator (for debugging, etc..)
    fn identify(&self) -> String {
        "strings::InferProofCons".to_owned()
    }
}
