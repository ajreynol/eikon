//! Port of src/theory/ext_theory.{h,cpp}: extended theory interface.
//!
//! This implements a generic module, used by theory solvers, for performing
//! "context-dependent simplification", as described in Reynolds et al
//! "Designing Theory Solvers with Extensions", FroCoS 2017.
//!
//! At a high level, this technique implements a generic inference scheme
//! based on the combination of SAT-context-dependent equality reasoning and
//! SAT-context-indepedent rewriting.
//!
//! As a simple example, say
//! (1) TheoryStrings tells us that the following facts hold in the SAT
//!     context:
//!     x = "A" ^ str.contains( str.++( x, z ), "B" ) = true.
//! (2) The Rewriter tells us that:
//!     str.contains( str.++( "A", z ), "B" ) ----> str.contains( z, "B" ).
//! From this, this class may infer that the following lemma is T-valid:
//!   x = "A" ^ str.contains( str.++( x, z ), "B" ) => str.contains( z, "B" )
//!
//! `ExtTheoryCallback` is a trait whose methods have cvc5's default bodies;
//! ExtTheory holds its callback and its inference manager by `Weak`, as
//! their owner holds it (docs/porting.md, "Ownership"). The overloads of
//! `doInferences`, `isActive`, `getActive` and
//! `isContextIndependentInactive` take a suffix: `doInferences_terms`,
//! `isActive_rid`, `getActive_kind` and `isContextIndependentInactive_rid`.
//! Left out: the member `d_true`, which nothing reads (docs/cvc5-changes.md,
//! "Code that nothing reaches"), and the default case of `toString`, which
//! the match makes unnecessary. Trace output is omitted, as in the safe
//! build.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdo::CDO;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::trust_node::TrustNode;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::inference_id::InferenceId;
use crate::theory::theory_inference_manager::TheoryInferenceManager;
use crate::{DebugUnhandled, Kind, Node, ProofRule, TNode};

#[derive(Copy, Clone, Default, PartialEq, Eq, Hash, Debug)]
pub enum ExtReducedId {
    // the extended function is not marked reduced
    #[default]
    NONE,
    // the extended function substitutes+rewrites to a constant
    SR_CONST,
    // the extended function was reduced by the callback
    REDUCTION,
    // the extended function substitutes+rewrites to zero
    ARITH_SR_ZERO,
    // the extended function substitutes+rewrites to a linear (non-zero) term
    ARITH_SR_LINEAR,
    // an extended string function substitutes+rewrites to a constant
    STRINGS_SR_CONST,
    // a negative str.contains was reduced to a disequality
    STRINGS_NEG_CTN_DEQ,
    // a str.contains was subsumed by another based on a decomposition
    STRINGS_CTN_DECOMPOSE,
    // reduced via an intersection inference
    STRINGS_REGEXP_INTER,
    // subsumed due to intersection reasoning
    STRINGS_REGEXP_INTER_SUBSUME,
    // subsumed due to RE inclusion reasoning for positive memberships
    STRINGS_REGEXP_INCLUDE,
    // subsumed due to RE inclusion reasoning for negative memberships
    STRINGS_REGEXP_INCLUDE_NEG,
    // satisfied due to normal form substitution into re memberships
    STRINGS_REGEXP_RE_SYM_NF,
    // satisfied due to partial derivative computation
    STRINGS_REGEXP_PDERIVATIVE,
    // reduction for seq.nth over seq.rev
    STRINGS_NTH_REV,
    // the reason for the reduction is unknown
    UNKNOWN,
}

/// Converts an ext reduced identifier to a string.
///
/// @param id The ext reduced identifier
/// @return The name of the ext reduced identifier
pub fn toString(id: ExtReducedId) -> &'static str {
    match id {
        ExtReducedId::NONE => "NONE",
        ExtReducedId::SR_CONST => "SR_CONST",
        ExtReducedId::REDUCTION => "REDUCTION",
        ExtReducedId::ARITH_SR_ZERO => "ARITH_SR_ZERO",
        ExtReducedId::ARITH_SR_LINEAR => "ARITH_SR_LINEAR",
        ExtReducedId::STRINGS_SR_CONST => "STRINGS_SR_CONST",
        ExtReducedId::STRINGS_NEG_CTN_DEQ => "STRINGS_NEG_CTN_DEQ",
        ExtReducedId::STRINGS_CTN_DECOMPOSE => "STRINGS_CTN_DECOMPOSE",
        ExtReducedId::STRINGS_REGEXP_INTER => "STRINGS_REGEXP_INTER",
        ExtReducedId::STRINGS_REGEXP_INTER_SUBSUME => "STRINGS_REGEXP_INTER_SUBSUME",
        ExtReducedId::STRINGS_REGEXP_INCLUDE => "STRINGS_REGEXP_INCLUDE",
        ExtReducedId::STRINGS_REGEXP_INCLUDE_NEG => "STRINGS_REGEXP_INCLUDE_NEG",
        ExtReducedId::STRINGS_REGEXP_RE_SYM_NF => "STRINGS_REGEXP_RE_SYM_NF",
        ExtReducedId::STRINGS_REGEXP_PDERIVATIVE => "STRINGS_REGEXP_PDERIVATIVE",
        ExtReducedId::STRINGS_NTH_REV => "STRINGS_NTH_REV",
        ExtReducedId::UNKNOWN => "?",
    }
}

/// Writes an ext reduced identifier to a stream.
impl fmt::Display for ExtReducedId {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(toString(*self))
    }
}

/// A callback class for ExtTheory below. This class is responsible for
/// determining how to apply context-dependent simplification.
pub trait ExtTheoryCallback {
    /// Get current substitution at an effort
    /// @param effort The effort identifier
    /// @param vars The variables to get a substitution for
    /// @param subs The terms to substitute for variables, in order. This
    /// vector should be updated to one the same size as vars.
    /// @param exp The map containing the explanation for each variable.
    /// Together with subs, we have that:
    ///   ( exp[vars[i]] => vars[i] = subs[i] ) holds for all i
    /// @return true if any (non-identity) substitution was added to subs.
    fn getCurrentSubstitution(
        &self,
        _effort: i32,
        _vars: &[Node],
        _subs: &mut Vec<Node>,
        _exp: &mut BTreeMap<Node, Vec<Node>>,
    ) -> bool {
        false
    }

    /// Is extended function n reduced? This returns true if n is reduced to a
    /// form that requires no further interaction from the theory.
    ///
    /// @param effort The effort identifier
    /// @param n The term to reduce
    /// @param on The original form of n, before substitution
    /// @param exp The explanation of on = n
    /// @param id If this method returns true, then id is updated to the
    /// reason why n was reduced.
    /// @return true if n is reduced.
    fn isExtfReduced(
        &self,
        _effort: i32,
        n: &Node,
        _on: &Node,
        _exp: &mut Vec<Node>,
        id: &mut ExtReducedId,
    ) -> bool {
        *id = ExtReducedId::SR_CONST;
        n.isConst()
    }

    /// Get reduction for node n.
    /// If return value is true, then n is reduced.
    /// If satDep is updated to false, then n is reduced independent of the
    /// SAT context (e.g. by a lemma that persists at this
    /// user-context level).
    /// If nr is non-null, then ( n = nr ) should be added as a lemma by
    /// caller, and return value of this method should be true.
    fn getReduction(&self, _effort: i32, _n: &Node, _nr: &mut Node, _satDep: &mut bool) -> bool {
        false
    }
}

/// information for each term in d_ext_func_terms
#[derive(Clone, Default)]
struct ExtfInfo {
    /// all variables in this term
    d_vars: Vec<Node>,
}

type NodeBoolMap = CDHashMap<Node, bool>;
type NodeExtReducedIdMap = CDHashMap<Node, ExtReducedId>;
type NodeSet = CDHashSet<Node>;

/// The extended theory class.
///
/// This class is used for constructing generic extensions to theory solvers.
/// In particular, it provides methods for "context-dependent
/// simplification" and "model-based refinement". For details, see Reynolds
/// et al "Design Theory Solvers with Extensions", FroCoS 2017.
///
/// It maintains:
/// (1) A set of "extended function" kinds (d_extf_kind),
/// (2) A database of active/inactive extended function terms
///     (d_ext_func_terms) that have been registered to the class.
///
/// This class has methods doInferences/doReductions, which send out lemmas
/// based on the current set of active extended function terms. The former
/// is based on context-dependent simplification, where this class asks the
/// underlying theory for a "derivable substitution", whereby extended
/// functions may be reducable.
pub struct ExtTheory {
    base: EnvObj,
    d_this: Weak<ExtTheory>,
    /// reference to the callback
    d_parent: Weak<dyn ExtTheoryCallback>,
    /// inference manager used to send lemmas
    d_im: Weak<dyn TheoryInferenceManager>,
    /// extended function terms, map to whether they are active
    d_ext_func_terms: NodeBoolMap,
    /// mapping to why extended function terms are inactive
    d_extfExtReducedIdMap: NodeExtReducedIdMap,
    /// The set of terms from d_ext_func_terms that are SAT-context-independent
    /// inactive. For instance, a term t is SAT-context-independent inactive
    /// if a reduction lemma of the form t = t' was added in this user-context
    /// level.
    d_ci_inactive: NodeExtReducedIdMap,
    /// Watched term for checking if any non-reduced extended functions
    /// exist. This is an arbitrary active member of d_ext_func_terms.
    d_has_extf: CDO<Node>,
    /// the set of kinds we are treated as extended functions
    d_extf_kind: RefCell<BTreeMap<Kind, bool>>,
    /// information for each term in d_ext_func_terms
    d_extf_info: RefCell<BTreeMap<Node, ExtfInfo>>,
    // cache of all lemmas sent
    d_lemmas: NodeSet,
}

impl ExtTheory {
    /// constructor
    ///
    /// If cacheEnabled is false, we do not cache results of
    /// getSubstitutedTerm.
    pub fn new(
        env: &Rc<Env>,
        p: &Weak<dyn ExtTheoryCallback>,
        im: &Weak<dyn TheoryInferenceManager>,
    ) -> Rc<Self> {
        Self::new_with(env, p, |_| im.clone())
    }

    /// eikon: the constructor above, for an inference manager that its owner
    /// makes before this object and that points to it (TheoryStrings's
    /// `d_im`, made with a reference to `d_extTheory`): mkIm makes it from
    /// the `Weak` to this object and returns the `Weak` to it
    /// (docs/porting.md, "Mutual references").
    pub fn new_with(
        env: &Rc<Env>,
        p: &Weak<dyn ExtTheoryCallback>,
        mkIm: impl FnOnce(&Weak<ExtTheory>) -> Weak<dyn TheoryInferenceManager>,
    ) -> Rc<Self> {
        Rc::new_cyclic(|this: &Weak<ExtTheory>| {
            let im = mkIm(this);
            let base = EnvObj::new(env);
            Self {
                d_this: this.clone(),
                d_parent: p.clone(),
                d_im: im,
                d_ext_func_terms: CDHashMap::new(&base.context()),
                d_extfExtReducedIdMap: CDHashMap::new(&base.context()),
                d_ci_inactive: CDHashMap::new(&base.userContext()),
                d_has_extf: CDO::new(&base.context(), None),
                d_extf_kind: RefCell::new(BTreeMap::new()),
                d_extf_info: RefCell::new(BTreeMap::new()),
                d_lemmas: CDHashSet::new(&base.userContext()),
                base,
            }
        })
    }

    /// Tells this class to treat terms with Kind k as extended functions
    pub fn addFunctionKind(&self, k: Kind) {
        self.d_extf_kind.borrow_mut().insert(k, true);
    }

    /// Is kind k treated as an extended function by this class?
    pub fn hasFunctionKind(&self, k: Kind) -> bool {
        self.d_extf_kind.borrow().contains_key(&k)
    }

    // Gets all leaf terms in n.
    /// returns the set of variable subterms of n
    fn collectVars(n: &Node) -> Vec<Node> {
        let mut vars = Vec::new();
        let mut visited: BTreeSet<Node> = BTreeSet::new();
        let mut worklist = vec![n.clone()];
        while let Some(current) = worklist.pop() {
            if current.isConst() || visited.contains(&current) {
                continue;
            }
            visited.insert(current.clone());
            // Treat terms not belonging to this theory as leaf
            // note : chould include terms not belonging to this theory
            // (commented below)
            if current.getNumChildren() > 0 {
                worklist.extend(current.begin().map(Node::from));
            } else {
                vars.push(current);
            }
        }
        vars
    }

    // do inferences
    /// getSubstitutedTerms
    ///
    ///  input : effort, terms
    ///  output : sterms, exp, where ( exp[i] => terms[i] = sterms[i] ) for
    ///  all i.
    ///
    /// For each i, sterms[i] = term[i] * sigma for some "derivable
    /// substitution" sigma. We obtain derivable substitutions and their
    /// explanations via calls to the underlying theory's
    /// Theory::getCurrentSubstitution method.
    pub fn getSubstitutedTerms(
        &self,
        effort: i32,
        terms: &[Node],
        sterms: &mut Vec<Node>,
        exp: &mut Vec<Vec<Node>>,
    ) {
        if !terms.is_empty() {
            // all variables we need to find a substitution for
            let mut vars: Vec<Node> = Vec::new();
            let mut sub: Vec<Node> = Vec::new();
            let mut expc: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
            for n in terms {
                // do substitution, rewrite
                let info = self.d_extf_info.borrow();
                let iti = info.get(n);
                crate::Assert!(iti.is_some());
                for v in iti.map(|i| i.d_vars.as_slice()).unwrap_or(&[]) {
                    if !vars.contains(v) {
                        vars.push(v.clone());
                    }
                }
            }
            let useSubs = self
                .d_parent
                .get()
                .getCurrentSubstitution(effort, &vars, &mut sub, &mut expc);
            // get the current substitution for all variables
            crate::Assert!(!useSubs || vars.len() == sub.len());
            for n in terms {
                let mut ns = n.clone();
                let mut expn: Vec<Node> = Vec::new();
                if useSubs {
                    // do substitution
                    ns = n.substitute_iter(&vars, &sub, None);
                    if ns != *n {
                        // build explanation: explanation vars = sub for each
                        // vars in FV(n)
                        let info = self.d_extf_info.borrow();
                        let iti = info.get(n);
                        crate::Assert!(iti.is_some());
                        for v in iti.map(|i| i.d_vars.as_slice()).unwrap_or(&[]) {
                            if let Some(itx) = expc.get(v) {
                                for e in itx {
                                    if !expn.contains(e) {
                                        expn.push(e.clone());
                                    }
                                }
                            }
                        }
                    }
                }
                // add to vector
                sterms.push(ns);
                exp.push(expn);
            }
        }
    }

    /// do inferences internal
    fn doInferencesInternal(&self, effort: i32, terms: &[Node], nred: &mut Vec<Node>) -> bool {
        let mut addedLemma = false;
        let mut sterms: Vec<Node> = Vec::new();
        let mut exp: Vec<Vec<Node>> = Vec::new();
        self.getSubstitutedTerms(effort, terms, &mut sterms, &mut exp);
        let nm = self.base.nodeManager();
        for i in 0..terms.len() {
            let mut processed = false;
            // if the substitution applied to terms[i] changed it
            if sterms[i] != terms[i] {
                let sr = self.base.rewrite(&TNode::from(&sterms[i]));
                // ask the theory if this term is reduced, e.g. is it constant
                // or it is a non-extf term.
                let mut id = ExtReducedId::NONE;
                if self
                    .d_parent
                    .get()
                    .isExtfReduced(effort, &sr, &terms[i], &mut exp[i], &mut id)
                {
                    processed = true;
                    self.markInactive(&terms[i], id, None);
                    // We have exp[i] => terms[i] = sr
                    let eq = terms[i].eqNode(&sr);
                    let mut lem = eq.clone();
                    if !exp[i].is_empty() {
                        let antec = nm.mkAnd(&exp[i]);
                        lem = nm.mkNode(Kind::IMPLIES, (&antec, &eq));
                    }
                    // will be able to generate a proof for this
                    let pg: Rc<dyn ProofGenerator> = self.d_this.get();
                    let trn = TrustNode::mkTrustLemma(&lem, Some(&pg));

                    if self.sendLemma(&trn, InferenceId::EXTT_SIMPLIFY) {
                        addedLemma = true;
                    }
                } else {
                    // note : can add (non-reducing) lemma :
                    //   exp[j] ^ exp[i] => sterms[i] = sterms[j]
                    // if there are any duplicates, but we do not do this
                    // currently.
                }
            }
            if !processed {
                nred.push(terms[i].clone());
            }
        }

        addedLemma
    }

    /// send lemma on the output channel
    fn sendLemma(&self, lem: &TrustNode, id: InferenceId) -> bool {
        let n = lem.getProven();
        if !self.d_lemmas.contains(&n) && self.d_im.get().trustedLemma(lem, id, None) {
            self.d_lemmas.insert(&n);
            return true;
        }
        false
    }

    /// doInferences
    ///
    /// This function performs "context-dependent simplification". The method
    /// takes as input:
    ///  effort: an identifier used to determine which terms we reduce and
    ///          the form of the derivable substitution we will use,
    ///  terms: the set of terms to simplify
    ///
    /// Sends rewriting lemmas of the form ( exp => t = c ) where t is in
    /// terms and c is a constant, c = rewrite( t*sigma ) where exp |= sigma.
    /// These lemmas are determined by asking the underlying theory for a
    /// derivable substitution (through getCurrentSubstitution with
    /// getSubstitutedTerm) above, applying this substitution to terms in
    /// terms, rewriting the result and checking with the theory whether the
    /// resulting term is in reduced form (isExtfReduced).
    ///
    /// This method adds the extended terms that are still active to nred,
    /// and returns true if and only if a lemma of the above form was sent.
    pub fn doInferences_terms(&self, effort: i32, terms: &[Node], nred: &mut Vec<Node>) -> bool {
        if !terms.is_empty() {
            return self.doInferencesInternal(effort, terms, nred);
        }
        false
    }

    /// Calls the above function, where terms is getActive(), the set of
    /// currently active terms.
    pub fn doInferences(&self, effort: i32, nred: &mut Vec<Node>) -> bool {
        let terms = self.getActive();
        self.doInferencesInternal(effort, &terms, nred)
    }

    // Register term.
    /// register term
    ///
    /// Registers term n with this class. Adds n to the set of extended
    /// function terms known by this class (d_ext_func_terms) if n is an
    /// extended function, that is, if addFunctionKind( n.getKind() ) was
    /// called.
    pub fn registerTerm(&self, n: &Node) {
        if self.d_extf_kind.borrow().contains_key(&n.getKind())
            && self.d_ext_func_terms.find(n).is_none()
        {
            self.d_ext_func_terms.insert(n, &true);
            self.d_has_extf.set(n);
            let vars = Self::collectVars(n);
            self.d_extf_info
                .borrow_mut()
                .entry(n.clone())
                .or_default()
                .d_vars = vars;
        }
    }

    // mark reduced
    /// set n as reduced/inactive
    ///
    /// If satDep = false, then n remains inactive in the duration of this
    /// user-context level
    pub fn markInactive(&self, n: &Node, rid: ExtReducedId, satDep: Option<bool>) {
        let satDep = satDep.unwrap_or(true);
        self.registerTerm(n);
        crate::Assert!(self.d_ext_func_terms.find(n).is_some());
        self.d_ext_func_terms.insert(n, &false);
        self.d_extfExtReducedIdMap.insert(n, &rid);
        if !satDep {
            self.d_ci_inactive.insert(n, &rid);
        }

        // update has_extf
        let hasExtf = self.d_has_extf.get().clone();
        if hasExtf == *n {
            for it in self.d_ext_func_terms.begin() {
                // if not already reduced
                if *it.get() && !self.isContextIndependentInactive(it.getKey()) {
                    self.d_has_extf.set(it.getKey());
                }
            }
        }
    }

    /// is n context dependent inactive?
    fn isContextIndependentInactive(&self, n: &Node) -> bool {
        let mut rid = ExtReducedId::UNKNOWN;
        self.isContextIndependentInactive_rid(n, &mut rid)
    }

    /// Same as above, but rid is updated to the reason if this method
    /// returns true.
    fn isContextIndependentInactive_rid(&self, n: &Node, rid: &mut ExtReducedId) -> bool {
        if let Some(it) = self.d_ci_inactive.find(n) {
            *rid = *it.get();
            return true;
        }
        false
    }

    /// get the set of all extended function terms from d_ext_func_terms
    pub fn getTerms(&self, terms: &mut Vec<Node>) {
        for it in self.d_ext_func_terms.begin() {
            terms.push(it.getKey().clone());
        }
    }

    /// is there at least one active extended function term?
    pub fn hasActiveTerm(&self) -> bool {
        !self.d_has_extf.get().isNull()
    }

    /// is n an active extended function term?
    pub fn isActive(&self, n: &Node) -> bool {
        let mut rid = ExtReducedId::UNKNOWN;
        self.isActive_rid(n, &mut rid)
    }

    /// Same as above, but rid is updated to the reason if this method
    /// returns false.
    pub fn isActive_rid(&self, n: &Node, rid: &mut ExtReducedId) -> bool {
        if let Some(it) = self.d_ext_func_terms.find(n) {
            if *it.get() {
                return !self.isContextIndependentInactive_rid(n, rid);
            }
            let itr = self.d_extfExtReducedIdMap.find(n);
            crate::Assert!(itr.is_some());
            if let Some(itr) = itr {
                *rid = *itr.get();
            }
            return false;
        }
        false
    }

    // get active
    /// get the set of active terms from d_ext_func_terms
    pub fn getActive(&self) -> Vec<Node> {
        let mut active = Vec::new();
        for it in self.d_ext_func_terms.begin() {
            // if not already reduced
            if *it.get() && !self.isContextIndependentInactive(it.getKey()) {
                active.push(it.getKey().clone());
            }
        }
        active
    }

    /// get the set of active terms from d_ext_func_terms of kind k
    pub fn getActive_kind(&self, k: Kind) -> Vec<Node> {
        let mut active = Vec::new();
        for it in self.d_ext_func_terms.begin() {
            // if not already reduced
            if it.getKey().getKind() == k
                && *it.get()
                && !self.isContextIndependentInactive(it.getKey())
            {
                active.push(it.getKey().clone());
            }
        }
        active
    }
}

impl ProofGenerator for ExtTheory {
    /// Get proof for a lemma sent via this class, which is of the form
    ///   (t1 = s1 ^ ... ^ tn = sn) => (t = s)
    /// where the conclusion can be shown via substitution + rewriting.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let pnm = self.base.env().getProofNodeManager()?;
        let proof = CDProof::new(&pnm, None, "CDProof", true);
        let mut antec: Vec<Node> = Vec::new();
        let mut conc = fact.clone();
        if conc.getKind() == Kind::IMPLIES {
            if conc[0].getKind() == Kind::AND {
                antec.extend(conc[0].begin().map(Node::from));
            } else {
                antec.push(Node::from(&conc[0]));
            }
            conc = Node::from(&conc[1]);
        }
        let pc = pnm.getChecker();
        let res = pc.checkDebug(
            ProofRule::MACRO_SR_PRED_INTRO,
            &antec,
            std::slice::from_ref(&conc),
            &conc,
        );
        if res.isNull() {
            DebugUnhandled!("ExtTheory failed to prove {}", fact.toString());
            return None;
        }
        proof.addStep(
            &conc,
            ProofRule::MACRO_SR_PRED_INTRO,
            &antec,
            std::slice::from_ref(&conc),
            false,
            CDPOverwrite::ASSUME_ONLY,
        );
        if !antec.is_empty() {
            proof.addStep(
                fact,
                ProofRule::SCOPE,
                std::slice::from_ref(&conc),
                &antec,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // t1 = s1 ... tn = sn
        // -------------------- MACRO_SR_PRED_INTRO {t}
        // t = s
        // ----------------------------------- SCOPE {t1 = s1 ... tn = sn}
        // (t1 = s1 ^ ... ^ tn = sn) => (t = s).
        Some(proof.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> String {
        String::from("ExtTheory")
    }
}
