//! Port of src/rewriter/rewrite_proof_rule.{h,cpp}.
//!
//! Rewrite proof rule class.
//!
//! The overload of getConclusionFor that computes witness terms is
//! `getConclusionFor_witness`.

use std::collections::BTreeMap;

use crate::expr::aci_norm::getNullTerminator;
use crate::expr::kind::Kind;
use crate::expr::match_trie::NotifyMatch;
use crate::expr::nary_match_trie::NaryMatchTrie;
use crate::expr::nary_term_util::{
    getListVarContext, isListVar, narySubstitute, narySubstitute_visited,
};
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm;
use crate::rewriter::rewrite_db_term_process::IndexedOpFoldNodeConverter;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, ProofRewriteRule, Unhandled};

/// The level for a rewrite, which determines which proof signature they are a
/// part of.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Level {
    NORMAL,
    EXPERT,
}

/// The definition of a (conditional) rewrite rule. An instance of this
/// class is generated for each DSL rule provided in the rewrite files. The
/// interface of this class is used by the proof reconstruction algorithm.
#[derive(Clone)]
pub struct RewriteProofRule {
    /// The id of the rule
    d_id: ProofRewriteRule,
    /// The conditions of the rule
    d_cond: Vec<Node>,
    /// The conclusion of the rule (an equality)
    d_conc: Node,
    /// Is the rule applied in some fixed point context?
    d_context: Node,
    /// The level
    d_level: Level,
    /// the ordered list of free variables, provided by the user
    d_userFvs: Vec<Node>,
    /// the ordered list of free variables
    d_fvs: Vec<Node>,
    /// number of free variables
    #[allow(dead_code)]
    d_numFv: usize,
    /// Whether this rule mentions an indexed operator, see above
    d_hasIndexedOp: bool,
    /// The free variables that do not occur in the conditions. These cannot be
    /// "holes" in a proof.
    d_noOccVars: HashSet<Node>,
    /// Maps variables to the term they are defined to be
    d_condDefinedVars: BTreeMap<Node, Node>,
    /// The context for list variables (see expr::getListVarContext).
    d_listVarCtx: BTreeMap<Node, Node>,
    /// The match trie (for fixed point matching)
    d_mt: NaryMatchTrie,
    /// Path to context variable
    d_pathToCtx: Vec<usize>,
}

impl Default for RewriteProofRule {
    fn default() -> Self {
        Self::new()
    }
}

impl RewriteProofRule {
    pub fn new() -> Self {
        RewriteProofRule {
            d_id: ProofRewriteRule::NONE,
            d_cond: Vec::new(),
            d_conc: Node::null(),
            d_context: Node::null(),
            d_level: Level::NORMAL,
            d_userFvs: Vec::new(),
            d_fvs: Vec::new(),
            d_numFv: 0,
            d_hasIndexedOp: false,
            d_noOccVars: HashSet::default(),
            d_condDefinedVars: BTreeMap::new(),
            d_listVarCtx: BTreeMap::new(),
            d_mt: NaryMatchTrie::default(),
            d_pathToCtx: Vec::new(),
        }
    }

    /// Initialize this rule.
    /// @param id The identifier of this rule
    /// @param userFvs The (user-provided) free variable list of the rule. This
    /// is used only to track the original names of the arguments to the rule.
    /// @param fvs The internal free variable list of the rule. Notice these
    /// variables are normalized such that *all* proof rules use the same
    /// variables, per type. In detail, the n^th argument left-to-right of a given
    /// type T is the same for all rules. This is to facilitate parallel matching.
    /// @param cond The conditions of the rule, normalized to fvs.
    /// @param conc The conclusion of the rule, which is an equality of the form
    /// (= t s), where t is specified as rewriting to s. This equality is
    /// normalized to fvs.
    /// @param context The term context for the conclusion of the rule. This is
    /// non-null for all rules that should be applied to fixed-point. The context
    /// is a lambda term that specifies the next position of the term to rewrite.
    /// @param _level The level of the rewrite, which determines which proof
    /// signature they should be added to (normal or expert).
    #[allow(clippy::too_many_arguments)]
    pub fn init(
        &mut self,
        id: ProofRewriteRule,
        userFvs: &[Node],
        fvs: &[Node],
        cond: &[Node],
        conc: &Node,
        context: &Node,
        _level: Level,
    ) {
        // not initialized yet
        Assert!(self.d_cond.is_empty() && self.d_fvs.is_empty());
        self.d_id = id;
        self.d_userFvs = userFvs.to_vec();
        self.d_level = _level;
        let mut condDef: BTreeMap<Node, Node> = BTreeMap::new();
        for c in cond {
            if !getListVarContext(&TNode::from(c), &mut self.d_listVarCtx) {
                Unhandled!(
                    "Ambiguous or illegal context for list variables in condition of rule {}",
                    id.toString()
                );
            }
            self.d_cond.push(c.clone());
            if c.getKind() == Kind::EQUAL && c[0].getKind() == Kind::BOUND_VARIABLE {
                condDef.insert(Node::from(&c[0]), Node::from(&c[1]));
            }
        }
        self.d_conc = conc.clone();
        self.d_context = context.clone();
        if !getListVarContext(&TNode::from(conc), &mut self.d_listVarCtx) {
            Unhandled!(
                "Ambiguous or illegal context for list variables in conclusion of rule {}",
                id.toString()
            );
        }

        let mut fvsCond: HashSet<Node> = HashSet::default();
        for c in &self.d_cond {
            node_algorithm::getFreeVariables(&TNode::from(c), &mut fvsCond);
        }

        // ensure free variables in conditions and right hand side are either matched
        // or are in defined conditions.
        let mut fvsLhs: HashSet<Node> = HashSet::default();
        node_algorithm::getFreeVariables(&self.d_conc[0], &mut fvsLhs);
        let mut fvsUnmatched: HashSet<Node> = HashSet::default();
        node_algorithm::getFreeVariables(&self.d_conc[1], &mut fvsUnmatched);
        fvsUnmatched.extend(fvsCond.iter().cloned());
        for v in &fvsUnmatched {
            if fvsLhs.contains(v) {
                // variable on left hand side
                continue;
            }
            let Some(itc) = condDef.get(v) else {
                Unhandled!(
                    "Free variable {:?} in rule {} is not on the left hand side, nor is defined in a condition",
                    v,
                    id.toString()
                );
            };
            // variable defined in the condition
            self.d_condDefinedVars.insert(v.clone(), itc.clone());
            // ensure the defining term does not itself contain free variables
            let mut fvst: HashSet<Node> = HashSet::default();
            node_algorithm::getFreeVariables(&TNode::from(itc), &mut fvst);
            for vt in &fvst {
                if !fvsLhs.contains(vt) {
                    Unhandled!(
                        "Free variable {:?} in rule {} is not on the left hand side of the rule, and it is used to give a definition to the free variable {:?}",
                        vt,
                        id.toString(),
                        v
                    );
                }
            }
        }

        // Determine whether this rule mentions an indexed operator whose indices are
        // given as explicit arguments. If so, its instances must be folded when
        // constructing proofs, see RewriteDbProofCons::fold.
        self.d_hasIndexedOp =
            IndexedOpFoldNodeConverter::hasIndexedSymbolic(&TNode::from(&self.d_conc))
                || (!self.d_context.isNull()
                    && IndexedOpFoldNodeConverter::hasIndexedSymbolic(&TNode::from(
                        &self.d_context,
                    )));
        for c in &self.d_cond {
            self.d_hasIndexedOp = self.d_hasIndexedOp
                || IndexedOpFoldNodeConverter::hasIndexedSymbolic(&TNode::from(c));
        }

        self.d_numFv = fvs.len();

        for v in fvs {
            self.d_fvs.push(v.clone());
            if !fvsCond.contains(v) {
                self.d_noOccVars.insert(v.clone());
            }
        }
        // if fixed point, initialize match utility
        if !self.d_context.isNull() {
            self.d_mt.addTerm(&Node::from(&conc[0]));

            Assert!(self.d_context.getKind() == Kind::LAMBDA);
            let var = Node::from(&self.d_context[0][0]);
            let mut curr = Node::from(&self.d_context[1]);
            while curr != var {
                let nchild = curr.getNumChildren();
                let mut cfind = nchild;
                for i in 0..nchild {
                    // TODO (wishue #160): could use utility for finding path
                    if node_algorithm::hasSubterm(&curr[i], &TNode::from(&var), None) {
                        cfind = i;
                        break;
                    }
                }
                if cfind == nchild {
                    Unhandled!("Failed to find context variable");
                }
                self.d_pathToCtx.push(cfind);
                curr = Node::from(&curr[cfind]);
            }
        }
    }

    /// get id
    pub fn getId(&self) -> ProofRewriteRule {
        self.d_id
    }

    /// get name
    pub fn getName(&self) -> &'static str {
        self.d_id.toString()
    }

    /// Get user variable list
    pub fn getUserVarList(&self) -> &Vec<Node> {
        &self.d_userFvs
    }

    /// Get variable list
    pub fn getVarList(&self) -> &Vec<Node> {
        &self.d_fvs
    }

    /// The context that the rule is applied in
    pub fn getContext(&self) -> Node {
        self.d_context.clone()
    }

    /// Get path to context variable, for example if
    /// d_context is (lambda x (f a (g x b))), then d_pathToCtx = [1,0].
    pub fn getPathToContextVar(&self) -> Vec<usize> {
        self.d_pathToCtx.clone()
    }

    /// @return the list of applications of Kind::TYPE_OF that appear in the
    /// conclusion or a premise. These require special handling by the
    /// printer.
    pub fn getExplicitTypeOfList(&self) -> Vec<Node> {
        let conc = self.getConclusion(Some(true));
        let mut ccts: HashSet<Node> = HashSet::default();
        node_algorithm::getKindSubterms(&TNode::from(&conc), Kind::TYPE_OF, true, &mut ccts);
        for c in &self.d_cond {
            node_algorithm::getKindSubterms(&TNode::from(c), Kind::TYPE_OF, true, &mut ccts);
        }
        ccts.into_iter().collect()
    }

    /// Is variable explicit? An explicit variable is one that does not occur
    /// in a condition and thus its value must be specified in a proof
    /// in languages that allow for implicit/unspecified hole arguments.
    pub fn isExplicitVar(&self, v: &Node) -> bool {
        Assert!(self.d_fvs.contains(v));
        self.d_noOccVars.contains(v)
    }

    /// Get list context. This returns the parent kind of the list variable v.
    /// For example, for
    ///   (define-rule bool-or-true ((xs Bool :list) (ys Bool :list))
    ///      (or xs true ys) true)
    /// The variable xs has list context `OR`.
    ///
    /// If v is in an ambiguous context, an exception will have been thrown
    /// in the constructor of this class.
    ///
    /// This method returns UNDEFINED_KIND if there is no list context for v,
    /// e.g. if v is not a list variable.
    pub fn getListContext(&self, v: &Node) -> Kind {
        match self.d_listVarCtx.get(v) {
            Some(it) => it.getKind(),
            None => Kind::UNDEFINED_KIND,
        }
    }

    /// Does the statement of this rule mention an indexed operator whose indices
    /// are given as explicit arguments (APPLY_INDEXED_SYMBOLIC)? If so, instances
    /// of this rule must be folded when constructing proofs, since such terms
    /// have no counterpart in external proof formats.
    pub fn hasIndexedOperator(&self) -> bool {
        self.d_hasIndexedOp
    }

    /// Does this rule have conditions?
    pub fn hasConditions(&self) -> bool {
        !self.d_cond.is_empty()
    }

    /// Get (declared) conditions
    pub fn getConditions(&self) -> &Vec<Node> {
        &self.d_cond
    }

    /// Get the conditions of the rule under the substitution { vs -> ss }.
    pub fn getObligations(&self, vs: &[Node], ss: &[Node], vcs: &mut Vec<Node>) -> bool {
        // substitute into each condition
        for c in &self.d_cond {
            let sc = narySubstitute(c, vs, ss);
            vcs.push(sc);
        }
        true
    }

    /// Check match, return true if h matches the head of this rule; notifies
    /// the match notify object ntm.
    ///
    /// Note this method is not run as the main matching algorithm for rewrite
    /// proof reconstruction, which considers all rules in parallel. This method
    /// can be used for debugging matches of h against the head of this rule.
    pub fn getMatches(&self, h: &Node, ntm: &mut dyn NotifyMatch) {
        self.d_mt.getMatches(h, ntm);
    }

    /// Get (uninstantiated) conclusion of the rule.
    /// @param includeContext If we should include the context of this rule (if
    /// the RARE rule is given a "context" as described in the constructor).
    /// @return The (uninstantiated) conclusion of the rule.
    pub fn getConclusion(&self, includeContext: Option<bool>) -> Node {
        let mut conc = self.d_conc.clone();
        // if the rule has conclusion s, and term context (lambda x. t[x]), then the
        // conclusion is t[s], which we compute in the block below.
        if includeContext.unwrap_or(false) && self.isFixedPoint() {
            let context = &self.d_context;
            let rhs = context[1].substitute(&context[0][0], &conc[1], None);
            conc = conc[0].eqNode(&TNode::from(&rhs));
        }
        conc
    }

    /// Get conclusion of the rule for the substituted terms ss for the variables
    /// v = getVarList() of this rule.
    ///
    /// @param ss The terms to substitute in this rule. Each ss[i] is the same sort
    /// as v[i] if v[i] is not a list variable, or is an SEXPR if v[i] is a list
    /// variable,
    /// @return the substituted conclusion of the rule.
    pub fn getConclusionFor(&self, ss: &[Node]) -> Node {
        Assert!(self.d_fvs.len() == ss.len());
        let conc = self.getConclusion(Some(true));
        narySubstitute(&conc, &self.d_fvs, ss)
    }

    /// Get conclusion of the rule for the substituted terms ss.
    /// Additionally computes the "witness term" for each variable in the rule
    /// which gives the corresponding term.
    /// In particular, for each v[i] where v = getVarList(),
    /// witnessTerms[i] is either:
    /// (UNDEFINED_KIND, {t}), specifying that v -> t,
    /// (k, {t1...tn}), specifying that v -> (<k> t1 ... tn).
    /// Note that we don't construct (<k> t1 ... tn) since it may be illegal to
    /// do so if e.g. k=or, and n=1 due to restrictions on the arity of Kinds.
    ///
    /// @param ss The terms to substitute in this rule. Each ss[i] is the same sort
    /// as v[i] if v[i] is not a list variable, or is an SEXPR if v[i] is a list
    /// variable,
    /// @param witnessTerms The computed witness terms for each variable of this
    /// rule.
    /// @return the substituted conclusion of the rule.
    pub fn getConclusionFor_witness(
        &self,
        ss: &[Node],
        witnessTerms: &mut Vec<(Kind, Vec<Node>)>,
    ) -> Node {
        Assert!(self.d_fvs.len() == ss.len());
        let conc = self.getConclusion(Some(true));
        let nm = conc.getNodeManager();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        let ret = narySubstitute_visited(&conc, &self.d_fvs, ss, &mut visited);
        // also compute for the condition
        for c in &self.d_cond {
            narySubstitute_visited(c, &self.d_fvs, ss, &mut visited);
        }
        for i in 0..ss.len() {
            let v = TNode::from(&self.d_fvs[i]);
            let mut wk = Kind::UNDEFINED_KIND;
            let mut wargs: Vec<Node> = Vec::new();
            if !isListVar(&v) {
                // if not a list variable, it is the given term
                wargs.push(ss[i].clone());
            } else {
                let itl = self.d_listVarCtx.get(&self.d_fvs[i]);
                Assert!(itl.is_some());
                let ctx = itl.unwrap();
                if ss[i].getNumChildren() == 0 {
                    // to determine the type, we get the type of the substitution of the
                    // list context of the variable.
                    let subsCtx = visited.get(&TNode::from(ctx)).cloned().unwrap_or_default();
                    Assert!(
                        !subsCtx.isNull(),
                        "Failed to get context for {:?} in {}",
                        ctx,
                        self.d_id.toString()
                    );
                    let nt = getNullTerminator(&nm, ctx.getKind(), &subsCtx.getType(None));
                    wargs.push(nt);
                } else {
                    wk = ctx.getKind();
                    wargs.extend(ss[i].begin().map(Node::from));
                }
            }
            witnessTerms.push((wk, wargs));
        }
        ret
    }

    /// Was this rule marked as being applied to fixed point?
    pub fn isFixedPoint(&self) -> bool {
        !self.d_context.isNull()
    }

    /// Get condition definitions given an application vs -> ss of this rule.
    /// This is used to handle variables that do not occur in the left hand side
    /// of rewrite rules and are defined in conditions of this rule.
    /// @param vs The matched variables of this rule.
    /// @param ss The terms to substitute in this rule for each vs.
    /// @param dvs The variables for which a definition can now be inferred.
    /// @param dss The terms that each dvs are defined as, for each dvs.
    pub fn getConditionalDefinitions(
        &self,
        vs: &[Node],
        ss: &[Node],
        dvs: &mut Vec<Node>,
        dss: &mut Vec<Node>,
    ) {
        for (v, t) in &self.d_condDefinedVars {
            dvs.push(v.clone());
            let cvs = narySubstitute(t, vs, ss);
            dss.push(cvs);
        }
    }

    /// Get the signature level for the rewrite rule
    pub fn getSignatureLevel(&self) -> Level {
        self.d_level
    }
}
