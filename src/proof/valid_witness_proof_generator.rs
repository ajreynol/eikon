//! Port of src/proof/valid_witness_proof_generator.{h,cpp}.
//!
//! Valid witness proof generator utility.
//!
//! eikon: a proof specification holds the value of its rule in eikon's
//! `ProofRule`, which is numbered without the rules eikon does not have,
//! where cvc5's holds the value in cvc5's. It is printed with the witness
//! terms that models of long strings have, so the number printed there can
//! differ from cvc5's. Left out, as nothing uses it (docs/cvc5-changes.md,
//! "Code that nothing reaches"): `ValidWitnessVarAttribute`.

use std::rc::Rc;

use crate::expr::bound_var_id::BoundVarId;
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::node_manager::NodeManager;
use crate::include::cvc5::cvc5_proof_rule::ProofRule;
use crate::include::cvc5::cvc5_skolem_id::SkolemId;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::{CDPOverwrite, ProofGenerator};
use crate::proof::proof_node::Pf;
use crate::proof::proof_rule_checker::ProofRuleChecker;
use crate::proof::trust_id::TrustId;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::rational::Rational;
use crate::util::string::String;
use crate::{Assert, attribute};

/// Mapping from predicates to the arguments used in mkAxiom
pub struct ValidWitnessAxiomAttributeId;
attribute!(ValidWitnessAxiomAttribute = Attribute<ValidWitnessAxiomAttributeId, Node>);

/// Makes an instantiation attribute whose value is an s-expression
/// corresponding to the application of a proof rule.
fn mkProofSpec(nm: &NodeManager, r: ProofRule, args: &[Node]) -> Node {
    let mut pfspec: Vec<Node> = Vec::new();
    pfspec.push(nm.mkConst(&String::new_str("witness", None)));
    let mut sargs: Vec<Node> = Vec::new();
    // store as uint32_t
    sargs.push(nm.mkConstInt(&Rational::from(r as u32)));
    sargs.extend_from_slice(args);
    pfspec.push(nm.mkNode(Kind::SEXPR, &sargs));
    nm.mkNode(Kind::INST_ATTRIBUTE, &pfspec)
}

/// Proof generator expected to prove axioms for all witness terms
/// (witness x. P) introduced.
pub struct ValidWitnessProofGenerator {
    base: EnvObj,
}

impl ValidWitnessProofGenerator {
    /// Get proof spec from attribute. This sets r and args based on the
    /// information stored in the attribute node attr.
    /// @param attr The instantiation attribute node.
    /// @param r The proof rule stored for attr.
    /// @param args The arguments to the proof rule stored for attr.
    /// @return true if the information r and args was successfully extracted.
    ///
    /// The inverse operation for mkProofSpec, if possible extracts the proof
    /// rule and args from a given instantiation attribute attr.
    pub fn getProofSpec(attr: &Node, r: &mut ProofRule, args: &mut Vec<Node>) -> bool {
        if attr.getKind() == Kind::INST_ATTRIBUTE
            && attr.getNumChildren() == 2
            && attr[0].getKind() == Kind::CONST_STRING
            && attr[1].getKind() == Kind::SEXPR
            && attr[1].getNumChildren() > 0
        {
            let str = attr[0].getConst::<String>().toString(None);
            if str == "witness" {
                let rn = &attr[1][0];
                let mut rval: u32 = 0;
                // eikon: a value that names no rule is rejected, as
                // ProofRuleChecker::getKind rejects one; UNKNOWN is the last
                // rule eikon has.
                if <dyn ProofRuleChecker>::getUInt32(rn, &mut rval)
                    && rval <= ProofRule::UNKNOWN as u32
                {
                    *r = ProofRule::new(rval);
                    args.extend(attr[1].begin().skip(1).map(Node::from));
                    return true;
                }
            }
        }
        false
    }

    /// @param env Reference to the environment
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
        }
    }
}

impl ProofGenerator for ValidWitnessProofGenerator {
    /// Get proof for fact. This is expected to be a formula returned by
    /// mkAxiom.
    fn getProofFor(&self, fact: &Node) -> Option<Pf> {
        let mut success = false;
        let pnm = self
            .base
            .env()
            .getProofNodeManager()
            .expect("proofs are enabled");
        let cdp = CDProof::new(&pnm, None, "CDProof", true);
        // if it was constructed via mkAxiom, we should have marked it with the
        // given attribute.
        let vwa = ValidWitnessAxiomAttribute;
        if fact.hasAttribute(vwa) {
            let spec = fact.getAttribute(vwa);
            let mut r = ProofRule::UNKNOWN;
            let mut args: Vec<Node> = Vec::new();
            if !spec.isNull() && Self::getProofSpec(&spec, &mut r, &mut args) {
                success = true;
                cdp.addStep(fact, r, &[], &args, false, CDPOverwrite::ASSUME_ONLY);
            }
        }
        if !success {
            // proof failed
            cdp.addTrustedStep(
                fact,
                TrustId::VALID_WITNESS,
                &[],
                &[],
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        Some(cdp.getProofFor(fact))
    }

    /// identify
    fn identify(&self) -> std::string::String {
        "ValidWitnessProofGenerator".to_string()
    }
}

impl ValidWitnessProofGenerator {
    /// Make the appropriate witness term for proof rule r with arguments args.
    /// This is a term (WITNESS (BOUND_VAR_LIST v) F (INST_PATTERN_LIST attr))
    /// where v is a canonical variable for (r, args), F is mkAxiom(nm, v, r
    /// args), and attr is a "proof spec" attribute node storing (r, args).
    /// @param nm Pointer to the node manager.
    /// @param r The proof rule.
    /// @param args The arguments to the proof rule.
    /// @return The witness term.
    pub fn mkWitness(nm: &NodeManager, r: ProofRule, args: &[Node]) -> Node {
        // must make the skolem to know what type the rule expects
        let k = Self::mkSkolem(nm, r, args);
        if k.isNull() {
            return k;
        }
        // construct the bound variable based on the type of the skolem
        let bvm = nm.getBoundVarManager();
        let v = bvm.mkBoundVar_name(
            BoundVarId::VALID_WITNESS_VAR,
            &k,
            "@var.witness",
            &k.getType(None),
        );
        // make the axiom
        let mut ax = Self::mkAxiom(nm, &k, r, args);
        if ax.isNull() {
            return ax;
        }
        let tk = TNode::from(&k);
        let tv = TNode::from(&v);
        ax = ax.substitute(&tk, &tv, None);
        let children: Vec<Node> = vec![
            nm.mkNode(Kind::BOUND_VAR_LIST, (&v,)),
            ax,
            // Store a marking to remember the origin of the witness. This
            // ensures we have a way to recognize
            nm.mkNode(Kind::INST_PATTERN_LIST, (&mkProofSpec(nm, r, args),)),
        ];
        nm.mkNode(Kind::WITNESS, &children)
    }

    /// Make the conclusion of proof rule r with the given arguments.
    /// @param nm Pointer to the node manager.
    /// @param v The variable to instantiate the axiom with.
    /// @param r The proof rule.
    /// @param args The arguments to the proof rule.
    /// @return The conclusion of rule r with the given arguments, witnessed by
    /// v.
    pub fn mkAxiom(nm: &NodeManager, v: &Node, r: ProofRule, args: &[Node]) -> Node {
        Assert!(!v.isNull());
        // then construct the predicate
        let mut pred = Node::null();
        let spec = mkProofSpec(nm, r, args);
        if r == ProofRule::EXISTS_STRING_LENGTH {
            Assert!(args.len() == 3);
            // only applicable for non-negative constants (for now)
            if args[1].getKind() == Kind::CONST_INTEGER
                && args[1].getConst::<Rational>().getNumerator().sgn() >= 0
            {
                pred = nm.mkNode(Kind::STRING_LENGTH, (v,)).eqNode(&args[1]);
            }
        }
        // mark the attribute, to remember proof reconstruction
        if !pred.isNull() {
            let vwa = ValidWitnessAxiomAttribute;
            pred.setAttribute(vwa, spec);
        }
        pred
    }

    /// Make the skolem that witnesses the conclusion of proof rule r with
    /// the given arguments.
    /// @param nm Pointer to the node manager.
    /// @param r The proof rule.
    /// @param args The arguments to the proof rule.
    /// @return The skolem that witnesses the conclusion of rule r with the
    /// given arguments.
    pub fn mkSkolem(nm: &NodeManager, r: ProofRule, args: &[Node]) -> Node {
        let mut id = SkolemId::NONE;
        if r == ProofRule::EXISTS_STRING_LENGTH {
            id = SkolemId::WITNESS_STRING_LENGTH;
        }
        if id == SkolemId::NONE {
            return Node::null();
        }
        nm.getSkolemManager().mkSkolemFunction_cacheVals(id, args)
    }
}
