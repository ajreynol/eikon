//! Structured Pathos adapter for the Boolean refutation smoke test.
//! The supported fragment is constants, Boolean symbols and negation, with
//! ASSUME, NOT_NOT_ELIM and CONTRA proof steps.

use std::collections::HashMap;
use std::fmt::Write;
use std::rc::Rc;

use eikon::proof::proof_node::{Pf, ProofNodeKey};
use eikon::smt::assertions::Assertions;
use eikon::{Kind, Node, ProofRule};
use pathos_compiled_checker::{CheckError, Integer, Limits, Lit, Store, Term, Verdict};

#[derive(Debug, PartialEq, Eq)]
pub enum RefutationError {
    InvalidProof(&'static str),
    MissingAssumption(Node),
    UnsupportedTerm(Kind),
    UnsupportedRule(ProofRule),
    Checker(CheckError),
    Rejected(Verdict),
}

impl From<CheckError> for RefutationError {
    fn from(error: CheckError) -> Self {
        Self::Checker(error)
    }
}

type Result<T> = std::result::Result<T, RefutationError>;

#[derive(Clone)]
struct Formula {
    term: Term,
    text: String,
}

struct Adapter {
    store: Store,
    formulas: HashMap<Node, Formula>,
    declarations: String,
    proof_text: String,
    commands: Vec<Term>,
    next_symbol: usize,
    state_len: usize,
}

/// Check that the proof refutes the active assertions. Return its CPC text
/// only when Pathos accepts the structured commands.
pub fn check_refutation(active: &Assertions, proof: &Pf) -> Result<String> {
    let conclusion = proof.getResult();
    if conclusion.getKind() != Kind::CONST_BOOLEAN || *conclusion.getConst::<bool>() {
        return Err(RefutationError::InvalidProof(
            "refutation must conclude false",
        ));
    }

    let mut adapter = Adapter {
        store: Store::new(Limits::default()),
        formulas: HashMap::new(),
        declarations: String::new(),
        proof_text: String::new(),
        commands: Vec::new(),
        next_symbol: 0,
        state_len: 0,
    };
    let mut positions = HashMap::new();
    let mut assumptions = Vec::new();
    for assertion in active.getAssertionList().begin() {
        let encoded = adapter.formula(&assertion)?;
        let position = assumptions.len();
        positions.insert(assertion.clone(), position);
        assumptions.push(encoded.term);
        writeln!(adapter.proof_text, "(assume h{position} {})", encoded.text).unwrap();
    }
    adapter.state_len = assumptions.len();
    adapter.add_proof(proof, &positions)?;

    // Pathos indexes its state back from the last assumption or step.
    assumptions.reverse();
    let assumptions = list(
        &mut adapter.store,
        "$emb_al.nil",
        "$emb_al.cons",
        &assumptions,
    )?;
    let commands = list(
        &mut adapter.store,
        "$emb_cmdl.nil",
        "$emb_cmdl.cons",
        &adapter.commands,
    )?;
    match adapter.store.check_proof(assumptions, commands)? {
        Verdict::Correct => Ok(adapter.declarations + &adapter.proof_text),
        rejected => Err(RefutationError::Rejected(rejected)),
    }
}

impl Adapter {
    fn formula(&mut self, n: &Node) -> Result<Formula> {
        let mut curr = n.clone();
        let mut negations = Vec::new();
        while curr.getKind() == Kind::NOT && !self.formulas.contains_key(&curr) {
            if curr.getNumChildren() != 1 {
                return Err(RefutationError::UnsupportedTerm(Kind::NOT));
            }
            let child = Node::from(&curr[0]);
            negations.push(curr);
            curr = child;
        }
        let mut formula = match self.formulas.get(&curr) {
            Some(cached) => cached.clone(),
            None => {
                let form = match curr.getKind() {
                    Kind::CONST_BOOLEAN => {
                        let value = *curr.getConst::<bool>();
                        Formula {
                            term: self.store.boolean(value)?,
                            text: value.to_string(),
                        }
                    }
                    Kind::VARIABLE | Kind::DUMMY_SKOLEM if curr.getType(None).isBoolean() => {
                        self.next_symbol += 1;
                        let name = format!("v{}", self.next_symbol);
                        let id = self
                            .store
                            .raw(Lit::Numeral(Integer::from(self.next_symbol)))?;
                        let sort = self.store.named("$emb_Bool", &[])?;
                        let term = self.store.named("$emb_UConst", &[id, sort])?;
                        writeln!(self.declarations, "(declare-const {name} Bool)").unwrap();
                        Formula { term, text: name }
                    }
                    kind => return Err(RefutationError::UnsupportedTerm(kind)),
                };
                self.formulas.insert(curr, form.clone());
                form
            }
        };
        for negation in negations.into_iter().rev() {
            let not = self.store.named("not", &[])?;
            formula = Formula {
                term: self.store.apply(not, formula.term)?,
                text: format!("(not {})", formula.text),
            };
            self.formulas.insert(negation, formula.clone());
        }
        Ok(formula)
    }

    fn add_proof(&mut self, proof: &Pf, active: &HashMap<Node, usize>) -> Result<()> {
        let mut positions: HashMap<ProofNodeKey, Option<usize>> = HashMap::new();
        let mut visit = vec![(proof.clone(), false)];
        while let Some((step, finish)) = visit.pop() {
            let key = Rc::as_ptr(&step);
            let children = step.getChildren();
            let args = step.getArguments();
            let conclusion = step.getResult();
            if !finish {
                match positions.get(&key) {
                    Some(Some(_)) => continue,
                    Some(None) => {
                        return Err(RefutationError::InvalidProof("proof contains a cycle"));
                    }
                    None => {}
                }
                if step.getRule() == ProofRule::ASSUME {
                    if !children.is_empty() || args.as_slice() != std::slice::from_ref(&conclusion)
                    {
                        return Err(RefutationError::InvalidProof("invalid ASSUME step"));
                    }
                    let Some(&position) = active.get(&conclusion) else {
                        return Err(RefutationError::MissingAssumption(conclusion));
                    };
                    positions.insert(key, Some(position));
                    continue;
                }
                positions.insert(key, None);
                visit.push((step, true));
                visit.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let rule = match (step.getRule(), children.len(), args.as_slice()) {
                (ProofRule::NOT_NOT_ELIM, 1, []) => "not_not_elim",
                (ProofRule::CONTRA, 2, []) => "contra",
                (ProofRule::NOT_NOT_ELIM | ProofRule::CONTRA, _, _) => {
                    return Err(RefutationError::InvalidProof("wrong proof step arity"));
                }
                (rule, _, _) => return Err(RefutationError::UnsupportedRule(rule)),
            };
            let rule_term = self.store.named(&format!("$emb_r.{rule}"), &[])?;
            let arg_list = self.store.named("$emb_al.nil", &[])?;
            let mut indices = Vec::new();
            let mut premises = Vec::new();
            for child in children {
                let position = positions[&Rc::as_ptr(&child)].expect("children were processed");
                let index = Integer::from(self.state_len - position - 1);
                indices.push(self.store.raw(Lit::Numeral(index))?);
                premises.push(format!("h{position}"));
            }
            let indices = list(&mut self.store, "$emb_indl.nil", "$emb_indl.cons", &indices)?;
            self.commands.push(
                self.store
                    .named("$emb_cmd.step", &[rule_term, arg_list, indices])?,
            );
            let conclusion = self.formula(&conclusion)?;
            self.commands.push(
                self.store
                    .named("$emb_cmd.check_proven", &[conclusion.term])?,
            );
            writeln!(
                self.proof_text,
                "(step h{} {} :rule {rule} :premises ({}))",
                self.state_len,
                conclusion.text,
                premises.join(" "),
            )
            .unwrap();
            positions.insert(key, Some(self.state_len));
            self.state_len += 1;
        }
        Ok(())
    }
}

fn list(store: &mut Store, nil: &str, cons: &str, items: &[Term]) -> Result<Term> {
    let mut result = store.named(nil, &[])?;
    for &item in items.iter().rev() {
        result = store.named(cons, &[item, result])?;
    }
    Ok(result)
}
