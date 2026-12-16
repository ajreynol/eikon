//! Port of src/smt/model_blocker.{h,cpp}.
//!
//! Utility for blocking models.
//!
//! eikon: the blockers are a `std::unordered_set` in cvc5, which is iterated
//! to build the blocking formula; eikon iterates its own hash set, so the
//! conjuncts of the blocker (and of the `block-model` output) may come in
//! another order (docs/porting.md, the recorded decision on hash tables).
//! Trace output is omitted, as in the safe build.

use std::collections::BTreeMap;
use std::rc::Rc;

use crate::base::ostream::endl;
use crate::expr::node::Node;
use crate::expr::node_algorithm as expr;
use crate::expr::non_closed_node_converter::NonClosedNodeConverter;
use crate::expr::subs::Subs;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_types::modes::BlockModelsMode;
use crate::options::base_options::OutputTag;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::theory::quantifiers::term_util::TermUtil;
use crate::theory::theory_model::TheoryModel;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, stream};

/// A utility for blocking the current model.
pub struct ModelBlocker {
    base: EnvObj,
}

impl ModelBlocker {
    pub fn new(e: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(e),
        }
    }

    /// get model blocker
    ///
    /// This returns a disjunction of literals ~L1 V ... V ~Ln with the
    /// following properties:
    /// (1) L1 ... Ln hold in the current model (given by argument m),
    /// (2) if mode is set to "literals", L1 ... Ln are literals that occur in
    /// assertions and propositionally entail all non-unit top-level
    /// assertions.
    /// (3) if mode is set to "values", L1 ... Ln are literals of the form x=c,
    /// where c is the value of x in the current model.
    /// (4) if exprToBlock is not empty, L1 ... Ln are literals of the form
    /// t=c, where c is the value of t in the current model. If exprToBlock is
    /// non-empty, then L1 ... Ln are t1=c1 ... tn=cn where exprToBlock is
    /// { t1 ... tn }; if exprToBlock is empty, then t1 ... tn are the free
    /// variables of assertions.
    ///
    /// We expect exprToBlock to be non-empty only if mode is
    /// BlockModelsMode::VALUES.
    ///
    /// For example, if our input is:
    ///    x > 0 ^ ( y < 0 V z < 0 V w < 0 )
    /// and m is { x -> 1, y -> 2, z -> -1, w -> -1 }, then this method may
    /// return ~(z < 0) or ~(w < 0) when set to mode "literals".
    ///
    /// Notice that we do not require that L1...Ln entail unit top-level
    /// assertions since these literals are trivially entailed to be true in
    /// all models of our input. In other words, we do not return
    /// ~(x < 0) V ~(w < 0) since the left disjunct is always false.
    pub fn getModelBlocker(
        &self,
        assertions: &[Node],
        m: &Rc<dyn TheoryModel>,
        mode: BlockModelsMode,
        exprToBlock: &[Node],
    ) -> Node {
        let nm = self.base.nodeManager();
        // convert to nodes
        let mut tlAsserts: Vec<Node> = assertions.to_vec();
        let mut nodesToBlock: Vec<Node> = exprToBlock.to_vec();
        // the list of literals that should be blocked
        let mut blockers: HashSet<Node> = HashSet::default();
        // a subset of the above vector that holds on top level
        let mut blockersTriv: HashSet<Node> = HashSet::default();
        if mode == BlockModelsMode::LITERALS {
            Assert!(nodesToBlock.is_empty());
            // optimization: filter out top-level unit assertions, as they
            // cannot contribute to model blocking.
            let mut counter = 0;
            let mut asserts: Vec<Node> = Vec::new();
            while counter < tlAsserts.len() {
                let cur = tlAsserts[counter].clone();
                counter += 1;
                let catom = if cur.getKind() == Kind::NOT {
                    Node::from(&cur[0])
                } else {
                    cur.clone()
                };
                let cpol = cur.getKind() != Kind::NOT;
                if catom.getKind() == Kind::NOT {
                    tlAsserts.push(Node::from(&catom[0]));
                } else if catom.getKind() == Kind::AND && cpol {
                    tlAsserts.extend(catom.begin().map(Node::from));
                } else if TermUtil::isBoolConnectiveTerm(&catom) {
                    asserts.push(cur);
                } else {
                    // otherwise store that the blocker is trivial
                    blockersTriv.insert(cur.clone());
                    blockers.insert(cur);
                }
            }
            let mut visited: HashSet<Node> = HashSet::default();
            let mut visit: Vec<Node> = Vec::new();
            visit.extend(asserts.iter().cloned());
            while let Some(cur) = visit.pop() {
                if visited.contains(&cur) {
                    continue;
                }
                visited.insert(cur.clone());
                let catom = if cur.getKind() == Kind::NOT {
                    Node::from(&cur[0])
                } else {
                    cur.clone()
                };
                let cpol = cur.getKind() != Kind::NOT;
                // compute the implicant
                // impl is a formula that implies cur that is also satisfied by m
                let mut r#impl = Node::null();
                if catom.getKind() == Kind::NOT {
                    // double negation
                    r#impl = Node::from(&catom[0]);
                } else if catom.getKind() == Kind::OR || catom.getKind() == Kind::AND {
                    // if disjunctive
                    if (catom.getKind() == Kind::OR) == cpol {
                        // take the first literal that is satisfied
                        for n in catom.begin() {
                            // rewrite, this ensures that e.g. the propositional
                            // value of quantified formulas can be queried
                            let nr = self.base.rewrite(n);
                            let vn = m.getValue(&nr);
                            if vn.isConst() && *vn.getConst::<bool>() == cpol {
                                r#impl = if cpol { nr } else { nr.negate() };
                                break;
                            }
                        }
                        if r#impl.isNull() {
                            // unknown value, take self
                            blockers.insert(cur.clone());
                        }
                    } else if catom.getKind() == Kind::OR {
                        // one step NNF
                        let children: Vec<Node> = catom.begin().map(|cn| cn.negate()).collect();
                        r#impl = nm.mkNode(Kind::AND, &children);
                    } else {
                        // otherwise a positive AND, recurse on this below
                        r#impl = cur.clone();
                    }
                } else if catom.getKind() == Kind::ITE {
                    let vcond = m.getValue(&catom[0]);
                    if vcond.isConst() {
                        let mut cond = Node::from(&catom[0]);
                        let branch;
                        if *vcond.getConst::<bool>() {
                            branch = Node::from(&catom[1]);
                        } else {
                            cond = cond.negate();
                            branch = Node::from(&catom[2]);
                        }
                        r#impl = nm.mkNode(
                            Kind::AND,
                            (
                                &cond,
                                &if cpol {
                                    branch.clone()
                                } else {
                                    branch.negate()
                                },
                            ),
                        );
                    } else {
                        // unknown value, take self
                        blockers.insert(cur.clone());
                    }
                } else if (catom.getKind() == Kind::EQUAL && catom[0].getType(None).isBoolean())
                    || catom.getKind() == Kind::XOR
                {
                    // based on how the children evaluate in the model
                    let mut children: Vec<Node> = Vec::new();
                    let mut success = true;
                    for cn in catom.begin() {
                        let vn = m.getValue(cn);
                        if !vn.isConst() {
                            success = false;
                            break;
                        }
                        children.push(if *vn.getConst::<bool>() {
                            Node::from(cn)
                        } else {
                            cn.negate()
                        });
                    }
                    if success {
                        r#impl = nm.mkNode(Kind::AND, &children);
                    } else {
                        // unknown value, take self
                        blockers.insert(cur.clone());
                    }
                } else {
                    // literals justified by themselves
                    blockers.insert(cur.clone());
                }
                if !r#impl.isNull() {
                    if r#impl.getKind() == Kind::AND {
                        visit.extend(r#impl.begin().map(Node::from));
                    } else {
                        visit.push(r#impl);
                    }
                }
            }
        } else {
            Assert!(mode == BlockModelsMode::VALUES);
            // if specific terms were not specified, block all variables of
            // the model
            if nodesToBlock.is_empty() {
                let mut symbols: HashSet<Node> = HashSet::default();
                for n in &tlAsserts {
                    expr::getSymbols(n, &mut symbols);
                }
                for s in &symbols {
                    if !s.getType(None).isFirstClass() {
                        // ignore e.g. constructors
                        continue;
                    }
                    // eikon: cvc5 ignores functions only if the logic is not
                    // higher-order, which it never is in safe mode
                    if s.getType(None).getKind() == Kind::FUNCTION_TYPE {
                        // ignore functions if not higher-order
                        continue;
                    }
                    nodesToBlock.push(s.clone());
                }
            }
            // otherwise, block all terms that were specified in get-value
            let mut allEnum: BTreeMap<TypeNode, Vec<Node>> = BTreeMap::new();
            let mut nonClosedType: HashSet<TypeNode> = HashSet::default();
            let mut nonClosedValue: HashMap<Node, Node> = HashMap::default();
            for n in &nodesToBlock {
                let v = m.getValue(n);
                let tn = n.getType(None);
                allEnum.entry(tn.clone()).or_default().push(n.clone());
                if NonClosedNodeConverter::isClosed(&self.base.env(), &v) {
                    // if its value is closed, then we can block its value
                    let a = n.eqNode(&v);
                    blockers.insert(a);
                } else {
                    // otherwise we will block (dis)equality with other
                    // variables of its type below
                    nonClosedValue.insert(n.clone(), v);
                    // remember this type has at least one non-closed value
                    nonClosedType.insert(tn);
                }
            }
            for tn in &nonClosedType {
                let enums = &allEnum[tn];
                let nenum = enums.len();
                for i in 0..nenum {
                    let Some(vi) = nonClosedValue.get(&enums[i]) else {
                        // closed value, already blocked its value above
                        continue;
                    };
                    // Given x that has a non-closed value, the following loop
                    // adds blockers of the form x != y or x = y, depending on
                    // whether y has the same value as x in the current model,
                    // for all other variables y of the same type as x. We do
                    // this even if y has a closed value in the model.
                    for j in 0..nenum {
                        if i == j {
                            continue;
                        }
                        let mut vj = &enums[j];
                        if let Some(v) = nonClosedValue.get(&enums[j]) {
                            if j < i {
                                // already processed reverse
                                continue;
                            }
                            vj = v;
                        }
                        // ...otherwise, we are comparing a non-closed and closed
                        // value, we assume these are disequal and leave vj
                        // unchanged.
                        let mut eq = enums[i].eqNode(&enums[j]);
                        if vi != vj {
                            eq = eq.notNode();
                        }
                        blockers.insert(eq);
                    }
                }
            }
        }
        // minimize, if in literals mode
        let minBlocker = mode == BlockModelsMode::LITERALS;
        if minBlocker {
            let s = Subs::default();
            let mut possible: Vec<Node> = Vec::new();
            let bvec: Vec<Node> = blockers.drain().collect();
            for a in &bvec {
                if a.getKind() == Kind::EQUAL {
                    // if it is an equality between a variable, turn into a
                    // substitution, which will help prune below.
                    let r#as = s.apply(a);
                    for i in 0..2 {
                        if r#as[i].isVar() && !expr::hasSubterm(&r#as[1 - i], &r#as[i], None) {
                            s.add(&Node::from(&r#as[i]), Some(&Node::from(&r#as[1 - i])));
                            // this equality is definitely relevant
                            blockers.insert(a.clone());
                        }
                    }
                }
                // otherwise, it may be relevant below
                possible.push(a.clone());
            }
            // do not add blockers that are implied by the substitution
            for a in &possible {
                let r#as = self.base.rewrite(&s.apply(a));
                if r#as.isConst() {
                    continue;
                }
                blockers.insert(a.clone());
            }
        }
        if self.base.isOutputOn(OutputTag::BLOCK_MODEL) {
            let bvec: Vec<Node> = blockers.iter().cloned().collect();
            let bu = nm.mkAnd(&bvec);
            let out = self.base.output(OutputTag::BLOCK_MODEL);
            let out = &mut *out.borrow_mut();
            stream!(out, "(block-model ", &bu, ")", endl);
        }
        // go back and erase the trivial blockers
        for bt in &blockersTriv {
            blockers.remove(bt);
        }
        let bvec: Vec<Node> = blockers.into_iter().collect();
        nm.mkAnd(&bvec).notNode()
    }
}
