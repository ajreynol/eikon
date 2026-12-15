//! Port of src/theory/arith/nl/ext_theory_callback.{h,cpp}: the callback
//! of the nonlinear extension's ExtTheory.
//!
//! The callback holds the equality engine by `Weak` (cvc5's
//! `eq::EqualityEngine*`; docs/porting.md, "Ownership"). Left out: the tests
//! for transcendental, IAND and PIAND kinds, which eikon does not have
//! (theory/arith/nl/mod.rs); POW2 is kept, as the kind exists, though it
//! never reaches the extension.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::theory::arith::arith_utilities::isZero;
use crate::theory::ext_theory::{ExtReducedId, ExtTheoryCallback};
use crate::theory::uf::equality_engine::EqualityEngine;
use crate::{Kind, Node};

pub struct NlExtTheoryCallback {
    /// The underlying equality engine.
    d_ee: Weak<EqualityEngine>,
}

impl NlExtTheoryCallback {
    pub fn new(ee: &Rc<EqualityEngine>) -> Self {
        Self {
            d_ee: Rc::downgrade(ee),
        }
    }
}

impl ExtTheoryCallback for NlExtTheoryCallback {
    /// Gets the current substitution, which maps v in vars to a constant c
    /// if there is a constant in its equivalence class, or to v itself
    /// otherwise. In this case, it adds (= v c) as the explanation for the
    /// substitution of v. Returns true if the substitution is non-trivial.
    fn getCurrentSubstitution(
        &self,
        _effort: i32,
        vars: &[Node],
        subs: &mut Vec<Node>,
        exp: &mut BTreeMap<Node, Vec<Node>>,
    ) -> bool {
        let ee = self.d_ee.get();
        // get the constant equivalence classes
        let mut retVal = false;
        for n in vars {
            if ee.hasTerm(n) {
                let nr = Node::from(&ee.getRepresentative(n));
                if nr.isConst() {
                    subs.push(nr.clone());
                    exp.entry(n.clone()).or_default().push(n.eqNode(&nr));
                    retVal = true;
                } else {
                    subs.push(n.clone());
                }
            } else {
                subs.push(n.clone());
            }
        }
        // return true if the substitution is non-trivial
        retVal
    }

    /// Check whether the extended function `on` which can be simplified to
    /// `n` should be considered "reduced". Terms that are considered reduced
    /// are guaranteed to have the correct value in models and thus can be
    /// ignored if necessary by the theory solver. For example, if (= x 0) and
    /// (= (* x y) 0), then (* x y) may be considered reduced. The motivation
    /// is to minimize the number of terms that the non-linear solver must
    /// consider.
    ///
    /// This method returns true if
    /// (1) the extended term on is not a transcendental function,
    /// (2) the top symobl of n does not belong to non-linear arithmetic.
    ///
    /// For example,
    /// if on, n = (* x y), (* 5 y), we return true
    /// if on, n = (* x y), 6, we return true
    /// if on, n = (* x y z), (* y z), we return false
    fn isExtfReduced(
        &self,
        _effort: i32,
        n: &Node,
        on: &Node,
        exp: &mut Vec<Node>,
        id: &mut ExtReducedId,
    ) -> bool {
        if !isZero(n) {
            let k = n.getKind();
            if k != Kind::NONLINEAR_MULT && k != Kind::POW2 {
                // we consider an extended function to be reduced if it
                // simplifies to something that is not a non-linear term. For
                // example, if we know that (= x 5), then (NONLINEAR_MULT x y)
                // can be simplified to (MULT 5 y). We may consider
                // (NONLINEAR_MULT x y) to be reduced.
                *id = ExtReducedId::ARITH_SR_LINEAR;
                return true;
            }
            return false;
        }
        // As an optimization, we minimize the explanation for why a term can
        // be simplified to zero, for example, if (= x 0) ^ (= y 5) => (= (* x
        // y) 0), we minimize the explanation to (= x 0) => (= (* x y) 0).
        *id = ExtReducedId::ARITH_SR_ZERO;
        if on.getKind() == Kind::NONLINEAR_MULT {
            // minimize explanation if a substitution+rewrite results in zero
            let vars: BTreeSet<Node> = on.begin().map(Node::from).collect();
            for i in 0..exp.len() {
                let mut eqs: Vec<Node> = Vec::new();
                if exp[i].getKind() == Kind::EQUAL && exp[i][0].getType(None).isRealOrInt() {
                    eqs.push(exp[i].clone());
                } else if exp[i].getKind() == Kind::AND {
                    for ec in exp[i].begin().map(Node::from) {
                        if ec.getKind() == Kind::EQUAL && ec[0].getType(None).isRealOrInt() {
                            eqs.push(ec);
                        }
                    }
                }
                for eq in &eqs {
                    for r in 0..2 {
                        if isZero(&Node::from(&eq[r])) && vars.contains(&eq[1 - r]) {
                            let eq = eq.clone();
                            exp.clear();
                            exp.push(eq);
                            return true;
                        }
                    }
                }
            }
        }
        true
    }
}
