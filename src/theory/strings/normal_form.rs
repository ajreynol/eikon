//! Port of src/theory/strings/normal_form.{h,cpp}.
//!
//! Normal form datastructure for the theory of strings.

use std::collections::BTreeMap;

use crate::expr::node::Node;
use crate::theory::strings::theory_strings_utils::utils;
use crate::theory::strings::word::Word;
use crate::{Assert, Kind};

/// normal forms
///
/// Stores information regarding the "normal form" of terms t in the current
/// context. Normal forms can be associated with terms, or with string
/// equivalence classes. For the latter, the normal form of an equivalence
/// class exists if exactly one unique normal form is associated to a subset of
/// its terms.
///
/// In the following we use example where assertions are:
///   { x = y, y = z, y = u ++ v, u = u1 ++ u2 }
/// and equivalence class [x] = { x, y, z, u ++ v }, whose normal form is
///   (u1, u2, v)
#[derive(Clone, Default)]
pub struct NormalForm {
    /// The "base" of the normal form. This is some term in the equivalence
    /// class of t that the normal form is based on. This is an arbitrary term
    /// which is used as the reference point for explanations. In the above
    /// running example, let us assume the base of [x] is y.
    pub d_base: Node,
    /// the normal form, (u1, u2, v), in the above example
    pub d_nf: Vec<Node>,
    /// is the normal form d_nf stored in reverse order?
    pub d_isRev: bool,
    /// The explanation for the normal form, this is a set of literals such
    /// that
    ///   d_exp => d_base = d_nf
    /// In the above example, this is the set of equalities
    ///   { y = u ++ v, u = u1 ++ u2 }
    /// If u ++ v was chosen as the base, then the first literal could be
    /// omitted.
    pub d_exp: Vec<Node>,
    /// Map from literals in the vector d_exp to integers indicating indices in
    /// d_nf for which that literal L is relevant for explaining d_base = d_nf.
    ///
    /// In particular:
    /// - false maps to an (ideally maximal) index relative to the start of
    ///   d_nf such that L is required for explaining why d_base has a prefix
    ///   that includes the term at that index,
    /// - true maps to an (ideally maximal) index relative to the end of d_nf
    ///   such that L is required for explaining why d_base has a suffix that
    ///   includes the term at that index.
    ///
    /// We call these the forward and backwards dependency indices.
    ///
    /// In the above example:
    ///   y = u ++ v   : false -> 0, true -> 0
    ///   u = u1 ++ u2 : false -> 0, true -> 1
    /// When explaining y = u1 ++ u2 ++ v, the equality y = u ++ v is required
    /// for explaining any prefix/suffix of y and its normal form. More
    /// interestingly, the equality u = u1 ++ u2 is not required for explaining
    /// that v is a suffix of y, since its reverse index in this map is 1,
    /// indicating that "u2" is the first position in u1 ++ u2 ++ v that it is
    /// required for explaining.
    ///
    /// This information is used to minimize explanations when conflicts
    /// arise, thereby strengthening conflict clauses and lemmas.
    ///
    /// For example, say u ++ v = y = x = u ++ w and w and v are distinct
    /// constants, using this dependency information, we could construct a
    /// conflict:
    ///   x = y ^ y = u ++ v ^ x = u ++ w
    /// that does not include u = u1 ++ u2, because the conflict only pertains
    /// to the last position in the normal form of y.
    pub d_expDep: BTreeMap<Node, BTreeMap<bool, u32>>,
}

impl NormalForm {
    pub fn new() -> Self {
        Self::default()
    }

    /// initialize
    ///
    /// Initialize the normal form with base node base. If base is not the
    /// empty string, then d_nf is set to the singleton list containing base,
    /// otherwise d_nf is empty.
    pub fn init(&mut self, base: &Node) {
        Assert!(base.getType(None).isStringLike());
        Assert!(base.getKind() != Kind::STRING_CONCAT);
        self.d_base = base.clone();
        self.d_nf.clear();
        self.d_isRev = false;
        self.d_exp.clear();
        self.d_expDep.clear();

        // add to normal form
        if !base.isConst() || Word::getLength(base) > 0 {
            self.d_nf.push(base.clone());
        }
    }

    /// reverse the content of normal form d_nf
    ///
    /// This operation is done in contexts where the normal form is being
    /// scanned in reverse order.
    pub fn reverse(&mut self) {
        self.d_nf.reverse();
        self.d_isRev = !self.d_isRev;
    }

    /// split constant
    ///
    /// Splits the constant in d_nf at index to constants c1 and c2.
    ///
    /// Notice this function depends on whether the normal form has been
    /// reversed d_isRev, as this impacts how the dependency indices are
    /// updated.
    pub fn splitConstant(&mut self, index: u32, c1: &Node, c2: &Node) {
        let index_u = index as usize;
        Assert!(
            Word::mkWordFlatten(&[
                if self.d_isRev { c2.clone() } else { c1.clone() },
                if self.d_isRev { c1.clone() } else { c2.clone() },
            ]) == self.d_nf[index_u]
        );
        self.d_nf.insert(index_u + 1, c2.clone());
        self.d_nf[index_u] = c1.clone();
        // update the dependency indices
        // notice this is not critical for soundness: not doing the below
        // incrementing will only lead to overapproximating when antecedants
        // are required in explanations
        let nfSize = self.d_nf.len();
        let isRev = self.d_isRev;
        for deps in self.d_expDep.values_mut() {
            for (pepFirst, pepSecond) in deps.iter_mut() {
                // See if this can be incremented: it can if this literal is
                // not relevant to the current index, and hence it is not
                // relevant for both c1 and c2.
                Assert!(*pepSecond as usize <= nfSize);
                // as in cvc5, the difference is unsigned, so it wraps around
                // when the index is the size of the normal form
                let increment = if *pepFirst == isRev {
                    *pepSecond > index
                } else {
                    (nfSize - 1).wrapping_sub(*pepSecond as usize) < index_u
                };
                if increment {
                    *pepSecond += 1;
                }
            }
        }
    }

    /// add to explanation
    ///
    /// This adds exp to the explanation vector d_exp with new forward and
    /// backwards dependency indices new_val and new_rev_val.
    ///
    /// If exp already has dependencies, we update the forward dependency
    /// index to the minimum of the previous value and the new value, and
    /// similarly update the backwards dependency index to the maximum.
    pub fn addToExplanation(&mut self, exp: &Node, new_val: u32, new_rev_val: u32) {
        Assert!(!exp.isConst());
        if !self.d_exp.contains(exp) {
            self.d_exp.push(exp.clone());
        }
        for k in 0..2 {
            let val = if k == 0 { new_val } else { new_rev_val };
            let deps = self.d_expDep.entry(exp.clone()).or_default();
            match deps.get(&(k == 1)) {
                None => {
                    deps.insert(k == 1, val);
                }
                Some(&prev) => {
                    // if we already have a dependency (in the case of
                    // non-linear string equalities), it is min/max
                    let cmp = val > prev;
                    if cmp == (k == 1) {
                        deps.insert(k == 1, val);
                    }
                }
            }
        }
    }

    /// get explanation
    ///
    /// This gets the explanation for the prefix (resp. suffix) of the normal
    /// form up to index when d_isRev is false (resp. true). In particular;
    ///
    /// If index is -1, then this method adds all literals in d_exp to
    /// curr_exp.
    ///
    /// If index>=0, this method adds all literals in d_exp to curr_exp whose
    /// forward (resp. backwards) dependency index is less than index
    /// when isRev is false (resp. true).
    pub fn getExplanation(&mut self, index: i32, curr_exp: &mut Vec<Node>) {
        if index == -1 {
            curr_exp.extend(self.d_exp.iter().cloned());
            return;
        }
        for exp in &self.d_exp {
            let dep = *self
                .d_expDep
                .entry(exp.clone())
                .or_default()
                .entry(self.d_isRev)
                .or_default() as i32;
            if dep <= index {
                curr_exp.push(exp.clone());
            }
        }
    }

    /// Collects the constant string starting at a given index, i.e.
    /// concatenates all the consecutive constant strings. If the normal form
    /// is reverse order, this function searches backwards but the result will
    /// be in the original order.
    ///
    /// @param index The index to start at, updated to point to the first
    ///              non-constant component of the normal form or set equal to
    ///              the size of the normal form if the remainder is all
    ///              constants
    /// @return The combined string constants
    pub fn collectConstantStringAt(&self, index: &mut usize) -> Node {
        let mut c: Vec<Node> = Vec::new();
        while self.d_nf.len() > *index && self.d_nf[*index].isConst() {
            c.push(self.d_nf[*index].clone());
            *index += 1;
        }
        if !c.is_empty() {
            if self.d_isRev {
                c.reverse();
            }
            return utils::mkConcat(&c, &c[0].getType(None));
        }
        Node::null()
    }

    /// get explanation for prefix equality
    ///
    /// This adds to curr_exp the reason why the prefix of nfi up to index
    /// index_i is equivalent to the prefix of nfj up to index_j. The values of
    /// nfi.d_isRev and nfj.d_isRev affect how dependency indices are updated
    /// during this call.
    pub fn getExplanationForPrefixEq(
        nfi: &mut NormalForm,
        nfj: &mut NormalForm,
        index_i: i32,
        index_j: i32,
        curr_exp: &mut Vec<Node>,
    ) {
        Assert!(nfi.d_isRev == nfj.d_isRev);
        // get explanations
        nfi.getExplanation(index_i, curr_exp);
        nfj.getExplanation(index_j, curr_exp);
        // add explanation for why they are equal
        let eq = nfi.d_base.eqNode(&nfj.d_base);
        curr_exp.push(eq);
    }
}
