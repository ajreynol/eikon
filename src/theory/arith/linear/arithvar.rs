//! Port of src/theory/arith/linear/arithvar.{h,cpp}.

use std::collections::BTreeSet;

use crate::util::index::Index;
use crate::util::rational::Rational;

pub type ArithVar = Index;
pub const ARITHVAR_SENTINEL: ArithVar = ArithVar::MAX;

pub type ArithVarVec = Vec<ArithVar>;
pub type ArithRatPair = (ArithVar, Rational);
pub type ArithRatPairVec = Vec<ArithRatPair>;

pub fn debugIsASet(variables: &[ArithVar]) -> bool {
    let asSet: BTreeSet<&ArithVar> = variables.iter().collect();
    asSet.len() == variables.len()
}
