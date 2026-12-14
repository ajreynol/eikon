//! Port of src/theory/uf/lambda_lift.{h,cpp}: only the static `isLambda`.
//!
//! The rest of LambdaLift lifts lambdas for the higher-order extension, which
//! only higher-order logic reaches, and eikon's LogicInfo rejects it
//! (docs/porting.md, "Logic-name spellings"). TheoryUF constructs one in cvc5
//! only to hand it to that extension; eikon's does not.

use crate::expr::kind::Kind;
use crate::expr::node::TNode;

pub struct LambdaLift;

impl LambdaLift {
    /// Is n a lambda, or a function array constant? Note that the skolem of a
    /// lifted lambda is not a lambda: it is an ordinary function, whose meaning
    /// is given by the lemma that defines it.
    pub fn isLambda(n: &TNode) -> bool {
        let k = n.getKind();
        k == Kind::LAMBDA || k == Kind::FUNCTION_ARRAY_CONST
    }
}
