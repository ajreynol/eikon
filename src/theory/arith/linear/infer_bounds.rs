//! Port of src/theory/arith/linear/infer_bounds.{h,cpp}.
//!
//! The parameters of TheoryArithPrivate's entailment check: the algorithms
//! it tries, which are always the bound lookup and the row sum.
//!
//! Left out, as nothing reaches them (docs/cvc5-changes.md, "Code that
//! nothing reaches"): the simplex algorithm (`Simplex`, `SimplexParamKind`,
//! `mkSimplex`, `getSimplexRounds` and the constructor from a number of
//! rounds), which nothing makes; `ArithEntailmentCheckSideEffects`, whose
//! only object is a local of `entailmentCheck` that nothing reads, and
//! `InferBoundsResult`, which only its `getSimplexSideEffects` makes and
//! nothing calls; and `operator<<` for the algorithms, which nothing prints.

pub mod inferbounds {
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum Algorithms {
        None = 0,
        Lookup,
        RowSum,
    }

    #[derive(Clone, Copy, Debug)]
    pub struct InferBoundAlgorithm {
        d_alg: Algorithms,
    }

    impl InferBoundAlgorithm {
        /// eikon: cvc5 asserts that `a` is not the simplex algorithm,
        /// which is not ported.
        fn new_alg(a: Algorithms) -> InferBoundAlgorithm {
            InferBoundAlgorithm { d_alg: a }
        }

        pub fn new() -> InferBoundAlgorithm {
            InferBoundAlgorithm {
                d_alg: Algorithms::None,
            }
        }

        pub fn getAlgorithm(&self) -> Algorithms {
            self.d_alg
        }

        pub fn mkLookup() -> InferBoundAlgorithm {
            InferBoundAlgorithm::new_alg(Algorithms::Lookup)
        }

        pub fn mkRowSum() -> InferBoundAlgorithm {
            InferBoundAlgorithm::new_alg(Algorithms::RowSum)
        }
    }

    impl Default for InferBoundAlgorithm {
        fn default() -> Self {
            Self::new()
        }
    }
}

use inferbounds::InferBoundAlgorithm;

type VecInferBoundAlg = Vec<InferBoundAlgorithm>;

pub struct ArithEntailmentCheckParameters {
    d_algorithms: VecInferBoundAlg,
}

impl ArithEntailmentCheckParameters {
    pub fn new() -> ArithEntailmentCheckParameters {
        ArithEntailmentCheckParameters {
            d_algorithms: VecInferBoundAlg::new(),
        }
    }

    pub fn addLookupRowSumAlgorithms(&mut self) {
        self.addAlgorithm(&InferBoundAlgorithm::mkLookup());
        self.addAlgorithm(&InferBoundAlgorithm::mkRowSum());
    }

    pub fn addAlgorithm(&mut self, alg: &InferBoundAlgorithm) {
        self.d_algorithms.push(*alg);
    }

    /// `begin()` to `end()`.
    pub fn begin(&self) -> std::slice::Iter<'_, InferBoundAlgorithm> {
        self.d_algorithms.iter()
    }
}

impl Default for ArithEntailmentCheckParameters {
    fn default() -> Self {
        Self::new()
    }
}
