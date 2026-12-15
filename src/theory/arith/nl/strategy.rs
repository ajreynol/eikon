//! Port of src/theory/arith/nl/strategy.{h,cpp}: the strategy of the
//! nonlinear extension.
//!
//! `InferStep` is numbered without the steps of what safe mode leaves out
//! (docs/porting.md, "Safe mode decides the scope"): the coverings, ICP,
//! transcendental, IAND, PIAND and POW2 solvers (theory/arith/nl/mod.rs),
//! and `NL_SPLIT_ZERO`, which only the expert `--nl-ext-split-zero` adds.
//! Each of the solvers' steps does nothing when there are no terms of its
//! kinds, so leaving them out keeps the steps that remain, and the effect of
//! every `BREAK`. With them goes `initializeStrategy`'s test of
//! `--nl-ext-rbound` (expert), and `--nl-cov` (off in safe mode) which
//! `--nl-cov-force` would override. Also left out: `NL_RESOLUTION_BOUNDS`,
//! which nothing adds, and `Interleaving::resetCounter`, which nothing calls
//! (docs/cvc5-changes.md, "Code that nothing reaches"); the printing of
//! steps, which only tracing uses.
//!
//! A `StepGenerator` holds a copy of its sequence, where cvc5's holds a
//! reference into the interleaving, so that no borrow of the strategy is
//! held while the steps run (docs/porting.md, "Ownership").

use crate::options::NlExtMode;
use crate::options::options::Options;
use crate::{Assert, DebugUnhandled};

/// The possible inference steps for the nonlinear extension
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum InferStep {
    /// Placeholder specifying no inference step
    NONE,
    /// Break if any lemma is pending
    BREAK,
    /// Flush waiting lemmas to be pending
    FLUSH_WAITING_LEMMAS,
    /// Initialize the NL solver
    NL_INIT,
    /// Nl factoring lemmas
    NL_FACTORING,
    /// Nl monomial equality propagation by flattening
    NL_FLATTEN_MON,
    /// Nl lemmas for monomial bound inference
    NL_MONOMIAL_INFER_BOUNDS,
    /// Nl lemmas for monomial magnitudes (class 0)
    NL_MONOMIAL_MAGNITUDE0,
    /// Nl lemmas for monomial magnitudes (class 1)
    NL_MONOMIAL_MAGNITUDE1,
    /// Nl lemmas for monomial magnitudes (class 2)
    NL_MONOMIAL_MAGNITUDE2,
    /// Nl lemmas for monomial signs
    NL_MONOMIAL_SIGN,
    /// Nl tangent plane lemmas
    NL_TANGENT_PLANES,
    /// Nl tangent plane lemmas as waiting lemmas
    NL_TANGENT_PLANES_WAITING,
    /// The inference step is unknown
    UNKNOWN,
}

/// A sequence of steps
pub type StepSequence = Vec<InferStep>;

/// Represents a single branch in an interleaving
struct Branch {
    d_steps: StepSequence,
    d_interleavingConstant: usize,
}

/// Stores an interleaving of multiple StepSequences.
///
/// Every Branch of the interleaving holds a StepSequence s_i and a constant
/// c_i. Once initialized, the interleaving may be asked repeatedly for a
/// StepSequence. Repeated calls cycle through the branches, but will return
/// every branch repeatedly as specified by its constant.
///
/// Let for example [(s_1, 1), (s_2, 2), (s_3, 1)], then the sequence
/// returned by get() would be: s_1, s_2, s_2, s_3, s_1, s_2, s_2, s_3, ...
#[derive(Default)]
pub struct Interleaving {
    /// The current counter of get() calls
    d_counter: usize,
    /// The overall size of interleaving (considering constants)
    d_size: usize,
    /// The branches
    d_branches: Vec<Branch>,
}

impl Interleaving {
    /// Add a new branch to this interleaving
    pub fn add(&mut self, ss: &StepSequence, constant: Option<usize>) {
        let constant = constant.unwrap_or(1);
        self.d_branches.push(Branch {
            d_steps: ss.clone(),
            d_interleavingConstant: constant,
        });
        self.d_size += constant;
    }

    /// Retrieve the next branch
    pub fn get(&mut self) -> &StepSequence {
        Assert!(
            !self.d_branches.is_empty(),
            "Can not get next sequence from an empty interleaving."
        );
        let mut cnt = self.d_counter;
        // Increase the counter
        self.d_counter = (self.d_counter + 1) % self.d_size;
        for branch in &self.d_branches {
            if cnt < branch.d_interleavingConstant {
                // This is the current branch
                return &branch.d_steps;
            }
            cnt -= branch.d_interleavingConstant;
        }
        DebugUnhandled!("Something went wrong.");
        &self.d_branches[0].d_steps
    }

    /// Check whether this interleaving is empty
    pub fn empty(&self) -> bool {
        self.d_branches.is_empty()
    }
}

/// A small wrapper around a StepSequence.
///
/// This class makes handling a StepSequence slightly more convenient.
/// Also, it may help wrapping a more flexible strategy implementation in the
/// future.
pub struct StepGenerator {
    /// The StepSequence to process
    d_steps: StepSequence,
    /// The next step
    d_next: usize,
}

impl StepGenerator {
    pub fn new(ss: &StepSequence) -> Self {
        Self {
            d_steps: ss.clone(),
            d_next: 0,
        }
    }

    /// Check if there is another step
    pub fn hasNext(&self) -> bool {
        self.d_next < self.d_steps.len()
    }

    /// Get the next step
    pub fn next(&mut self) -> InferStep {
        let s = self.d_steps[self.d_next];
        self.d_next += 1;
        s
    }
}

/// A strategy for the nonlinear extension
///
/// A strategy consists of multiple step sequences that are interleaved for
/// every Theory::Effort. The initialization creates the strategy. Calling
/// getStrategy() yields a StepGenerator that produces a sequence of
/// InferSteps.
#[derive(Default)]
pub struct Strategy {
    /// The interleaving for this strategy
    d_interleaving: Interleaving,
}

impl Strategy {
    /// Is this strategy initialized?
    pub fn isStrategyInit(&self) -> bool {
        !self.d_interleaving.empty()
    }

    /// Initialize this strategy
    pub fn initializeStrategy(&mut self, options: &Options) {
        let arith = options.arith();
        let mut one: StepSequence = Vec::new();
        if arith.nlExt == NlExtMode::FULL || arith.nlExt == NlExtMode::LIGHT {
            one.extend([InferStep::NL_INIT, InferStep::BREAK]);
        }
        if arith.nlExt == NlExtMode::FULL || arith.nlExt == NlExtMode::LIGHT {
            one.extend([InferStep::NL_MONOMIAL_SIGN, InferStep::BREAK]);
            one.extend([InferStep::NL_MONOMIAL_MAGNITUDE0, InferStep::BREAK]);
        }
        if arith.nlExtFlattenMon {
            one.extend([InferStep::NL_FLATTEN_MON, InferStep::BREAK]);
        }
        if arith.nlExt == NlExtMode::FULL {
            one.extend([InferStep::NL_MONOMIAL_MAGNITUDE1, InferStep::BREAK]);
            one.extend([InferStep::NL_MONOMIAL_MAGNITUDE2, InferStep::BREAK]);
            one.push(InferStep::NL_MONOMIAL_INFER_BOUNDS);
            if arith.nlExtTangentPlanes && arith.nlExtTangentPlanesInterleave {
                one.push(InferStep::NL_TANGENT_PLANES);
            }
            one.push(InferStep::BREAK);
        }
        if arith.nlExt == NlExtMode::FULL {
            // if nl-cov is not enabled or we forced it to be enabled, then we
            // use heuristic non-terminating techniques as a last resort
            one.extend([InferStep::FLUSH_WAITING_LEMMAS, InferStep::BREAK]);
            if arith.nlExtFactor {
                one.extend([InferStep::NL_FACTORING, InferStep::BREAK]);
            }
            if arith.nlExtTangentPlanes && !arith.nlExtTangentPlanesInterleave {
                one.push(InferStep::NL_TANGENT_PLANES_WAITING);
            }
            one.push(InferStep::BREAK);
        }

        self.d_interleaving.add(&one, None);
    }

    /// Retrieve the strategy for the given effort e
    pub fn getStrategy(&mut self) -> StepGenerator {
        StepGenerator::new(self.d_interleaving.get())
    }
}
