//! Port of src/theory/theory_traits_template.h, which mktheorytraits.py
//! fills from the kinds files: the generated theory_traits.h is included
//! here.
//!
//! The traits of each theory (`TheoryTraits<THEORY_X>`), which the theory
//! engine reads for each theory in `CVC5_FOR_EACH_THEORY`, and
//! `TheoryConstructor::addTheory`, which makes the theory of an identifier.

use std::rc::Rc;

use crate::theory::theory_engine::TheoryEngine;
use crate::theory::theory_id::*;

include!(concat!(env!("OUT_DIR"), "/src/theory/theory_traits.rs"));
