//! Port of src/prop/minisat/mtl/Alg.h: `remove` and `find`. Its `copy` and
//! `append`, which copy nested vectors, are `clone_from` and `extend`.

// Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
// Copyright (c) 2007-2010, Niklas Sorensson
// MIT license, see licenses/minisat-LICENSE.

use crate::Assert;

/// Remove the first element equal to `t`, keeping the order of the rest.
pub fn remove<T: PartialEq>(ts: &mut Vec<T>, t: &T) {
    let j = ts.iter().position(|x| x == t);
    Assert!(j.is_some());
    if let Some(j) = j {
        ts.remove(j);
    }
}

pub fn find<T: PartialEq>(ts: &[T], t: &T) -> bool {
    ts.contains(t)
}
