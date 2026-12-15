//! Port of src/theory/arith/linear/bound_counts.h.
//!
//! The comparison `>=`, which is not a total order, is the method `geq`.
//! The stream operators serve only tracing, which is omitted, as in the safe
//! build.

use std::ops::{Add, AddAssign, Sub, SubAssign};

use crate::Assert;
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::util::dense_map::DenseMap;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BoundCounts {
    d_lowerBoundCount: u32,
    d_upperBoundCount: u32,
}

impl BoundCounts {
    pub fn new(lbs: u32, ubs: u32) -> BoundCounts {
        BoundCounts {
            d_lowerBoundCount: lbs,
            d_upperBoundCount: ubs,
        }
    }

    /// `operator>=`: this is not a total order!
    pub fn geq(&self, bc: BoundCounts) -> bool {
        self.d_lowerBoundCount >= bc.d_lowerBoundCount
            && self.d_upperBoundCount >= bc.d_upperBoundCount
    }

    pub fn isZero(&self) -> bool {
        self.d_lowerBoundCount == 0 && self.d_upperBoundCount == 0
    }
    pub fn lowerBoundCount(&self) -> u32 {
        self.d_lowerBoundCount
    }
    pub fn upperBoundCount(&self) -> u32 {
        self.d_upperBoundCount
    }

    /// Based on the sign coefficient a variable is multiplied by,
    /// the effects the bound counts either has no effect (sgn == 0),
    /// the lower bounds and upper bounds flip (sgn < 0), or nothing (sgn >0).
    pub fn multiplyBySgn(&self, sgn: i32) -> BoundCounts {
        if sgn > 0 {
            *self
        } else if sgn == 0 {
            BoundCounts::new(0, 0)
        } else {
            BoundCounts::new(self.d_upperBoundCount, self.d_lowerBoundCount)
        }
    }

    pub fn addInChange(&mut self, sgn: i32, before: BoundCounts, after: BoundCounts) {
        if before == after {
            return;
        }
        if sgn < 0 {
            Assert!(self.d_upperBoundCount >= before.d_lowerBoundCount);
            Assert!(self.d_lowerBoundCount >= before.d_upperBoundCount);
            self.d_upperBoundCount = self.d_upperBoundCount.wrapping_add(
                after
                    .d_lowerBoundCount
                    .wrapping_sub(before.d_lowerBoundCount),
            );
            self.d_lowerBoundCount = self.d_lowerBoundCount.wrapping_add(
                after
                    .d_upperBoundCount
                    .wrapping_sub(before.d_upperBoundCount),
            );
        } else if sgn > 0 {
            Assert!(self.d_upperBoundCount >= before.d_upperBoundCount);
            Assert!(self.d_lowerBoundCount >= before.d_lowerBoundCount);
            self.d_upperBoundCount = self.d_upperBoundCount.wrapping_add(
                after
                    .d_upperBoundCount
                    .wrapping_sub(before.d_upperBoundCount),
            );
            self.d_lowerBoundCount = self.d_lowerBoundCount.wrapping_add(
                after
                    .d_lowerBoundCount
                    .wrapping_sub(before.d_lowerBoundCount),
            );
        }
    }

    pub fn addInSgn(&mut self, bc: BoundCounts, before: i32, after: i32) {
        Assert!(before != after);
        Assert!(!bc.isZero());

        if before < 0 {
            self.d_upperBoundCount -= bc.d_lowerBoundCount;
            self.d_lowerBoundCount -= bc.d_upperBoundCount;
        } else if before > 0 {
            self.d_upperBoundCount -= bc.d_upperBoundCount;
            self.d_lowerBoundCount -= bc.d_lowerBoundCount;
        }
        if after < 0 {
            self.d_upperBoundCount += bc.d_lowerBoundCount;
            self.d_lowerBoundCount += bc.d_upperBoundCount;
        } else if after > 0 {
            self.d_upperBoundCount += bc.d_upperBoundCount;
            self.d_lowerBoundCount += bc.d_lowerBoundCount;
        }
    }
}

impl Add for BoundCounts {
    type Output = BoundCounts;
    fn add(self, bc: BoundCounts) -> BoundCounts {
        BoundCounts::new(
            self.d_lowerBoundCount + bc.d_lowerBoundCount,
            self.d_upperBoundCount + bc.d_upperBoundCount,
        )
    }
}

impl Sub for BoundCounts {
    type Output = BoundCounts;
    fn sub(self, bc: BoundCounts) -> BoundCounts {
        Assert!(self.geq(bc));
        BoundCounts::new(
            self.d_lowerBoundCount - bc.d_lowerBoundCount,
            self.d_upperBoundCount - bc.d_upperBoundCount,
        )
    }
}

impl AddAssign for BoundCounts {
    fn add_assign(&mut self, bc: BoundCounts) {
        self.d_upperBoundCount += bc.d_upperBoundCount;
        self.d_lowerBoundCount += bc.d_lowerBoundCount;
    }
}

impl SubAssign for BoundCounts {
    fn sub_assign(&mut self, bc: BoundCounts) {
        Assert!(self.d_lowerBoundCount >= bc.d_lowerBoundCount);
        Assert!(self.d_upperBoundCount >= bc.d_upperBoundCount);
        self.d_upperBoundCount -= bc.d_upperBoundCount;
        self.d_lowerBoundCount -= bc.d_lowerBoundCount;
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BoundsInfo {
    /// x = \sum_{a < 0} a_i i + \sum_{b > 0} b_j j
    ///
    /// AtUpperBound = {assignment(i) = lb(i)} \cup {assignment(j) = ub(j)}
    /// AtLowerBound = {assignment(i) = ub(i)} \cup {assignment(j) = lb(j)}
    d_atBounds: BoundCounts,

    /// This is for counting how many upper and lower bounds a row has.
    d_hasBounds: BoundCounts,
}

impl BoundsInfo {
    pub fn new(atBounds: BoundCounts, hasBounds: BoundCounts) -> BoundsInfo {
        BoundsInfo {
            d_atBounds: atBounds,
            d_hasBounds: hasBounds,
        }
    }

    pub fn atBounds(&self) -> BoundCounts {
        self.d_atBounds
    }
    pub fn hasBounds(&self) -> BoundCounts {
        self.d_hasBounds
    }

    /// Based on the sign coefficient a variable is multiplied by,
    /// the effects the bound counts either has no effect (sgn == 0),
    /// the lower bounds and upper bounds flip (sgn < 0), or nothing (sgn >0).
    pub fn multiplyBySgn(&self, sgn: i32) -> BoundsInfo {
        BoundsInfo::new(
            self.d_atBounds.multiplyBySgn(sgn),
            self.d_hasBounds.multiplyBySgn(sgn),
        )
    }

    /// `operator>=`: this is not a total order!
    pub fn geq(&self, other: &BoundsInfo) -> bool {
        self.d_atBounds.geq(other.d_atBounds) && self.d_hasBounds.geq(other.d_hasBounds)
    }
    pub fn addInChange(&mut self, sgn: i32, before: &BoundsInfo, after: &BoundsInfo) {
        self.addInAtBoundChange(sgn, before.d_atBounds, after.d_atBounds);
        self.addInHasBoundChange(sgn, before.d_hasBounds, after.d_hasBounds);
    }
    pub fn addInAtBoundChange(&mut self, sgn: i32, before: BoundCounts, after: BoundCounts) {
        self.d_atBounds.addInChange(sgn, before, after);
    }
    pub fn addInHasBoundChange(&mut self, sgn: i32, before: BoundCounts, after: BoundCounts) {
        self.d_hasBounds.addInChange(sgn, before, after);
    }

    pub fn addInSgn(&mut self, bc: &BoundsInfo, before: i32, after: i32) {
        if !bc.d_atBounds.isZero() {
            self.d_atBounds.addInSgn(bc.d_atBounds, before, after);
        }
        if !bc.d_hasBounds.isZero() {
            self.d_hasBounds.addInSgn(bc.d_hasBounds, before, after);
        }
    }
}

/// This corresponds to adding in another variable to the row.
impl Add for BoundsInfo {
    type Output = BoundsInfo;
    fn add(self, bc: BoundsInfo) -> BoundsInfo {
        BoundsInfo::new(
            self.d_atBounds + bc.d_atBounds,
            self.d_hasBounds + bc.d_hasBounds,
        )
    }
}

/// This corresponds to removing a variable from the row.
impl Sub for BoundsInfo {
    type Output = BoundsInfo;
    fn sub(self, bc: BoundsInfo) -> BoundsInfo {
        Assert!(self.geq(&bc));
        BoundsInfo::new(
            self.d_atBounds - bc.d_atBounds,
            self.d_hasBounds - bc.d_hasBounds,
        )
    }
}

impl AddAssign for BoundsInfo {
    fn add_assign(&mut self, bc: BoundsInfo) {
        self.d_atBounds += bc.d_atBounds;
        self.d_hasBounds += bc.d_hasBounds;
    }
}

/// This is intended to map each row to its relevant bound information.
pub type BoundInfoMap = DenseMap<BoundsInfo>;

pub trait BoundUpdateCallback {
    /// `operator()`
    fn call(&self, v: ArithVar, up: &BoundsInfo);
}
