//! Port of src/decision/justify_info.{h,cpp}.

use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::prop::sat_solver_types::SatValue;
use crate::{Assert, TNode};

pub type JustifyNode = (TNode, SatValue);

/// A formula to justify, its target value and the next child to consider.
pub struct JustifyInfo {
    d_node: CDO<TNode>,
    d_desiredVal: CDO<SatValue>,
    d_childIndex: CDO<usize>,
}

impl JustifyInfo {
    pub fn new(c: &Context) -> Self {
        Self {
            d_node: CDO::new(c, None),
            d_desiredVal: CDO::new(c, None),
            d_childIndex: CDO::new(c, None),
        }
    }

    pub fn getNode(&self) -> JustifyNode {
        (self.d_node.get().clone(), *self.d_desiredVal.get())
    }

    pub fn getNextChildIndex(&self) -> usize {
        let i = *self.d_childIndex.get();
        self.d_childIndex.set(&(i + 1));
        i
    }

    pub fn revertChildIndex(&self) {
        let i = *self.d_childIndex.get();
        Assert!(i > 0);
        self.d_childIndex.set(&(i - 1));
    }

    pub fn set(&self, n: &TNode, desiredVal: SatValue) {
        self.d_node.set(n);
        self.d_desiredVal.set(&desiredVal);
        self.d_childIndex.set(&0);
    }
}
