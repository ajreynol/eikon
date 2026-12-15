//! Port of src/theory/arith/linear/tableau_sizes.{h,cpp}.
//!
//! The tableau it points to is a `Weak` (docs/porting.md, "Mutual
//! references").

use std::rc::{Rc, Weak};

use crate::base::pointer::Pointer;
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::theory::arith::linear::tableau::Tableau;

#[derive(Clone)]
pub struct TableauSizes {
    d_tab: Weak<Tableau>,
}

impl TableauSizes {
    pub fn new(tab: &Rc<Tableau>) -> TableauSizes {
        TableauSizes {
            d_tab: Rc::downgrade(tab),
        }
    }

    pub fn getRowLength(&self, b: ArithVar) -> u32 {
        self.d_tab.get().basicRowLength(b)
    }

    pub fn getColumnLength(&self, x: ArithVar) -> u32 {
        self.d_tab.get().base.getColLength(x)
    }
}
