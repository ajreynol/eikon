//! Port of src/decision/justify_stack.{h,cpp}. Tracing is omitted.

use std::rc::{Rc, Weak};

use crate::Assert;
use crate::TNode;
use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::decision::justify_info::JustifyInfo;
use crate::prop::sat_solver_types::{SAT_VALUE_TRUE, SatValue};

/// SAT-context-dependent traversal of the current assertion. Stack slots
/// survive a logical pop so each slot's earlier contents can be restored on
/// SAT backtracking.
pub struct JustifyStack {
    d_context: Weak<Context>,
    d_current: CDO<TNode>,
    d_stack: CDList<Rc<JustifyInfo>>,
    d_stackSizeValid: CDO<usize>,
}

impl JustifyStack {
    pub fn new(c: &Context) -> Self {
        Self {
            d_context: Rc::downgrade(&c.this()),
            d_current: CDO::new(c, None),
            d_stack: CDList::new(c, None, None),
            d_stackSizeValid: CDO::new(c, None),
        }
    }

    pub fn reset(&self, curr: &TNode) {
        self.d_current.set(curr);
        self.d_stackSizeValid.set(&0);
        self.pushToStack(curr, SAT_VALUE_TRUE);
    }

    pub fn clear(&self) {
        self.d_current.set(&TNode::null());
        self.d_stackSizeValid.set(&0);
    }

    pub fn size(&self) -> usize {
        *self.d_stackSizeValid.get()
    }

    pub fn getCurrentAssertion(&self) -> TNode {
        self.d_current.get().clone()
    }

    pub fn hasCurrentAssertion(&self) -> bool {
        !self.d_current.get().isNull()
    }

    pub fn getCurrent(&self) -> Option<Rc<JustifyInfo>> {
        self.size()
            .checked_sub(1)
            .map(|i| self.d_stack.index(i).clone())
    }

    pub fn pushToStack(&self, n: &TNode, desiredVal: SatValue) {
        let size = self.size();
        let ji = self.getOrAllocJustifyInfo(size);
        ji.set(n, desiredVal);
        self.d_stackSizeValid.set(&(size + 1));
    }

    pub fn popStack(&self) {
        let size = self.size();
        Assert!(size > 0);
        self.d_stackSizeValid.set(&(size - 1));
    }

    fn getOrAllocJustifyInfo(&self, i: usize) -> Rc<JustifyInfo> {
        Assert!(i <= self.d_stack.size());
        if i == self.d_stack.size() {
            let context = self
                .d_context
                .upgrade()
                .expect("SAT context must outlive the justification stack");
            self.d_stack.push_back(&Rc::new(JustifyInfo::new(&context)));
        }
        self.d_stack.index(i).clone()
    }
}
