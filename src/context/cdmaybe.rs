//! Port of src/context/cdmaybe.h.
//!
//! A context-dependent "maybe" template type
//!
//! This implements a CDMaybe.
//! This has either been set in the context or it has not.
//! Template parameter T must have a default constructor and support
//! assignment.
//!
//! eikon: `CDMaybe::get` lends the value as a `Ref`, as `CDO::get` does.

use std::cell::Ref;

use crate::Assert;
use crate::context::cdo::CDO;
use crate::context::context::Context;

pub struct CDRaised {
    d_flag: CDO<bool>,
}

impl CDRaised {
    pub fn new(c: &Context) -> CDRaised {
        CDRaised {
            d_flag: CDO::new(c, Some(&false)),
        }
    }

    pub fn isRaised(&self) -> bool {
        *self.d_flag.get()
    }

    pub fn raise(&self) {
        Assert!(!self.isRaised());
        self.d_flag.set(&true);
    }
}

pub struct CDMaybe<T: Clone + Default + 'static> {
    d_data: CDO<(bool, T)>,
}

impl<T: Clone + Default + 'static> CDMaybe<T> {
    pub fn new(c: &Context) -> CDMaybe<T> {
        CDMaybe {
            d_data: CDO::new(c, Some(&(false, T::default()))),
        }
    }

    pub fn isSet(&self) -> bool {
        self.d_data.get().0
    }

    pub fn set(&self, d: &T) {
        Assert!(!self.isSet());
        self.d_data.set(&(true, d.clone()));
    }

    pub fn get(&self) -> Ref<'_, T> {
        Assert!(self.isSet());
        Ref::map(self.d_data.get(), |p| &p.1)
    }
}
