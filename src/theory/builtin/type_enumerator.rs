//! Port of src/theory/builtin/type_enumerator.{h,cpp}.
//!
//! Enumerator for uninterpreted sorts.
//!
//! eikon: Trace output (`Trace("uf-type-enum")`) is not ported.

use std::rc::Rc;

use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::{
    NoMoreValuesException, TypeEnumeratorInterface, TypeEnumeratorInterface_data,
    TypeEnumeratorProperties,
};
use crate::util::integer::Integer;
use crate::util::uninterpreted_sort_value::UninterpretedSortValue;
use crate::{Assert, throw};

#[derive(Clone)]
pub struct UninterpretedSortEnumerator {
    base: TypeEnumeratorInterface_data,
    d_count: Integer,
    d_has_fixed_bound: bool,
    d_fixed_bound: Integer,
}

impl UninterpretedSortEnumerator {
    pub fn new(
        r#type: &TypeNode,
        tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> UninterpretedSortEnumerator {
        let mut this = UninterpretedSortEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_count: Integer::from(0),
            d_has_fixed_bound: false,
            d_fixed_bound: Integer::default(),
        };
        Assert!(r#type.isUninterpretedSort());
        this.d_has_fixed_bound = false;
        if let Some(tep) = tep
            && tep.d_fixed_usort_card.get()
        {
            this.d_has_fixed_bound = true;
            let it = tep.d_fixed_card.borrow().get(r#type).cloned();
            if let Some(it) = it {
                this.d_fixed_bound = it;
            } else {
                this.d_fixed_bound = Integer::from(1);
            }
        }
        this
    }
}

impl TypeEnumeratorInterface for UninterpretedSortEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        if self.isFinished() {
            throw!(NoMoreValuesException::new(&self.getType()));
        }
        self.getType()
            .getNodeManager()
            .mkConst(&UninterpretedSortValue::new(&self.getType(), &self.d_count))
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        self.d_count += Integer::from(1);
        self
    }

    fn isFinished(&mut self) -> bool {
        if self.d_has_fixed_bound {
            return self.d_count >= self.d_fixed_bound;
        }
        false
    }
}
