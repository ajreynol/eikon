//! Port of src/theory/arith/type_enumerator.h.
//!
//! Enumerators for rationals and integers.

use std::rc::Rc;

use crate::Assert;
use crate::expr::kind::{Kind, TypeConstant};
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::type_enumerator::{
    TypeEnumeratorInterface, TypeEnumeratorInterface_data, TypeEnumeratorProperties,
};
use crate::util::integer::Integer;
use crate::util::rational::Rational;

#[derive(Clone)]
pub struct RationalEnumerator {
    base: TypeEnumeratorInterface_data,
    d_rat: Rational,
}

impl RationalEnumerator {
    pub fn new(
        r#type: &TypeNode,
        _tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> RationalEnumerator {
        Assert!(
            r#type.getKind() == Kind::TYPE_CONSTANT
                && *r#type.getConst::<TypeConstant>() == TypeConstant::REAL_TYPE
        );
        RationalEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_rat: Rational::from(0),
        }
    }
}

impl TypeEnumeratorInterface for RationalEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        self.getType().getNodeManager().mkConstReal(&self.d_rat)
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        // sequence is 0, then diagonal with negatives interleaved
        // ( 0, 1/1, -1/1, 2/1, -2/1, 1/2, -1/2, 3/1, -3/1, 1/3, -1/3,
        // 4/1, -4/1, 3/2, -3/2, 2/3, -2/3, 1/4, -1/4, ...)
        if self.d_rat == 0 {
            self.d_rat = Rational::from(1);
        } else if self.d_rat < 0 {
            self.d_rat = -&self.d_rat;
            let mut num = self.d_rat.getNumerator();
            let mut den = self.d_rat.getDenominator();
            // eikon: cvc5's `do { ... } while (d_rat.getNumerator() != num);`
            loop {
                num -= Integer::from(1);
                den += Integer::from(1);
                if num == 0 {
                    num = den.clone();
                    den = Integer::from(1);
                }
                self.d_rat = Rational::new_frac(num.clone(), den.clone());
                if self.d_rat.getNumerator() == num {
                    break;
                }
            }
        } else {
            self.d_rat = -&self.d_rat;
        }
        self
    }

    fn isFinished(&mut self) -> bool {
        false
    }
}

#[derive(Clone)]
pub struct IntegerEnumerator {
    base: TypeEnumeratorInterface_data,
    d_int: Integer,
}

impl IntegerEnumerator {
    pub fn new(
        r#type: &TypeNode,
        _tep: Option<&Rc<TypeEnumeratorProperties>>,
    ) -> IntegerEnumerator {
        Assert!(
            r#type.getKind() == Kind::TYPE_CONSTANT
                && *r#type.getConst::<TypeConstant>() == TypeConstant::INTEGER_TYPE
        );
        IntegerEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_int: Integer::from(0),
        }
    }
}

impl TypeEnumeratorInterface for IntegerEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }

    fn star(&mut self) -> Node {
        self.getType()
            .getNodeManager()
            .mkConstInt(&Rational::from(self.d_int.clone()))
    }

    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        // sequence is 0, 1, -1, 2, -2, 3, -3, ...
        if self.d_int <= 0 {
            self.d_int = -&self.d_int + Integer::from(1);
        } else {
            self.d_int = -&self.d_int;
        }
        self
    }

    fn isFinished(&mut self) -> bool {
        false
    }
}
