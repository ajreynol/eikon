//! Port of src/theory/strings/regexp_enumerator.{h,cpp}.
//!
//! Enumerators for regular expressions.
//!
//! eikon: the copy constructor copies every member, so it is derived.

use std::rc::Rc;

use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::theory::strings::StringEnumerator;
use crate::theory::type_enumerator::{
    TypeEnumeratorInterface, TypeEnumeratorInterface_data, TypeEnumeratorProperties,
};

/// Simple regular expression enumerator, generates only singleton language
/// regular expressions from a string enumeration, in other words:
///   (str.to_re s1) ... (str.to_re sn) ....
/// where s1 ... sn ... is the enumeration for strings.
#[derive(Clone)]
pub struct RegExpEnumerator {
    base: TypeEnumeratorInterface_data,
    /// underlying string enumerator
    d_senum: StringEnumerator,
}

impl RegExpEnumerator {
    pub fn new(r#type: &TypeNode, tep: Option<&Rc<TypeEnumeratorProperties>>) -> RegExpEnumerator {
        RegExpEnumerator {
            base: TypeEnumeratorInterface_data::new(r#type),
            d_senum: StringEnumerator::new(&r#type.getNodeManager().stringType(), tep),
        }
    }
}

impl TypeEnumeratorInterface for RegExpEnumerator {
    fn TypeEnumeratorInterface_data(&self) -> &TypeEnumeratorInterface_data {
        &self.base
    }
    /// get the current term
    fn star(&mut self) -> Node {
        let nm = self.getType().getNodeManager();
        nm.mkNode(Kind::STRING_TO_REGEXP, self.d_senum.star())
    }
    /// increment
    fn inc(&mut self) -> &mut dyn TypeEnumeratorInterface {
        self.d_senum.inc();
        self
    }
    /// is this enumerator finished?
    fn isFinished(&mut self) -> bool {
        self.d_senum.isFinished()
    }
}
