//! Port of src/proof/eo/eo_list_node_converter.{h,cpp}.
//!
//! Utility for converting n-ary terms with list variables in Eunoia.
//!
//! eikon: without the cases of kinds that safe mode excludes (docs/
//! porting.md, "Safe mode decides the scope"): the empty bag, the finite
//! field operators and separation logic's star.

use std::collections::BTreeMap;

use crate::expr::emptyset::EmptySet;
use crate::expr::nary_term_util as expr;
use crate::expr::node::Node;
use crate::expr::node_converter::{NodeConverter, NodeConverter_data};
use crate::expr::node_manager::NodeManager;
use crate::printer::smt2::smt2_printer::Smt2Printer;
use crate::proof::eo::eo_node_converter::BaseEoNodeConverter;
use crate::{Assert, DebugUnhandled, Kind};

/// This converts a node into one that respects the list semantics of
/// Eunoia: n-ary terms whose arguments may collapse to a single element
/// (when list variables are empty) are wrapped in
/// eo::list_singleton_elim, and the empty set and sequence of the type of a
/// symbol are given that type, as dependent types print it.
pub struct EoListNodeConverter<'a> {
    base: NodeConverter_data,
    /// The parent converter, used for getting internal symbols and utilities
    d_tproc: &'a dyn BaseEoNodeConverter,
    /// Are we introducing $singleton_elim?
    d_useSingletonElim: bool,
    /// Mapping symbols to a node whose name is the type associated to that
    /// symbol
    d_adtcMap: &'a BTreeMap<Node, Node>,
}

impl<'a> EoListNodeConverter<'a> {
    /// `useSingletonElim` is true by default.
    pub fn new(
        nm: &NodeManager,
        tproc: &'a dyn BaseEoNodeConverter,
        adtcMap: &'a BTreeMap<Node, Node>,
        useSingletonElim: Option<bool>,
    ) -> Self {
        Self {
            base: NodeConverter_data::new(nm, None),
            d_tproc: tproc,
            d_useSingletonElim: useSingletonElim.unwrap_or(true),
            d_adtcMap: adtcMap,
        }
    }
}

impl NodeConverter for EoListNodeConverter<'_> {
    fn NodeConverter_data(&self) -> &NodeConverter_data {
        &self.base
    }

    /// Convert node n based on the conversion described above.
    fn preConvert(&self, n: &Node) -> Node {
        let k = n.getKind();
        let nm = &self.base.d_nm;
        if k == Kind::SET_EMPTY_OF_TYPE || k == Kind::SEQ_EMPTY_OF_TYPE {
            if n[0].getKind() == Kind::TYPE_OF {
                let t = Node::from(&n[0][0]);
                if let Some(it) = self.d_adtcMap.get(&t) {
                    let tn = nm.mkSort_name(&it[0].toString(), None);
                    if k == Kind::SET_EMPTY_OF_TYPE {
                        let tn = nm.mkSetType(&tn);
                        return self.d_tproc.convert(&nm.mkConst(&EmptySet::new(&tn)), None);
                    }
                    let tn = nm.mkSequenceType(&tn);
                    let ntn = self.d_tproc.typeAsNode(&tn);
                    // must use $seq_empty side condition, since string and
                    // sequence have different representations in the Eunoia
                    // signature
                    return self.d_tproc.mkInternalApp(
                        "$seq_empty",
                        &[ntn],
                        &n.getType(None),
                        None,
                    );
                }
            }
            DebugUnhandled!("EoListNodeConverter: unhandled term {}", n.toString());
        } else {
            Assert!(
                k != Kind::TYPE_OF,
                "EoListNodeConverter: unhandled term {}",
                n.toString()
            );
        }
        n.clone()
    }

    /// Convert node n based on the conversion described above.
    fn postConvert(&self, n: &Node) -> Node {
        if !self.d_useSingletonElim {
            return n.clone();
        }
        let k = n.getKind();
        match k {
            Kind::STRING_CONCAT
            | Kind::BITVECTOR_ADD
            | Kind::BITVECTOR_MULT
            | Kind::BITVECTOR_AND
            | Kind::BITVECTOR_OR
            | Kind::BITVECTOR_XOR
            | Kind::OR
            | Kind::AND
            | Kind::ADD
            | Kind::MULT
            | Kind::NONLINEAR_MULT
            | Kind::BITVECTOR_CONCAT
            | Kind::REGEXP_CONCAT
            | Kind::REGEXP_UNION
            | Kind::REGEXP_INTER => {
                // operators with a ground null terminator
            }
            _ => {
                // not an n-ary kind
                return n.clone();
            }
        }
        let nlistChildren = n.begin().filter(|nc| !expr::isListVar(nc)).count();
        // if less than 2 non-list children, it might collapse to a single
        // element
        if nlistChildren < 2 {
            // prints as an operator parameterized by a variadic function, due
            // to use of raw symbol in mkInternalApp.
            let name = format!("eo::list_singleton_elim {}", Smt2Printer::smtKindString(k));
            return self.d_tproc.mkInternalApp(
                &name,
                std::slice::from_ref(n),
                &n.getType(None),
                None,
            );
        }
        n.clone()
    }
}
