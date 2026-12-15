//! Port of src/theory/arith/linear/arithvar_node_map.h.
//!
//! Left out: the class ArithVarNodeMap, which nothing uses; only its two
//! map types are (docs/cvc5-changes.md, "Code that nothing reaches").

use crate::expr::node::Node;
use crate::theory::arith::linear::arithvar::ArithVar;
use crate::util::dense_map::DenseMap;
use crate::util::hash::HashMap;

// Maps from Nodes -> ArithVars, and vice versa
pub type NodeToArithVarMap = HashMap<Node, ArithVar>;
pub type ArithVarToNodeMap = DenseMap<Node>;
