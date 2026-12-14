//! Port of src/theory/uf/theory_uf_model.{h,cpp}.
//!
//! eikon ports what `TheoryModel::assignFunctionDefault`, the only user of
//! UfModelTree, reaches. It leaves out the model-basis test of
//! `UfModelTreeNode::setValue`, the constructors without an operator and with
//! an index order, `clear`, `update`, `isTotal` and `isEmpty` of the tree,
//! `getFunctionValue` of a vector of arguments as a public method,
//! `clear` and `update` of `UfModelTreeNode`, and both `debugPrint`s (docs/cvc5-changes.md,
//! "Code that nothing reaches"). The map of a tree node is a `BTreeMap`; its
//! order of destruction has not been audited (docs/porting.md, "Order of
//! destruction").

use std::collections::BTreeMap;

use crate::Assert;
use crate::expr::kind::Kind;
use crate::expr::node::Node;
use crate::expr::node_manager::NodeManager;
use crate::theory::rewriter::Rewriter;
use crate::theory::theory_model::TheoryModel;

#[derive(Clone, Default)]
pub struct UfModelTreeNode {
    /// the data
    pub d_data: BTreeMap<Node, UfModelTreeNode>,
    /// the value of this tree node (if all paths lead to same value)
    pub d_value: Node,
}

impl UfModelTreeNode {
    /// is this model tree empty?
    pub fn isEmpty(&self) -> bool {
        self.d_data.is_empty() && self.d_value.isNull()
    }

    /// setValue function
    ///
    /// eikon: cvc5 takes `r` as the representative also where `ground` is
    /// false and the argument of `n` is not a model basis term; but `ground`
    /// is false only from `setDefaultValue`, whose `n` is null.
    pub fn setValue(
        &mut self,
        m: &dyn TheoryModel,
        n: &Node,
        v: &Node,
        indexOrder: &[i32],
        ground: bool,
        argIndex: i32,
    ) {
        if self.d_data.is_empty() {
            // overwrite value if either at leaf or this is a fresh tree
            self.d_value = v.clone();
        } else if !self.d_value.isNull() && self.d_value != *v {
            // value is no longer constant
            self.d_value = Node::null();
        }
        if argIndex < indexOrder.len() as i32 {
            // take r = null when argument is the model basis
            let mut r = Node::null();
            if ground {
                r = m.getRepresentative(&n[indexOrder[argIndex as usize] as usize]);
            }
            self.d_data
                .entry(r)
                .or_default()
                .setValue(m, n, v, indexOrder, ground, argIndex + 1);
        }
    }

    /// getFunctionValue
    pub fn getFunctionValue(&self, args: &[Node], index: i32, argDefaultValue: &Node) -> Node {
        if !self.d_data.is_empty() {
            let mut defaultValue = argDefaultValue.clone();
            if let Some(d) = self.d_data.get(&Node::null()) {
                defaultValue = d.getFunctionValue(args, index + 1, argDefaultValue);
            }

            let mut caseArgs: Vec<Node> = Vec::new();
            let mut caseValues: BTreeMap<Node, Node> = BTreeMap::new();

            for (k, child) in &self.d_data {
                if !k.isNull() {
                    let val = child.getFunctionValue(args, index + 1, &defaultValue);
                    caseArgs.push(k.clone());
                    caseValues.insert(k.clone(), val);
                }
            }

            let mut retNode = defaultValue;
            // condense function values
            let cargs = caseArgs.len();
            for i in 0..cargs {
                let ii = cargs - i - 1;
                let nm = args[index as usize].getNodeManager();
                retNode = nm.mkNode(
                    Kind::ITE,
                    (
                        &args[index as usize].eqNode(&caseArgs[ii]),
                        &caseValues[&caseArgs[ii]],
                        &retNode,
                    ),
                );
            }
            return retNode;
        }
        Assert!(!self.d_value.isNull());
        self.d_value.clone()
    }

    /// simplify function
    pub fn simplify(&mut self, op: &Node, defaultVal: &Node, argIndex: i32) {
        let mut defaultVal = defaultVal.clone();
        if argIndex < op.getType(None).getNumChildren() as i32 - 1 {
            let mut eraseData: Vec<Node> = Vec::new();
            // first process the default argument
            let r = Node::null();
            if let Some(it) = self.d_data.get_mut(&r) {
                if !defaultVal.isNull() && it.d_value == defaultVal {
                    eraseData.push(r.clone());
                } else {
                    it.simplify(op, &defaultVal, argIndex + 1);
                    if !it.d_value.isNull() && it.isTotal(op, argIndex + 1) {
                        defaultVal = it.d_value.clone();
                    } else {
                        defaultVal = Node::null();
                        if it.isEmpty() {
                            eraseData.push(r.clone());
                        }
                    }
                }
            }
            // now see if any children can be removed, and simplify the ones that cannot
            for (k, child) in self.d_data.iter_mut() {
                if !k.isNull() {
                    if !defaultVal.isNull() && child.d_value == defaultVal {
                        eraseData.push(k.clone());
                    } else {
                        child.simplify(op, &defaultVal, argIndex + 1);
                        if child.isEmpty() {
                            eraseData.push(k.clone());
                        }
                    }
                }
            }
            for e in &eraseData {
                self.d_data.remove(e);
            }
        }
    }

    /// is total ?
    pub fn isTotal(&self, op: &Node, argIndex: i32) -> bool {
        if argIndex == op.getType(None).getNumChildren() as i32 - 1 {
            !self.d_value.isNull()
        } else {
            match self.d_data.get(&Node::null()) {
                Some(it) => it.isTotal(op, argIndex + 1),
                None => false,
            }
        }
    }
}

pub struct UfModelTree {
    // the op this model is for
    d_op: Node,
    // the order we will treat the arguments
    d_index_order: Vec<i32>,
    // the data
    d_tree: UfModelTreeNode,
}

impl UfModelTree {
    // constructors
    pub fn new(op: &Node) -> Self {
        let tn = op.getType(None);
        let d_index_order = (0..tn.getNumChildren() as i32 - 1).collect();
        Self {
            d_op: op.clone(),
            d_index_order,
            d_tree: UfModelTreeNode::default(),
        }
    }

    /// setValue function
    ///
    /// For each argument of n with ModelBasisAttribute() set to true will be
    /// considered default arguments if ground=false
    pub fn setValue(&mut self, m: &dyn TheoryModel, n: &Node, v: &Node, ground: Option<bool>) {
        self.d_tree
            .setValue(m, n, v, &self.d_index_order, ground.unwrap_or(true), 0);
    }

    /// setDefaultValue function
    pub fn setDefaultValue(&mut self, m: &dyn TheoryModel, v: &Node) {
        self.d_tree
            .setValue(m, &Node::null(), v, &self.d_index_order, false, 0);
    }

    /// getFunctionValue
    /// Returns a representation of this function. The body of the function is
    /// rewritten if r is non-null.
    fn getFunctionValue(&self, args: &[Node], r: Option<&Rewriter>) -> Node {
        let mut body = self.d_tree.getFunctionValue(args, 0, &Node::null());
        if let Some(r) = r {
            body = r.rewrite(&body);
        }
        let nm = body.getNodeManager();
        let boundVarList = nm.mkNode(Kind::BOUND_VAR_LIST, args);
        nm.mkNode(Kind::LAMBDA, (&boundVarList, &body))
    }

    /// getFunctionValue for args with set prefix
    pub fn getFunctionValue_prefix(&self, argPrefix: &str, r: Option<&Rewriter>) -> Node {
        let r#type = self.d_op.getType(None);
        let mut vars: Vec<Node> = Vec::new();
        for i in 0..r#type.getNumChildren() - 1 {
            let name = format!("{argPrefix}{}", i + 1);
            vars.push(NodeManager::mkBoundVar(&name, &r#type.index(i)));
        }
        self.getFunctionValue(&vars, r)
    }

    /// simplify the tree
    pub fn simplify(&mut self) {
        self.d_tree.simplify(&self.d_op, &Node::null(), 0);
    }
}
