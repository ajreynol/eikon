//! Port of src/smt/env_obj.{h,cpp}.
//!
//! An environment user composes EnvObj and keeps a non-owning link to Env.

use std::cell::RefCell;
use std::rc::{Rc, Weak};

use crate::base::ostream::ostream;
use crate::context::context::{Context, UserContext};
use crate::options::base_options::OutputTag;
use crate::smt::env::Env;
use crate::util::hash::HashMap;
use crate::util::resource_manager::ResourceManager;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::{LogicInfo, Node, NodeManager, Options, TNode};

pub struct EnvObj {
    d_env: Weak<Env>,
}

impl EnvObj {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            d_env: Rc::downgrade(env),
        }
    }

    pub fn env(&self) -> Rc<Env> {
        self.d_env
            .upgrade()
            .expect("Env must outlive its EnvObj users")
    }

    pub fn nodeManager(&self) -> Rc<NodeManager> {
        self.env().getNodeManager()
    }

    pub fn rewrite(&self, node: &TNode) -> Node {
        self.env().getRewriter().rewrite(node)
    }

    pub fn rewriteEqualityExt(&self, node: &TNode) -> Node {
        self.env().getRewriter().rewriteEqualityExt(node)
    }

    pub fn extendedRewrite(&self, node: &TNode, aggr: Option<bool>) -> Node {
        self.env().getRewriter().extendedRewrite(node, aggr)
    }

    pub fn evaluate(&self, n: &TNode, args: &[Node], vals: &[Node], useRewriter: bool) -> Node {
        self.env().evaluate(n, args, vals, useRewriter)
    }

    pub fn evaluate_visited(
        &self,
        n: &TNode,
        args: &[Node],
        vals: &[Node],
        visited: &HashMap<Node, Node>,
        useRewriter: bool,
    ) -> Node {
        self.env()
            .evaluate_visited(n, args, vals, visited, useRewriter)
    }

    pub fn options(&self) -> Rc<RefCell<Options>> {
        self.env().getOptions()
    }

    pub fn context(&self) -> Rc<Context> {
        self.env().getContext()
    }

    pub fn userContext(&self) -> Rc<UserContext> {
        self.env().getUserContext()
    }

    pub fn logicInfo(&self) -> Rc<LogicInfo> {
        self.env().getLogicInfo()
    }

    pub fn resourceManager(&self) -> Rc<ResourceManager> {
        self.env().getResourceManager()
    }

    pub fn statisticsRegistry(&self) -> Rc<StatisticsRegistry> {
        self.env().getStatisticsRegistry()
    }

    pub fn isOutputOn(&self, tag: OutputTag) -> bool {
        self.env().isOutputOn(tag)
    }

    pub fn output(&self, tag: OutputTag) -> Rc<RefCell<dyn ostream>> {
        self.env().output(tag)
    }

    pub fn isVerboseOn(&self, level: i64) -> bool {
        self.env().isVerboseOn(level)
    }

    pub fn verbose(&self, level: i64) -> Rc<RefCell<dyn ostream>> {
        self.env().verbose(level)
    }

    pub fn warning(&self) -> Rc<RefCell<dyn ostream>> {
        self.env().warning()
    }
}
