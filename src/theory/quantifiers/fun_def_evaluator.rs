//! Port of src/theory/quantifiers/fun_def_evaluator.{h,cpp}.
//!
//! Techniques for evaluating terms with recursively defined functions.
//!
//! eikon: `assertDefinition` does not look for the head that the `:fun-def`
//! attribute marks (`QuantAttributes::getFunDefHead`), which only recursive
//! function definitions set, and safe mode refuses them (docs/porting.md,
//! "Safe mode decides the scope"); it infers the definition from the shape
//! of the formula, as cvc5 does when there is no such head. The members that
//! change are in `RefCell`s, so that the methods take `&self`. The `Trace`
//! statements are not ported.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::expr::metakind::MetaKind;
use crate::expr::node::{Node, TNode};
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind};

/// information cached per function definition
#[derive(Default)]
struct FunDefInfo {
    /// the quantified formula
    d_quant: Node,
    /// the body
    d_body: Node,
    /// the formal argument list
    d_args: Vec<Node>,
}

/// Techniques for evaluating recursively defined functions.
pub struct FunDefEvaluator {
    base: EnvObj,
    /// maps functions to the above information
    d_funDefMap: RefCell<BTreeMap<Node, FunDefInfo>>,
    /// list of all definitions
    d_funDefs: RefCell<Vec<Node>>,
}

impl FunDefEvaluator {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_funDefMap: RefCell::new(BTreeMap::new()),
            d_funDefs: RefCell::new(Vec::new()),
        }
    }

    /// Assert definition of a (recursive) function definition given by
    /// quantified formula q.
    /// @param q The quantified formula to assert.
    /// @return true if we added a definition to this class for q.
    pub fn assertDefinition(&self, q: &Node) -> bool {
        let mut index = 0;
        if self.getDefinitionIndex(q, &mut index) {
            Assert!(q[1].getKind() == Kind::EQUAL);
            self.addDefinition(&Node::from(&q[1][index]), &Node::from(&q[1][1 - index]), q);
            return true;
        }
        // not a function definition
        false
    }

    /// Same as above, without asserting.
    /// @param q The quantified formula.
    /// @return true if a definition could be inferred for q.
    pub fn isDefinition(&self, q: &Node) -> bool {
        let mut index = 0;
        self.getDefinitionIndex(q, &mut index)
    }

    /// If returns true, updates index to the child index of the equality that
    /// is the head, i.e. for (forall ((x Int)) (= (f x) t)) we set index to 0,
    /// for (forall ((x Int)) (= t (f x))) we set index to 1.
    fn getDefinitionIndex(&self, q: &Node, index: &mut usize) -> bool {
        Assert!(q.getKind() == Kind::FORALL);
        if q[1].getKind() == Kind::EQUAL {
            let nvars = q[0].getNumChildren();
            // check if we are (f x) = t or t = (f x).
            for i in 0..2 {
                let nchild = q[1][i].getNumChildren();
                if q[1][i].getKind() != Kind::APPLY_UF || nchild != nvars {
                    continue;
                }
                // if this side of the equality is (f x1 ... xn) where the
                // quantified formula is (forall ((x1 T1) ... (xn Tn)) ...).
                let isMacro = (0..nvars).all(|j| q[1][i][j] == q[0][j]);
                if isMacro {
                    *index = i;
                    return true;
                }
            }
        }
        false
    }

    /// Add definition head = body, from quantified formula q
    fn addDefinition(&self, head: &Node, body: &Node, q: &Node) {
        // h possibly with zero arguments?
        let f = if head.hasOperator() {
            head.getOperator()
        } else {
            head.clone()
        };
        let mut map = self.d_funDefMap.borrow_mut();
        Assert!(
            !map.contains_key(&f),
            "FunDefEvaluator::assertDefinition: function already defined"
        );
        self.d_funDefs.borrow_mut().push(q.clone());
        let fdi = map.entry(f).or_default();
        fdi.d_quant = q.clone();
        fdi.d_body = body.clone();
        fdi.d_args.extend(q[0].begin().map(Node::from));
    }

    /// Simplify node based on the (recursive) function definitions known by
    /// this class. If n cannot be simplified to a constant, then this method
    /// returns null.
    pub fn evaluateDefinitions(&self, n: &Node) -> Node {
        // should do standard rewrite before this call
        Assert!(self.base.rewrite(n) == *n);
        let nm = self.base.nodeManager();
        let mut funDefCount: HashMap<TNode, u64> = HashMap::default();
        let mut visited: HashMap<TNode, Node> = HashMap::default();
        // to ensure all nodes are ref counted
        let mut keep: HashSet<Node> = HashSet::default();
        let funDefMap = self.d_funDefMap.borrow();
        let evalLimit = self
            .base
            .options()
            .borrow()
            .quantifiers()
            .sygusRecFunEvalLimit;
        let mut visit: Vec<TNode> = vec![TNode::from(n)];
        while let Some(cur) = visit.pop() {
            match visited.get(&cur).cloned() {
                None => {
                    if cur.isConst() {
                        visited.insert(cur.clone(), Node::from(&cur));
                    } else if cur.getKind() == Kind::ITE {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        visit.push(cur[0].clone());
                    } else {
                        visited.insert(cur.clone(), Node::null());
                        visit.push(cur.clone());
                        for cn in cur.begin() {
                            visit.push(cn.clone());
                        }
                    }
                }
                Some(curEval) if curEval.isNull() => {
                    let mut ret = Node::from(&cur);
                    let mut childChanged = false;
                    let mut children: Vec<Node> = Vec::new();
                    let ck = cur.getKind();
                    // If a parameterized node that is not APPLY_UF (which is
                    // handled below, we add it to the children vector.
                    if ck != Kind::APPLY_UF && cur.getMetaKind() == MetaKind::PARAMETERIZED {
                        children.push(cur.getOperator());
                    } else if ck == Kind::ITE {
                        // get evaluation of condition
                        let cond = visited.get(&cur[0]).cloned();
                        Assert!(cond.as_ref().is_some_and(|c| !c.isNull()));
                        let cond = cond.unwrap_or_default();
                        if !cond.isConst() {
                            return Node::null();
                        }
                        // pick child to evaluate depending on condition eval
                        let childIdxToEval = if *cond.getConst::<bool>() { 1 } else { 2 };
                        // the result will be the result of evaluation the
                        // child
                        visited.insert(cur.clone(), Node::from(&cur[childIdxToEval]));
                        // push back self and child. The child will be
                        // evaluated first and result will be the result of
                        // evaluation child
                        visit.push(cur.clone());
                        visit.push(cur[childIdxToEval].clone());
                        continue;
                    }
                    for cn in cur.begin() {
                        let cv = visited.get(&cn).cloned();
                        Assert!(cv.as_ref().is_some_and(|c| !c.isNull()));
                        let cv = cv.unwrap_or_default();
                        childChanged = childChanged || *cn != *cv;
                        children.push(cv);
                    }
                    if cur.getKind() == Kind::APPLY_UF {
                        // need to evaluate it
                        let f = cur.getOperator();
                        let itf = funDefMap.get(&f);
                        let count = funDefCount.entry(TNode::from(&f)).or_insert(0);
                        let Some(itf) = itf.filter(|_| *count <= evalLimit) else {
                            return Node::null();
                        };
                        *count += 1;
                        // get the function definition
                        let mut sbody = itf.d_body.clone();
                        let args = &itf.d_args;
                        if !args.is_empty() {
                            // invoke it on arguments using the evaluator
                            sbody = self.base.evaluate(&sbody, args, &children, true);
                            Assert!(!sbody.isNull());
                        }
                        keep.insert(sbody.clone());
                        // our result is the result of the body
                        visited.insert(cur.clone(), sbody.clone());
                        // If its not constant, we push back self and the
                        // substituted body. Thus, we evaluate the body first;
                        // our result will be the result of evaluating the
                        // body.
                        if !sbody.isConst() {
                            visit.push(cur.clone());
                            visit.push(TNode::from(&sbody));
                        }
                    } else {
                        if childChanged {
                            ret = nm.mkNode(cur.getKind(), &children);
                            ret = self.base.rewrite(&ret);
                            keep.insert(ret.clone());
                        }
                        visited.insert(cur.clone(), ret);
                    }
                }
                Some(curEval) if cur != *curEval && !curEval.isConst() => {
                    // we had to evaluate our body, which should have a
                    // definition now
                    match visited.get(&TNode::from(&curEval)).cloned() {
                        // this is the case where curEval was not a constant
                        // but it was irreducible, for example
                        // (DT_SYGUS_EVAL e args)
                        None => {
                            visited.insert(cur.clone(), curEval);
                        }
                        Some(v) => {
                            visited.insert(cur.clone(), v);
                        }
                    }
                }
                Some(_) => {}
            }
        }
        let ret = visited.get(&TNode::from(n)).cloned();
        Assert!(ret.as_ref().is_some_and(|r| !r.isNull()));
        ret.unwrap_or_default()
    }

    /// Has a call to assertDefinition been made? If this returns false, then
    /// the evaluate method is the same as calling the rewriter, and returning
    /// false if the result is non-constant.
    pub fn hasDefinitions(&self) -> bool {
        !self.d_funDefMap.borrow().is_empty()
    }

    /// Get definitions
    pub fn getDefinitions(&self) -> std::cell::Ref<'_, Vec<Node>> {
        self.d_funDefs.borrow()
    }

    /// Get definition for function symbol f, if it is cached by this class
    pub fn getDefinitionFor(&self, f: &Node) -> Node {
        match self.d_funDefMap.borrow().get(f) {
            Some(fdi) => fdi.d_quant.clone(),
            None => Node::null(),
        }
    }

    /// Get lambda for function symbol f, if it is cached by this class
    pub fn getLambdaFor(&self, f: &Node) -> Node {
        match self.d_funDefMap.borrow().get(f) {
            Some(fdi) => {
                let nm = self.base.nodeManager();
                nm.mkNode(
                    Kind::LAMBDA,
                    (&nm.mkNode(Kind::BOUND_VAR_LIST, &fdi.d_args), &fdi.d_body),
                )
            }
            None => Node::null(),
        }
    }
}
