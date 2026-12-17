//! Port of src/preprocessing/passes/normalize.{h,cpp}.
//!
//! Normalize the order, symbols and sorts of a benchmark for -o normalize.
//! Classes and occurrence lists index a single vector of NodeInfo. Symbols
//! are keyed directly by node id instead of its decimal string.

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::rc::Rc;

use crate::expr::cardinality_constraint::CardinalityConstraint;
use crate::expr::metakind::metakind;
use crate::expr::node_converter::NodeConverter;
use crate::expr::normalize_sort_converter::NormalizeSortNodeConverter;
use crate::preprocessing::assertion_pipeline::AssertionPipeline;
use crate::preprocessing::preprocessing_pass::{
    PreprocessingPass, PreprocessingPass_data, PreprocessingPassResult,
};
use crate::preprocessing::preprocessing_pass_context::PreprocessingPassContext;
use crate::util::hash::{HashMap, HashSet};
use crate::util::statistics_stats::{CodeTimer, TimerStat};
use crate::{Kind, Node, NodeManager, SkolemFlags, TypeNode};

struct NodeInfo {
    node: Node,
    encoding: String,
    role: HashMap<u64, i32>,
    varNames: Vec<u64>,
    id: usize,
}

/// Encode the DAG in reverse postorder, traversing children right to left.
/// A variable's role is the position of its first occurrence. Both visits
/// to a variable and references to it in a parent's encoding count.
fn getNodeInfo(root: &Node) -> NodeInfo {
    let mut visited = HashSet::default();
    let mut subtreeIdMap = HashMap::default();
    let mut symbolMap = HashMap::default();
    let mut role = HashMap::default();
    let mut cnt = 0;
    let mut record = |symbol, parent| {
        if parent != Kind::INST_ATTRIBUTE {
            role.entry(symbol).or_insert(cnt);
        }
        cnt += 1;
    };
    let mut nodeEncodings = Vec::new();
    let mut stack = vec![(root.clone(), root.getKind(), false)];
    while let Some((n, parent, post)) = stack.pop() {
        let k = n.getKind();
        if !post {
            if !visited.insert(n.clone()) {
                continue;
            }
            if n.isVar() {
                record(n.getId(), parent);
            } else if !n.isConst() {
                stack.push((n.clone(), parent, true));
                stack.extend(n.begin().map(|c| (Node::from(c), k, false)));
            }
            continue;
        }
        if n.hasOperator() {
            let op = n.getOperator();
            if op.isVar() {
                record(op.getId(), k);
            }
        }
        let id = subtreeIdMap.len() + 1;
        subtreeIdMap.insert(n.clone(), id);
        let mut enc = format!("{id}:{},", k.toString());
        for child in n.begin().rev() {
            if child.isConst() {
                write!(enc, "^{}^,", child.getId()).unwrap();
            } else if child.isVar() {
                record(child.getId(), k);
                let next = symbolMap.len() + 1;
                let varId = symbolMap.entry(child.getId()).or_insert(next);
                write!(enc, "{varId},").unwrap();
            } else {
                write!(enc, "|{}|,", subtreeIdMap[child]).unwrap();
            }
        }
        if n.getNumChildren() > 0 {
            enc.pop();
        }
        enc.push(';');
        nodeEncodings.push(enc);
    }
    let mut varNames: Vec<_> = role.keys().copied().collect();
    varNames.sort_by_key(|s| std::cmp::Reverse(role[s]));
    NodeInfo {
        node: root.clone(),
        encoding: nodeEncodings.into_iter().rev().collect(),
        role,
        varNames,
        id: 0,
    }
}

/// In each class, count the assertions missing this symbol, followed by
/// the sorted roles in the assertions containing it.
fn computeSuperpattern(
    symbol: u64,
    occurrences: &[usize],
    infos: &[NodeInfo],
    sizes: &[usize],
) -> Vec<Vec<i32>> {
    let mut patterns = vec![Vec::new(); sizes.len()];
    for &i in occurrences {
        let ni = &infos[i];
        patterns[ni.id].push(ni.role[&symbol]);
    }
    for (pat, size) in patterns.iter_mut().zip(sizes) {
        pat.sort();
        pat.insert(0, (size - pat.len()) as i32);
    }
    patterns
}

fn getEquivalenceClasses(infos: &mut [NodeInfo]) -> Vec<Vec<usize>> {
    let mut occurrences: HashMap<u64, Vec<usize>> = HashMap::default();
    let mut encodings = BTreeMap::new();
    for (i, ni) in infos.iter().enumerate() {
        for &s in &ni.varNames {
            occurrences.entry(s).or_default().push(i);
        }
        encodings
            .entry(&ni.encoding)
            .or_insert_with(Vec::new)
            .push(i);
    }
    let mut classes: Vec<_> = encodings.into_values().rev().collect();
    for (id, class) in classes.iter().enumerate() {
        for &i in class {
            infos[i].id = id;
        }
    }
    let sizes: Vec<_> = classes.iter().map(Vec::len).collect();
    let mut cache = HashMap::default();
    for class in &mut classes {
        class.sort_by(|&i, &j| {
            let a = &infos[i].varNames;
            let b = &infos[j].varNames;
            for (&x, &y) in a.iter().zip(b) {
                if x == y {
                    continue;
                }
                for s in [x, y] {
                    cache
                        .entry(s)
                        .or_insert_with(|| computeSuperpattern(s, &occurrences[&s], infos, &sizes));
                }
                let cmp = cache[&x].cmp(&cache[&y]);
                if cmp != Ordering::Equal {
                    return cmp;
                }
            }
            b.len().cmp(&a.len())
        });
    }
    classes
}

fn collectTypes(
    root: &Node,
    types: &mut Vec<TypeNode>,
    visited: &mut HashSet<Node>,
    mark: &mut HashSet<TypeNode>,
) {
    let mut add = |tn: TypeNode| {
        if mark.insert(tn.clone()) {
            types.push(tn);
        }
    };
    let mut visit = vec![root.clone()];
    while let Some(n) = visit.pop() {
        if !visited.insert(n.clone()) {
            continue;
        }
        add(n.getType(None));
        if n.getKind() == Kind::CARDINALITY_CONSTRAINT {
            add(n
                .getOperator()
                .getConst::<CardinalityConstraint>()
                .getType()
                .clone());
        }
        visit.extend(n.begin().map(Node::from));
    }
}

/// Shared left-to-right traversal for rename and renameQid. Visit the UF
/// operator before its arguments. Keep other parameterized operators intact.
fn renameDag(
    root: &Node,
    nm: &NodeManager,
    mut renameVar: impl FnMut(&Node, Kind) -> Node,
) -> Node {
    let mut normalized: HashMap<Node, Node> = HashMap::default();
    let mut stack = vec![(root.clone(), Kind::NULL_EXPR, false)];
    while let Some((n, parent, post)) = stack.pop() {
        if normalized.contains_key(&n) {
            continue;
        }
        let k = n.getKind();
        let ret = if n.isVar() {
            renameVar(&n, parent)
        } else if n.isConst() {
            n.clone()
        } else if !post {
            stack.push((n.clone(), parent, true));
            // Visiting the list first allocates quantified variables in
            // binder order, before any occurrences in the body.
            let childParent =
                if k == Kind::BOUND_VAR_LIST && matches!(parent, Kind::FORALL | Kind::EXISTS) {
                    parent
                } else {
                    k
                };
            stack.extend(n.begin().rev().map(|c| (Node::from(c), childParent, false)));
            if k == Kind::APPLY_UF {
                stack.push((n.getOperator(), k, false));
            }
            continue;
        } else {
            let mut children = Vec::new();
            if k == Kind::APPLY_UF {
                children.push(normalized[&n.getOperator()].clone());
            } else if n.getMetaKind() == metakind::PARAMETERIZED {
                children.push(n.getOperator());
            }
            children.extend(n.begin().map(|c| normalized[c].clone()));
            nm.mkNode(k, &children)
        };
        normalized.insert(n, ret);
    }
    normalized.remove(root).unwrap()
}

pub struct Normalize {
    base: PreprocessingPass_data,
    d_passTime: TimerStat,
}

impl Normalize {
    pub fn new(c: &Rc<PreprocessingPassContext>) -> Self {
        let base = PreprocessingPass_data::new(c, "normalize");
        let d_passTime = base
            .base
            .statisticsRegistry()
            .registerTimer("Normalize::pass_time", None);
        Self { base, d_passTime }
    }
}

impl PreprocessingPass for Normalize {
    fn PreprocessingPass_data(&self) -> &PreprocessingPass_data {
        &self.base
    }

    fn applyInternal(&self, ap: &mut AssertionPipeline) -> PreprocessingPassResult {
        let _timer = CodeTimer::new(&self.d_passTime, None);
        let nm = self.base.base.nodeManager();
        let pc = self.base.preprocContext();
        let mut infos = Vec::new();
        for n in ap.r#ref() {
            if (n.getKind() == Kind::EQUAL && n[0] == n[1])
                || (n.isConst() && n.getType(None).isBoolean() && *n.getConst::<bool>())
            {
                continue;
            }
            infos.push(getNodeInfo(n));
        }
        let mut classes = getEquivalenceClasses(&mut infos);
        let mut types = Vec::new();
        let mut visited = HashSet::default();
        let mut mark = HashSet::default();
        for &i in classes.iter().flatten() {
            collectTypes(&infos[i].node, &mut types, &mut visited, &mut mark);
        }
        let mut normalizedSorts = HashMap::default();
        for tn in types {
            if tn.isUninterpretedSort() && tn.getNumChildren() == 0 {
                let name = format!("S{:08}", normalizedSorts.len());
                normalizedSorts.insert(tn, nm.mkSort_name(&name, None));
            }
        }
        let sortNormalizer = NormalizeSortNodeConverter::new(normalizedSorts, &nm);
        let skm = nm.getSkolemManager();
        let exact = Some(SkolemFlags::SKOLEM_EXACT_NAME);
        // cvc5's static counters survive reset (docs/cvc5-changes.md,
        // "Normalization remembers earlier benchmarks"). Count free names
        // and qids per benchmark. Bound names restart per assertion.
        let mut freeVar2node: HashMap<Node, Node> = HashMap::default();
        let mut normalizedName = HashMap::default();
        let mut hasQID = false;
        for &i in classes.iter().flatten() {
            let mut boundVarCounter = 0;
            infos[i].node = renameDag(&infos[i].node, &nm, |n, parent| {
                hasQID |= parent == Kind::INST_ATTRIBUTE;
                if n.getKind() == Kind::BOUND_VARIABLE {
                    let name = format!("u{boundVarCounter:08}");
                    boundVarCounter += 1;
                    let ret = NodeManager::mkBoundVar(
                        &name,
                        &sortNormalizer.convertType(&n.getType(None)),
                    );
                    if !matches!(parent, Kind::FORALL | Kind::EXISTS) {
                        normalizedName.insert(n.getId(), name);
                    }
                    return ret;
                }
                if let Some(ret) = freeVar2node.get(n) {
                    return ret.clone();
                }
                let name = format!("v{:08}", freeVar2node.len());
                let tn = n.getType(None);
                let substVar = skm.mkDummySkolem(&name, &tn, exact);
                let ret = skm.mkDummySkolem(&name, &sortNormalizer.convertType(&tn), exact);
                pc.addSubstitution(n, &substVar, None);
                normalizedName.insert(n.getId(), name);
                freeVar2node.insert(n.clone(), ret.clone());
                ret
            });
        }
        for class in &mut classes {
            class.sort_by(|&i, &j| {
                for (x, y) in infos[i].varNames.iter().zip(&infos[j].varNames) {
                    let cmp = normalizedName.get(x).cmp(&normalizedName.get(y));
                    if cmp != Ordering::Equal {
                        return cmp;
                    }
                }
                Ordering::Equal
            });
        }
        if hasQID {
            let mut qidRenamed = HashMap::default();
            for &i in classes.iter().flatten() {
                infos[i].node = renameDag(&infos[i].node, &nm, |n, parent| {
                    if parent != Kind::INST_ATTRIBUTE {
                        return n.clone();
                    }
                    let id = qidRenamed.len() + 1;
                    qidRenamed
                        .entry(n.clone())
                        .or_insert_with(|| {
                            skm.mkDummySkolem(&format!("q{id:08}"), &n.getType(None), exact)
                        })
                        .clone()
                });
            }
        }
        for (idx, &i) in classes.iter().flatten().enumerate() {
            ap.replace(idx, &infos[i].node, None, None);
        }
        ap.resize(infos.len());
        PreprocessingPassResult::NO_CONFLICT
    }
}
