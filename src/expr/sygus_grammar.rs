//! Port of src/expr/sygus_grammar.{h,cpp}.
//!
//! A class for constructing SyGuS grammars.
//!
//! eikon: the constructor of the non-terminals is `new`, and the one that
//! reconstructs a grammar from a sygus datatype `new_sdt`. A copy is `Clone`.
//! `std::hash<SygusGrammar>` is `SygusGrammarHashFunction`. Two places
//! iterate a hash table, whose order is eikon's own (docs/porting.md, "Hash
//! tables iterate in their own order"): `new_sdt` takes the subfield types of
//! each datatype in the order of `DType::getSubfieldTypes`, so the
//! non-terminals of a grammar of more than two may be in another order than
//! cvc5's, and the hash combines the rules of the non-terminals in the order
//! of `d_rules`, so its value is not cvc5's.

use std::collections::BTreeMap;

use crate::Assert;
use crate::base::ostream::stringstream;
use crate::expr::dtype::DType;
use crate::expr::internal_skolem_id::InternalSkolemId;
use crate::expr::kind::Kind;
use crate::expr::metakind::metakind;
use crate::expr::node::{Node, NodeHashFunction};
use crate::expr::node_builder::NodeBuilder;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::{TypeNode, TypeNodeHashFunction};
use crate::printer::smt2::smt2_printer::Smt2Printer;
use crate::stream;
use crate::theory::datatypes::utils;
use crate::util::hash::{HashMap, HashSet, fnv1a};

/// A Sygus Grammar. This class can be used to define a context-free grammar
/// of Nodes. Its interface coincides with the definition of grammars
/// (``GrammarDef``) in the SyGuS IF 2.1 standard.
#[derive(Clone)]
pub struct SygusGrammar {
    /// Input variables to the corresponding function/invariant to synthesize.
    d_sygusVars: Vec<Node>,
    /// The non-terminal symbols of this grammar.
    d_ntSyms: Vec<Node>,
    /// Mapping from non-terminal symbols to their production rules.
    d_rules: HashMap<Node, Vec<Node>>,
    /// The datatype type constructed by this grammar.
    d_datatype: TypeNode,
}

impl SygusGrammar {
    /// Constructor.
    /// @param sygusVars The input variables to synth-fun/synth-var.
    /// @param ntSyms The non-terminals of this grammar.
    pub fn new(sygusVars: &[Node], ntSyms: &[Node]) -> SygusGrammar {
        let mut d_rules: HashMap<Node, Vec<Node>> = HashMap::default();
        for ntSym in ntSyms {
            d_rules.entry(ntSym.clone()).or_default();
        }
        SygusGrammar {
            d_sygusVars: sygusVars.to_vec(),
            d_ntSyms: ntSyms.to_vec(),
            d_rules,
            d_datatype: TypeNode::null(),
        }
    }

    /// Reconstruct grammar from sygus datatype
    pub fn new_sdt(sygusVars: &[Node], sdt: &TypeNode) -> SygusGrammar {
        let mut g = SygusGrammar {
            d_sygusVars: sygusVars.to_vec(),
            d_ntSyms: Vec::new(),
            d_rules: HashMap::default(),
            d_datatype: TypeNode::null(),
        };
        Assert!(sdt.isSygusDatatype());
        let mut tnlist: Vec<TypeNode> = Vec::new();
        // ensure that sdt is first
        tnlist.push(sdt.clone());
        let mut ntsyms: BTreeMap<TypeNode, Node> = BTreeMap::new();
        let mut i = 0;
        while i < tnlist.len() {
            let tn = tnlist[i].clone();
            Assert!(tn.isSygusDatatype());
            let dt = tn.getDType();
            let mut ss = stringstream::new();
            stream!(&mut ss, dt.getName());
            let v = NodeManager::mkBoundVar(&ss.str(), &dt.getSygusType());
            ntsyms.insert(tn, v.clone());
            g.d_ntSyms.push(v.clone());
            g.d_rules.entry(v).or_default();
            // process the subfield types
            let tns: HashSet<TypeNode> = dt.getSubfieldTypes();
            for tnsc in &tns {
                if tnsc.isSygusDatatype() && !tnlist.contains(tnsc) {
                    tnlist.push(tnsc.clone());
                }
            }
            i += 1;
        }
        for tn in &tnlist {
            if !tn.isSygusDatatype() {
                continue;
            }
            let nts = ntsyms[tn].clone();
            let dt = tn.getDType();
            for i in 0..dt.getNumConstructors() {
                let cons = dt.index(i);
                if cons.isSygusAnyConstant() {
                    g.addAnyConstant(&nts, &cons.index(0).getRangeType());
                    continue;
                }
                let op = cons.getSygusOp();
                let mut args: Vec<Node> = Vec::new();
                for j in 0..cons.getNumArgs() {
                    let argType = cons.index(j).getRangeType();
                    let itn = ntsyms.get(&argType);
                    Assert!(
                        itn.is_some(),
                        "Missing {} in {}",
                        argType.toString(),
                        op.toString()
                    );
                    args.push(itn.expect("the non-terminal of an argument").clone());
                }
                let rule = utils::mkSygusTerm_op(&op, &args, Some(true));
                g.addRule(&nts, &rule);
            }
        }
        g
    }

    /// Add \p rule to the set of rules corresponding to \p ntSym.
    /// @param ntSym The non-terminal to which the rule is added.
    /// @param rule The rule to add.
    pub fn addRule(&mut self, ntSym: &Node, rule: &Node) {
        Assert!(self.d_rules.contains_key(ntSym));
        Assert!(rule.getType(None).isInstanceOf(&ntSym.getType(None)));
        // avoid duplication
        let rs = self.d_rules.entry(ntSym.clone()).or_default();
        if !rs.contains(rule) {
            rs.push(rule.clone());
        }
    }

    /// Add \p rules to the set of rules corresponding to \p ntSym.
    /// @param ntSym The non-terminal to which the rules are added.
    /// @param rules The rules to add.
    pub fn addRules(&mut self, ntSym: &Node, rules: &[Node]) {
        for rule in rules {
            self.addRule(ntSym, rule);
        }
    }

    /// Allow \p ntSym to be an arbitrary constant of type \p tn.
    /// @param ntSym The non-terminal allowed to be any constant.
    /// @param tn The type of allowed constants.
    pub fn addAnyConstant(&mut self, ntSym: &Node, tn: &TypeNode) {
        Assert!(self.d_rules.contains_key(ntSym));
        Assert!(tn.isInstanceOf(&ntSym.getType(None)));
        let nm = tn.getNodeManager();
        let sm = nm.getSkolemManager();
        let anyConst = sm.mkInternalSkolemFunction(InternalSkolemId::SYGUS_ANY_CONSTANT, tn, None);
        self.addRule(ntSym, &anyConst);
    }

    /// Allow \p ntSym to be any input variable to corresponding
    /// synth-fun/synth-inv with the same type as \p ntSym.
    /// @param ntSym The non-terminal allowed to be any input variable.
    pub fn addAnyVariable(&mut self, ntSym: &Node) {
        Assert!(self.d_rules.contains_key(ntSym));
        // each variable of appropriate type becomes a rule.
        for v in self.d_sygusVars.clone() {
            if v.getType(None).isInstanceOf(&ntSym.getType(None)) {
                self.addRule(ntSym, &v);
            }
        }
    }

    /// Remove \p rule from the set of rules corresponding to \p ntSym.
    /// @param ntSym The non-terminal from which the rule is removed.
    /// @param rule The rule to remove. This must be a rule that occurs
    /// in the list of rules for ntSym.
    pub fn removeRule(&mut self, ntSym: &Node, rule: &Node) {
        let itr = self.d_rules.get_mut(ntSym);
        Assert!(itr.is_some());
        let rules = itr.expect("the rules of a non-terminal");
        let it = rules.iter().position(|r| r == rule);
        Assert!(it.is_some());
        rules.remove(it.expect("a rule of the non-terminal"));
    }

    /// @return The resolved datatype of the Start symbol of the grammar.
    pub fn resolve(&mut self, allowAny: Option<bool>) -> TypeNode {
        let allowAny = allowAny.unwrap_or(false);
        if !self.isResolved() {
            Assert!(!self.d_ntSyms.is_empty());
            let nm = self.d_ntSyms[0].getNodeManager();
            let mut bvl = Node::null();
            if !self.d_sygusVars.is_empty() {
                bvl = nm.mkNode(Kind::BOUND_VAR_LIST, &self.d_sygusVars);
            }
            let mut ntsToUnres: HashMap<Node, TypeNode> = HashMap::default();
            for ntSym in &self.d_ntSyms {
                // make the unresolved type, used for referencing the final version of
                // the ntSym's datatype
                ntsToUnres
                    .entry(ntSym.clone())
                    .or_insert_with(|| nm.mkUnresolvedDatatypeSort(&ntSym.getName(), None));
            }
            // Set of non-terminals that can be arbitrary constants.
            let mut allowConsts: HashSet<Node> = HashSet::default();
            // push the rules into the sygus datatypes
            let mut dts: Vec<DType> = Vec::new();
            for ntSym in &self.d_ntSyms {
                // make the datatype, which encodes terms generated by this non-terminal
                let dt = DType::new(ntSym.getName());

                for rule in self.d_rules.entry(ntSym.clone()).or_default().iter() {
                    if rule.getKind() == Kind::SKOLEM
                        && rule.getInternalSkolemId() == InternalSkolemId::SYGUS_ANY_CONSTANT
                    {
                        allowConsts.insert(ntSym.clone());
                    }
                    addSygusConstructor(&dt, rule, &self.d_ntSyms, &ntsToUnres);
                }
                let allowConst = allowConsts.contains(ntSym);
                dt.setSygus(&ntSym.getType(None), &bvl, allowConst || allowAny, allowAny);
                // We can be in a case where the only rule specified was (Variable T)
                // and there are no variables of type T, in which case this is a bogus
                // grammar. This results in the error below.
                Assert!(
                    dt.getNumConstructors() != 0,
                    "Grouped rule listing for {} produced an empty rule list",
                    dt.getName()
                );
                dts.push(dt);
            }
            self.d_datatype = nm.mkMutualDatatypeTypes(&dts)[0].clone();
        }
        // return the first datatype
        self.d_datatype.clone()
    }

    /// @return whether or not this grammar is resolved.
    pub fn isResolved(&self) -> bool {
        !self.d_datatype.isNull()
    }

    /// @return The sygus variables of this grammar.
    pub fn getSygusVars(&self) -> &Vec<Node> {
        &self.d_sygusVars
    }

    /// @return The non-terminal symbols of this grammar.
    pub fn getNtSyms(&self) -> &Vec<Node> {
        &self.d_ntSyms
    }

    /// @return The rules for non-terminal ntSym
    pub fn getRulesFor(&self, ntSym: &Node) -> &Vec<Node> {
        let itr = self.d_rules.get(ntSym);
        Assert!(itr.is_some());
        itr.expect("the rules of a non-terminal")
    }

    /// @return A string representation of this grammar.
    pub fn toString(&self) -> String {
        // clone this grammar before printing it to avoid freezing it.
        Smt2Printer::sygusGrammarString(&self.clone().resolve(None))
    }

    /// Get lambda for rule. This returns a lambda of the form
    ///   (lambda (x1...xn) r')
    /// where r' is the result of replacing each occurrence of a non-terminal
    /// from this grammar in r by a fresh variable. All variables introduced in
    /// this way are included in x1...xn. An entry is added to ntSymMap for each
    /// variable xi mapping it to the non-terminal that it replaced.
    /// Returns r itself if it has no non-terminals.
    pub fn getLambdaForRule(&self, r: &Node, ntSymMap: &mut BTreeMap<Node, Node>) -> Node {
        let mut args: Vec<Node> = Vec::new();
        let rp = purifySygusGNode(r, &mut args, ntSymMap, &self.d_ntSyms);
        if !args.is_empty() {
            let nm = r.getNodeManager();
            return nm.mkNode(Kind::LAMBDA, (&nm.mkNode(Kind::BOUND_VAR_LIST, &args), &rp));
        }
        r.clone()
    }

    /// Determine if any rules have been added to this grammar.
    /// @return True if rules have been added.
    pub fn hasRules(&self) -> bool {
        for r in self.d_rules.values() {
            if !r.is_empty() {
                return true;
            }
        }
        false
    }
}

/// Purify SyGuS grammar node.
///
/// This returns a node where all occurrences of non-terminal symbols (those in
/// the domain of \p ntsToUnres) are replaced by fresh variables. For each
/// variable replaced in this way, we add the fresh variable it is replaced with
/// to \p args, and the unresolved types corresponding to the non-terminal symbol
/// to \p cargs (constructor args). In other words, \p args contains the free
/// variables in the node returned by this method (which should be bound by a
/// lambda), and \p cargs contains the types of the arguments of the sygus
/// constructor.
///
/// @param n The node to purify.
/// @param args The free variables in the node returned by this method.
/// @param ntSymMap Map from each variable in args to the non-terminal they were
/// introduced for.
/// @param nts The list of non-terminal symbols
/// @return The purfied node.
fn purifySygusGNode(
    n: &Node,
    args: &mut Vec<Node>,
    ntSymMap: &mut BTreeMap<Node, Node>,
    nts: &[Node],
) -> Node {
    let nm = n.getNodeManager();
    // if n is non-terminal
    if nts.contains(n) {
        let ret = NodeManager::mkBoundVar_type(&n.getType(None));
        ntSymMap.insert(ret.clone(), n.clone());
        args.push(ret.clone());
        return ret;
    }
    let mut pchildren: Vec<Node> = Vec::new();
    let mut childChanged = false;
    for i in 0..n.getNumChildren() {
        let ptermc = purifySygusGNode(&Node::from(&n[i]), args, ntSymMap, nts);
        childChanged = childChanged || ptermc != n[i];
        pchildren.push(ptermc);
    }
    if !childChanged {
        return n.clone();
    }
    if n.getMetaKind() == metakind::PARAMETERIZED {
        // it's an indexed operator so we should provide the op
        let mut nb = NodeBuilder::new(&n.getNodeManager(), Some(n.getKind()));
        nb <<= &n.getOperator();
        nb.append(&pchildren);
        nb.constructNode()
    } else {
        nm.mkNode(n.getKind(), &pchildren)
    }
}

fn isId(n: &Node) -> bool {
    n.getKind() == Kind::LAMBDA && n[0].getNumChildren() == 1 && n[0][0] == n[1]
}

/// Add \p rule to the set of constructors of \p dt.
///
/// @param dt The datatype to which the rule is added.
/// @param rule The rule to add.
/// @param ntsToUnres Mapping from non-terminals to their unresolved types.
fn addSygusConstructor(
    dt: &DType,
    rule: &Node,
    nts: &[Node],
    ntsToUnres: &HashMap<Node, TypeNode>,
) {
    let nm = rule.getNodeManager();
    let mut ss = stringstream::new();
    if rule.getKind() == Kind::SKOLEM
        && rule.getInternalSkolemId() == InternalSkolemId::SYGUS_ANY_CONSTANT
    {
        stream!(&mut ss, dt.getName(), "_any_constant");
        dt.addSygusConstructor(rule, &ss.str(), &[rule.getType(None)], Some(0));
    } else {
        let mut args: Vec<Node> = Vec::new();
        let mut ntSymMap: BTreeMap<Node, Node> = BTreeMap::new();
        let mut op = purifySygusGNode(rule, &mut args, &mut ntSymMap, nts);
        let mut cargs: Vec<TypeNode> = Vec::new();
        for a in &args {
            Assert!(ntSymMap.contains_key(a));
            let na = &ntSymMap[a];
            let it = ntsToUnres.get(na);
            Assert!(it.is_some());
            cargs.push(it.expect("the unresolved type of a non-terminal").clone());
        }
        stream!(&mut ss, op.getKind());
        if !args.is_empty() {
            let lbvl = nm.mkNode(Kind::BOUND_VAR_LIST, &args);
            op = nm.mkNode(Kind::LAMBDA, (&lbvl, &op));
        }
        // assign identity rules a weight of 0.
        dt.addSygusConstructor(&op, &ss.str(), &cargs, Some(if isId(&op) { 0 } else { -1 }));
    }
}

/// `std::hash<SygusGrammar>`
pub struct SygusGrammarHashFunction;

impl SygusGrammarHashFunction {
    pub fn hash(grammar: &SygusGrammar) -> usize {
        let mut ret: u64 = fnv1a::offsetBasis;
        for v in &grammar.d_sygusVars {
            ret = fnv1a::fnv1a_64(ret, Some(NodeHashFunction::hash(&v.into()) as u64));
        }
        for nts in &grammar.d_ntSyms {
            ret = fnv1a::fnv1a_64(ret, Some(NodeHashFunction::hash(&nts.into()) as u64));
        }
        for (first, second) in &grammar.d_rules {
            let mut rhash: u64 = fnv1a::offsetBasis;
            for n in second {
                rhash = fnv1a::fnv1a_64(rhash, Some(NodeHashFunction::hash(&n.into()) as u64));
            }
            rhash = fnv1a::fnv1a_64(rhash, Some(NodeHashFunction::hash(&first.into()) as u64));
            ret = fnv1a::fnv1a_64(ret, Some(rhash));
        }
        fnv1a::fnv1a_64(
            ret,
            Some(TypeNodeHashFunction::hash(&grammar.d_datatype) as u64),
        ) as usize
    }
}
