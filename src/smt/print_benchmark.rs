//! Port of src/smt/print_benchmark.{h,cpp}.
//!
//! Print benchmark utility.
//!
//! eikon: a sort declaration prints the sort as the converter converts it,
//! where cvc5 converts it and prints the original (docs/cvc5-changes.md,
//! "Code that nothing reaches", `ctnp`; no converter converts sorts today).
//! The converter, which cvc5's utility points to without owning, is a
//! `Weak`. `printDeclarationsFrom` takes the stream for definitions as an
//! `Option`, `None` meaning the stream for declarations (docs/porting.md,
//! "Streams").
//!
//! Left out, as safe mode cannot reach them (docs/porting.md, "Safe mode
//! decides the scope"):
//! - recursive function definitions, which safe mode rejects: their
//!   `forall` definitions, `recDefs` and `toStreamCmdDefineFunctionRec`. A
//!   `forall` given as a definition is unhandled, as any other form is;
//! - nullable datatypes, which safe mode rejects.

use std::rc::{Rc, Weak};

use crate::attribute;
use crate::base::ostream::ostream;
use crate::base::pointer::Pointer;
use crate::expr::node::{Node, TNode};
use crate::expr::node_algorithm::{getSymbols_visited, getTypes_visited};
use crate::expr::node_converter::NodeConverter;
use crate::expr::node_manager::NodeManager;
use crate::expr::type_node::TypeNode;
use crate::options::io_utils;
use crate::printer::printer::Printer;
use crate::util::hash::{HashMap, HashSet};
use crate::{Assert, Kind, SkolemId, Warning};

/// Attribute true for symbols that should be excluded from the output of
/// this utility.
struct BenchmarkNoPrintAttributeId;
attribute!(BenchmarkNoPrintAttribute = Attribute<BenchmarkNoPrintAttributeId, bool>);

/// A utility for printing a benchmark. This utility requires no bookkeeping
/// about which commands have been executed. It reconstructs the set of
/// commands that would have been required for generating a benchmark based on
/// a list of nodes.
pub struct PrintBenchmark {
    /// Pointer to the node manager
    d_nm: Rc<NodeManager>,
    /// Pointer to the printer we are using, which is responsible for printing
    /// individual commands.
    d_printer: Rc<dyn Printer>,
    /// True if declarations should be sorted wrt node id.
    d_sorted: bool,
    /// (Optional) node converter
    d_converter: Option<Weak<dyn NodeConverter>>,
}

impl PrintBenchmark {
    /// Constructor.
    /// @param nm     The associated node manager.
    /// @param p      The associated printer.
    /// @param sorted True if declarations should be sorted wrt node id.
    /// @param c      The (optional) node converter.
    pub fn new(
        nm: &Rc<NodeManager>,
        p: &Rc<dyn Printer>,
        sorted: Option<bool>,
        c: Option<&Rc<dyn NodeConverter>>,
    ) -> Self {
        Self {
            d_nm: nm.clone(),
            d_printer: p.clone(),
            d_sorted: sorted.unwrap_or(true),
            d_converter: c.map(Rc::downgrade),
        }
    }

    /// Print the declarations and definitions from a set of definitions and
    /// terms.
    ///
    /// @param outDecl The output stream to print the declarations on
    /// @param outDef The output stream to print the definitions on, `None`
    /// for outDecl.
    /// @param def The definitions to print.
    /// @param term The terms to print declarations and definitions from.
    /// @param skipDefs If non-null, the symbols whose (non-recursive)
    /// definitions are printed by the caller. These are neither defined nor
    /// declared here.
    pub fn printDeclarationsFrom(
        &self,
        outDecl: &mut dyn ostream,
        mut outDef: Option<&mut dyn ostream>,
        defs: &[Node],
        terms: &[Node],
        skipDefs: Option<&HashSet<Node>>,
    ) {
        let mut unorderedTypes: HashSet<TypeNode> = HashSet::default();
        let mut typeVisited: HashSet<TNode> = HashSet::default();
        for a in defs {
            getTypes_visited(&TNode::from(a), &mut unorderedTypes, &mut typeVisited);
        }
        for a in terms {
            getTypes_visited(&TNode::from(a), &mut unorderedTypes, &mut typeVisited);
        }
        let mut types: Vec<TypeNode> = unorderedTypes.into_iter().collect();
        if self.d_sorted {
            // We want to print declarations in a deterministic order,
            // independent of the implementation of data structures. Hence, we
            // insert into a vector and reorder. Note that collecting the types
            // in an std::unordered_map, then inserting them into a vector and
            // sorting the vector is faster than immediately using an std::set
            // instead.
            types.sort();
        }
        // print the declared types first
        let mut alreadyPrintedDeclSorts: HashSet<TypeNode> = HashSet::default();
        for st in &types {
            // note that we must get all "component types" of a type, so that
            // e.g. U is printed as a sort declaration when we have type
            // (Array U Int).
            // get all connected datatypes to this one
            let mut connectedTypes: Vec<TypeNode> = Vec::new();
            self.getConnectedSubfieldTypes(st, &mut connectedTypes, &mut alreadyPrintedDeclSorts);
            // now, separate into sorts and datatypes
            let mut datatypeBlock: Vec<TypeNode> = Vec::new();
            for ctn in &connectedTypes {
                if ctn.isRawSymbolType() {
                    // Raw symbol types are used as atoms in larger type
                    // expressions. They are not declared as ordinary sort
                    // symbols.
                    continue;
                }
                if (ctn.isUninterpretedSort() && ctn.getNumChildren() == 0)
                    || ctn.isUninterpretedSortConstructor()
                {
                    let mut ctnp = ctn.clone();
                    if let Some(c) = &self.d_converter {
                        ctnp = c.get().convertType(&ctnp);
                    }
                    // eikon: prints the converted sort, where cvc5 prints
                    // `ctn` (docs/cvc5-changes.md, "Code that nothing
                    // reaches").
                    self.d_printer.toStreamCmdDeclareType_type(outDecl, &ctnp);
                    crate::stream!(&mut *outDecl, "\n");
                } else if ctn.isDatatype() && !ctn.isTuple() {
                    datatypeBlock.push(ctn.clone());
                }
            }
            // Print each set of mutually recursive datatypes (those reachable
            // from one another) as its own block. Sorting by the number of
            // reachable types ensures dependencies are printed first.
            let mut reach: HashMap<TypeNode, HashSet<TypeNode>> = HashMap::default();
            for dt in &datatypeBlock {
                let mut reachable: Vec<TypeNode> = Vec::new();
                let mut processed: HashSet<TypeNode> = HashSet::default();
                self.getConnectedSubfieldTypes(dt, &mut reachable, &mut processed);
                reach.entry(dt.clone()).or_default().extend(reachable);
            }
            datatypeBlock.sort_by_key(|t| reach[t].len());
            let mut printed: HashSet<TypeNode> = HashSet::default();
            for dt in &datatypeBlock {
                if printed.contains(dt) {
                    continue;
                }
                let mut block: Vec<TypeNode> = Vec::new();
                for odt in &datatypeBlock {
                    if reach[dt].contains(odt) && reach[odt].contains(dt) {
                        block.push(odt.clone());
                        printed.insert(odt.clone());
                    }
                }
                self.d_printer
                    .toStreamCmdDatatypeDeclaration(outDecl, &block);
                crate::stream!(&mut *outDecl, "\n");
            }
        }

        // global visited cache for expr::getSymbols calls
        let mut visited: HashSet<TNode> = HashSet::default();

        // print the definitions
        let mut defMap: HashMap<Node, (bool, Node)> = HashMap::default();
        let mut defSyms: Vec<Node> = Vec::new();
        // first, record all the defined symbols
        for a in defs {
            let mut isRec = false;
            let mut defSym = Node::null();
            let mut defBody = Node::null();
            if !self.decomposeDefinition(a, &mut isRec, &mut defSym, &mut defBody) {
                continue;
            }
            if !defSym.isNull() {
                Assert!(!defMap.contains_key(&defSym));
                defMap.insert(defSym.clone(), (isRec, defBody));
                defSyms.push(defSym);
            }
        }
        // go back and print the definitions
        let mut alreadyPrintedDecl: HashSet<Node> = HashSet::default();
        let mut alreadyPrintedDef: HashSet<Node> = HashSet::default();

        for s in &defSyms {
            let mut ordinaryDefs: Vec<Node> = Vec::new();
            let mut unorderedSyms: HashSet<Node> = HashSet::default();
            self.getConnectedDefinitions(
                s,
                &mut ordinaryDefs,
                &mut unorderedSyms,
                &defMap,
                &mut alreadyPrintedDef,
                &mut visited,
            );
            let mut syms: Vec<Node> = unorderedSyms.into_iter().collect();
            if self.d_sorted {
                // We want to print declarations in a deterministic order,
                // independent of the implementation of data structures.
                syms.sort();
            }
            // print the declarations that are encountered for the first time
            // in this block
            self.printDeclaredFuns(outDecl, &syms, &mut alreadyPrintedDecl);
            // In general, we cannot sort the ordinary definitions since they
            // were added to the vector in an order which ensures the functions
            // they depend on are defined first.
            //
            // print the ordinary definitions
            for f in &ordinaryDefs {
                // a definition is also a declaration
                alreadyPrintedDecl.insert(f.clone());
                if skipDefs.is_some_and(|sd| sd.contains(f)) {
                    // printed by the caller
                    continue;
                }
                let itd = defMap.get(f);
                Assert!(itd.is_some());
                let itd = itd.expect("a definition of the symbol");
                Assert!(!itd.0);
                let mut def = itd.1.clone();
                if let Some(c) = &self.d_converter {
                    def = c.get().convert(&def, None);
                }
                let out: &mut dyn ostream = match outDef.as_deref_mut() {
                    Some(o) => o,
                    None => &mut *outDecl,
                };
                self.d_printer
                    .toStreamCmdDefineFunction_lambda(out, f, &def);
                crate::stream!(&mut *out, "\n");
            }
        }

        // print the remaining declared symbols
        let mut unorderedSyms: HashSet<Node> = HashSet::default();
        for a in terms {
            getSymbols_visited(&TNode::from(a), &mut unorderedSyms, &mut visited);
        }
        let mut syms: Vec<Node> = unorderedSyms.into_iter().collect();
        if self.d_sorted {
            // We want to print declarations in a deterministic order,
            // independent of the implementation of data structures.
            syms.sort();
        }
        self.printDeclaredFuns(outDecl, &syms, &mut alreadyPrintedDecl);
    }

    /// Print assertions. This prints a parsable set of commands on the output
    /// stream out that defines functions in defs, and asserts assertions. It
    /// does not print a set-logic or check-sat command.
    ///
    /// Each node in defs is of the form (= s t), where s is a
    /// (non-recursively) defined function, where the term t may be a lambda
    /// if s has non-zero arity.
    pub fn printAssertions(&self, out: &mut dyn ostream, defs: &[Node], assertions: &[Node]) {
        self.printDeclarationsFrom(out, None, defs, assertions, None);
        // print the assertions
        for a in assertions {
            let mut ap = a.clone();
            if let Some(c) = &self.d_converter {
                ap = c.get().convert(&ap, None);
            }
            self.d_printer.toStreamCmdAssert(out, &ap);
            crate::stream!(&mut *out, "\n");
        }
    }

    /// Print assertions, without special handling of defined functions.
    pub fn printAssertions_nodefs(&self, out: &mut dyn ostream, assertions: &[Node]) {
        self.printAssertions(out, &[], assertions);
    }

    /// Print benchmark, which prints a parsable benchmark on the output
    /// stream out. It relies on the printAssertions method above, as well as
    /// printing the logic based on given string and a final check-sat
    /// command.
    ///
    /// For the best printing, defs should be given in the order in which
    /// the symbols were declared. If this is not the case, then we may e.g.
    /// group blocks of definitions that were not grouped in the input.
    pub fn printBenchmark(
        &self,
        out: &mut dyn ostream,
        logic: &str,
        defs: &[Node],
        assertions: &[Node],
    ) {
        self.d_printer.toStreamCmdSetBenchmarkLogic(out, logic);
        crate::stream!(&mut *out, "\n");
        self.printAssertions(out, defs, assertions);
        self.d_printer.toStreamCmdCheckSat(out);
        crate::stream!(&mut *out, "\n");
    }

    /// Mark that the given symbol should not be printed in benchmark outputs.
    pub fn markNoPrint(sym: &Node) {
        sym.setAttribute(BenchmarkNoPrintAttribute, true);
    }

    /// print declared symbols in funs but not processed; updates processed to
    /// include what was printed
    fn printDeclaredFuns(
        &self,
        out: &mut dyn ostream,
        funs: &[Node],
        alreadyPrinted: &mut HashSet<Node>,
    ) {
        let printSkolemDefs = io_utils::getPrintSkolemDefinitions(out);
        let sm = self.d_nm.getSkolemManager();
        for f in funs {
            Assert!(f.isVar());
            // do not print selectors, constructors, testers, updaters
            let ft = f.getType(None);
            if ft.isDatatypeSelector()
                || ft.isDatatypeConstructor()
                || ft.isDatatypeTester()
                || ft.isDatatypeUpdater()
            {
                continue;
            }
            // don't print symbols that have been marked
            if f.getAttribute(BenchmarkNoPrintAttribute) {
                continue;
            }
            // if print skolem definitions is true, we shouldn't print
            // declarations for (exported) skolems, as they are printed as
            // parsable terms.
            if printSkolemDefs
                && f.getKind() == Kind::SKOLEM
                && sm.getId(&TNode::from(f)) != SkolemId::INTERNAL
            {
                continue;
            }
            if !alreadyPrinted.contains(f) {
                self.d_printer.toStreamCmdDeclareFunction_var(out, f);
                crate::stream!(&mut *out, "\n");
            }
        }
        alreadyPrinted.extend(funs.iter().cloned());
    }

    /// Get the connected types. This traverses subfield types of datatypes
    /// and adds to connectedTypes everything that is necessary for printing
    /// tn.
    ///
    /// @param tn The type to traverse
    /// @param connectedTypes The types that tn depends on
    /// @param process The types we have already processed. We update this
    /// set with those added to connectedTypes.
    fn getConnectedSubfieldTypes(
        &self,
        tn: &TypeNode,
        connectedTypes: &mut Vec<TypeNode>,
        processed: &mut HashSet<TypeNode>,
    ) {
        if processed.contains(tn) {
            return;
        }
        processed.insert(tn.clone());
        if tn.isParametricDatatype() {
            let dt = tn.getDType();
            // ignore its parameters
            for i in 0..dt.getNumParameters() {
                processed.insert(dt.getParameter(i));
            }
            // we do not process the datatype here, instead we will traverse
            // to the head of the parameteric datatype (tn[0]), which will
            // subsequently process its subfield types.
        } else {
            connectedTypes.push(tn.clone());
            if tn.isDatatype() {
                let subfieldTypes = tn.getDType().getSubfieldTypes();
                for ctn in &subfieldTypes {
                    self.getConnectedSubfieldTypes(ctn, connectedTypes, processed);
                }
            }
        }
        for i in 0..tn.getNumChildren() {
            self.getConnectedSubfieldTypes(&tn.index(i), connectedTypes, processed);
        }
    }

    /// Get connected definitions for symbol v.
    ///
    /// @param ordinaryDefs The non-recursive definitions that v depends on
    /// @param syms The declared symbols that v depends on
    /// @param defMap Map from symbols to their definitions
    /// @param processedDefs The definitions we have processed already. We
    /// update this with symbols we add to ordinaryDefs.
    /// @param visited The set of terms we have already visited when searching
    /// for free symbols. This set is updated for the bodies of definitions
    /// processed in this call.
    fn getConnectedDefinitions(
        &self,
        n: &Node,
        ordinaryDefs: &mut Vec<Node>,
        syms: &mut HashSet<Node>,
        defMap: &HashMap<Node, (bool, Node)>,
        processedDefs: &mut HashSet<Node>,
        visited: &mut HashSet<TNode>,
    ) {
        // does it have a definition?
        let Some(it) = defMap.get(n) else {
            // an ordinary declared symbol
            syms.insert(n.clone());
            return;
        };
        if processedDefs.contains(n) {
            return;
        }
        processedDefs.insert(n.clone());
        // get the symbols in the body
        let mut symsBody: HashSet<Node> = HashSet::default();
        getSymbols_visited(&TNode::from(&it.1), &mut symsBody, visited);
        for s in &symsBody {
            self.getConnectedDefinitions(s, ordinaryDefs, syms, defMap, processedDefs, visited);
        }
        // add the symbol after we add the definitions
        // an ordinary define-fun symbol
        ordinaryDefs.push(n.clone());
    }

    /// Decompose definition assertion a.
    ///
    /// @param a The definition assertion
    /// @param isRecDef Updated to true if a is a recursive function
    /// definition (a quantified formula)
    /// @param sym Updated to the symbol that a defines
    /// @param body Update to the term that defines sym
    /// @return true if the definition was successfully inferred
    fn decomposeDefinition(
        &self,
        a: &Node,
        isRecDef: &mut bool,
        sym: &mut Node,
        body: &mut Node,
    ) -> bool {
        if a.getKind() == Kind::EQUAL && a[0].isVar() {
            // an ordinary define-fun
            *isRecDef = false;
            *sym = Node::from(&a[0]);
            *body = Node::from(&a[1]);
            return true;
        }
        Warning!("Unhandled definition: ", a, "\n");
        false
    }
}
