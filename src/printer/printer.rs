//! Port of src/printer/printer.{h,cpp}.
//!
//! Base of the pretty-printer interface.
//!
//! eikon: `Printer` is a trait (docs/porting.md, "Inheritance and virtual
//! methods"). Its pure virtual methods are required, and the virtual methods
//! that it defines are provided methods, which a printer overrides where
//! cvc5's does. The overloads of `toStream` are told apart by a suffix
//! (`toStream_lbind`, `toStream_kind`), as are the variants of the commands
//! that take a variable, a type or a definition (`_var`, `_type`, `_lambda`).
//! The static `getPrinter` is a function of `dyn Printer`
//! (`<dyn Printer>::getPrinter(out)`), and the printers are shared `Rc`s,
//! which the thread-local table keeps as cvc5's `unique_ptr`s.
//!
//! Not ported: the printers of the commands that safe mode rejects
//! (`toStreamCmdDeclarePool`, `toStreamCmdDeclareOracleFun`, both
//! `toStreamCmdDefineFunctionRec`, `toStreamCmdDeclareHeap`; docs/porting.md,
//! "Safe mode decides the scope"), and in `toStream` of an
//! `InstantiationList`, the `:source` of an instantiation, which only
//! `--dump-instantiations-debug` sets, and safe mode refuses that expert
//! option. `toStream` of a `smt::Model` is `toStream_model`, of an
//! `UnsatCore` `toStream_core`, of an `InstantiationList`
//! `toStream_instantiationList` and of a `SkolemList`
//! `toStream_skolemList`; the body of the first, which the printers'
//! overrides call, is the function `Printer_toStream_model`.

use std::cell::RefCell;
use std::rc::Rc;

use crate::base::ostream::{endl, ostream, stringstream};
use crate::expr::kind::Kind;
use crate::expr::node::{Node, TNode};
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_types::modes;
use crate::options::io_utils;
use crate::options::language::Language;
use crate::printer::ast::ast_printer::AstPrinter;
use crate::printer::let_binding::LetBinding;
use crate::printer::smt2::smt2_printer::Smt2Printer;
use crate::proof::unsat_core::UnsatCore;
use crate::smt::model::Model;
use crate::theory::quantifiers::instantiation_list::{InstantiationList, SkolemList};
use crate::theory::uf::function_const::FunctionConst;
use crate::{Assert, Unhandled, stream};

thread_local! {
    static global_printers: RefCell<[Option<Rc<dyn Printer>>; Language::LANG_MAX as usize]> =
        const { RefCell::new([None, None, None]) };
}

pub trait Printer {
    /// Write a Node out to a stream with this Printer.
    fn toStream(&self, out: &mut dyn ostream, n: &TNode);

    /// Write a Node out to a stream with this Printer, with the provided
    /// let binding.
    /// @param out The output stream to write to.
    /// @param n The node to print.
    /// @param lbind The let binding, which determines which nodes are
    /// letified.
    /// @param lbindTop If false, the topmost term in n does not take into
    /// account lbind.
    fn toStream_lbind(
        &self,
        out: &mut dyn ostream,
        n: &TNode,
        lbind: Option<&LetBinding>,
        lbindTop: bool,
    ) {
        // no special implementation, just convert and print with default
        // prefix
        if let Some(lbind) = lbind {
            let nc = lbind.convert(&Node::from(n), Some(lbindTop));
            self.toStream(out, &nc);
        } else {
            self.toStream(out, n);
        }
    }

    /// Write a Kind out to a stream with this Printer.
    fn toStream_kind(&self, out: &mut dyn ostream, k: Kind);

    /// Write a Model out to a stream with this Printer.
    fn toStream_model(&self, out: &mut dyn ostream, m: &Model) {
        Printer_toStream_model(self, out, m);
    }

    /// Write an UnsatCore out to a stream with this Printer.
    fn toStream_core(&self, out: &mut dyn ostream, core: &UnsatCore) {
        for i in core.iter() {
            self.toStreamCmdAssert(out, i);
            stream!(out, endl);
        }
    } /* Printer::toStream(UnsatCore) */

    /// Write an instantiation list out to a stream with this Printer.
    fn toStream_instantiationList(&self, out: &mut dyn ostream, is: &InstantiationList) {
        stream!(out, "(instantiations ", &is.d_quant, endl);
        for i in &is.d_inst {
            stream!(out, "  ");
            stream!(out, "( ");
            for n in &i.d_vec {
                stream!(out, n, " ");
            }
            stream!(out, ")");
            stream!(out, endl);
        }
        stream!(out, ")", endl);
    }

    /// Write a skolem list out to a stream with this Printer.
    fn toStream_skolemList(&self, out: &mut dyn ostream, sks: &SkolemList) {
        stream!(out, "(skolem ", &sks.d_quant, endl);
        stream!(out, "  ( ");
        for n in &sks.d_sks {
            stream!(out, n, " ");
        }
        stream!(out, ")", endl);
        stream!(out, ")", endl);
    }

    /// Print command success status
    fn toStreamCmdSuccess(&self, out: &mut dyn ostream) {
        self.printUnknownCommandStatus(out, "success");
    }

    /// Print command interrupted status
    fn toStreamCmdInterrupted(&self, out: &mut dyn ostream) {
        self.printUnknownCommandStatus(out, "interrupted");
    }

    /// Print command unsupported status
    fn toStreamCmdUnsupported(&self, out: &mut dyn ostream) {
        self.printUnknownCommandStatus(out, "unsupported");
    }

    /// Print command failure status
    fn toStreamCmdFailure(&self, out: &mut dyn ostream, _message: &str) {
        self.printUnknownCommandStatus(out, "failure");
    }

    /// Print command recoverable failure status
    fn toStreamCmdRecoverableFailure(&self, out: &mut dyn ostream, _message: &str) {
        self.printUnknownCommandStatus(out, "recoverable-failure");
    }

    /// Print empty command
    fn toStreamCmdEmpty(&self, out: &mut dyn ostream, _name: &str) {
        self.printUnknownCommand(out, "empty");
    }

    /// Print echo command
    fn toStreamCmdEcho(&self, out: &mut dyn ostream, _output: &str) {
        self.printUnknownCommand(out, "echo");
    }

    /// Print assert command
    fn toStreamCmdAssert(&self, out: &mut dyn ostream, _n: &Node) {
        self.printUnknownCommand(out, "assert");
    }

    /// Print push command
    fn toStreamCmdPush(&self, out: &mut dyn ostream, _nscopes: u32) {
        self.printUnknownCommand(out, "push");
    }

    /// Print pop command
    fn toStreamCmdPop(&self, out: &mut dyn ostream, _nscopes: u32) {
        self.printUnknownCommand(out, "pop");
    }

    /// Print declare-fun command
    fn toStreamCmdDeclareFunction(
        &self,
        out: &mut dyn ostream,
        _id: &str,
        _argTypes: &[TypeNode],
        _type: &TypeNode,
    ) {
        self.printUnknownCommand(out, "declare-fun");
    }

    /// Variant of above for a pre-existing variable
    fn toStreamCmdDeclareFunction_var(&self, out: &mut dyn ostream, v: &Node) {
        // Must print the variable on the output stream (instead of just
        // getting the name of v), since this method may be called on
        // variables that do not have assigned names.
        let mut ss = stringstream::new();
        self.toStream(&mut ss, v);
        let mut vt = v.getType(None);
        let mut argTypes: Vec<TypeNode> = Vec::new();
        if vt.isFunction() {
            argTypes = vt.getArgTypes();
            vt = vt.getRangeType();
        }
        self.toStreamCmdDeclareFunction(out, &ss.str(), &argTypes, &vt);
    }

    /// Print declare-sort command
    fn toStreamCmdDeclareType(&self, out: &mut dyn ostream, _id: &str, _arity: usize) {
        self.printUnknownCommand(out, "declare-sort");
    }

    /// Variant of above that takes the type
    fn toStreamCmdDeclareType_type(&self, out: &mut dyn ostream, r#type: &TypeNode) {
        Assert!(r#type.isUninterpretedSort() || r#type.isUninterpretedSortConstructor());
        let arity = if r#type.isUninterpretedSortConstructor() {
            r#type.getUninterpretedSortConstructorArity() as usize
        } else {
            0
        };
        self.toStreamCmdDeclareType(out, &r#type.getName(), arity);
    }

    /// Print define-sort command
    fn toStreamCmdDefineType(
        &self,
        out: &mut dyn ostream,
        _id: &str,
        _params: &[TypeNode],
        _t: &TypeNode,
    ) {
        self.printUnknownCommand(out, "define-sort");
    }

    /// Print define-fun command
    fn toStreamCmdDefineFunction(
        &self,
        out: &mut dyn ostream,
        _id: &str,
        _formals: &[Node],
        _range: &TypeNode,
        _formula: &Node,
    ) {
        self.printUnknownCommand(out, "define-fun");
    }

    /// Variant of above that takes the definition
    fn toStreamCmdDefineFunction_lambda(&self, out: &mut dyn ostream, v: &Node, lambda: &Node) {
        let mut vs = stringstream::new();
        stream!(&mut vs, v);
        let mut formals: Vec<Node> = Vec::new();
        let mut rangeType = v.getType(None);
        // could be a function constant
        let lam = FunctionConst::toLambda(lambda);
        let mut body = lambda.clone();
        if !lam.isNull() {
            Assert!(lam.getKind() == Kind::LAMBDA);
            formals.extend(lam[0].begin().map(Node::from));
            body = Node::from(&lam[1]);
            Assert!(rangeType.isFunction());
            rangeType = rangeType.getRangeType();
        }
        self.toStreamCmdDefineFunction(out, &vs.str(), &formals, &rangeType, &body);
    }

    /// Print set-user-attribute command
    fn toStreamCmdSetUserAttribute(&self, out: &mut dyn ostream, _attr: &str, _n: &Node) {
        self.printUnknownCommand(out, "set-user-attribute");
    }

    /// Print check-sat command
    fn toStreamCmdCheckSat(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "check-sat");
    }

    /// Print check-sat-assuming command
    fn toStreamCmdCheckSatAssuming(&self, out: &mut dyn ostream, _nodes: &[Node]) {
        self.printUnknownCommand(out, "check-sat-assuming");
    }

    /// Print query command
    fn toStreamCmdQuery(&self, out: &mut dyn ostream, _n: &Node) {
        self.printUnknownCommand(out, "query");
    }

    /// Print declare-var command
    fn toStreamCmdDeclareVar(&self, out: &mut dyn ostream, _id: &str, _type: &TypeNode) {
        self.printUnknownCommand(out, "declare-var");
    }

    /// Print synth-fun command
    fn toStreamCmdSynthFun(
        &self,
        out: &mut dyn ostream,
        _id: &str,
        _vars: &[Node],
        _rangeType: &TypeNode,
        _sygusType: &TypeNode,
    ) {
        self.printUnknownCommand(out, "synth-fun");
    }

    /// Print constraint command
    fn toStreamCmdConstraint(&self, out: &mut dyn ostream, _n: &Node) {
        self.printUnknownCommand(out, "constraint");
    }

    /// Print assume command
    fn toStreamCmdAssume(&self, out: &mut dyn ostream, _n: &Node) {
        self.printUnknownCommand(out, "assume");
    }

    /// Print inv-constraint command
    fn toStreamCmdInvConstraint(
        &self,
        out: &mut dyn ostream,
        _inv: &Node,
        _pre: &Node,
        _trans: &Node,
        _post: &Node,
    ) {
        self.printUnknownCommand(out, "inv-constraint");
    }

    /// Print check-synth command
    fn toStreamCmdCheckSynth(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "check-synth");
    }

    /// Print check-synth-next command
    fn toStreamCmdCheckSynthNext(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "check-synth-next");
    }

    /// Print find-synth command
    fn toStreamCmdFindSynth(
        &self,
        out: &mut dyn ostream,
        _fst: modes::FindSynthTarget,
        _sygusType: &TypeNode,
    ) {
        self.printUnknownCommand(out, "find-synth");
    }

    /// Print find-synth-next command
    fn toStreamCmdFindSynthNext(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "find-synth-next");
    }

    /// Print simplify command
    fn toStreamCmdSimplify(&self, out: &mut dyn ostream, _n: &Node) {
        self.printUnknownCommand(out, "simplify");
    }

    /// Print get-value command
    fn toStreamCmdGetValue(&self, out: &mut dyn ostream, _nodes: &[Node]) {
        self.printUnknownCommand(out, "get-value");
    }

    /// Print get-model-domain-elements command
    fn toStreamCmdGetModelDomainElements(&self, out: &mut dyn ostream, _type: &TypeNode) {
        self.printUnknownCommand(out, "get-model-domain-elements");
    }

    /// Print get-assignment command
    fn toStreamCmdGetAssignment(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-assignment");
    }

    /// Print get-model command
    fn toStreamCmdGetModel(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "ge-model");
    }

    /// Print block-model command
    fn toStreamCmdBlockModel(&self, out: &mut dyn ostream, _mode: modes::BlockModelsMode) {
        self.printUnknownCommand(out, "block-model");
    }

    /// Print block-model-values command
    fn toStreamCmdBlockModelValues(&self, out: &mut dyn ostream, _nodes: &[Node]) {
        self.printUnknownCommand(out, "block-model-values");
    }

    /// Print get-proof command
    fn toStreamCmdGetProof(&self, out: &mut dyn ostream, _c: modes::ProofComponent) {
        self.printUnknownCommand(out, "get-proof");
    }

    /// Print get-instantiations command
    fn toStreamCmdGetInstantiations(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-instantiations");
    }

    /// Print get-interpolant command
    fn toStreamCmdGetInterpol(
        &self,
        out: &mut dyn ostream,
        _name: &str,
        _conj: &Node,
        _sygusType: &TypeNode,
    ) {
        self.printUnknownCommand(out, "get-interpolant");
    }

    /// Print get-interpolant-next command
    fn toStreamCmdGetInterpolNext(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-interpolant-next");
    }

    /// Print get-abduct command
    fn toStreamCmdGetAbduct(
        &self,
        out: &mut dyn ostream,
        _name: &str,
        _conj: &Node,
        _sygusType: &TypeNode,
    ) {
        self.printUnknownCommand(out, "get-abduct");
    }

    /// Print get-abduct-next command
    fn toStreamCmdGetAbductNext(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-abduct-next");
    }

    /// Print get-quantifier-elimination command
    fn toStreamCmdGetQuantifierElimination(&self, out: &mut dyn ostream, _n: &Node, _doFull: bool) {
        self.printUnknownCommand(out, "get-quantifier-elimination");
    }

    /// Print get-unsat-assumptions command
    fn toStreamCmdGetUnsatAssumptions(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-unsat-assumption");
    }

    /// Print get-unsat-core command
    fn toStreamCmdGetUnsatCore(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-unsat-core");
    }

    /// Print get-difficulty command
    fn toStreamCmdGetDifficulty(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-difficulty");
    }

    /// Print get-timeout-core command
    fn toStreamCmdGetTimeoutCore(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-timeout-core");
    }

    /// Print get-timeout-core-assuming command
    fn toStreamCmdGetTimeoutCoreAssuming(&self, out: &mut dyn ostream, _assumptions: &[Node]) {
        self.printUnknownCommand(out, "get-timeout-core-assuming");
    }

    /// Print get-learned-literals command
    fn toStreamCmdGetLearnedLiterals(&self, out: &mut dyn ostream, _t: modes::LearnedLitType) {
        self.printUnknownCommand(out, "get-learned-literals");
    }

    /// Print get-assertions command
    fn toStreamCmdGetAssertions(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "get-assertions");
    }

    /// Print set-logic command
    fn toStreamCmdSetBenchmarkLogic(&self, out: &mut dyn ostream, _logic: &str) {
        self.printUnknownCommand(out, "set-logic");
    }

    /// Print set-info command
    fn toStreamCmdSetInfo(&self, out: &mut dyn ostream, _flag: &str, _value: &str) {
        self.printUnknownCommand(out, "set-info");
    }

    /// Print get-info command
    fn toStreamCmdGetInfo(&self, out: &mut dyn ostream, _flag: &str) {
        self.printUnknownCommand(out, "get-info");
    }

    /// Print set-option command
    fn toStreamCmdSetOption(&self, out: &mut dyn ostream, _flag: &str, _value: &str) {
        self.printUnknownCommand(out, "set-option");
    }

    /// Print get-option command
    fn toStreamCmdGetOption(&self, out: &mut dyn ostream, _flag: &str) {
        self.printUnknownCommand(out, "get-option");
    }

    /// Print set-expression-name command
    fn toStreamCmdSetExpressionName(&self, out: &mut dyn ostream, _n: &Node, _name: &str) {
        self.printUnknownCommand(out, "set-expression-name");
    }

    /// Print declare-datatype(s) command
    fn toStreamCmdDatatypeDeclaration(&self, out: &mut dyn ostream, datatypes: &[TypeNode]) {
        self.printUnknownCommand(
            out,
            if datatypes.len() == 1 {
                "declare-datatype"
            } else {
                "declare-datatypes"
            },
        );
    }

    /// Print reset command
    fn toStreamCmdReset(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "reset");
    }

    /// Print reset-assertions command
    fn toStreamCmdResetAssertions(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "reset-assertions");
    }

    /// Print quit command
    fn toStreamCmdQuit(&self, out: &mut dyn ostream) {
        self.printUnknownCommand(out, "quit");
    }

    // protected:

    /// To stream model sort. This prints the appropriate output for type
    /// tn declared via declare-sort.
    fn toStreamModelSort(&self, out: &mut dyn ostream, tn: &TypeNode, elements: &[Node]);

    /// To stream model term. This prints the appropriate output for term
    /// n declared via declare-fun.
    fn toStreamModelTerm(&self, out: &mut dyn ostream, n: &Node, value: &Node);

    /// Write an error to `out` stating that command status `name` is not
    /// supported by this printer.
    fn printUnknownCommandStatus(&self, out: &mut dyn ostream, name: &str) {
        stream!(
            out,
            "ERROR: don't know how to print ",
            name,
            " command status",
            endl
        );
    }

    /// Write an error to `out` stating that command `name` is not supported
    /// by this printer.
    fn printUnknownCommand(&self, out: &mut dyn ostream, name: &str) {
        stream!(out, "ERROR: don't know how to print ", name, " command");
    }
}

/// `Printer::toStream(out, m)`, `Printer`'s version of the virtual method:
/// the provided method `toStream_model` calls it, and so do the overrides
/// where cvc5's call `this->Printer::toStream(out, m)` (docs/porting.md,
/// "Inheritance and virtual methods").
pub fn Printer_toStream_model<P: Printer + ?Sized>(this: &P, out: &mut dyn ostream, m: &Model) {
    // print the declared sorts
    let dsorts = m.getDeclaredSorts();
    for tn in dsorts {
        this.toStreamModelSort(out, tn, m.getDomainElements(tn));
    }
    // print the declared terms
    let dterms = m.getDeclaredTerms();
    for n in dterms {
        this.toStreamModelTerm(out, n, &m.getValue(n));
    }
}

impl dyn Printer {
    /// Get the Printer for a given output stream
    pub fn getPrinter(out: &mut dyn ostream) -> Rc<dyn Printer> {
        let lang = io_utils::getOutputLanguage(out);
        Self::getPrinter_lang(lang)
    }

    /// Get the Printer for a given Language
    pub fn getPrinter_lang(mut lang: Language) -> Rc<dyn Printer> {
        if lang == Language::LANG_AUTO {
            lang = Language::LANG_SMTLIB_V2_6; // default
        }
        global_printers.with(|printers| {
            printers.borrow_mut()[lang as usize]
                .get_or_insert_with(|| Self::makePrinter(lang))
                .clone()
        })
    }

    // private:

    /// Make a Printer for a given Language
    fn makePrinter(lang: Language) -> Rc<dyn Printer> {
        match lang {
            Language::LANG_SMTLIB_V2_6 => Rc::new(Smt2Printer::new(None)),

            Language::LANG_SYGUS_V2 => {
                // sygus version 2.0 does not have discrepancies with smt2,
                // hence we use a normal smt2 variant here.
                Rc::new(Smt2Printer::new(None))
            }

            Language::LANG_AST => Rc::new(AstPrinter),

            _ => Unhandled!("{}", lang),
        }
    }
}
