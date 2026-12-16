//! Port of src/smt/find_synth_solver.{h,cpp}.
//!
//! The solver for find-synth queries.
//!
//! eikon: the solver engine owns the solver alone, so its methods take
//! `&mut self`, and it owns its synthesis finders directly.
//! `d_finished`, an unordered set that is only searched, is a `HashSet`.

use std::rc::Rc;

use crate::base::ostream::endl;
use crate::expr::node::Node;
use crate::expr::type_node::TypeNode;
use crate::include::cvc5::cvc5_types::modes::FindSynthTarget;
use crate::smt::env::Env;
use crate::smt::env_obj::EnvObj;
use crate::stream;
use crate::theory::quantifiers::sygus::synth_finder::SynthFinder;
use crate::util::hash::HashSet;
use crate::util::resource_manager::Resource;

/// Find synthesis solver, which is responsible for implementing find-synth.
/// It initializes (possibly mulitiple) sygus enumerators and runs them in
/// an interleaved fashion until one returns a solution.
pub struct FindSynthSolver {
    base: EnvObj,
    /// The synthesis finder utilities that are active. These are initialized
    /// for each type node in gtns called by findSynth above.
    d_sfinders: Vec<SynthFinder>,
    /// finished indices
    d_finished: HashSet<usize>,
    /// Current index in d_sfinders we are looking at.
    d_currIndex: usize,
    /// The current target we are given as input
    d_fst: FindSynthTarget,
}

impl FindSynthSolver {
    pub fn new(env: &Rc<Env>) -> Self {
        Self {
            base: EnvObj::new(env),
            d_sfinders: Vec::new(),
            d_finished: HashSet::default(),
            d_currIndex: 0,
            // eikon: set by findSynth, which the solver engine calls first.
            d_fst: FindSynthTarget::ENUM,
        }
    }

    /// Find synth for the given target and (possibly multiple) grammars.
    /// Returns the result of the find-synth query.
    pub fn findSynth(&mut self, fst: FindSynthTarget, gtns: &[TypeNode]) -> Node {
        self.d_fst = fst;
        // initialize the synthesis finders
        self.d_sfinders.clear();
        self.d_finished.clear();
        for gtn in gtns {
            let mut sf = SynthFinder::new(&self.base.env());
            sf.initialize(fst, gtn);
            self.d_sfinders.push(sf);
        }
        self.d_currIndex = 0;
        self.findSynthNext()
    }

    /// Find synth next, which gets the next solution after a successful call
    /// to findSynth above.
    pub fn findSynthNext(&mut self) -> Node {
        // cycle through each until one returns a solution
        let mut ret = Node::null();
        let rm = self.base.resourceManager();
        while self.d_finished.len() < self.d_sfinders.len() && !rm.out() {
            rm.spendResource(Resource::FindSynthStep);
            if self.d_currIndex == self.d_sfinders.len() {
                self.d_currIndex = 0;
            }
            if !self.d_finished.contains(&self.d_currIndex) {
                let curr = &mut self.d_sfinders[self.d_currIndex];
                ret = curr.getCurrent();
                if !curr.increment() {
                    self.d_finished.insert(self.d_currIndex);
                }
            }
            self.d_currIndex += 1;
            // if we terminated
            if !ret.isNull() {
                let sygusStream = self.base.options().borrow().quantifiers().sygusStream;
                if sygusStream {
                    let out = self.base.options().borrow().base().out.star();
                    stream!(
                        &mut *out.borrow_mut(),
                        "(",
                        self.d_fst,
                        " ",
                        &ret,
                        ")",
                        endl
                    );
                    ret = Node::null();
                } else {
                    return ret;
                }
            }
        }
        Node::null()
    }
}
