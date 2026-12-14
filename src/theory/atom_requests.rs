//! Port of src/theory/atom_requests.{h,cpp}.

use std::hash::{Hash, Hasher};

use crate::context::cdhashmap::CDHashMap;
use crate::context::cdhashset::CDHashSet;
use crate::context::cdlist::CDList;
use crate::context::context::Context;
use crate::theory::theory_id::{THEORY_LAST, TheoryId};
use crate::{Node, TNode};

pub struct AtomRequests {
    /// Set of all requests so we don't add twice
    d_allRequests: CDHashSet<Request>,
    /// We index the requests in this vector, it's a list
    d_requests: CDList<Element>,
    /// Map from triggers, to the list of elements they trigger
    d_triggerToRequestMap: trigger_to_list_map,
}

/// Which atom and where to send it
#[derive(Clone, PartialEq, Eq)]
pub struct Request {
    /// Atom
    pub d_atom: Node,
    /// Where to send it
    pub d_toTheory: TheoryId,
}

impl Request {
    pub fn new(a: &TNode, tt: TheoryId) -> Self {
        Self {
            d_atom: Node::from(a),
            d_toTheory: tt,
        }
    }
}

impl Default for Request {
    fn default() -> Self {
        Self {
            d_atom: Node::null(),
            d_toTheory: THEORY_LAST,
        }
    }
}

/// eikon: `hash()` and `RequestHashFunction`, which hash the atom alone.
impl Hash for Request {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.d_atom.hash(state);
    }
}

/// Indices in lists
pub type element_index = usize;

pub struct atom_iterator<'a> {
    d_requests: &'a AtomRequests,
    d_index: element_index,
}

impl atom_iterator<'_> {
    /// Is this iterator done
    pub fn done(&self) -> bool {
        self.d_index == null_index
    }
    /// Go to the next element
    pub fn next(&mut self) {
        self.d_index = self.d_requests.d_requests.index(self.d_index).d_previous;
    }
    /// Get the actual request
    ///
    /// eikon: a copy of it, as the list hands out a guard.
    pub fn get(&self) -> Request {
        self.d_requests
            .d_requests
            .index(self.d_index)
            .d_request
            .clone()
    }
}

const null_index: element_index = usize::MAX;

#[derive(Clone)]
struct Element {
    /// Current request
    d_request: Request,
    /// Previous request
    d_previous: element_index,
}

type trigger_to_list_map = CDHashMap<Node, element_index>;

impl AtomRequests {
    pub fn new(context: &Context) -> Self {
        Self {
            d_allRequests: CDHashSet::new(context),
            d_requests: CDList::new(context, None, None),
            d_triggerToRequestMap: CDHashMap::new(context),
        }
    }

    /// Get the list index of the trigger
    fn getList(&self, trigger: &TNode) -> element_index {
        match self.d_triggerToRequestMap.find(&Node::from(trigger)) {
            None => null_index,
            Some(find) => *find.get(),
        }
    }

    /// Returns true if the node is a trigger and has a list of atoms to send
    pub fn isTrigger(&self, atom: &TNode) -> bool {
        self.getList(atom) != null_index
    }

    pub fn getAtomIterator(&self, trigger: &TNode) -> atom_iterator<'_> {
        atom_iterator {
            d_requests: self,
            d_index: self.getList(trigger),
        }
    }

    /// Mark the atom to be sent to a theory, when the trigger atom gets
    /// assigned
    pub fn add(&self, triggerAtom: &TNode, atomToSend: &TNode, toTheory: TheoryId) {
        let request = Request::new(atomToSend, toTheory);

        if self.d_allRequests.contains(&request) {
            // Have it already
            return;
        }

        // Mark the new request
        self.d_allRequests.insert(&request);

        // Index of the new request in the list of trigger
        let index = self.d_requests.size();
        let previous = self.getList(triggerAtom);
        self.d_requests.push_back(&Element {
            d_request: request,
            d_previous: previous,
        });
        self.d_triggerToRequestMap
            .index(&Node::from(triggerAtom))
            .set(&index);
    }
}
