//! Port of src/theory/arrays/array_info.{h,cpp}.
//!
//! Contains information on arrays.
//!
//! eikon: a `CTNodeList*`, which cvc5 allocates in context memory and frees
//! with `deleteSelf`, is an `Rc<CTNodeList>`, which callers hold while they
//! walk it: the arrays solver adds to a list while it walks it, re-reading
//! its size at each step, as cvc5 does. The map from representatives to
//! their `Info` keeps an `Rc<Info>` where cvc5 keeps an `Info*`.
//! `RowLemmaTypeHashFunction` is not ported: the sets of row lemmas use the
//! tuple's own hash, and nothing iterates over them.
//!
//! eikon leaves out what only the expert option `--arrays-weak-equiv` reaches
//! (docs/porting.md, "Safe mode decides the scope"): the weak equivalence
//! members of `Info` and their accessors. It leaves out what nothing reads
//! (docs/cvc5-changes.md, "Code that nothing reaches"): `rIntro1Applied` and
//! `modelRep` with their accessors, which only set them, and `emptyInfo`,
//! `getInfo`, `print` and `printList`, which only tracing reads (tracing is
//! not ported).

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use crate::context::cdlist::CDList;
use crate::context::cdo::CDO;
use crate::context::context::Context;
use crate::util::hash::HashMap;
use crate::util::statistics_registry::StatisticsRegistry;
use crate::util::statistics_stats::{AverageStat, CodeTimer, IntStat, SizeStat, TimerStat};
use crate::{Assert, Kind, Node, TNode};

pub type CTNodeList = CDList<TNode>;
pub type RowLemmaType = (TNode, TNode, TNode, TNode);

pub fn inList(l: &CTNodeList, el: &TNode) -> bool {
    l.begin().any(|it| *it == *el)
}

/// Small class encapsulating the information
/// in the map. It's a class and not a struct to
/// call the destructor.
pub struct Info {
    pub isNonLinear: CDO<bool>,
    pub constArr: CDO<TNode>,
    pub indices: Rc<CTNodeList>,
    pub stores: Rc<CTNodeList>,
    pub in_stores: Rc<CTNodeList>,
}

impl Info {
    pub fn new(c: &Context) -> Self {
        Self {
            isNonLinear: CDO::new(c, Some(&false)),
            constArr: CDO::new(c, Some(&TNode::null())),
            indices: Rc::new(CTNodeList::new(c, None, None)),
            stores: Rc::new(CTNodeList::new(c, None, None)),
            in_stores: Rc::new(CTNodeList::new(c, None, None)),
        }
    }
}

type CNodeInfoMap = RefCell<HashMap<Node, Rc<Info>>>;

/// Class keeping track of the following information for canonical
/// representatives of type array [a] :
///    indices at which it is being read (all i for which there is a
///            term of the form SELECT a i)
///    all store terms in the congruence class
///    stores in which it appears (terms of the form STORE a _ _ )
pub struct ArrayInfo {
    ct: Rc<Context>,
    info_map: Rc<CNodeInfoMap>,
    emptyList: Rc<CTNodeList>,

    /* == STATISTICS == */
    /// time spent in preregisterTerm()
    d_mergeInfoTimer: TimerStat,
    d_avgIndexListLength: AverageStat,
    d_avgStoresListLength: AverageStat,
    d_avgInStoresListLength: AverageStat,
    d_listsCount: IntStat,
    d_callsMergeInfo: IntStat,
    d_maxList: IntStat,
    #[allow(dead_code)]
    d_tableSize: SizeStat<CNodeInfoMap>,
}

impl ArrayInfo {
    pub fn new(sr: &StatisticsRegistry, c: &Rc<Context>, statisticsPrefix: Option<&str>) -> Self {
        let statisticsPrefix = statisticsPrefix.unwrap_or("");
        let info_map: Rc<CNodeInfoMap> = Rc::new(RefCell::new(HashMap::default()));
        Self {
            ct: c.clone(),
            d_mergeInfoTimer: sr.registerTimer(&format!("{statisticsPrefix}mergeInfoTimer"), None),
            d_avgIndexListLength: sr
                .registerAverage(&format!("{statisticsPrefix}avgIndexListLength"), None),
            d_avgStoresListLength: sr
                .registerAverage(&format!("{statisticsPrefix}avgStoresListLength"), None),
            d_avgInStoresListLength: sr
                .registerAverage(&format!("{statisticsPrefix}avgInStoresListLength"), None),
            d_listsCount: sr.registerInt(&format!("{statisticsPrefix}listsCount"), None),
            d_callsMergeInfo: sr.registerInt(&format!("{statisticsPrefix}callsMergeInfo"), None),
            d_maxList: sr.registerInt(&format!("{statisticsPrefix}maxList"), None),
            d_tableSize: sr.registerSize(
                &format!("{statisticsPrefix}infoTableSize"),
                &info_map,
                None,
            ),
            emptyList: Rc::new(CTNodeList::new(c, None, None)),
            info_map,
        }
    }

    /// checks if a certain element is in the list l
    /// FIXME: better way to check for duplicates?
    ///
    /// helper method that merges two lists into the first
    /// without adding duplicates
    fn mergeLists(&self, la: &CTNodeList, lb: &CTNodeList) {
        let mut temp: BTreeSet<TNode> = BTreeSet::new();
        for it in la.begin() {
            temp.insert(it.clone());
        }
        let lb: Vec<TNode> = lb.begin().map(|it| it.clone()).collect();
        for it in &lb {
            if !temp.contains(it) {
                la.push_back(it);
            }
        }
    }

    /// The `Info` of `a`, made and added to the map if `a` has none.
    fn findOrMake(&self, a: &TNode) -> (Rc<Info>, bool) {
        if let Some(info) = self.info_map.borrow().get(a) {
            return (info.clone(), false);
        }
        let temp_info = Rc::new(Info::new(&self.ct));
        self.info_map
            .borrow_mut()
            .insert(Node::from(a), temp_info.clone());
        (temp_info, true)
    }

    /// adds the node a to the map if it does not exist
    /// and it initializes the info. checks for duplicate i's
    pub fn addIndex(&self, a: &TNode, i: &TNode) {
        Assert!(a.getType(None).isArray());
        Assert!(!i.getType(None).isArray()); // temporary for flat arrays
        let (info, made) = self.findOrMake(a);
        let temp_indices = &info.indices;
        if made || !inList(temp_indices, i) {
            temp_indices.push_back(i);
        }
    }

    pub fn addStore(&self, a: &TNode, st: &TNode) {
        Assert!(a.getType(None).isArray());
        Assert!(st.getKind() == Kind::STORE); // temporary for flat arrays
        let (info, made) = self.findOrMake(a);
        let temp_store = &info.stores;
        if made || !inList(temp_store, st) {
            temp_store.push_back(st);
        }
    }

    pub fn addInStore(&self, a: &TNode, b: &TNode) {
        Assert!(a.getType(None).isArray());
        Assert!(b.getType(None).isArray());
        let (info, made) = self.findOrMake(a);
        let temp_inst = &info.in_stores;
        if made || !inList(temp_inst, b) {
            temp_inst.push_back(b);
        }
    }

    pub fn setNonLinear(&self, a: &TNode) {
        Assert!(a.getType(None).isArray());
        let (info, _) = self.findOrMake(a);
        info.isNonLinear.set(&true);
    }

    pub fn setConstArr(&self, a: &TNode, constArr: &TNode) {
        Assert!(a.getType(None).isArray());
        let (info, _) = self.findOrMake(a);
        info.constArr.set(constArr);
    }

    fn find(&self, a: &TNode) -> Option<Rc<Info>> {
        self.info_map.borrow().get(a).cloned()
    }

    pub fn isNonLinear(&self, a: &TNode) -> bool {
        match self.find(a) {
            Some(info) => *info.isNonLinear.get(),
            None => false,
        }
    }

    pub fn getConstArr(&self, a: &TNode) -> TNode {
        match self.find(a) {
            Some(info) => info.constArr.get().clone(),
            None => TNode::null(),
        }
    }

    pub fn getIndices(&self, a: &TNode) -> Rc<CTNodeList> {
        match self.find(a) {
            Some(info) => info.indices.clone(),
            None => self.emptyList.clone(),
        }
    }

    pub fn getStores(&self, a: &TNode) -> Rc<CTNodeList> {
        match self.find(a) {
            Some(info) => info.stores.clone(),
            None => self.emptyList.clone(),
        }
    }

    pub fn getInStores(&self, a: &TNode) -> Rc<CTNodeList> {
        match self.find(a) {
            Some(info) => info.in_stores.clone(),
            None => self.emptyList.clone(),
        }
    }

    /// merges the information of  nodes a and b
    /// the nodes do not have to actually be in the map.
    /// pre-condition
    ///  a should be the canonical representative of b
    pub fn mergeInfo(&self, a: &TNode, b: &TNode) {
        // can't have assertion that find(b) = a !
        let _codeTimer = CodeTimer::new(&self.d_mergeInfoTimer, None);
        self.d_callsMergeInfo.inc();

        let ita = self.find(a);
        let itb = self.find(b);

        if let Some(ita) = ita {
            if let Some(itb) = itb {
                let lista_i = &ita.indices;
                let lista_st = &ita.stores;
                let lista_inst = &ita.in_stores;

                let listb_i = &itb.indices;
                let listb_st = &itb.stores;
                let listb_inst = &itb.in_stores;

                self.mergeLists(lista_i, listb_i);
                self.mergeLists(lista_st, listb_st);
                self.mergeLists(lista_inst, listb_inst);

                /* sketchy stats */

                // FIXME
                let mut s: i64 = 0; // lista_i->size();
                self.d_maxList.maxAssign(s);

                if s != 0 {
                    self.d_avgIndexListLength.add(s as f64);
                    self.d_listsCount.inc();
                }
                s = lista_st.size() as i64;
                self.d_maxList.maxAssign(s);
                if s != 0 {
                    self.d_avgStoresListLength.add(s as f64);
                    self.d_listsCount.inc();
                }

                s = lista_inst.size() as i64;
                self.d_maxList.maxAssign(s);
                if s != 0 {
                    self.d_avgInStoresListLength.add(s as f64);
                    self.d_listsCount.inc();
                }

                /* end sketchy stats */
            }
        } else if let Some(itb) = itb {
            let listb_i = &itb.indices;
            let listb_st = &itb.stores;
            let listb_inst = &itb.in_stores;

            let temp_info = Rc::new(Info::new(&self.ct));

            self.mergeLists(&temp_info.indices, listb_i);
            self.mergeLists(&temp_info.stores, listb_st);
            self.mergeLists(&temp_info.in_stores, listb_inst);
            self.info_map.borrow_mut().insert(Node::from(a), temp_info);
        }
    }
}
