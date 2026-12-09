//! cvc5's `src/context/`: context-dependent state, saved by `push` and
//! restored by `pop`.
//!
//! The safe-Rust form of cvc5's scopes and objects is described in
//! context.rs and in docs/porting.md ("Context-dependent state"). Not
//! ported: context_mm.{h,cpp}, the ContextMemoryManager, since the saved
//! copies it allocates are kept in the objects; and the headers that only
//! declare classes ahead (cdlist_forward.h and the others), since Rust needs
//! no forward declarations; each class's default template arguments are
//! where the class is.

pub mod cdhashmap;
pub mod cdhashset;
pub mod cdinsert_hashmap;
pub mod cdlist;
pub mod cdmaybe;
pub mod cdo;
pub mod cdqueue;
pub mod cdtrail_queue;
pub mod context;
pub mod default_clean_up;
