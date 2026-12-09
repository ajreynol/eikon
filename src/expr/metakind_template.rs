// Port of src/expr/metakind_template.{h,cpp}: the template that mkmetakind.py
// fills to make metakind.rs. It is not compiled as it stands; build.rs writes
// the filled template to $OUT_DIR/src/expr/metakind.rs, which src/expr/mod.rs
// includes.
//
// The items of namespace kind::metakind are in the module `metakind` below;
// those of namespace kind (MetaKind, metaKindOf, operatorToKind) are at the
// top, and crate::kind re-exports them. NodeValuePoolEq is in namespace expr,
// which crate::expr re-exports.
//
// Differences forced by Rust:
// - NodeValueConstCompare<k, T, pool> has no parameter k: a Kind cannot be a
//   const generic in stable Rust, and the comparison does not use it.
// - A constant's payload is a separate object (NodeValue::getConst downcasts
//   it), not one inlined after the NodeValue. cvc5 looks a constant up in
//   its pool with a "non-inlined" NodeValue, whose child points at the
//   payload; eikon hashes the payload itself (constHashOf) and the
//   NodeManager compares it with the pool's constants of the same kind, so
//   there are no "non-inlined" NodeValues to compare.



use crate::expr::kind::Kind;
use crate::expr::node_value::NodeValue;
use crate::*;
use crate::base::ostream::ostream;
use crate::{Assert, Unhandled, stream};

// eikon: cvc5 includes here the headers of the payload classes; Rust names
// them by path (`use crate::*` above).
// clang-format off
${metakind_includes}
// clang-format off

pub mod metakind {

  use super::*;

  pub struct NodeValueCompare;

  /// enum MetaKind_t
  #[repr(i32)]
  #[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
  pub enum MetaKind_t {
    /// special node non-kinds like NULL_EXPR or LAST_KIND
    INVALID = -1,
    /// special node kinds: no operator
    VARIABLE,
    /// operators that get "inlined"
    OPERATOR,
    /// parameterized ops (like APPLYs) that carry extra data
    PARAMETERIZED,
    /// constants
    CONSTANT,
    /// nullary operator
    NULLARY_OPERATOR,
  }

  pub use self::MetaKind_t::*;

  // clang-format off
${metakind_constantMaps}
  // clang-format on

  /// Static, compile-time mapping from CONSTANT kinds to comparison
  /// functors on NodeValue*.  The single element of this structure is:
  ///
  /// ```text
  /// static bool NodeValueCompare<K, pool>::compare(NodeValue* x, NodeValue* y)
  /// ```
  ///
  /// Compares x and y, given that they are both K-kinded (and the
  /// meta-kind of K is CONSTANT).  If pool == true, one of x and y
  /// (but not both) may be a "non-inlined" NodeValue.  If pool ==
  /// false, neither x nor y may be a "non-inlined" NodeValue.
  pub struct NodeValueConstCompare<T, const pool: bool>(std::marker::PhantomData<T>);

  impl<T: PartialEq + 'static, const pool: bool> NodeValueConstCompare<T, pool> {
    pub fn compare(x: &NodeValue, y: &NodeValue) -> bool {
      // eikon: no NodeValue is "non-inlined" (see the top of this file).
      Assert!(x.d_children.is_empty());
      Assert!(y.d_children.is_empty());
      *x.getConst::<T>() == *y.getConst::<T>()
    }
  }

  impl NodeValueCompare {
    pub fn constHash(nv: &NodeValue) -> usize {
      Assert!(nv.getMetaKind() == CONSTANT);

      let c = nv.d_const.borrow();
      Self::constHashOf(nv.getKind(), &**c.as_ref().expect("a constant has a payload"))
    }

    /// eikon: the hash of a constant of kind `k` whose payload is `c`, as
    /// cvc5's constHash computes it for a "non-inlined" NodeValue.
    pub fn constHashOf(k: Kind, c: &dyn std::any::Any) -> usize {
      Assert!(super::metaKindOf(k) == CONSTANT);

      match k {
        // clang-format off
        ${metakind_constHashes}
        // clang-format on
        #[allow(unreachable_patterns)]
        _ => Unhandled!("{}", k.toString()),
      }
    }

    pub fn compare<const pool: bool>(nv1: &NodeValue, nv2: &NodeValue) -> bool {
      if nv1.d_kind != nv2.d_kind {
        return false;
      }

      if nv1.getMetaKind() == CONSTANT {
        match nv1.getKind() {
          // clang-format off
${metakind_compares}
          // clang-format on
          #[allow(unreachable_patterns)]
          _ => Unhandled!("{}", NodeValue::dKindToKind(nv1.d_kind).toString()),
        }
      }

      if nv1.d_children.len() != nv2.d_children.len() {
        return false;
      }

      for (i, j) in nv1.d_children.iter().zip(nv2.d_children.iter()) {
        if !std::rc::Rc::ptr_eq(&i.d_nv, &j.d_nv) {
          return false;
        }
      }

      true
    }
  }

  pub fn nodeValueConstantToStream(out: &mut dyn ostream, nv: &NodeValue) {
    Assert!(nv.getMetaKind() == CONSTANT);

    match nv.getKind() {
      // clang-format off
${metakind_constPrinters}
      // clang-format on
      k => Unhandled!("{}", crate::expr::kind::kindToString(k)),
    }
  }

  /// eikon: `std::destroy_at(reinterpret_cast<T*>(nv->d_children))`.
  fn destroy_at<T: 'static>(nv: &NodeValue) {
    let payload = nv.d_const.borrow_mut().take();
    Assert!(payload.as_ref().is_some_and(|p| p.is::<T>()));
    drop(payload);
  }

  /// Cleanup to be performed when a NodeValue zombie is collected, and
  /// it has CONSTANT metakind.  This calls the destructor for the underlying
  /// C++ type representing the constant value.  See
  /// NodeManager::reclaimZombies() for more information.
  ///
  /// This doesn't support "non-inlined" NodeValues, which shouldn't need this
  /// kind of cleanup.
  pub fn deleteNodeValueConstant(nv: &NodeValue) {
    Assert!(nv.getMetaKind() == CONSTANT);

    match nv.getKind() {
      // clang-format off
${metakind_constDeleters}
      // clang-format on
      #[allow(unreachable_patterns)]
      _ => Unhandled!("{}", NodeValue::dKindToKind(nv.d_kind).toString()),
    }
  }

  pub fn getMinArityForKind(k: Kind) -> u32 {
    static lbs: &[u32] = &[
      0, /* NULL_EXPR */
         // clang-format off
${metakind_lbchildren}
         // clang-format on

      0 /* LAST_KIND */
    ];

    lbs[k as i32 as usize]
  }

  pub fn getMaxArityForKind(k: Kind) -> u32 {
    static ubs: &[u32] = &[
      0, /* NULL_EXPR */
         // clang-format off
${metakind_ubchildren}
         // clang-format on

      0, /* LAST_KIND */
    ];

    ubs[k as i32 as usize]
  }
}

// import MetaKind into the "cvc5::internal::kind" namespace but keep the
// individual MetaKind constants under kind::metakind::
pub type MetaKind = metakind::MetaKind_t;

/// Get the metakind for a particular kind.
pub fn metaKindOf(k: Kind) -> MetaKind {
  static metaKinds: &[MetaKind] = &[
      metakind::INVALID, /* UNDEFINED_KIND */
      metakind::INVALID, /* NULL_EXPR */
      // clang-format off
${metakind_kinds}  // clang-format on
      metakind::INVALID  /* LAST_KIND */
  ]; /* metaKinds[] */

  Assert!(k >= Kind::NULL_EXPR && k < Kind::LAST_KIND);

  // We've asserted that k >= NULL_EXPR (which is 0), but we still
  // handle the UNDEFINED_KIND (-1) case.  If we don't, the compiler
  // emits warnings for non-assertion builds, since the check isn't done.
  metaKinds[(k as i32 + 1) as usize]
} /* metaKindOf(k) */

/// Map a kind of the operator to the kind of the enclosing expression. For
/// example, since the kind of functions is just VARIABLE, it should map
/// VARIABLE to APPLY_UF.
pub fn operatorToKind(nv: &NodeValue) -> Kind {
  if nv.getKind() == Kind::BUILTIN {
    return *nv.getConst::<Kind>();
  } else if nv.getKind() == Kind::LAMBDA {
    return Kind::APPLY_UF;
  }

  #[allow(unreachable_code)]
  match nv.getKind() {
    // clang-format off
    ${metakind_operatorKinds}
      // clang-format on

    _ => return Kind::UNDEFINED_KIND, /* LAST_KIND */
  };
}

// Comparison predicate
pub struct NodeValuePoolEq;

impl NodeValuePoolEq {
  pub fn eq(nv1: &NodeValue, nv2: &NodeValue) -> bool {
    metakind::NodeValueCompare::compare::<true>(nv1, nv2)
  }
}
