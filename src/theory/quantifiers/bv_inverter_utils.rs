//! Port of src/theory/quantifiers/bv_inverter_utils.{h,cpp}.
//!
//! The positive-equality conditions reached by safe-mode rewriting. Safe mode
//! disables CEGQI BV and varEntEqElimQuant. Its remaining callers pass a
//! positive equality to an inverter without a rewriter or witness query, and
//! exclude CONCAT paths. Inequality, negative-polarity and concatenation
//! conditions, and the two standalone comparison helpers, are excluded.
//!
//! These conditions are still built for paths that fail without a witness;
//! retaining them preserves cvc5's term construction and node identities.
//! The namespace quantifiers::utils is re-exported by quantifiers.

use crate::expr::node::Node;
use crate::expr::node_builder::NodeBuilder;
use crate::theory::bv::utils as bv_utils;
use crate::{Assert, Kind};

pub fn getICBvMult(
    pol: bool,
    litk: Kind,
    k: Kind,
    idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_MULT);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let scl: Node;
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));

    {
        let z = bv_utils::mkZero(&nm, w);
        let _ = &z;

        {
            /* x * s = t
             * with invertibility condition (synthesized):
             * (= (bvand (bvor (bvneg s) s) t) t)
             *
             * is equivalent to:
             * ctz(t) >= ctz(s)
             * ->
             * (or
             *   (= t z)
             *   (and
             *     (bvuge (bvand t (bvneg t)) (bvand s (bvneg s)))
             *     (distinct s z)))
             * where
             * z = 0 with getSize(z) = w  */
            let o = nm.mkNode(
                Kind::BITVECTOR_OR,
                (&(nm.mkNode(Kind::BITVECTOR_NEG, s)), s),
            );
            scl = nm.mkNode(Kind::EQUAL, (&(nm.mkNode(Kind::BITVECTOR_AND, (&o, t))), t));
        }
    }

    let scr = nm.mkNode(
        litk,
        (
            &(if idx == 0 {
                nm.mkNode(k, (x, s))
            } else {
                nm.mkNode(k, (s, x))
            }),
            t,
        ),
    );

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

pub fn getICBvUrem(
    pol: bool,
    litk: Kind,
    k: Kind,
    idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_UREM);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let scl: Node;
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));

    {
        if idx == 0 {
            {
                /* x % s = t
                 * with invertibility condition (synthesized):
                 * (bvuge (bvnot (bvneg s)) t)  */
                let neg = nm.mkNode(Kind::BITVECTOR_NEG, s);
                scl = nm.mkNode(
                    Kind::BITVECTOR_UGE,
                    (&(nm.mkNode(Kind::BITVECTOR_NOT, &neg)), t),
                );
            }
        } else {
            {
                /* s % x = t
                 * with invertibility condition (synthesized):
                 * (bvuge (bvand (bvsub (bvadd t t) s) s) t)
                 *
                 * is equivalent to:
                 * (or (= s t)
                 *     (and (bvugt s t)
                 *          (bvugt (bvsub s t) t)
                 *          (or (= t z) (distinct (bvsub s (_ bv1 w)) t))))
                 * where
                 * z = 0 with getSize(z) = w  */
                let add = nm.mkNode(Kind::BITVECTOR_ADD, (t, t));
                let sub = nm.mkNode(Kind::BITVECTOR_SUB, (&add, s));
                let a = nm.mkNode(Kind::BITVECTOR_AND, (&sub, s));
                scl = nm.mkNode(Kind::BITVECTOR_UGE, (&a, t));
            }
        }
    }

    let scr = nm.mkNode(
        litk,
        (
            &(if idx == 0 {
                nm.mkNode(k, (x, s))
            } else {
                nm.mkNode(k, (s, x))
            }),
            t,
        ),
    );

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

pub fn getICBvUdiv(
    pol: bool,
    litk: Kind,
    k: Kind,
    idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_UDIV);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));
    let scl: Node;
    let z = bv_utils::mkZero(&nm, w);
    let _ = &z;

    {
        if idx == 0 {
            {
                /* x udiv s = t
                 * with invertibility condition (synthesized):
                 * (= (bvudiv (bvmul s t) s) t)
                 *
                 * is equivalent to:
                 * (or
                 *   (and (= t (bvnot z))
                 *        (or (= s z) (= s (_ bv1 w))))
                 *   (and (distinct t (bvnot z))
                 *        (distinct s z)
                 *        (not (umulo s t))))
                 *
                 * where
                 * umulo(s, t) is true if s * t produces and overflow
                 * and z = 0 with getSize(z) = w  */
                let mul = nm.mkNode(Kind::BITVECTOR_MULT, (s, t));
                let div = nm.mkNode(Kind::BITVECTOR_UDIV, (&mul, s));
                scl = nm.mkNode(Kind::EQUAL, (&div, t));
            }
        } else {
            {
                /* s udiv x = t
                 * with invertibility condition (synthesized):
                 * (= (bvudiv s (bvudiv s t)) t)
                 *
                 * is equivalent to:
                 * (or
                 *   (= s t)
                 *   (= t (bvnot z))
                 *   (and
                 *     (bvuge s t)
                 *     (or
                 *       (= (bvurem s t) z)
                 *       (bvule (bvadd (bvudiv s (bvadd t (_ bv1 w))) (_ bv1 w))
                 *              (bvudiv s t)))
                 *     (=> (= s (bvnot (_ bv0 8))) (distinct t (_ bv0 8)))))
                 *
                 * where
                 * z = 0 with getSize(z) = w  */
                let div = nm.mkNode(Kind::BITVECTOR_UDIV, (s, t));
                scl = nm.mkNode(
                    Kind::EQUAL,
                    (&(nm.mkNode(Kind::BITVECTOR_UDIV, (s, &div))), t),
                );
            }
        }
    }

    let scr = nm.mkNode(
        litk,
        (
            &(if idx == 0 {
                nm.mkNode(k, (x, s))
            } else {
                nm.mkNode(k, (s, x))
            }),
            t,
        ),
    );

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

pub fn getICBvAndOr(
    pol: bool,
    litk: Kind,
    k: Kind,
    _idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_AND || k == Kind::BITVECTOR_OR);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));
    let scl: Node;

    {
        {
            /* x & s = t
             * x | s = t
             * with invertibility condition:
             * (= (bvand t s) t)
             * (= (bvor t s) t)  */
            scl = nm.mkNode(Kind::EQUAL, (t, &(nm.mkNode(k, (t, s)))));
        }
    }
    let scr = nm.mkNode(litk, (&(nm.mkNode(k, (x, s))), t));

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

fn defaultShiftIC(litk: Kind, shk: Kind, s: &Node, t: &Node) -> Node {
    let nm = s.getNodeManager();
    let mut nb = NodeBuilder::new(&nm, Some(Kind::OR));

    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));

    nb <<= &(nm.mkNode(litk, (s, t)));
    for i in 1..=w {
        let sw = bv_utils::mkConst(&nm, w, i);
        nb <<= &(nm.mkNode(litk, (&(nm.mkNode(shk, (s, &sw))), t)));
    }
    if nb.getNumChildren() == 1 {
        return nb.getChild(0);
    }
    nb.constructNode()
}

pub fn getICBvLshr(
    pol: bool,
    litk: Kind,
    k: Kind,
    idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_LSHR);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let scl: Node;
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));
    let z = bv_utils::mkZero(&nm, w);
    let _ = &z;

    {
        if idx == 0 {
            let ww = bv_utils::mkConst(&nm, w, w);
            let _ = &ww;

            {
                /* x >> s = t
                 * with invertibility condition (synthesized):
                 * (= (bvlshr (bvshl t s) s) t)  */
                let shl = nm.mkNode(Kind::BITVECTOR_SHL, (t, s));
                let lshr = nm.mkNode(Kind::BITVECTOR_LSHR, (&shl, s));
                scl = lshr.eqNode(t);
            }
        } else {
            {
                /* s >> x = t
                 * with invertibility condition:
                 * (or (= (bvlshr s i) t) ...)
                 * for i in 0..w  */
                scl = defaultShiftIC(Kind::EQUAL, Kind::BITVECTOR_LSHR, s, t);
            }
        }
    }
    let scr = nm.mkNode(
        litk,
        (
            &(if idx == 0 {
                nm.mkNode(k, (x, s))
            } else {
                nm.mkNode(k, (s, x))
            }),
            t,
        ),
    );

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

pub fn getICBvAshr(
    pol: bool,
    litk: Kind,
    k: Kind,
    idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_ASHR);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let scl: Node;
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));
    let z = bv_utils::mkZero(&nm, w);
    let _ = &z;
    let n = bv_utils::mkOnes(&nm, w);

    {
        if idx == 0 {
            {
                /* x >> s = t
                 * with invertibility condition:
                 * (and
                 *  (=> (bvult s w) (= (bvashr (bvshl t s) s) t))
                 *  (=> (bvuge s w) (or (= t ones) (= t z)))
                 * )
                 * where
                 * z = 0 with getSize(z) = w
                 * and ones = ~0 with getSize(ones) = w
                 * and w = getSize(t) = getSize(s)  */
                let ww = bv_utils::mkConst(&nm, w, w);
                let _ = &ww;
                let shl = nm.mkNode(Kind::BITVECTOR_SHL, (t, s));
                let ashr = nm.mkNode(Kind::BITVECTOR_ASHR, (&shl, s));
                let ult = nm.mkNode(Kind::BITVECTOR_ULT, (s, &ww));
                let imp1 = ult.impNode(&(ashr.eqNode(t)));
                let to = t.eqNode(&n);
                let tz = t.eqNode(&z);
                let imp2 = ult.notNode().impNode(&(to.orNode(&tz)));
                scl = imp1.andNode(&imp2);
            }
        } else {
            {
                /* s >> x = t
                 * with invertibility condition:
                 * (or (= (bvashr s i) t) ...)
                 * for i in 0..w  */
                scl = defaultShiftIC(Kind::EQUAL, Kind::BITVECTOR_ASHR, s, t);
            }
        }
    }
    let scr = nm.mkNode(
        litk,
        (
            &(if idx == 0 {
                nm.mkNode(k, (x, s))
            } else {
                nm.mkNode(k, (s, x))
            }),
            t,
        ),
    );

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

pub fn getICBvShl(
    pol: bool,
    litk: Kind,
    k: Kind,
    idx: usize,
    x: &Node,
    s: &Node,
    t: &Node,
) -> Node {
    Assert!(k == Kind::BITVECTOR_SHL);
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let scl: Node;
    let w: u32 = bv_utils::getSize(s);
    Assert!(w == bv_utils::getSize(t));
    let z = bv_utils::mkZero(&nm, w);
    let _ = &z;

    {
        if idx == 0 {
            let ww = bv_utils::mkConst(&nm, w, w);
            let _ = &ww;

            {
                /* x << s = t
                 * with invertibility condition (synthesized):
                 * (= (bvshl (bvlshr t s) s) t)  */
                let lshr = nm.mkNode(Kind::BITVECTOR_LSHR, (t, s));
                let shl = nm.mkNode(Kind::BITVECTOR_SHL, (&lshr, s));
                scl = shl.eqNode(t);
            }
        } else {
            {
                /* s << x = t
                 * with invertibility condition:
                 * (or (= (bvshl s i) t) ...)
                 * for i in 0..w  */
                scl = defaultShiftIC(Kind::EQUAL, Kind::BITVECTOR_SHL, s, t);
            }
        }
    }
    let scr = nm.mkNode(
        litk,
        (
            &(if idx == 0 {
                nm.mkNode(k, (x, s))
            } else {
                nm.mkNode(k, (s, x))
            }),
            t,
        ),
    );

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}

pub fn getICBvSext(pol: bool, litk: Kind, idx: usize, x: &Node, sv_t: &Node, t: &Node) -> Node {
    Assert!(pol && litk == Kind::EQUAL);

    let nm = x.getNodeManager();
    let scl: Node;
    Assert!(idx == 0);
    let _ = idx;
    let ws: u32 = bv_utils::getSignExtendAmount(sv_t);
    let w: u32 = bv_utils::getSize(t);

    {
        {
            /* x sext ws = t
             * with invertibility condition:
             * (or (= ((_ extract u l) t) z)
             *     (= ((_ extract u l) t) ones))
             * where
             * u = w - 1
             * l = w - 1 - ws
             * z = 0 with getSize(z) = ws + 1
             * ones = ~0 with getSize(ones) = ws + 1  */
            let ext = bv_utils::mkExtract(t, w - 1, w - 1 - ws);
            let z = bv_utils::mkZero(&nm, ws + 1);
            let _ = &z;
            let n = bv_utils::mkOnes(&nm, ws + 1);
            scl = nm.mkNode(Kind::OR, (&(ext.eqNode(&z)), &(ext.eqNode(&n))));
        }
    }
    let scr = nm.mkNode(litk, (&(bv_utils::mkSignExtend(x, ws)), t));

    nm.mkNode(Kind::IMPLIES, (&scl, &scr))
}
