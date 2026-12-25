/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Track T1 Pure-GPR Arbitrary-Precision Total Polyhedral B-Rep Boolean Producer
  (`BRep/Src/PolyBoolTotal.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`, `<= 6` GPR args/fn Extended C0 kernel
(`34` functions: `20` public API exports + `14` internal helpers):
1. `brep_pbt_bi_cmp_mag`: exact arbitrary-precision unsigned base-`2^32` limb-slice comparator.
2. `brep_pbt_bi_cmp`: exact signed arbitrary-precision `BrepPbtNum` comparator (`-1 / 0 / +1`).
3. `brep_pbt_bi_add_sub`: exact signed arbitrary-precision `a ± b` in monotonic `BrepPbtArena`.
4. `brep_pbt_bi_mul`: exact schoolbook base-`2^32` arbitrary-precision `a * b` (ZERO overflow!).
5. `brep_pbt_eval_plane_hom`: exact homogeneous plane evaluation `A*X + B*Y + C*Z + D*W`.
6. `brep_pbt_plane_dot_sgn`: exact arbitrary-precision plane normal dot-product sign.
7. `brep_pbt_hom_pt_eq`: exact homogeneous `ℚ³` point equality (`X1*W2 == X2*W1`, etc.).
8. `brep_pbt_hom_edge_isect`: exact homogeneous edge-plane split `|e1|*P0 + |e0|*P1` (`W* > 0`).
9. `brep_pbt_bi_divexact`: exact signed multi-limb division `a / b` (fails closed on non-div).
10. `brep_pbt_bi_gcd`: exact multi-limb unsigned Euclidean GCD with `u64` fast path.
11. `brep_pbt_reduce_hom_pt`: exact homogeneous GCD reduction `(X,Y,Z,W)/gcd(|X|,|Y|,|Z|,W)`.
12. `brep_pbt_copy_pt` (internal): 16-word `BrepPbtHomPt` copy helper.
13. `brep_pbt_sh_split_poly_hom`: total arbitrary-precision Sutherland-Hodgman polygon splitter
    with mid-BSP exact homogeneous GCD vertex reduction (ZERO `2^18` cap, ZERO `SPLIT_NEEDED`!).
14. `brep_pbt_check_bsp_wf`: O(N) flat homogeneous topological-DAG BSP well-formedness validator.
15. `brep_pbt_filter_poly_in_bsp`: total iterative worklist BSP face filter with exact 2-stage
    coplanar tie-breaking & `DIFF` orientation flip (ZERO recursion, ZERO geometric failure!).
16. `brep_pbt_cancel_coplanar_seams`: exact homogeneous 1-to-1 opposite directed seam canceller.
17. `brep_pbt_dihedral_lt`: exact arbitrary-precision CCW dihedral radial comparator around `+d`.
18. `brep_pbt_pair_pinch_edge`: exact non-manifold edge-pinch dihedral twin pairer (`2k` faces
    -> `k` solid-interior-bounding `(BWD, next CCW FWD)` pairs).
19. `brep_pbt_extract_cellular_shells`: exact cellular twin-involution (`∂C = 0`) certifier &
    iterative BFS multi-shell extractor (`n_shells >= 0`, including `0` for `A \ A = ∅`).
20. `brep_pbt_build_nesting_tree`: arbitrary-depth polyhedral shell nesting forest builder &
    strict containment / alternating volume-sign parity certifier (`d >= 0`).
21. `brep_pbt_eval_nested_bool_mask`: arbitrary-depth parity-depth solid membership & regularized
    Boolean inclusion-exclusion survival / orientation-flip evaluator.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.PolyBoolTotal

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_pbt_types.h" "
#ifndef LEANQBE_BREP_PBT_TYPES_H
#define LEANQBE_BREP_PBT_TYPES_H

#include \"brep_types.h\"

#define BREP_PBT_MAX_COUNT      0x0FFFFFFFULL
#define BREP_PBT_LIMB_MASK      0xFFFFFFFFULL
#define BREP_PBT_LIMB_BASE      0x100000000ULL

#define BREP_PBT_EVAL_INVALID   2LL
#define BREP_PBT_EVAL_CAP       3LL

#define BREP_PBT_SPLIT_COPLANAR 0ULL
#define BREP_PBT_SPLIT_BACK     1ULL
#define BREP_PBT_SPLIT_FRONT    2ULL
#define BREP_PBT_SPLIT_BOTH     3ULL

#define BREP_PBT_NEST_MAX_SHELLS 1024ULL
#define BREP_PBT_NO_PARENT       0xFFFFFFFFFFFFFFFFULL

/* 32-byte LP64 ABI-locked arbitrary-precision base-2^32 signed integer descriptor. */
typedef struct {
  u64 off; /* offset 0:  first limb index in arena->limbs[] */
  u64 len; /* offset 8:  active limb count (0 iff value == 0) */
  u64 neg; /* offset 16: 0 (>= 0) or 1 (< 0; 0 when len == 0) */
  u64 pad; /* offset 24: reserved */
} BrepPbtNum;

_Static_assert(sizeof(BrepPbtNum) == 32, \"BrepPbtNum must be 32 bytes\");
_Static_assert(offsetof(BrepPbtNum, off) == 0, \"BrepPbtNum.off\");
_Static_assert(offsetof(BrepPbtNum, len) == 8, \"BrepPbtNum.len\");
_Static_assert(offsetof(BrepPbtNum, neg) == 16, \"BrepPbtNum.neg\");
_Static_assert(offsetof(BrepPbtNum, pad) == 24, \"BrepPbtNum.pad\");

/* 32-byte LP64 ABI-locked monotonic base-2^32 limb arena + 8 scratch BrepPbtNum slots. */
typedef struct {
  u64        *limbs; /* offset 0:  writable u64 limb buffer (each limb < 2^32) */
  u64         len;   /* offset 8:  monotonic committed limb high-water mark */
  u64         cap;   /* offset 16: total capacity in u64 words */
  BrepPbtNum *tmp;   /* offset 24: caller 8-slot BrepPbtNum scratch array */
} BrepPbtArena;

_Static_assert(sizeof(BrepPbtArena) == 32, \"BrepPbtArena must be 32 bytes\");
_Static_assert(offsetof(BrepPbtArena, limbs) == 0, \"BrepPbtArena.limbs\");
_Static_assert(offsetof(BrepPbtArena, len) == 8, \"BrepPbtArena.len\");
_Static_assert(offsetof(BrepPbtArena, cap) == 16, \"BrepPbtArena.cap\");
_Static_assert(offsetof(BrepPbtArena, tmp) == 24, \"BrepPbtArena.tmp\");

/* 128-byte LP64 ABI-locked homogeneous 3D rational point (X/W, Y/W, Z/W), W > 0. */
typedef struct {
  BrepPbtNum x; /* offset 0  */
  BrepPbtNum y; /* offset 32 */
  BrepPbtNum z; /* offset 64 */
  BrepPbtNum w; /* offset 96 */
} BrepPbtHomPt;

_Static_assert(sizeof(BrepPbtHomPt) == 128, \"BrepPbtHomPt must be 128 bytes\");
_Static_assert(offsetof(BrepPbtHomPt, x) == 0, \"BrepPbtHomPt.x\");
_Static_assert(offsetof(BrepPbtHomPt, y) == 32, \"BrepPbtHomPt.y\");
_Static_assert(offsetof(BrepPbtHomPt, z) == 64, \"BrepPbtHomPt.z\");
_Static_assert(offsetof(BrepPbtHomPt, w) == 96, \"BrepPbtHomPt.w\");

/* 128-byte LP64 ABI-locked homogeneous 3D oriented plane A*x + B*y + C*z + D = 0. */
typedef struct {
  BrepPbtNum a; /* offset 0  */
  BrepPbtNum b; /* offset 32 */
  BrepPbtNum c; /* offset 64 */
  BrepPbtNum d; /* offset 96 */
} BrepPbtHomPlane;

_Static_assert(sizeof(BrepPbtHomPlane) == 128, \"BrepPbtHomPlane must be 128 bytes\");
_Static_assert(offsetof(BrepPbtHomPlane, a) == 0, \"BrepPbtHomPlane.a\");
_Static_assert(offsetof(BrepPbtHomPlane, b) == 32, \"BrepPbtHomPlane.b\");
_Static_assert(offsetof(BrepPbtHomPlane, c) == 64, \"BrepPbtHomPlane.c\");
_Static_assert(offsetof(BrepPbtHomPlane, d) == 96, \"BrepPbtHomPlane.d\");

/* 64-byte LP64 ABI-locked flat topological-DAG homogeneous BSP node. */
typedef struct {
  u64 is_leaf;   /* offset 0  */
  u64 solid;     /* offset 8  */
  u64 plane_id;  /* offset 16 */
  u64 child_neg; /* offset 24 */
  u64 child_pos; /* offset 32 */
  u64 pad0;      /* offset 40 */
  u64 pad1;      /* offset 48 */
  u64 pad2;      /* offset 56 */
} BrepPbtBspNode;

_Static_assert(sizeof(BrepPbtBspNode) == 64, \"BrepPbtBspNode must be 64 bytes\");
_Static_assert(offsetof(BrepPbtBspNode, is_leaf) == 0, \"BrepPbtBspNode.is_leaf\");
_Static_assert(offsetof(BrepPbtBspNode, child_pos) == 32, \"BrepPbtBspNode.child_pos\");

/* 64-byte LP64 ABI-locked oriented homogeneous 3D convex polygon descriptor. */
typedef struct {
  u64 plane_id;  /* offset 0  */
  u64 v_start;   /* offset 8  */
  u64 v_count;   /* offset 16 */
  u64 src_solid; /* offset 24 */
  u64 face_id;   /* offset 32 */
  u64 flipped;   /* offset 40 */
  u64 pad0;      /* offset 48 */
  u64 pad1;      /* offset 56 */
} BrepPbtPoly;

_Static_assert(sizeof(BrepPbtPoly) == 64, \"BrepPbtPoly must be 64 bytes\");
_Static_assert(offsetof(BrepPbtPoly, plane_id) == 0, \"BrepPbtPoly.plane_id\");
_Static_assert(offsetof(BrepPbtPoly, flipped) == 40, \"BrepPbtPoly.flipped\");

/* 64-byte LP64 ABI-locked iterative BSP worklist entry. */
typedef struct {
  u64 plane_id;  /* offset 0  */
  u64 v_start;   /* offset 8  */
  u64 v_count;   /* offset 16 */
  u64 src_solid; /* offset 24 */
  u64 face_id;   /* offset 32 */
  u64 flipped;   /* offset 40 */
  u64 node_idx;  /* offset 48 */
  u64 stage;     /* offset 56 */
} BrepPbtWorkItem;

_Static_assert(sizeof(BrepPbtWorkItem) == 64, \"BrepPbtWorkItem must be 64 bytes\");
_Static_assert(offsetof(BrepPbtWorkItem, node_idx) == 48, \"BrepPbtWorkItem.node_idx\");
_Static_assert(offsetof(BrepPbtWorkItem, stage) == 56, \"BrepPbtWorkItem.stage\");

/* 64-byte LP64 ABI-locked split/filter scratch & vertex arena context. */
typedef struct {
  BrepPbtArena *arena;    /* offset 0  */
  BrepPbtHomPt *verts;    /* offset 8  */
  u64           v_len;    /* offset 16 */
  u64           v_cap;    /* offset 24 */
  BrepPbtNum   *eval_buf; /* offset 32 */
  u64           eval_cap; /* offset 40 */
  BrepPbtPoly  *poly_tmp; /* offset 48: caller 3-slot BrepPbtPoly scratch (cur, neg, pos) */
  u64           pad;      /* offset 56 */
} BrepPbtCtx;

_Static_assert(sizeof(BrepPbtCtx) == 64, \"BrepPbtCtx must be 64 bytes\");
_Static_assert(offsetof(BrepPbtCtx, arena) == 0, \"BrepPbtCtx.arena\");
_Static_assert(offsetof(BrepPbtCtx, poly_tmp) == 48, \"BrepPbtCtx.poly_tmp\");

/* 48-byte LP64 ABI-locked read-only homogeneous BSP view + caller worklist stack. */
typedef struct {
  const BrepPbtBspNode  *nodes;    /* offset 0  */
  u64                    n_nodes;  /* offset 8  */
  const BrepPbtHomPlane *planes;   /* offset 16 */
  u64                    n_planes; /* offset 24 */
  BrepPbtWorkItem       *work;     /* offset 32 */
  u64                    work_cap; /* offset 40 */
} BrepPbtBspView;

_Static_assert(sizeof(BrepPbtBspView) == 48, \"BrepPbtBspView must be 48 bytes\");
_Static_assert(offsetof(BrepPbtBspView, work_cap) == 40, \"BrepPbtBspView.work_cap\");

/* 32-byte LP64 ABI-locked surviving output polygon buffer descriptor. */
typedef struct {
  BrepPbtPoly *polys; /* offset 0  */
  u64          cap;   /* offset 8  */
  u64          count; /* offset 16 */
  u64          pad;   /* offset 24 */
} BrepPbtPolyBuf;

_Static_assert(sizeof(BrepPbtPolyBuf) == 32, \"BrepPbtPolyBuf must be 32 bytes\");
_Static_assert(offsetof(BrepPbtPolyBuf, count) == 16, \"BrepPbtPolyBuf.count\");

/* 32-byte LP64 ABI-locked directed coplanar boundary edge for exact seam cancellation. */
typedef struct {
  u64 v0;        /* offset 0  */
  u64 v1;        /* offset 8  */
  u64 face_id;   /* offset 16 */
  u64 cancelled; /* offset 24 */
} BrepPbtDirEdge;

_Static_assert(sizeof(BrepPbtDirEdge) == 32, \"BrepPbtDirEdge must be 32 bytes\");
_Static_assert(offsetof(BrepPbtDirEdge, cancelled) == 24, \"BrepPbtDirEdge.cancelled\");

/* 80-byte LP64 ABI-locked incident half-edge around a non-manifold pinch edge. */
typedef struct {
  BrepPbtNum wu;    /* offset 0:  exact inward-to-face U coord (w . b1) */
  BrepPbtNum wv;    /* offset 32: exact inward-to-face V coord (w . b2) */
  u64        he_id; /* offset 64: global half-edge index */
  u64        dir;   /* offset 72: 0 = FWD, 1 = BWD */
} BrepPbtPinchHe;

_Static_assert(sizeof(BrepPbtPinchHe) == 80, \"BrepPbtPinchHe must be 80 bytes\");
_Static_assert(offsetof(BrepPbtPinchHe, wu) == 0, \"BrepPbtPinchHe.wu\");
_Static_assert(offsetof(BrepPbtPinchHe, wv) == 32, \"BrepPbtPinchHe.wv\");
_Static_assert(offsetof(BrepPbtPinchHe, he_id) == 64, \"BrepPbtPinchHe.he_id\");
_Static_assert(offsetof(BrepPbtPinchHe, dir) == 72, \"BrepPbtPinchHe.dir\");

/* 64-byte LP64 ABI-locked cellular half-edge record for watertight multi-shell extraction. */
typedef struct {
  u64 face_id; /* offset 0  */
  u64 v0;      /* offset 8  */
  u64 v1;      /* offset 16 */
  u64 twin;    /* offset 24 */
  u64 next;    /* offset 32 */
  u64 prev;    /* offset 40 */
  u64 pad0;    /* offset 48 */
  u64 pad1;    /* offset 56 */
} BrepPbtCellHe;

_Static_assert(sizeof(BrepPbtCellHe) == 64, \"BrepPbtCellHe must be 64 bytes\");
_Static_assert(offsetof(BrepPbtCellHe, twin) == 24, \"BrepPbtCellHe.twin\");
_Static_assert(offsetof(BrepPbtCellHe, prev) == 40, \"BrepPbtCellHe.prev\");

/* 32-byte LP64 ABI-locked nesting forest view + cell membership bitvector for one solid. */
typedef struct {
  const u64 *parent;   /* offset 0:  parent[n_shells] (BREP_PBT_NO_PARENT for roots) */
  const u64 *depth;    /* offset 8:  depth[n_shells]  (arbitrary depth >= 0, < n_shells) */
  const u64 *in_shell; /* offset 16: in_shell[n_shells] in {0, 1} */
  u64        n_shells; /* offset 24: 0 <= n_shells <= BREP_PBT_NEST_MAX_SHELLS */
} BrepPbtNestForestView;

_Static_assert(sizeof(BrepPbtNestForestView) == 32, \"BrepPbtNestForestView must be 32 bytes\");
_Static_assert(offsetof(BrepPbtNestForestView, parent) == 0, \"BrepPbtNestForestView.parent\");
_Static_assert(offsetof(BrepPbtNestForestView, depth) == 8, \"BrepPbtNestForestView.depth\");
_Static_assert(offsetof(BrepPbtNestForestView, in_shell) == 16, \"BrepPbtNestForestView.in_shell\");
_Static_assert(offsetof(BrepPbtNestForestView, n_shells) == 24, \"BrepPbtNestForestView.n_shells\");

/* 48-byte LP64 ABI-locked parity-depth Boolean evaluation output. */
typedef struct {
  u64 in_solid_A;        /* offset 0:  0 or 1 (even_A - odd_A) */
  u64 in_solid_B;        /* offset 8:  0 or 1 (even_B - odd_B) */
  u64 in_result;         /* offset 16: 0 or 1 (op(in_solid_A, in_solid_B)) */
  u64 survive_A_at_cell; /* offset 24: 0 or 1 */
  u64 survive_B_at_cell; /* offset 32: 0 or 1 */
  u64 flip_B_op;         /* offset 40: 1 iff op == BREP_OP_DIFF else 0 */
} BrepPbtNestedBoolOut;

_Static_assert(sizeof(BrepPbtNestedBoolOut) == 48, \"BrepPbtNestedBoolOut must be 48 bytes\");
_Static_assert(offsetof(BrepPbtNestedBoolOut, in_solid_A) == 0,
               \"BrepPbtNestedBoolOut.in_solid_A\");
_Static_assert(offsetof(BrepPbtNestedBoolOut, flip_B_op) == 40, \"BrepPbtNestedBoolOut.flip_B_op\");

#endif
"

brep_c0! brepPolyBoolTotal "
#include \"brep_pbt_types.h\"

/* 1. Exact unsigned arbitrary-precision base-2^32 limb-slice comparator (-1 / 0 / +1). */
i64 brep_pbt_bi_cmp_mag(const u64 *limbs, u64 off_a, u64 len_a, u64 off_b, u64 len_b) {
  if (len_a < len_b) return 0LL - 1LL;
  if (len_a > len_b) return 1LL;
  u64 i = len_a;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 la = limbs[off_a + i];
    u64 lb = limbs[off_b + i];
    if (la < lb) return 0LL - 1LL;
    if (la > lb) return 1LL;
  }
  return 0LL;
}

/* 2. Exact signed arbitrary-precision BrepPbtNum comparator (-1 / 0 / +1). */
i64 brep_pbt_bi_cmp(const u64 *limbs, const BrepPbtNum *a, const BrepPbtNum *b) {
  u64 alen = a->len;
  u64 blen = b->len;
  if (alen == 0ULL && blen == 0ULL) return 0LL;
  u64 aneg = a->neg;
  u64 bneg = b->neg;
  if (alen == 0ULL) {
    if (bneg == 1ULL) return 1LL;
    return 0LL - 1LL;
  }
  if (blen == 0ULL) {
    if (aneg == 1ULL) return 0LL - 1LL;
    return 1LL;
  }
  if (aneg != bneg) {
    if (aneg == 1ULL) return 0LL - 1LL;
    return 1LL;
  }
  i64 c = brep_pbt_bi_cmp_mag(limbs, a->off, alen, b->off, blen);
  if (aneg == 1ULL) return 0LL - c;
  return c;
}

/* 3a. Internal helper: exact unsigned magnitude sum hi + lo (hlen >= llen, hlen > 0). */
u64 brep_pbt_mag_add(BrepPbtArena *arena, const BrepPbtNum *hi, const BrepPbtNum *lo,
                     u64 rneg, BrepPbtNum *out) {
  u64 hoff = hi->off;
  u64 hlen = hi->len;
  u64 loff = lo->off;
  u64 llen = lo->len;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (hlen >= BREP_PBT_MAX_COUNT || hlen + 1ULL > cap - base) return BREP_ERR_CAPACITY;
  u64 carry = 0ULL;
  u64 k = 0ULL;
  while (k < hlen) {
    u64 la = limbs[hoff + k];
    u64 lb = 0ULL;
    if (k < llen) lb = limbs[loff + k];
    u64 sum = la + lb + carry;
    limbs[base + k] = sum & BREP_PBT_LIMB_MASK;
    carry = sum >> 32ULL;
    k = k + 1ULL;
  }
  u64 out_len = hlen;
  if (carry != 0ULL) {
    limbs[base + hlen] = carry;
    out_len = hlen + 1ULL;
  }
  arena->len = base + out_len;
  out->off = base;
  out->len = out_len;
  out->neg = rneg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 3b. Internal helper: exact unsigned magnitude difference hi - lo (mag(hi) > mag(lo)). */
u64 brep_pbt_mag_sub(BrepPbtArena *arena, const BrepPbtNum *hi, const BrepPbtNum *lo,
                     u64 rneg, BrepPbtNum *out) {
  u64 hoff = hi->off;
  u64 hlen = hi->len;
  u64 loff = lo->off;
  u64 llen = lo->len;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (hlen > cap - base) return BREP_ERR_CAPACITY;
  u64 borrow = 0ULL;
  u64 k = 0ULL;
  while (k < hlen) {
    u64 la = limbs[hoff + k];
    u64 lb = 0ULL;
    if (k < llen) lb = limbs[loff + k];
    u64 need = lb + borrow;
    if (la >= need) {
      limbs[base + k] = la - need;
      borrow = 0ULL;
    } else {
      limbs[base + k] = (la + BREP_PBT_LIMB_BASE) - need;
      borrow = 1ULL;
    }
    k = k + 1ULL;
  }
  u64 out_len = hlen;
  while (out_len > 0ULL && limbs[base + out_len - 1ULL] == 0ULL) {
    out_len = out_len - 1ULL;
  }
  arena->len = base + out_len;
  out->off = base;
  out->len = out_len;
  out->neg = rneg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 3. Exact signed arbitrary-precision a + b (flip_b=0) or a - b (flip_b=1) in monotonic arena. */
u64 brep_pbt_bi_add_sub(BrepPbtArena *arena, const BrepPbtNum *a, const BrepPbtNum *b,
                        u64 flip_b, BrepPbtNum *out) {
  u64 alen = a->len;
  u64 blen = b->len;
  u64 aneg = 0ULL;
  if (alen != 0ULL) aneg = a->neg;
  u64 bneg = 0ULL;
  if (blen != 0ULL) bneg = b->neg ^ (flip_b & 1ULL);
  if (alen == 0ULL && blen == 0ULL) {
    out->off = arena->len;
    out->len = 0ULL;
    out->neg = 0ULL;
    out->pad = 0ULL;
    return BREP_OK;
  }
  if (alen == 0ULL) {
    return brep_pbt_mag_add(arena, b, a, bneg, out);
  }
  if (blen == 0ULL) {
    return brep_pbt_mag_add(arena, a, b, aneg, out);
  }
  if (aneg == bneg) {
    if (alen >= blen) return brep_pbt_mag_add(arena, a, b, aneg, out);
    return brep_pbt_mag_add(arena, b, a, aneg, out);
  }
  i64 cmp = brep_pbt_bi_cmp_mag(arena->limbs, a->off, alen, b->off, blen);
  if (cmp == 0LL) {
    out->off = arena->len;
    out->len = 0ULL;
    out->neg = 0ULL;
    out->pad = 0ULL;
    return BREP_OK;
  }
  if (cmp > 0LL) {
    return brep_pbt_mag_sub(arena, a, b, aneg, out);
  }
  return brep_pbt_mag_sub(arena, b, a, bneg, out);
}

/* 4. Exact arbitrary-precision schoolbook base-2^32 multiplication a * b (ZERO overflow!). */
u64 brep_pbt_bi_mul(BrepPbtArena *arena, const BrepPbtNum *a, const BrepPbtNum *b,
                    BrepPbtNum *out) {
  u64 aoff = a->off;
  u64 alen = a->len;
  u64 boff = b->off;
  u64 blen = b->len;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (alen == 0ULL || blen == 0ULL) {
    out->off = base;
    out->len = 0ULL;
    out->neg = 0ULL;
    out->pad = 0ULL;
    return BREP_OK;
  }
  if (alen > BREP_PBT_MAX_COUNT || blen > BREP_PBT_MAX_COUNT) return BREP_ERR_CAPACITY;
  u64 prod_len = alen + blen;
  if (prod_len > cap - base) return BREP_ERR_CAPACITY;
  u64 z = 0ULL;
  while (z < prod_len) {
    limbs[base + z] = 0ULL;
    z = z + 1ULL;
  }
  u64 i = 0ULL;
  while (i < alen) {
    u64 ai = limbs[aoff + i];
    u64 carry = 0ULL;
    u64 j = 0ULL;
    while (j < blen) {
      u64 prod = ai * limbs[boff + j] + limbs[base + i + j] + carry;
      limbs[base + i + j] = prod & BREP_PBT_LIMB_MASK;
      carry = prod >> 32ULL;
      j = j + 1ULL;
    }
    limbs[base + i + blen] = carry;
    i = i + 1ULL;
  }
  if (limbs[base + prod_len - 1ULL] == 0ULL) {
    prod_len = prod_len - 1ULL;
  }
  arena->len = base + prod_len;
  out->off = base;
  out->len = prod_len;
  out->neg = a->neg ^ b->neg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 5. Exact homogeneous plane evaluation: out_val = A*X + B*Y + C*Z + D*W; returns sign/-1/0/+1. */
i64 brep_pbt_eval_plane_hom(BrepPbtArena *arena, const BrepPbtHomPt *pt,
                            const BrepPbtHomPlane *pl, BrepPbtNum *out_val) {
  if (pt->w.len == 0ULL || pt->w.neg != 0ULL) return BREP_PBT_EVAL_INVALID;
  if ((pl->a.len | pl->b.len | pl->c.len) == 0ULL) return BREP_PBT_EVAL_INVALID;
  BrepPbtNum *t = arena->tmp;
  if (brep_pbt_bi_mul(arena, &pl->a, &pt->x, &t[0]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_mul(arena, &pl->b, &pt->y, &t[1]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_mul(arena, &pl->c, &pt->z, &t[2]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_mul(arena, &pl->d, &pt->w, &t[3]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_add_sub(arena, &t[0], &t[1], 0ULL, &t[4]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_add_sub(arena, &t[2], &t[3], 0ULL, &t[5]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_add_sub(arena, &t[4], &t[5], 0ULL, out_val) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (out_val->len == 0ULL) return 0LL;
  if (out_val->neg == 1ULL) return 0LL - 1LL;
  return 1LL;
}

/* 6. Exact arbitrary-precision plane normal dot-product sign (-1/0/+1, 2=invalid, 3=cap). */
i64 brep_pbt_plane_dot_sgn(BrepPbtArena *arena, const BrepPbtHomPlane *p,
                           const BrepPbtHomPlane *q) {
  if ((p->a.len | p->b.len | p->c.len) == 0ULL) return BREP_PBT_EVAL_INVALID;
  if ((q->a.len | q->b.len | q->c.len) == 0ULL) return BREP_PBT_EVAL_INVALID;
  BrepPbtNum *t = arena->tmp;
  if (brep_pbt_bi_mul(arena, &p->a, &q->a, &t[0]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_mul(arena, &p->b, &q->b, &t[1]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_mul(arena, &p->c, &q->c, &t[2]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_add_sub(arena, &t[0], &t[1], 0ULL, &t[3]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (brep_pbt_bi_add_sub(arena, &t[3], &t[2], 0ULL, &t[4]) != BREP_OK) return BREP_PBT_EVAL_CAP;
  if (t[4].len == 0ULL) return 0LL;
  if (t[4].neg == 1ULL) return 0LL - 1LL;
  return 1LL;
}

/* 7. Exact homogeneous Q^3 point equality (0=NEQ, 1=EQ, 5=CAP, 6=INVALID). */
u64 brep_pbt_hom_pt_eq(BrepPbtArena *arena, const BrepPbtHomPt *p, const BrepPbtHomPt *q) {
  if (p->w.len == 0ULL || p->w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
  if (q->w.len == 0ULL || q->w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
  BrepPbtNum *t = arena->tmp;
  if (brep_pbt_bi_mul(arena, &p->x, &q->w, &t[0]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &q->x, &p->w, &t[1]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_cmp(arena->limbs, &t[0], &t[1]) != 0LL) return 0ULL;
  if (brep_pbt_bi_mul(arena, &p->y, &q->w, &t[0]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &q->y, &p->w, &t[1]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_cmp(arena->limbs, &t[0], &t[1]) != 0LL) return 0ULL;
  if (brep_pbt_bi_mul(arena, &p->z, &q->w, &t[0]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &q->z, &p->w, &t[1]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_cmp(arena->limbs, &t[0], &t[1]) != 0LL) return 0ULL;
  return 1ULL;
}

/* 8. Exact homogeneous edge-plane intersection P* = |e1|*P0 + |e0|*P1 (W* > 0, eval(P*,H) == 0). */
u64 brep_pbt_hom_edge_isect(BrepPbtArena *arena, const BrepPbtHomPt *p0, const BrepPbtHomPt *p1,
                            const BrepPbtNum *e0, const BrepPbtNum *e1, BrepPbtHomPt *out_pt) {
  if (p0->w.len == 0ULL || p0->w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
  if (p1->w.len == 0ULL || p1->w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
  if (e0->len == 0ULL || e1->len == 0ULL || e0->neg == e1->neg) return BREP_ERR_CERT_FAIL;
  BrepPbtNum *t = arena->tmp;
  t[0].off = e1->off;
  t[0].len = e1->len;
  t[0].neg = 0ULL;
  t[0].pad = 0ULL;
  t[1].off = e0->off;
  t[1].len = e0->len;
  t[1].neg = 0ULL;
  t[1].pad = 0ULL;
  if (brep_pbt_bi_mul(arena, &t[0], &p0->x, &t[2]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &t[1], &p1->x, &t[3]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_add_sub(arena, &t[2], &t[3], 0ULL, &out_pt->x) != BREP_OK) {
    return BREP_ERR_CAPACITY;
  }
  if (brep_pbt_bi_mul(arena, &t[0], &p0->y, &t[2]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &t[1], &p1->y, &t[3]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_add_sub(arena, &t[2], &t[3], 0ULL, &out_pt->y) != BREP_OK) {
    return BREP_ERR_CAPACITY;
  }
  if (brep_pbt_bi_mul(arena, &t[0], &p0->z, &t[2]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &t[1], &p1->z, &t[3]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_add_sub(arena, &t[2], &t[3], 0ULL, &out_pt->z) != BREP_OK) {
    return BREP_ERR_CAPACITY;
  }
  if (brep_pbt_bi_mul(arena, &t[0], &p0->w, &t[2]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &t[1], &p1->w, &t[3]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_add_sub(arena, &t[2], &t[3], 0ULL, &out_pt->w) != BREP_OK) {
    return BREP_ERR_CAPACITY;
  }
  return BREP_OK;
}

/* 8a. Internal helper: exact 64-bit unsigned Euclidean GCD. */
u64 brep_pbt_bi_gcd_u64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 r = a % b;
    a = b;
    b = r;
  }
  return a;
}

/* 8b. Internal helper: shift limbs[r_off..r_off+rlen) left by 1 bit and insert bit (0/1). */
u64 brep_pbt_divrem_shl1(u64 *limbs, u64 r_off, u64 rlen, u64 bit) {
  u64 carry = bit;
  u64 k = 0ULL;
  while (k < rlen) {
    u64 v = (limbs[r_off + k] << 1ULL) | carry;
    limbs[r_off + k] = v & BREP_PBT_LIMB_MASK;
    carry = v >> 32ULL;
    k = k + 1ULL;
  }
  if (carry != 0ULL) {
    limbs[r_off + rlen] = carry;
    rlen = rlen + 1ULL;
  }
  return rlen;
}

/* 8c. Internal helper: in-place r -= b (r >= b) and trim leading zero limbs; returns new rlen. */
u64 brep_pbt_divrem_sub_trim(u64 *limbs, u64 r_off, u64 rlen, u64 boff, u64 blen) {
  u64 borrow = 0ULL;
  u64 s = 0ULL;
  while (s < rlen) {
    u64 la = limbs[r_off + s];
    u64 lb = 0ULL;
    if (s < blen) lb = limbs[boff + s];
    u64 nd = lb + borrow;
    u64 la_hi = la + BREP_PBT_LIMB_BASE;
    if (la >= nd) {
      limbs[r_off + s] = la - nd;
      borrow = 0ULL;
    } else {
      limbs[r_off + s] = la_hi - nd;
      borrow = 1ULL;
    }
    s = s + 1ULL;
  }
  while (rlen > 0ULL && limbs[r_off + rlen - 1ULL] == 0ULL) {
    rlen = rlen - 1ULL;
  }
  return rlen;
}

/* 8d. Internal helper: zero q/r workspace and run bit-by-bit restoring division loop. */
u64 brep_pbt_divrem_core_loop(u64 *limbs, const BrepPbtNum *a, const BrepPbtNum *b,
                              u64 q_off, u64 r_off) {
  u64 aoff = a->off;
  u64 alen = a->len;
  u64 boff = b->off;
  u64 blen = b->len;
  u64 need = alen + blen + 1ULL;
  u64 z = 0ULL;
  while (z < need) {
    limbs[q_off + z] = 0ULL;
    z = z + 1ULL;
  }
  u64 rlen = 0ULL;
  u64 pos = alen * 32ULL;
  while (pos > 0ULL) {
    pos = pos - 1ULL;
    u64 li = pos >> 5ULL;
    u64 bi = pos & 31ULL;
    u64 bit = (limbs[aoff + li] >> bi) & 1ULL;
    rlen = brep_pbt_divrem_shl1(limbs, r_off, rlen, bit);
    i64 rc = brep_pbt_bi_cmp_mag(limbs, r_off, rlen, boff, blen);
    if (rc >= 0LL) {
      rlen = brep_pbt_divrem_sub_trim(limbs, r_off, rlen, boff, blen);
      limbs[q_off + li] = limbs[q_off + li] | (1ULL << bi);
    }
  }
  return rlen;
}

/* 8e. Internal helper: exact unsigned multi-limb division |a| = q * |b| + r (0 <= r < |b|). */
u64 brep_pbt_bi_divrem_mag(BrepPbtArena *arena, const BrepPbtNum *a, const BrepPbtNum *b,
                           BrepPbtNum *out_q, BrepPbtNum *out_r) {
  u64 alen = a->len;
  u64 blen = b->len;
  if (blen == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 *limbs = arena->limbs;
  u64 base = arena->len;
  u64 cap = arena->cap;
  if (alen == 0ULL) {
    out_q->off = base; out_q->len = 0ULL; out_q->neg = 0ULL; out_q->pad = 0ULL;
    out_r->off = base; out_r->len = 0ULL; out_r->neg = 0ULL; out_r->pad = 0ULL;
    return BREP_OK;
  }
  u64 aoff = a->off;
  u64 boff = b->off;
  i64 cmp = brep_pbt_bi_cmp_mag(limbs, aoff, alen, boff, blen);
  if (cmp < 0LL) {
    out_q->off = base; out_q->len = 0ULL; out_q->neg = 0ULL; out_q->pad = 0ULL;
    out_r->off = aoff; out_r->len = alen; out_r->neg = 0ULL; out_r->pad = 0ULL;
    return BREP_OK;
  }
  if (cmp == 0LL) {
    if (1ULL > cap - base) return BREP_ERR_CAPACITY;
    limbs[base] = 1ULL;
    arena->len = base + 1ULL;
    out_q->off = base; out_q->len = 1ULL; out_q->neg = 0ULL; out_q->pad = 0ULL;
    out_r->off = base + 1ULL; out_r->len = 0ULL; out_r->neg = 0ULL; out_r->pad = 0ULL;
    return BREP_OK;
  }
  if (alen > BREP_PBT_MAX_COUNT || blen > BREP_PBT_MAX_COUNT) return BREP_ERR_CAPACITY;
  u64 need = alen + blen + 1ULL;
  if (need > cap - base) return BREP_ERR_CAPACITY;
  u64 q_off = base;
  u64 r_off = base + alen;
  u64 rlen = brep_pbt_divrem_core_loop(limbs, a, b, q_off, r_off);
  u64 qlen = alen;
  while (qlen > 0ULL && limbs[q_off + qlen - 1ULL] == 0ULL) {
    qlen = qlen - 1ULL;
  }
  out_q->off = q_off; out_q->len = qlen; out_q->neg = 0ULL; out_q->pad = 0ULL;
  out_r->off = r_off; out_r->len = rlen; out_r->neg = 0ULL; out_r->pad = 0ULL;
  if (rlen == 0ULL) {
    arena->len = q_off + qlen;
    out_r->off = q_off + qlen;
  } else {
    arena->len = r_off + rlen;
  }
  return BREP_OK;
}

/* 8f. Exact signed arbitrary-precision division a / b (fails closed if b==0 or b ∤ a). */
u64 brep_pbt_bi_divexact(BrepPbtArena *arena, const BrepPbtNum *a, const BrepPbtNum *b,
                         BrepPbtNum *out_q) {
  if (b->len == 0ULL) return BREP_ERR_CERT_FAIL;
  BrepPbtNum *t = arena->tmp;
  u64 rc = brep_pbt_bi_divrem_mag(arena, a, b, &t[0], &t[1]);
  if (rc != BREP_OK) return rc;
  if (t[1].len != 0ULL) return BREP_ERR_CERT_FAIL;
  out_q->off = t[0].off;
  out_q->len = t[0].len;
  if (t[0].len == 0ULL) {
    out_q->neg = 0ULL;
  } else {
    out_q->neg = a->neg ^ b->neg;
  }
  out_q->pad = 0ULL;
  return BREP_OK;
}

/* 8g. Exact arbitrary-precision non-negative Euclidean GCD(a, b) (with u64 fast path). */
u64 brep_pbt_bi_gcd(BrepPbtArena *arena, const BrepPbtNum *a, const BrepPbtNum *b,
                    BrepPbtNum *out_g) {
  if (a->len == 0ULL && b->len == 0ULL) {
    out_g->off = arena->len; out_g->len = 0ULL; out_g->neg = 0ULL; out_g->pad = 0ULL;
    return BREP_OK;
  }
  if (a->len == 0ULL) {
    out_g->off = b->off; out_g->len = b->len; out_g->neg = 0ULL; out_g->pad = 0ULL;
    return BREP_OK;
  }
  if (b->len == 0ULL) {
    out_g->off = a->off; out_g->len = a->len; out_g->neg = 0ULL; out_g->pad = 0ULL;
    return BREP_OK;
  }
  BrepPbtNum *t = arena->tmp;
  t[0].off = a->off; t[0].len = a->len; t[0].neg = 0ULL; t[0].pad = 0ULL;
  t[1].off = b->off; t[1].len = b->len; t[1].neg = 0ULL; t[1].pad = 0ULL;
  while (t[1].len > 0ULL) {
    if (t[0].len <= 2ULL && t[1].len <= 2ULL) {
      u64 *limbs = arena->limbs;
      u64 va = limbs[t[0].off];
      if (t[0].len == 2ULL) va = va | (limbs[t[0].off + 1ULL] << 32ULL);
      u64 vb = limbs[t[1].off];
      if (t[1].len == 2ULL) vb = vb | (limbs[t[1].off + 1ULL] << 32ULL);
      u64 g = brep_pbt_bi_gcd_u64(va, vb);
      u64 base = arena->len;
      u64 cap = arena->cap;
      if (g == 0ULL) {
        out_g->off = base; out_g->len = 0ULL; out_g->neg = 0ULL; out_g->pad = 0ULL;
        return BREP_OK;
      }
      u64 hi = g >> 32ULL;
      u64 need = (hi != 0ULL) ? 2ULL : 1ULL;
      if (need > cap - base) return BREP_ERR_CAPACITY;
      limbs[base] = g & BREP_PBT_LIMB_MASK;
      if (hi != 0ULL) limbs[base + 1ULL] = hi;
      arena->len = base + need;
      out_g->off = base; out_g->len = need; out_g->neg = 0ULL; out_g->pad = 0ULL;
      return BREP_OK;
    }
    u64 rc = brep_pbt_bi_divrem_mag(arena, &t[0], &t[1], &t[2], &t[3]);
    if (rc != BREP_OK) return rc;
    t[0].off = t[1].off; t[0].len = t[1].len; t[0].neg = 0ULL; t[0].pad = 0ULL;
    t[1].off = t[3].off; t[1].len = t[3].len; t[1].neg = 0ULL; t[1].pad = 0ULL;
  }
  out_g->off = t[0].off; out_g->len = t[0].len; out_g->neg = 0ULL; out_g->pad = 0ULL;
  return BREP_OK;
}

/* 8h. Exact in-place homogeneous GCD reduction (X,Y,Z,W) /= gcd(W,|X|,|Y|,|Z|), W > 0. */
u64 brep_pbt_reduce_hom_pt(BrepPbtArena *arena, BrepPbtHomPt *pt) {
  if (pt->w.len == 0ULL || pt->w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
  if (pt->w.len == 1ULL && arena->limbs[pt->w.off] == 1ULL) return BREP_OK;
  BrepPbtNum *t = arena->tmp;
  u64 rc = brep_pbt_bi_gcd(arena, &pt->w, &pt->x, &t[4]);
  if (rc != BREP_OK) return rc;
  if (t[4].len == 1ULL && arena->limbs[t[4].off] == 1ULL) return BREP_OK;
  rc = brep_pbt_bi_gcd(arena, &t[4], &pt->y, &t[5]);
  if (rc != BREP_OK) return rc;
  if (t[5].len == 1ULL && arena->limbs[t[5].off] == 1ULL) return BREP_OK;
  rc = brep_pbt_bi_gcd(arena, &t[5], &pt->z, &t[4]);
  if (rc != BREP_OK) return rc;
  if (t[4].len == 1ULL && arena->limbs[t[4].off] == 1ULL) return BREP_OK;
  rc = brep_pbt_bi_divexact(arena, &pt->x, &t[4], &t[5]);
  if (rc != BREP_OK) return rc;
  rc = brep_pbt_bi_divexact(arena, &pt->y, &t[4], &t[6]);
  if (rc != BREP_OK) return rc;
  rc = brep_pbt_bi_divexact(arena, &pt->z, &t[4], &t[7]);
  if (rc != BREP_OK) return rc;
  rc = brep_pbt_bi_divexact(arena, &pt->w, &t[4], &t[2]);
  if (rc != BREP_OK) return rc;
  pt->x.off = t[5].off; pt->x.len = t[5].len; pt->x.neg = t[5].neg; pt->x.pad = 0ULL;
  pt->y.off = t[6].off; pt->y.len = t[6].len; pt->y.neg = t[6].neg; pt->y.pad = 0ULL;
  pt->z.off = t[7].off; pt->z.len = t[7].len; pt->z.neg = t[7].neg; pt->z.pad = 0ULL;
  pt->w.off = t[2].off; pt->w.len = t[2].len; pt->w.neg = t[2].neg; pt->w.pad = 0ULL;
  return BREP_OK;
}

/* 9. Internal helper: copy 128-byte BrepPbtHomPt (16 u64 words). */
u64 brep_pbt_copy_pt(BrepPbtHomPt *dst, const BrepPbtHomPt *src) {
  dst->x.off = src->x.off;
  dst->x.len = src->x.len;
  dst->x.neg = src->x.neg;
  dst->x.pad = src->x.pad;
  dst->y.off = src->y.off;
  dst->y.len = src->y.len;
  dst->y.neg = src->y.neg;
  dst->y.pad = src->y.pad;
  dst->z.off = src->z.off;
  dst->z.len = src->z.len;
  dst->z.neg = src->z.neg;
  dst->z.pad = src->z.pad;
  dst->w.off = src->w.off;
  dst->w.len = src->w.len;
  dst->w.neg = src->w.neg;
  dst->w.pad = src->w.pad;
  return BREP_OK;
}

/* 9b. Internal helper: emit one SH half-space side (target_neg=1: back, 0: front).
 * Returns new cur_v (<= v_cap <= BREP_PBT_MAX_COUNT) or BREP_PBT_MAX_COUNT + 1 on capacity. */
u64 brep_pbt_sh_emit_side(BrepPbtCtx *ctx, const BrepPbtPoly *in_poly,
                          u64 target_neg, u64 cur_v) {
  u64 vs = in_poly->v_start;
  u64 vc = in_poly->v_count;
  u64 vcap = ctx->v_cap;
  BrepPbtArena *arena = ctx->arena;
  BrepPbtHomPt *verts = ctx->verts;
  BrepPbtNum *ebuf = ctx->eval_buf;
  u64 i = 0ULL;
  while (i < vc) {
    u64 j = (i + 1ULL < vc) ? (i + 1ULL) : 0ULL;
    u64 ei_len = ebuf[i].len;
    u64 ei_neg = ebuf[i].neg;
    if (ei_len == 0ULL || ei_neg == target_neg) {
      if (cur_v >= vcap) return BREP_PBT_MAX_COUNT + 1ULL;
      brep_pbt_copy_pt(&verts[cur_v], &verts[vs + i]);
      cur_v = cur_v + 1ULL;
    }
    if (ei_len != 0ULL && ebuf[j].len != 0ULL && ei_neg != ebuf[j].neg) {
      if (cur_v >= vcap) return BREP_PBT_MAX_COUNT + 1ULL;
      u64 irc = brep_pbt_hom_edge_isect(arena, &verts[vs + i], &verts[vs + j],
                                        &ebuf[i], &ebuf[j], &verts[cur_v]);
      if (irc != BREP_OK) return BREP_PBT_MAX_COUNT + 1ULL;
      u64 rrc = brep_pbt_reduce_hom_pt(arena, &verts[cur_v]);
      if (rrc != BREP_OK) return BREP_PBT_MAX_COUNT + 1ULL;
      cur_v = cur_v + 1ULL;
    }
    i = i + 1ULL;
  }
  return cur_v;
}

/* 10. Total arbitrary-precision homogeneous Sutherland-Hodgman polygon splitter
 * (returns 0=COPLANAR, 1=BACK, 2=FRONT, 3=BOTH, 5=CAPACITY, 6=INVALID). */
u64 brep_pbt_sh_split_poly_hom(BrepPbtCtx *ctx, const BrepPbtPoly *in_poly,
                               const BrepPbtHomPlane *pl,
                               BrepPbtPoly *out_neg, BrepPbtPoly *out_pos) {
  u64 vs = in_poly->v_start;
  u64 vc = in_poly->v_count;
  u64 vlen = ctx->v_len;
  if (vc < 3ULL || vs > vlen || vc > vlen - vs) return BREP_ERR_CERT_FAIL;
  if ((pl->a.len | pl->b.len | pl->c.len) == 0ULL) return BREP_ERR_CERT_FAIL;
  BrepPbtHomPt *verts = ctx->verts;
  u64 chk = 0ULL;
  while (chk < vc) {
    if (verts[vs + chk].w.len == 0ULL || verts[vs + chk].w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
    chk = chk + 1ULL;
  }
  if (vc > ctx->eval_cap) return BREP_ERR_CAPACITY;
  BrepPbtArena *arena = ctx->arena;
  BrepPbtNum *ebuf = ctx->eval_buf;
  u64 has_neg = 0ULL;
  u64 has_pos = 0ULL;
  u64 k = 0ULL;
  while (k < vc) {
    i64 s = brep_pbt_eval_plane_hom(arena, &verts[vs + k], pl, &ebuf[k]);
    if (s == BREP_PBT_EVAL_INVALID) return BREP_ERR_CERT_FAIL;
    if (s == BREP_PBT_EVAL_CAP) return BREP_ERR_CAPACITY;
    if (s < 0LL) {
      has_neg = 1ULL;
    } else {
      if (s > 0LL) {
        has_pos = 1ULL;
      }
    }
    k = k + 1ULL;
  }
  u64 pid = in_poly->plane_id;
  u64 ss = in_poly->src_solid;
  u64 fid = in_poly->face_id;
  u64 flp = in_poly->flipped;
  if (has_neg == 0ULL && has_pos == 0ULL) {
    out_neg->v_count = 0ULL;
    out_pos->v_count = 0ULL;
    return BREP_PBT_SPLIT_COPLANAR;
  }
  if (has_pos == 0ULL) {
    out_neg->plane_id = pid;
    out_neg->v_start = vs;
    out_neg->v_count = vc;
    out_neg->src_solid = ss;
    out_neg->face_id = fid;
    out_neg->flipped = flp;
    out_neg->pad0 = 0ULL;
    out_neg->pad1 = 0ULL;
    out_pos->v_count = 0ULL;
    return BREP_PBT_SPLIT_BACK;
  }
  if (has_neg == 0ULL) {
    out_pos->plane_id = pid;
    out_pos->v_start = vs;
    out_pos->v_count = vc;
    out_pos->src_solid = ss;
    out_pos->face_id = fid;
    out_pos->flipped = flp;
    out_pos->pad0 = 0ULL;
    out_pos->pad1 = 0ULL;
    out_neg->v_count = 0ULL;
    return BREP_PBT_SPLIT_FRONT;
  }
  u64 neg_start = vlen;
  u64 cur_v = brep_pbt_sh_emit_side(ctx, in_poly, 1ULL, vlen);
  if (cur_v > BREP_PBT_MAX_COUNT) return BREP_ERR_CAPACITY;
  u64 neg_cnt = cur_v - neg_start;
  u64 pos_start = cur_v;
  cur_v = brep_pbt_sh_emit_side(ctx, in_poly, 0ULL, pos_start);
  if (cur_v > BREP_PBT_MAX_COUNT) return BREP_ERR_CAPACITY;
  u64 pos_cnt = cur_v - pos_start;
  ctx->v_len = cur_v;
  out_neg->plane_id = pid;
  out_neg->v_start = neg_start;
  out_neg->v_count = neg_cnt;
  out_neg->src_solid = ss;
  out_neg->face_id = fid;
  out_neg->flipped = flp;
  out_neg->pad0 = 0ULL;
  out_neg->pad1 = 0ULL;
  out_pos->plane_id = pid;
  out_pos->v_start = pos_start;
  out_pos->v_count = pos_cnt;
  out_pos->src_solid = ss;
  out_pos->face_id = fid;
  out_pos->flipped = flp;
  out_pos->pad0 = 0ULL;
  out_pos->pad1 = 0ULL;
  return BREP_PBT_SPLIT_BOTH;
}

/* 11. O(N) flat homogeneous topological-DAG BSP tree well-formedness validator. */
u64 brep_pbt_check_bsp_wf(const BrepPbtBspNode *nodes, u64 n_nodes,
                          const BrepPbtHomPlane *planes, u64 n_planes) {
  if (n_nodes == 0ULL || n_nodes > BREP_PBT_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (n_planes > BREP_PBT_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_nodes) {
    u64 is_l = nodes[i].is_leaf;
    u64 sol = nodes[i].solid;
    u64 pid = nodes[i].plane_id;
    u64 cn = nodes[i].child_neg;
    u64 cp = nodes[i].child_pos;
    if (is_l == 1ULL) {
      if (sol > 1ULL || pid != 0ULL || cn != 0ULL || cp != 0ULL) return BREP_ERR_CERT_FAIL;
    } else {
      if (is_l != 0ULL || sol != 0ULL) return BREP_ERR_CERT_FAIL;
      if (pid >= n_planes) return BREP_ERR_CERT_FAIL;
      if (cn <= i || cn >= n_nodes || cp <= i || cp >= n_nodes) return BREP_ERR_CERT_FAIL;
      if ((planes[pid].a.len | planes[pid].b.len | planes[pid].c.len) == 0ULL) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 11b. Internal helper: single leaf-node pop step of iterative worklist BSP filter. */
u64 brep_pbt_filter_leaf_step(const BrepPbtBspNode *nd, BrepPbtWorkItem *work,
                              u64 sp, u64 op, BrepPbtPolyBuf *out_buf) {
  u64 sol = nd->solid;
  u64 src = work[sp].src_solid;
  u64 stg = work[sp].stage;
  if (src == 0ULL) {
    u64 keep = (op == BREP_OP_INTER) ? ((sol == 1ULL) ? 1ULL : 0ULL)
                                     : ((sol == 0ULL) ? 1ULL : 0ULL);
    if (keep == 1ULL) {
      u64 ocnt = out_buf->count;
      if (ocnt >= out_buf->cap) return BREP_PBT_MAX_COUNT + 1ULL;
      BrepPbtPoly *dst = out_buf->polys;
      dst[ocnt].plane_id = work[sp].plane_id;
      dst[ocnt].v_start = work[sp].v_start;
      dst[ocnt].v_count = work[sp].v_count;
      dst[ocnt].src_solid = 0ULL;
      dst[ocnt].face_id = work[sp].face_id;
      dst[ocnt].flipped = work[sp].flipped;
      dst[ocnt].pad0 = 0ULL;
      dst[ocnt].pad1 = 0ULL;
      out_buf->count = ocnt + 1ULL;
    }
    return sp;
  }
  u64 want = (op == BREP_OP_UNION) ? 0ULL : 1ULL;
  if (sol == want) {
    if (stg == 0ULL) {
      work[sp].node_idx = 0ULL;
      work[sp].stage = 1ULL;
      return sp + 1ULL;
    }
    u64 ocnt = out_buf->count;
    if (ocnt >= out_buf->cap) return BREP_PBT_MAX_COUNT + 1ULL;
    BrepPbtPoly *dst = out_buf->polys;
    u64 flp_out = (op == BREP_OP_DIFF) ? (1ULL - work[sp].flipped) : work[sp].flipped;
    dst[ocnt].plane_id = work[sp].plane_id;
    dst[ocnt].v_start = work[sp].v_start;
    dst[ocnt].v_count = work[sp].v_count;
    dst[ocnt].src_solid = 1ULL;
    dst[ocnt].face_id = work[sp].face_id;
    dst[ocnt].flipped = flp_out;
    dst[ocnt].pad0 = 0ULL;
    dst[ocnt].pad1 = 0ULL;
    out_buf->count = ocnt + 1ULL;
  }
  return sp;
}

/* 11c0. Internal helper: copy BrepPbtPoly + (nidx, stg) into a BrepPbtWorkItem slot. */
u64 brep_pbt_poly_to_work(BrepPbtWorkItem *dst, const BrepPbtPoly *src, u64 nidx, u64 stg) {
  dst->plane_id = src->plane_id;
  dst->v_start = src->v_start;
  dst->v_count = src->v_count;
  dst->src_solid = src->src_solid;
  dst->face_id = src->face_id;
  dst->flipped = src->flipped;
  dst->node_idx = nidx;
  dst->stage = stg;
  return BREP_OK;
}

/* 11c. Internal helper: single internal-node pop step of iterative worklist BSP filter. */
u64 brep_pbt_filter_node_step(BrepPbtCtx *ctx, const BrepPbtBspView *bsp, u64 sp, u64 op) {
  BrepPbtWorkItem *work = bsp->work;
  const BrepPbtBspNode *nodes = bsp->nodes;
  const BrepPbtHomPlane *planes = bsp->planes;
  u64 wcap = bsp->work_cap;
  u64 nidx = work[sp].node_idx;
  u64 stg = work[sp].stage;
  BrepPbtPoly *ptmp = ctx->poly_tmp;
  ptmp[0].plane_id = work[sp].plane_id;
  ptmp[0].v_start = work[sp].v_start;
  ptmp[0].v_count = work[sp].v_count;
  ptmp[0].src_solid = work[sp].src_solid;
  ptmp[0].face_id = work[sp].face_id;
  ptmp[0].flipped = work[sp].flipped;
  ptmp[0].pad0 = 0ULL;
  ptmp[0].pad1 = 0ULL;
  u64 spl_pid = nodes[nidx].plane_id;
  u64 cn = nodes[nidx].child_neg;
  u64 cp = nodes[nidx].child_pos;
  u64 sr = brep_pbt_sh_split_poly_hom(ctx, &ptmp[0], &planes[spl_pid], &ptmp[1], &ptmp[2]);
  if (sr == BREP_ERR_CAPACITY) return BREP_PBT_MAX_COUNT + 1ULL;
  if (sr == BREP_ERR_CERT_FAIL) return BREP_PBT_MAX_COUNT + 2ULL;
  if (sr == BREP_PBT_SPLIT_BACK) {
    work[sp].node_idx = cn;
    return sp + 1ULL;
  }
  if (sr == BREP_PBT_SPLIT_FRONT) {
    work[sp].node_idx = cp;
    return sp + 1ULL;
  }
  if (sr == BREP_PBT_SPLIT_BOTH) {
    if (sp + 2ULL > wcap) return BREP_PBT_MAX_COUNT + 1ULL;
    brep_pbt_poly_to_work(&work[sp], &ptmp[2], cp, stg);
    brep_pbt_poly_to_work(&work[sp + 1ULL], &ptmp[1], cn, stg);
    return sp + 2ULL;
  }
  i64 ds = brep_pbt_plane_dot_sgn(ctx->arena, &planes[ptmp[0].plane_id], &planes[spl_pid]);
  if (ds == BREP_PBT_EVAL_CAP) return BREP_PBT_MAX_COUNT + 1ULL;
  if (ds == BREP_PBT_EVAL_INVALID || ds == 0LL) return BREP_PBT_MAX_COUNT + 2ULL;
  u64 probe_pos = (ptmp[0].src_solid == 0ULL) ? ((op == BREP_OP_UNION) ? 1ULL : 0ULL) : stg;
  u64 go_pos = (ds > 0LL) ? probe_pos : (1ULL - probe_pos);
  work[sp].node_idx = (go_pos == 1ULL) ? cp : cn;
  return sp + 1ULL;
}

/* 12. Total arbitrary-precision iterative worklist BSP face filter (ZERO SPLIT_NEEDED!). */
u64 brep_pbt_filter_poly_in_bsp(BrepPbtCtx *ctx, const BrepPbtBspView *bsp,
                                const BrepPbtPoly *in_poly, u64 op,
                                BrepPbtPolyBuf *out_buf) {
  if (op > BREP_OP_DIFF) return BREP_ERR_CERT_FAIL;
  if (in_poly->src_solid > 1ULL) return BREP_ERR_CERT_FAIL;
  const BrepPbtBspNode *nodes = bsp->nodes;
  u64 n_nodes = bsp->n_nodes;
  const BrepPbtHomPlane *planes = bsp->planes;
  u64 n_planes = bsp->n_planes;
  if (brep_pbt_check_bsp_wf(nodes, n_nodes, planes, n_planes) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (in_poly->plane_id >= n_planes) return BREP_ERR_CERT_FAIL;
  u64 in_pid = in_poly->plane_id;
  if ((planes[in_pid].a.len | planes[in_pid].b.len | planes[in_pid].c.len) == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (in_poly->v_count < 3ULL || in_poly->v_start > ctx->v_len ||
      in_poly->v_count > ctx->v_len - in_poly->v_start) {
    return BREP_ERR_CERT_FAIL;
  }
  BrepPbtHomPt *iverts = ctx->verts;
  u64 ivs = in_poly->v_start;
  u64 ivc = in_poly->v_count;
  u64 chk = 0ULL;
  while (chk < ivc) {
    if (iverts[ivs + chk].w.len == 0ULL || iverts[ivs + chk].w.neg != 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    chk = chk + 1ULL;
  }
  if (out_buf->count > out_buf->cap) return BREP_ERR_CERT_FAIL;
  BrepPbtWorkItem *work = bsp->work;
  u64 wcap = bsp->work_cap;
  if (wcap == 0ULL) return BREP_ERR_CAPACITY;
  u64 orig_ocnt = out_buf->count;
  work[0].plane_id = in_pid;
  work[0].v_start = in_poly->v_start;
  work[0].v_count = in_poly->v_count;
  work[0].src_solid = in_poly->src_solid;
  work[0].face_id = in_poly->face_id;
  work[0].flipped = in_poly->flipped & 1ULL;
  work[0].node_idx = 0ULL;
  work[0].stage = 0ULL;
  u64 sp = 1ULL;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 nidx = work[sp].node_idx;
    u64 nxt_sp = 0ULL;
    if (nodes[nidx].is_leaf == 1ULL) {
      nxt_sp = brep_pbt_filter_leaf_step(&nodes[nidx], work, sp, op, out_buf);
    } else {
      nxt_sp = brep_pbt_filter_node_step(ctx, bsp, sp, op);
    }
    if (nxt_sp > BREP_PBT_MAX_COUNT) {
      out_buf->count = orig_ocnt;
      if (nxt_sp == BREP_PBT_MAX_COUNT + 1ULL) return BREP_ERR_CAPACITY;
      return BREP_ERR_CERT_FAIL;
    }
    sp = nxt_sp;
  }
  return BREP_OK;
}

/* 13. Exact homogeneous 1-to-1 opposite directed seam cancellation on coplanar sub-polygons. */
u64 brep_pbt_cancel_coplanar_seams(BrepPbtArena *arena, const BrepPbtHomPt *verts, u64 n_verts,
                                   BrepPbtDirEdge *edges, u64 n_edges) {
  if (n_verts > BREP_PBT_MAX_COUNT || n_edges > BREP_PBT_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 k = 0ULL;
  while (k < n_edges) {
    u64 ev0 = edges[k].v0;
    u64 ev1 = edges[k].v1;
    if (ev0 >= n_verts || ev1 >= n_verts) return BREP_ERR_CERT_FAIL;
    if (verts[ev0].w.len == 0ULL || verts[ev0].w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
    if (verts[ev1].w.len == 0ULL || verts[ev1].w.neg != 0ULL) return BREP_ERR_CERT_FAIL;
    edges[k].cancelled = 0ULL;
    k = k + 1ULL;
  }
  u64 i = 0ULL;
  while (i < n_edges) {
    if (edges[i].cancelled == 0ULL) {
      u64 iv0 = edges[i].v0;
      u64 iv1 = edges[i].v1;
      u64 j = i + 1ULL;
      u64 matched = 0ULL;
      while (j < n_edges && matched == 0ULL) {
        if (edges[j].cancelled == 0ULL) {
          u64 eq0 = brep_pbt_hom_pt_eq(arena, &verts[iv0], &verts[edges[j].v1]);
          if (eq0 >= BREP_ERR_CAPACITY) return eq0;
          if (eq0 == 1ULL) {
            u64 eq1 = brep_pbt_hom_pt_eq(arena, &verts[iv1], &verts[edges[j].v0]);
            if (eq1 >= BREP_ERR_CAPACITY) return eq1;
            if (eq1 == 1ULL) {
              edges[i].cancelled = 1ULL;
              edges[j].cancelled = 1ULL;
              matched = 1ULL;
            }
          }
        }
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 14. Exact arbitrary-precision CCW dihedral radial comparator (0=GE, 1=LT, 5=CAP, 6=INVALID). */
u64 brep_pbt_dihedral_lt(BrepPbtArena *arena, const BrepPbtPinchHe *a, const BrepPbtPinchHe *b) {
  if ((a->wu.len | a->wv.len) == 0ULL) return BREP_ERR_CERT_FAIL;
  if ((b->wu.len | b->wv.len) == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 ha = 1ULL;
  if ((a->wv.len != 0ULL && a->wv.neg == 0ULL) ||
      (a->wv.len == 0ULL && a->wu.len != 0ULL && a->wu.neg == 0ULL)) {
    ha = 0ULL;
  }
  u64 hb = 1ULL;
  if ((b->wv.len != 0ULL && b->wv.neg == 0ULL) ||
      (b->wv.len == 0ULL && b->wu.len != 0ULL && b->wu.neg == 0ULL)) {
    hb = 0ULL;
  }
  if (ha < hb) return 1ULL;
  if (ha > hb) return 0ULL;
  BrepPbtNum *t = arena->tmp;
  if (brep_pbt_bi_mul(arena, &a->wu, &b->wv, &t[0]) != BREP_OK) return BREP_ERR_CAPACITY;
  if (brep_pbt_bi_mul(arena, &a->wv, &b->wu, &t[1]) != BREP_OK) return BREP_ERR_CAPACITY;
  i64 c = brep_pbt_bi_cmp(arena->limbs, &t[0], &t[1]);
  if (c > 0LL) return 1ULL;
  return 0ULL;
}

/* 15. Verified non-manifold edge-pinch dihedral twin pairer (2k balanced -> k interior pairs). */
u64 brep_pbt_pair_pinch_edge(BrepPbtArena *arena, const BrepPbtPinchHe *items, u64 deg,
                             u64 *order, u64 *out_twins) {
  if (deg < 2ULL || deg > BREP_PBT_MAX_COUNT || (deg & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
  u64 n_fwd = 0ULL;
  u64 n_bwd = 0ULL;
  u64 i = 0ULL;
  while (i < deg) {
    u64 d = items[i].dir;
    if (d > 1ULL) return BREP_ERR_CERT_FAIL;
    if ((items[i].wu.len | items[i].wv.len) == 0ULL) return BREP_ERR_CERT_FAIL;
    if (d == 0ULL) {
      n_fwd = n_fwd + 1ULL;
    } else {
      n_bwd = n_bwd + 1ULL;
    }
    order[i] = i;
    i = i + 1ULL;
  }
  if (n_fwd != n_bwd) return BREP_ERR_CERT_FAIL;
  i = 1ULL;
  while (i < deg) {
    u64 key = order[i];
    u64 j = i;
    u64 done = 0ULL;
    while (j > 0ULL && done == 0ULL) {
      u64 prev = order[j - 1ULL];
      u64 lt = brep_pbt_dihedral_lt(arena, &items[key], &items[prev]);
      if (lt >= BREP_ERR_CAPACITY) return lt;
      if (lt == 1ULL) {
        order[j] = prev;
        j = j - 1ULL;
      } else {
        done = 1ULL;
      }
    }
    order[j] = key;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < deg) {
    u64 nxt = (i + 1ULL < deg) ? (i + 1ULL) : 0ULL;
    if (items[order[i]].dir == items[order[nxt]].dir) return BREP_ERR_CERT_FAIL;
    if (i + 1ULL < deg) {
      u64 slt = brep_pbt_dihedral_lt(arena, &items[order[i]], &items[order[i + 1ULL]]);
      if (slt >= BREP_ERR_CAPACITY) return slt;
      if (slt != 1ULL) return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  u64 start = (items[order[0]].dir == 1ULL) ? 0ULL : 1ULL;
  u64 half = deg >> 1ULL;
  u64 p = 0ULL;
  while (p < half) {
    u64 a_pos = start + (p << 1ULL);
    if (a_pos >= deg) a_pos = a_pos - deg;
    u64 b_pos = a_pos + 1ULL;
    if (b_pos >= deg) b_pos = b_pos - deg;
    out_twins[p << 1ULL] = items[order[a_pos]].he_id;
    out_twins[(p << 1ULL) + 1ULL] = items[order[b_pos]].he_id;
    p = p + 1ULL;
  }
  return BREP_OK;
}

/* 16. Verified cellular 2-manifold involution certifier (dC=0) & BFS multi-shell extractor. */
u64 brep_pbt_extract_cellular_shells(const BrepPbtCellHe *hes, u64 n_he, u64 n_faces,
                                     u64 *face_shell, u64 *queue, u64 *n_shells_out) {
  if (n_he == 0ULL && n_faces == 0ULL) {
    *n_shells_out = 0ULL;
    return BREP_OK;
  }
  if (n_he == 0ULL || n_faces == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_he > BREP_PBT_MAX_COUNT || n_faces > BREP_PBT_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 h = 0ULL;
  while (h < n_he) {
    u64 f = hes[h].face_id;
    u64 tw = hes[h].twin;
    u64 nx = hes[h].next;
    u64 pv = hes[h].prev;
    if (f >= n_faces || tw >= n_he || tw == h) return BREP_ERR_CERT_FAIL;
    if (nx >= n_he || pv >= n_he) return BREP_ERR_CERT_FAIL;
    if (hes[tw].twin != h) return BREP_ERR_CERT_FAIL;
    if (hes[tw].v0 != hes[h].v1 || hes[tw].v1 != hes[h].v0) return BREP_ERR_CERT_FAIL;
    if (hes[nx].prev != h || hes[pv].next != h) return BREP_ERR_CERT_FAIL;
    if (hes[nx].face_id != f || hes[nx].v0 != hes[h].v1) return BREP_ERR_CERT_FAIL;
    h = h + 1ULL;
  }
  u64 f = 0ULL;
  while (f < n_faces) {
    face_shell[f] = n_faces;
    f = f + 1ULL;
  }
  u64 n_shells = 0ULL;
  u64 seed = 0ULL;
  while (seed < n_faces) {
    if (face_shell[seed] == n_faces) {
      face_shell[seed] = n_shells;
      queue[0] = seed;
      u64 qh = 0ULL;
      u64 qt = 1ULL;
      while (qh < qt) {
        u64 cur = queue[qh];
        qh = qh + 1ULL;
        u64 eh = 0ULL;
        while (eh < n_he) {
          if (hes[eh].face_id == cur) {
            u64 tw_h = hes[eh].twin;
            u64 nf = hes[tw_h].face_id;
            if (face_shell[nf] == n_faces) {
              face_shell[nf] = n_shells;
              queue[qt] = nf;
              qt = qt + 1ULL;
            }
          }
          eh = eh + 1ULL;
        }
      }
      n_shells = n_shells + 1ULL;
    }
    seed = seed + 1ULL;
  }
  *n_shells_out = n_shells;
  return BREP_OK;
}

/* 17a. Internal helper: validate arbitrary-depth shell nesting containment matrix & sign parity. */
u64 brep_pbt_validate_nesting_input(u64 n, const i64 *vol_sign, const u64 *contains) {
  if (n > BREP_PBT_NEST_MAX_SHELLS) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n) {
    i64 vs = vol_sign[i];
    if (vs != 1LL && vs != (0LL - 1LL)) return BREP_ERR_CERT_FAIL;
    u64 j = 0ULL;
    while (j < n) {
      u64 cij = contains[i * n + j];
      if (cij > 1ULL) return BREP_ERR_CERT_FAIL;
      if (i == j && cij != 0ULL) return BREP_ERR_CERT_FAIL;
      if (cij == 1ULL && contains[j * n + i] != 0ULL) return BREP_ERR_CERT_FAIL;
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < n) {
    u64 j = 0ULL;
    while (j < n) {
      u64 k = 0ULL;
      while (k < n) {
        u64 cij = contains[i * n + j];
        u64 cjk = contains[j * n + k];
        u64 cik = contains[i * n + k];
        if (cij == 1ULL && cjk == 1ULL && cik == 0ULL) return BREP_ERR_CERT_FAIL;
        if (cik == 1ULL && cjk == 1ULL && i != j) {
          if (cij == 0ULL && contains[j * n + i] == 0ULL) return BREP_ERR_CERT_FAIL;
        }
        k = k + 1ULL;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 k = 0ULL;
  while (k < n) {
    u64 d = 0ULL;
    u64 a = 0ULL;
    while (a < n) {
      if (contains[a * n + k] == 1ULL) d = d + 1ULL;
      a = a + 1ULL;
    }
    i64 expected = ((d & 1ULL) == 0ULL) ? 1LL : (0LL - 1LL);
    if (vol_sign[k] != expected) return BREP_ERR_CERT_FAIL;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 17. Verified arbitrary-depth polyhedral shell nesting forest builder (parent[i], depth[i]). */
u64 brep_pbt_build_nesting_tree(u64 n, const i64 *vol_sign, const u64 *contains,
                                u64 *out_parent, u64 *out_depth) {
  if (brep_pbt_validate_nesting_input(n, vol_sign, contains) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 k = 0ULL;
  while (k < n) {
    u64 d = 0ULL;
    u64 a = 0ULL;
    while (a < n) {
      if (contains[a * n + k] == 1ULL) d = d + 1ULL;
      a = a + 1ULL;
    }
    out_depth[k] = d;
    k = k + 1ULL;
  }
  k = 0ULL;
  while (k < n) {
    u64 dk = out_depth[k];
    u64 par = BREP_PBT_NO_PARENT;
    if (dk > 0ULL) {
      u64 a = 0ULL;
      while (a < n) {
        if (contains[a * n + k] == 1ULL && out_depth[a] + 1ULL == dk) {
          par = a;
        }
        a = a + 1ULL;
      }
    }
    out_parent[k] = par;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 18a. Internal helper: validate one nesting forest + membership bitvector, return parity (0/1). */
u64 brep_pbt_eval_forest_parity(const BrepPbtNestForestView *fv) {
  u64 n = fv->n_shells;
  if (n > BREP_PBT_NEST_MAX_SHELLS) return BREP_ERR_CERT_FAIL;
  const u64 *parent = fv->parent;
  const u64 *depth = fv->depth;
  const u64 *in_sh = fv->in_shell;
  u64 i = 0ULL;
  while (i < n) {
    u64 p = parent[i];
    u64 d = depth[i];
    u64 m = in_sh[i];
    if (d >= n || m > 1ULL) return BREP_ERR_CERT_FAIL;
    if (p == BREP_PBT_NO_PARENT) {
      if (d != 0ULL) return BREP_ERR_CERT_FAIL;
    } else {
      if (p >= n) return BREP_ERR_CERT_FAIL;
      if (depth[p] + 1ULL != d) return BREP_ERR_CERT_FAIL;
      if (m == 1ULL && in_sh[p] != 1ULL) return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < n) {
    if (in_sh[i] == 1ULL) {
      u64 di = depth[i];
      u64 j = i + 1ULL;
      while (j < n) {
        if (in_sh[j] == 1ULL && depth[j] == di) return BREP_ERR_CERT_FAIL;
        j = j + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  u64 cnt_even = 0ULL;
  u64 cnt_odd = 0ULL;
  i = 0ULL;
  while (i < n) {
    if (in_sh[i] == 1ULL) {
      if ((depth[i] & 1ULL) == 0ULL) {
        cnt_even = cnt_even + 1ULL;
      } else {
        cnt_odd = cnt_odd + 1ULL;
      }
    }
    i = i + 1ULL;
  }
  if (cnt_even < cnt_odd || cnt_even - cnt_odd > 1ULL) return BREP_ERR_CERT_FAIL;
  return cnt_even - cnt_odd;
}

/* 18. Verified arbitrary-depth parity-depth Boolean membership & shell inclusion-exclusion mask. */
u64 brep_pbt_eval_nested_bool_mask(const BrepPbtNestForestView *forest_A,
                                   const BrepPbtNestForestView *forest_B,
                                   u64 op, BrepPbtNestedBoolOut *out,
                                   u64 *out_flags_A, u64 *out_flags_B) {
  if (op > BREP_OP_DIFF) return BREP_ERR_CERT_FAIL;
  u64 in_A = brep_pbt_eval_forest_parity(forest_A);
  if (in_A > 1ULL) return BREP_ERR_CERT_FAIL;
  u64 in_B = brep_pbt_eval_forest_parity(forest_B);
  if (in_B > 1ULL) return BREP_ERR_CERT_FAIL;
  u64 in_res = 0ULL;
  if (op == BREP_OP_UNION) {
    in_res = in_A | in_B;
  } else {
    if (op == BREP_OP_INTER) {
      in_res = in_A & in_B;
    } else {
      in_res = in_A & (1ULL - in_B);
    }
  }
  u64 surv_A = (op == BREP_OP_INTER) ? in_B : (1ULL - in_B);
  u64 surv_B = (op == BREP_OP_UNION) ? (1ULL - in_A) : in_A;
  u64 flip_B = (op == BREP_OP_DIFF) ? 1ULL : 0ULL;
  out->in_solid_A = in_A;
  out->in_solid_B = in_B;
  out->in_result = in_res;
  out->survive_A_at_cell = surv_A;
  out->survive_B_at_cell = surv_B;
  out->flip_B_op = flip_B;
  u64 nA = forest_A->n_shells;
  const u64 *depA = forest_A->depth;
  const u64 *inShA = forest_A->in_shell;
  u64 i = 0ULL;
  while (i < nA) {
    out_flags_A[i] = surv_A | ((depA[i] & 1ULL) << 1ULL) | (inShA[i] << 2ULL);
    i = i + 1ULL;
  }
  u64 nB = forest_B->n_shells;
  const u64 *depB = forest_B->depth;
  const u64 *inShB = forest_B->in_shell;
  u64 j = 0ULL;
  while (j < nB) {
    u64 flp = (depB[j] ^ flip_B) & 1ULL;
    out_flags_B[j] = surv_B | (flp << 1ULL) | (inShB[j] << 2ULL);
    j = j + 1ULL;
  }
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Track-T1 Total Polyhedral Boolean C0 module
(`34` fns: `20` exported public API symbols + `14` internal helpers). -/
def brepPolyBoolTotalMod : Module :=
  { fns := brepPolyBoolTotal_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.PolyBoolTotal
