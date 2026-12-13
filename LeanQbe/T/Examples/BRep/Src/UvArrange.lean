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
# Stage 2a Pure-GPR 2D UV Arrangement & Topology Verification Primitives
  (`BRep/Src/UvArrange.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero `BiPool`,
zero floating-point ops, zero recursion, `<= 5` GPR args/fn, `0` externs, `0` exits Extended C0
Stage-2a UV arrangement & topology kernels:
1. `brep_key_widen_sat`: saturating lower/upper order-key ULP shift.
2. `brep_ivbox3_widen_ulp`: aliasing-safe outward ULP `BrepIvBox3` expansion (Learning #9).
3. `brep_i64_mul_eq_i128`: branchless-abs exact 128-bit signed product equality test (`c0_umul128`).
4. `brep_uv_dcel_check_twins`: arena-indirect 32-byte `BrepUvHalfEdge` DCEL structural,
   strict twin-involution, cycle-consistency, and `UV_POLE_EDGE` 2D retention checker
   (Learnings #1, #4).
5. `brep_uv_can_merge_collinear`: exact 128-bit collinear `LINE` merge & strict forward-monotonicity
   validator over `BrepUvVert2` (Learning #6).
6. `brep_uv_cw_hole_probe_edge`: single-pass CW hole-nesting lowest-slab probe edge selector
   strictly below every outgoing upper-boundary edge `h_out` (Learning #5).
7. `brep_uv_check_face_nesting`: single-pass UV face outer CCW + `k` CW hole loop winding,
   SolveSpace `>= 2`-arc rule, and contiguous DCEL slice partition validator (Learnings #4, #5).
8. `brep_coplanar_faces_mergeable`: coplanar sub-face merge compatibility & non-pole twin seam
   cancellation predicate for chained Boolean `T14` speedup (Learning #7).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.UvArrange

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_uv_arrange_types.h" "
#ifndef LEANQBE_BREP_UV_ARRANGE_TYPES_H
#define LEANQBE_BREP_UV_ARRANGE_TYPES_H

#include \"brep_types.h\"

/* Canonical finite IEEE-754 order-key bounds (skipping unused 0x7FFFFFFFFFFFFFFFULL). */
#define BREP_KEY_NEG_DBL_MAX 0x0010000000000000ULL
#define BREP_KEY_POS_DBL_MAX 0xFFEFFFFFFFFFFFFFULL
#define BREP_KEY_ZERO        0x8000000000000000ULL
#define BREP_KEY_NEG_ZERO    0x7FFFFFFFFFFFFFFFULL
#define BREP_KEY_NEG_MIN     0x7FFFFFFFFFFFFFFEULL

/* Half-edge flag bits (Learning #1 & #4) */
#define BREP_UV_HE_POLE      1u  /* UV_POLE_EDGE: retained in 2D UV, contracted in 3D */
#define BREP_UV_HE_LINE      2u  /* exact straight LINE segment in UV */
#define BREP_UV_HE_BOUNDARY  4u  /* boundary / T-junction pinned edge */
#define BREP_UV_HE_ACTIVE    8u  /* active in 2D UV cycle (required for all edges incl. poles) */

/* 32-byte arena-indirect 2D UV half-edge (zero inline polynomial bloat, LP64 ABI locked). */
typedef struct {
  u32 v_from;      /* offset 0:  origin UV vertex index (< n_verts) */
  u32 v_to;        /* offset 4:  destination UV vertex index (< n_verts) */
  u32 twin;        /* offset 8:  opposite half-edge index (< n_he) */
  u32 next;        /* offset 12: next half-edge around 2D UV cycle (< n_he) */
  u32 prev;        /* offset 16: prev half-edge around 2D UV cycle (< n_he) */
  u32 loop_id;     /* offset 20: owning UV loop index (< n_loops) */
  u32 flags;       /* offset 24: bit0=POLE, bit1=LINE, bit2=BOUNDARY, bit3=ACTIVE */
  u32 poly_handle; /* offset 28: arena handle to optional curve polynomial (0 for LINE/POLE) */
} BrepUvHalfEdge;

_Static_assert(sizeof(BrepUvHalfEdge) == 32, \"BrepUvHalfEdge must be 32 bytes\");
_Static_assert(offsetof(BrepUvHalfEdge, v_from) == 0, \"BrepUvHalfEdge.v_from offset\");
_Static_assert(offsetof(BrepUvHalfEdge, v_to) == 4, \"BrepUvHalfEdge.v_to offset\");
_Static_assert(offsetof(BrepUvHalfEdge, twin) == 8, \"BrepUvHalfEdge.twin offset\");
_Static_assert(offsetof(BrepUvHalfEdge, next) == 12, \"BrepUvHalfEdge.next offset\");
_Static_assert(offsetof(BrepUvHalfEdge, prev) == 16, \"BrepUvHalfEdge.prev offset\");
_Static_assert(offsetof(BrepUvHalfEdge, loop_id) == 20, \"BrepUvHalfEdge.loop_id offset\");
_Static_assert(offsetof(BrepUvHalfEdge, flags) == 24, \"BrepUvHalfEdge.flags offset\");
_Static_assert(offsetof(BrepUvHalfEdge, poly_handle) == 28, \"BrepUvHalfEdge.poly_handle offset\");

/* 16-byte exact quantized/dyadic 2D UV vertex (LP64 ABI locked). */
typedef struct {
  i64 u; /* offset 0 */
  i64 v; /* offset 8 */
} BrepUvVert2;

_Static_assert(sizeof(BrepUvVert2) == 16, \"BrepUvVert2 must be 16 bytes\");
_Static_assert(offsetof(BrepUvVert2, u) == 0, \"BrepUvVert2.u offset\");
_Static_assert(offsetof(BrepUvVert2, v) == 8, \"BrepUvVert2.v offset\");

/* UV loop orientation and flag bits (Learning #4 & #5) */
#define BREP_UV_LOOP_CW       0u
#define BREP_UV_LOOP_CCW      1u
#define BREP_UV_LOOP_CURVED   1u
#define BREP_UV_LOOP_HAS_POLE 2u

/* 32-byte UV face loop winding & nesting descriptor (LP64 ABI locked). */
typedef struct {
  u32 face_id;        /* offset 0:  owning face id */
  u32 orient;         /* offset 4:  1 = CCW outer, 0 = CW hole */
  u32 enclosing_loop; /* offset 8:  own index for outer, outer index for holes */
  u32 first_he;       /* offset 12: start half-edge offset in face DCEL slice */
  u32 edge_cnt;       /* offset 16: half-edge count (>=2 curved, >=3 LINE) */
  u32 flags;          /* offset 20: bit0=CURVED, bit1=HAS_POLE */
  u32 probe_he;       /* offset 24: lowest-slab CW probe edge for holes */
  u32 min_vert;       /* offset 28: leftmost vertex index of loop */
} BrepUvLoopDesc;

_Static_assert(sizeof(BrepUvLoopDesc) == 32, \"BrepUvLoopDesc must be 32 bytes\");
_Static_assert(offsetof(BrepUvLoopDesc, face_id) == 0, \"BrepUvLoopDesc.face_id offset\");
_Static_assert(offsetof(BrepUvLoopDesc, orient) == 4, \"BrepUvLoopDesc.orient offset\");
_Static_assert(offsetof(BrepUvLoopDesc, enclosing_loop) == 8,
               \"BrepUvLoopDesc.enclosing_loop offset\");
_Static_assert(offsetof(BrepUvLoopDesc, first_he) == 12, \"BrepUvLoopDesc.first_he offset\");
_Static_assert(offsetof(BrepUvLoopDesc, edge_cnt) == 16, \"BrepUvLoopDesc.edge_cnt offset\");
_Static_assert(offsetof(BrepUvLoopDesc, flags) == 20, \"BrepUvLoopDesc.flags offset\");
_Static_assert(offsetof(BrepUvLoopDesc, probe_he) == 24, \"BrepUvLoopDesc.probe_he offset\");
_Static_assert(offsetof(BrepUvLoopDesc, min_vert) == 28, \"BrepUvLoopDesc.min_vert offset\");

/* Surface kind constants for coplanar sub-face merge (Learning #7) */
#define BREP_SURF_KIND_PLANE    1u
#define BREP_SURF_KIND_CYLINDER 2u
#define BREP_SURF_KIND_SPHERE   3u
#define BREP_SURF_KIND_TORUS    4u

/* 32-byte surviving sub-face descriptor for coplanar seam elimination (LP64 ABI locked). */
typedef struct {
  u32 surf_id;      /* offset 0:  canonical supporting surface ID */
  u32 surf_kind;    /* offset 4:  1 = PLANE */
  u32 orient_bit;   /* offset 8:  0 or 1: effective outward normal orientation bit */
  u32 origin_shell; /* offset 12: 0 = A, 1 = B */
  u32 origin_class; /* offset 16: 0=OUT, 1=IN, 2=COPLANAR_SAME, 3=COPLANAR_OPP */
  u32 kept;         /* offset 20: 1 iff face survives into Boolean output C */
  u32 he_first;     /* offset 24: first half-edge index in face DCEL slice */
  u32 he_cnt;       /* offset 28: half-edge count in face DCEL slice */
} BrepCoplanarFaceDesc;

_Static_assert(sizeof(BrepCoplanarFaceDesc) == 32, \"BrepCoplanarFaceDesc must be 32 bytes\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, surf_id) == 0,
               \"BrepCoplanarFaceDesc.surf_id offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, surf_kind) == 4,
               \"BrepCoplanarFaceDesc.surf_kind offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, orient_bit) == 8,
               \"BrepCoplanarFaceDesc.orient_bit offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, origin_shell) == 12,
               \"BrepCoplanarFaceDesc.origin_shell offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, origin_class) == 16,
               \"BrepCoplanarFaceDesc.origin_class offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, kept) == 20, \"BrepCoplanarFaceDesc.kept offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, he_first) == 24,
               \"BrepCoplanarFaceDesc.he_first offset\");
_Static_assert(offsetof(BrepCoplanarFaceDesc, he_cnt) == 28,
               \"BrepCoplanarFaceDesc.he_cnt offset\");

#endif
"

brep_c0! brepUvArrange "
#include \"brep_uv_arrange_types.h\"

/* 1. Pure-GPR saturating outward finite order-key shift (Learning #9).
 * Clamps strictly inside [KEY_NEG_DBL_MAX, KEY_POS_DBL_MAX] \\ {0x7FFFFFFFFFFFFFFFULL}
 * and skips the unused 0x7FFFFFFFFFFFFFFFULL slot cleanly when crossing zero! */
u64 brep_key_widen_sat(u64 k, u64 d, u64 is_upper) {
  u64 lo_lim = BREP_KEY_NEG_DBL_MAX;
  u64 hi_lim = BREP_KEY_POS_DBL_MAX;
  if (is_upper == 0ULL) {
    if (k <= lo_lim) {
      return lo_lim;
    }
    u64 res = (d < k - lo_lim) ? (k - d) : lo_lim;
    if (k >= BREP_KEY_ZERO && res < BREP_KEY_ZERO) {
      if (res > lo_lim) {
        res = res - 1ULL;
      }
    }
    return res;
  }
  if (k >= hi_lim) {
    return hi_lim;
  }
  u64 res = (d < hi_lim - k) ? (k + d) : hi_lim;
  if (k <= BREP_KEY_NEG_MIN && res >= BREP_KEY_NEG_ZERO) {
    if (res < hi_lim) {
      res = res + 1ULL;
    }
  }
  return res;
}

/* 2. Aliasing-safe outward ULP expansion of a 48-byte BrepIvBox3 (Learning #9). */
void brep_ivbox3_widen_ulp(BrepIvBox3 *dst, const BrepIvBox3 *src, u64 delta_ulp) {
  u64 x0 = brep_key_widen_sat(src->xmin_k, delta_ulp, 0ULL);
  u64 x1 = brep_key_widen_sat(src->xmax_k, delta_ulp, 1ULL);
  u64 y0 = brep_key_widen_sat(src->ymin_k, delta_ulp, 0ULL);
  u64 y1 = brep_key_widen_sat(src->ymax_k, delta_ulp, 1ULL);
  u64 z0 = brep_key_widen_sat(src->zmin_k, delta_ulp, 0ULL);
  u64 z1 = brep_key_widen_sat(src->zmax_k, delta_ulp, 1ULL);
  dst->xmin_k = x0;
  dst->xmax_k = x1;
  dst->ymin_k = y0;
  dst->ymax_k = y1;
  dst->zmin_k = z0;
  dst->zmax_k = z1;
}

/* 3. Exact 128-bit signed product equality test: returns 1 iff a*b == c*d in Z
 * over ALL i64 inputs including INT64_MIN (branchless u64 abs, zero overflow/UB). */
u64 brep_i64_mul_eq_i128(i64 a, i64 b, i64 c, i64 d) {
  u64 ua = (u64)a;
  u64 ub = (u64)b;
  u64 uc = (u64)c;
  u64 ud = (u64)d;
  u64 na = ua >> 63ULL;
  u64 nb = ub >> 63ULL;
  u64 nc = uc >> 63ULL;
  u64 nd = ud >> 63ULL;
  u64 ma = 0ULL - na;
  u64 mb = 0ULL - nb;
  u64 mc = 0ULL - nc;
  u64 md = 0ULL - nd;
  u64 aa = (ua ^ ma) - ma;
  u64 ab = (ub ^ mb) - mb;
  u64 ac = (uc ^ mc) - mc;
  u64 ad = (ud ^ md) - md;
  u64 p1lo = 0ULL;
  u64 p1hi = 0ULL;
  C0_TIE2(p1lo, p1hi, c0_umul128(aa, ab));
  u64 p2lo = 0ULL;
  u64 p2hi = 0ULL;
  C0_TIE2(p2lo, p2hi, c0_umul128(ac, ad));
  if (p1lo != p2lo || p1hi != p2hi) {
    return 0ULL;
  }
  if ((p1lo | p1hi) == 0ULL) {
    return 1ULL;
  }
  if ((na ^ nb) == (nc ^ nd)) {
    return 1ULL;
  }
  return 0ULL;
}

/* 4. Arena-indirect 2D UV DCEL structural, twin-involution & UV_POLE_EDGE retention checker
 * (Learnings #1 & #4). */
u64 brep_uv_dcel_check_twins(const BrepUvHalfEdge *hes, u64 n_he, u64 n_verts, u64 n_loops) {
  if (n_he == 0ULL || n_he > 0x0FFFFFFFULL || n_verts > 0x0FFFFFFFULL || n_loops > 0x0FFFFFFFULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 e = 0ULL;
  while (e < n_he) {
    u64 vf = (u64)hes[e].v_from;
    u64 vt = (u64)hes[e].v_to;
    u64 tw = (u64)hes[e].twin;
    u64 nx = (u64)hes[e].next;
    u64 pr = (u64)hes[e].prev;
    u64 lp = (u64)hes[e].loop_id;
    u32 fl = hes[e].flags;
    if (vf >= n_verts || vt >= n_verts || vf == vt || tw >= n_he || nx >= n_he ||
        pr >= n_he || lp >= n_loops) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((fl & BREP_UV_HE_ACTIVE) == 0u) {
      return BREP_ERR_CERT_FAIL;
    }
    if (tw == e || (u64)hes[tw].twin != e || (u64)hes[tw].v_from != vt || (u64)hes[tw].v_to != vf) {
      return BREP_ERR_CERT_FAIL;
    }
    u32 tfl = hes[tw].flags;
    if ((tfl & BREP_UV_HE_POLE) != (fl & BREP_UV_HE_POLE)) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((tfl & BREP_UV_HE_LINE) != (fl & BREP_UV_HE_LINE)) {
      return BREP_ERR_CERT_FAIL;
    }
    if (nx == e || pr == e || (u64)hes[nx].prev != e || (u64)hes[pr].next != e) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)hes[nx].loop_id != lp || (u64)hes[pr].loop_id != lp || (u64)hes[nx].v_from != vt) {
      return BREP_ERR_CERT_FAIL;
    }
    e = e + 1ULL;
  }
  return BREP_OK;
}

/* 5. Exact 128-bit collinear LINE merge & strict forward-monotonicity validator (Learning #6). */
u64 brep_uv_can_merge_collinear(const BrepUvHalfEdge *hes, u64 n_he,
                                const BrepUvVert2 *verts, u64 n_verts, u64 e1) {
  if (e1 >= n_he) {
    return 0ULL;
  }
  u64 e2 = (u64)hes[e1].next;
  if (e2 >= n_he || e2 == e1) {
    return 0ULL;
  }
  if ((u64)hes[e2].prev != e1) {
    return 0ULL;
  }
  if (hes[e1].loop_id != hes[e2].loop_id || hes[e1].v_to != hes[e2].v_from) {
    return 0ULL;
  }
  u32 fl1 = hes[e1].flags;
  u32 fl2 = hes[e2].flags;
  if (fl1 != fl2 || (fl1 & 15u) != (BREP_UV_HE_LINE | BREP_UV_HE_ACTIVE)) {
    return 0ULL;
  }
  u64 i0 = (u64)hes[e1].v_from;
  u64 i1 = (u64)hes[e1].v_to;
  u64 i2 = (u64)hes[e2].v_to;
  if (i0 >= n_verts || i1 >= n_verts || i2 >= n_verts) {
    return 0ULL;
  }
  i64 u0 = verts[i0].u;
  i64 v0 = verts[i0].v;
  i64 u1 = verts[i1].u;
  i64 v1 = verts[i1].v;
  i64 u2 = verts[i2].u;
  i64 v2 = verts[i2].v;
  i64 lim = (i64)0x3FFFFFFFFFFFFFFFULL;
  i64 nlim = 0 - lim;
  if (u0 < nlim || u0 > lim || v0 < nlim || v0 > lim) {
    return 0ULL;
  }
  if (u1 < nlim || u1 > lim || v1 < nlim || v1 > lim) {
    return 0ULL;
  }
  if (u2 < nlim || u2 > lim || v2 < nlim || v2 > lim) {
    return 0ULL;
  }
  i64 du1 = u1 - u0;
  i64 dv1 = v1 - v0;
  i64 du2 = u2 - u1;
  i64 dv2 = v2 - v1;
  if (brep_i64_mul_eq_i128(du1, dv2, dv1, du2) == 0ULL) {
    return 0ULL;
  }
  if (du1 != 0) {
    if (du2 == 0) {
      return 0ULL;
    }
    if ((((u64)du1 ^ (u64)du2) >> 63ULL) == 0ULL) {
      return 1ULL;
    }
    return 0ULL;
  }
  if (dv1 == 0 || dv2 == 0) {
    return 0ULL;
  }
  if ((((u64)dv1 ^ (u64)dv2) >> 63ULL) == 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}

/* 6. CW hole-nesting lowest-slab probe edge selector (Learning #5).
 * Returns unique active edge entering min_vert in target_loop with strictly minimal slab_key
 * among ALL active incident edges (entering or outgoing h_out), or n_he if none/ambiguous. */
u64 brep_uv_cw_hole_probe_edge(const BrepUvHalfEdge *hes, const u64 *slab_keys,
                               u64 n_he, u64 target_loop, u64 min_vert) {
  u64 best_e = n_he;
  u64 best_key = 0ULL;
  u64 tie = 0ULL;
  u64 has_out = 0ULL;
  u64 min_out_key = 0ULL;
  u64 i = 0ULL;
  while (i < n_he) {
    if ((hes[i].flags & BREP_UV_HE_ACTIVE) != 0u && (u64)hes[i].loop_id == target_loop) {
      u64 sk = slab_keys[i];
      if ((u64)hes[i].v_to == min_vert) {
        if (best_e == n_he || sk < best_key) {
          best_e = i;
          best_key = sk;
          tie = 0ULL;
        } else {
          if (sk == best_key) {
            tie = 1ULL;
          }
        }
      }
      if ((u64)hes[i].v_from == min_vert) {
        if (has_out == 0ULL || sk < min_out_key) {
          has_out = 1ULL;
          min_out_key = sk;
        }
      }
    }
    i = i + 1ULL;
  }
  if (best_e == n_he || tie != 0ULL) {
    return n_he;
  }
  if (has_out != 0ULL && best_key >= min_out_key) {
    return n_he;
  }
  return best_e;
}

/* 7. UV face loop winding & nesting-tree validator (Learnings #4 & #5). */
u64 brep_uv_check_face_nesting(const BrepUvLoopDesc *loops, u64 n_loops,
                               u64 face_id, u64 face_he_cnt) {
  if (n_loops == 0ULL || n_loops > 0x0FFFFFFFULL || face_he_cnt > 0x0FFFFFFFULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 outer_cnt = 0ULL;
  u64 outer_idx = n_loops;
  u64 hole_cnt = 0ULL;
  u64 hole_enc = n_loops;
  u64 sum_he = 0ULL;
  u64 i = 0ULL;
  while (i < n_loops) {
    if ((u64)loops[i].face_id != face_id) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 orient = (u64)loops[i].orient;
    u64 enc = (u64)loops[i].enclosing_loop;
    u64 fhe = (u64)loops[i].first_he;
    u64 ecnt = (u64)loops[i].edge_cnt;
    u32 flags = loops[i].flags;
    if (ecnt < 2ULL || ((flags & BREP_UV_LOOP_CURVED) == 0u && ecnt < 3ULL)) {
      return BREP_ERR_CERT_FAIL;
    }
    if (fhe != sum_he || ecnt > face_he_cnt - sum_he) {
      return BREP_ERR_CERT_FAIL;
    }
    sum_he = sum_he + ecnt;
    if (orient == (u64)BREP_UV_LOOP_CCW) {
      if (outer_cnt != 0ULL || enc != i) {
        return BREP_ERR_CERT_FAIL;
      }
      outer_cnt = 1ULL;
      outer_idx = i;
    } else {
      if (orient != (u64)BREP_UV_LOOP_CW || enc >= n_loops || enc == i) {
        return BREP_ERR_CERT_FAIL;
      }
      if (hole_cnt == 0ULL) {
        hole_enc = enc;
      } else {
        if (enc != hole_enc) {
          return BREP_ERR_CERT_FAIL;
        }
      }
      hole_cnt = hole_cnt + 1ULL;
    }
    i = i + 1ULL;
  }
  if (outer_cnt != 1ULL || sum_he != face_he_cnt) {
    return BREP_ERR_CERT_FAIL;
  }
  if (hole_cnt != 0ULL && hole_enc != outer_idx) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}

/* 8. Coplanar sub-face merge compatibility predicate (Learning #7). */
u64 brep_coplanar_faces_mergeable(const BrepCoplanarFaceDesc *f1, const BrepCoplanarFaceDesc *f2,
                                  const BrepUvHalfEdge *hes, u64 n_he, u64 e1) {
  if (f1->kept != 1u || f2->kept != 1u) {
    return 0ULL;
  }
  if (f1->surf_kind != BREP_SURF_KIND_PLANE || f2->surf_kind != BREP_SURF_KIND_PLANE) {
    return 0ULL;
  }
  if (f1->surf_id != f2->surf_id) {
    return 0ULL;
  }
  u32 o1 = f1->orient_bit;
  if (o1 > 1u || o1 != f2->orient_bit) {
    return 0ULL;
  }
  u32 sh1 = f1->origin_shell;
  if (sh1 > 1u || sh1 != f2->origin_shell) {
    return 0ULL;
  }
  u32 cl1 = f1->origin_class;
  if (cl1 > 3u || cl1 != f2->origin_class) {
    return 0ULL;
  }
  if (e1 >= n_he) {
    return 0ULL;
  }
  u64 e2 = (u64)hes[e1].twin;
  if (e2 >= n_he || e2 == e1) {
    return 0ULL;
  }
  if ((u64)hes[e2].twin != e1) {
    return 0ULL;
  }
  if (hes[e2].v_from != hes[e1].v_to || hes[e2].v_to != hes[e1].v_from) {
    return 0ULL;
  }
  u32 fl1 = hes[e1].flags;
  u32 fl2 = hes[e2].flags;
  if ((fl1 & BREP_UV_HE_ACTIVE) == 0u || (fl2 & BREP_UV_HE_ACTIVE) == 0u) {
    return 0ULL;
  }
  if ((fl1 & BREP_UV_HE_POLE) != 0u || (fl2 & BREP_UV_HE_POLE) != 0u) {
    return 0ULL;
  }
  u64 s1 = (u64)f1->he_first;
  u64 c1 = (u64)f1->he_cnt;
  u64 s2 = (u64)f2->he_first;
  u64 c2 = (u64)f2->he_cnt;
  if (s1 > n_he || c1 > n_he - s1 || s2 > n_he || c2 > n_he - s2) {
    return 0ULL;
  }
  if (e1 < s1 || e1 >= s1 + c1 || e2 < s2 || e2 >= s2 + c2) {
    return 0ULL;
  }
  if (s1 + c1 <= s2 || s2 + c2 <= s1) {
    return 1ULL;
  }
  return 0ULL;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Stage-2a 2D UV arrangement C0 module (`8` functions). -/
def brepUvArrangeMod : Module :=
  { fns := brepUvArrange_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.UvArrange
