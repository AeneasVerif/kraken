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
# Phase 6 Wave P6-4 Pure-GPR Exact Polyhedral Minkowski & Chamfer Producer
  (`BRep/Src/MinkowskiProd.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero rodata, `<= 6` GPR args/fn Extended C0 module
(`14` exported functions, zero nested loops):
1. `brep_minkp_support_norm`: exact `L∞` (`|a|+|b|+|c|`) or `L1` (`max(|a|,|b|,|c|)`) support
   norm with full `Plane3D.Bounded` & `metric_kind <= 1` validation (`>= 1` or `-1` on error).
2. `brep_minkp_offset_plane_linf`: exact single-plane `L∞`/`L1` erode (`dir=0`) or dilate
   (`dir=1`) plane shift (`d ± r * h`) with overflow-checked `|d'| <= 2^38`.
3. `brep_minkp_check_offset_planes`: read-only array validator for open-face masked offset
   half-space planes (`1 <= n_planes <= 2^26-1`, `1 <= r <= 2^18`, all planes & shifts bounded).
4. `brep_minkp_check_hspace_bounds`: validates a bounded half-space list + strict interior
   Slater non-emptiness witness (`evalPlane(wit, H_i) < 0` for all `i`).
5. `brep_minkp_build_hspace_bsp`: builds a `Bsp3DFlatWf` `(n+2)`-node right-linear half-space
   intersection `Bsp3D` DAG directly from validated planes.
6. `brep_minkp_produce_erode_bsp`: exact `L∞`/`L1` Minkowski erosion `Bsp3D` producer
   (`A ⊖_mask B_r`) with optional `open_mask` for open-face cavities.
7. `brep_minkp_produce_dilate_box_bsp`: exact rectilinear box dilation `A ⊕ [-r, r]³` `Bsp3D`
   producer (`8`-node canonical box DAG).
8. `brep_minkp_produce_dilate_conv_bsp`: exact convex half-space outer dilation `Bsp3D` producer
   shifting all support planes outward by `r * h`.
9. `brep_minkp_make_edge_chamfer_plane`: exact integer edge bevel plane generator
   (`s1*p1 + s2*p2 + (0,0,0,setback)`).
10. `brep_minkp_make_corner_chamfer_plane`: exact integer corner clip plane generator
    (`p1 + p2 + p3 + (0,0,0,setback)`).
11. `brep_minkp_produce_chamfer_bsp`: exact polyhedral chamfer `Bsp3D` producer intersecting
    `base_planes ++ chamfer_planes` into a single `Bsp3DFlatWf` DAG.
12. `brep_minkp_produce_shell_bsp`: linear-space `O(k)` (`2k+2` nodes) exact polyhedral shelling
    `Bsp3D` producer structurally implementing `bspDiff A (A ⊖_mask B_r)`.
13. `brep_minkp_check_pt_in_eroded`: single-point eroded-cavity membership (`strict=0`) / strict
    non-emptiness witness (`strict=1`) & `>= r` clearance checker.
14. `brep_minkp_check_shell_cavity_sep`: batch cavity vertex wall-thickness separation & strict
    witness checker across `BrepBsp3DVert[]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.MinkowskiProd

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_minkowski_prod_types.h" "
#ifndef LEANQBE_BREP_MINKOWSKI_PROD_TYPES_H
#define LEANQBE_BREP_MINKOWSKI_PROD_TYPES_H

#include \"brep_types.h\"

/* Overflow-free bounds matching BRep/Src/Bsp3D.lean (byte-for-byte ABI lock!) */
#define BREP_MINKP_MAX_PLANES      0x03FFFFFFULL    /* 2^26 - 1; 2*k + 2 < 2^28 */
#define BREP_MINKP_COORD_BOUND     262144ULL        /* 2^18 */
#define BREP_MINKP_COORD_BOUND_I   262144LL         /* 2^18 */
#define BREP_MINKP_COORD_SPAN      524288ULL        /* 2^19 */
#define BREP_MINKP_PLANE_D_BOUND   274877906944ULL  /* 2^38 */
#define BREP_MINKP_PLANE_D_BOUND_I 274877906944LL   /* 2^38 */
#define BREP_MINKP_PLANE_D_SPAN    549755813888ULL  /* 2^39 */

/* Metric & direction tags */
#define BREP_MINKP_METRIC_LINF     0ULL
#define BREP_MINKP_METRIC_L1       1ULL
#define BREP_MINKP_DIR_ERODE       0ULL
#define BREP_MINKP_DIR_DILATE      1ULL

/* 32-byte LP64 ABI-locked oriented integer half-space plane a*x + b*y + c*z + d <= 0. */
typedef struct {
  i64 a; /* offset 0:  outward normal x (|a| <= 2^18) */
  i64 b; /* offset 8:  outward normal y (|b| <= 2^18) */
  i64 c; /* offset 16: outward normal z (|c| <= 2^18) */
  i64 d; /* offset 24: plane offset     (|d| <= 2^38) */
} BrepMinkPlane;

_Static_assert(sizeof(BrepMinkPlane) == 32, \"BrepMinkPlane must be 32 bytes\");
_Static_assert(offsetof(BrepMinkPlane, a) == 0, \"BrepMinkPlane.a\");
_Static_assert(offsetof(BrepMinkPlane, b) == 8, \"BrepMinkPlane.b\");
_Static_assert(offsetof(BrepMinkPlane, c) == 16, \"BrepMinkPlane.c\");
_Static_assert(offsetof(BrepMinkPlane, d) == 24, \"BrepMinkPlane.d\");

/* 48-byte LP64 ABI-locked integer axis-aligned box [x0,x1] x [y0,y1] x [z0,z1]. */
typedef struct {
  i64 x0; /* offset 0 */
  i64 x1; /* offset 8 */
  i64 y0; /* offset 16 */
  i64 y1; /* offset 24 */
  i64 z0; /* offset 32 */
  i64 z1; /* offset 40 */
} BrepMinkBox;

_Static_assert(sizeof(BrepMinkBox) == 48, \"BrepMinkBox must be 48 bytes\");
_Static_assert(offsetof(BrepMinkBox, x0) == 0, \"BrepMinkBox.x0\");
_Static_assert(offsetof(BrepMinkBox, x1) == 8, \"BrepMinkBox.x1\");
_Static_assert(offsetof(BrepMinkBox, y0) == 16, \"BrepMinkBox.y0\");
_Static_assert(offsetof(BrepMinkBox, y1) == 24, \"BrepMinkBox.y1\");
_Static_assert(offsetof(BrepMinkBox, z0) == 32, \"BrepMinkBox.z0\");
_Static_assert(offsetof(BrepMinkBox, z1) == 40, \"BrepMinkBox.z1\");

/* 32-byte LP64 ABI-locked shell/cavity parameter block (<= 6 GPR args/fn). */
typedef struct {
  i64 radius;      /* offset 0:  1 <= radius <= 2^18 */
  u64 metric_kind; /* offset 8:  0 = L_inf box, 1 = L_1 octahedron */
  u64 open_mask;   /* offset 16: bitmask of un-eroded open faces (i < 64) */
  u64 strict;      /* offset 24: 0 = closed (<= 0), 1 = strict interior (< 0) */
} BrepMinkShellParams;

_Static_assert(sizeof(BrepMinkShellParams) == 32, \"BrepMinkShellParams must be 32 bytes\");
_Static_assert(offsetof(BrepMinkShellParams, radius) == 0, \"BrepMinkShellParams.radius\");
_Static_assert(offsetof(BrepMinkShellParams, metric_kind) == 8,
  \"BrepMinkShellParams.metric_kind\");
_Static_assert(offsetof(BrepMinkShellParams, open_mask) == 16, \"BrepMinkShellParams.open_mask\");
_Static_assert(offsetof(BrepMinkShellParams, strict) == 24, \"BrepMinkShellParams.strict\");

#ifndef LEANQBE_BREP_BSP3D_TYPES_H
/* 64-byte LP64 ABI-locked flat topological-DAG BSP node (exact match with Bsp3D). */
typedef struct {
  i64 a;
  i64 b;
  i64 c;
  i64 d;
  u64 is_leaf;
  u64 solid;
  u64 child_neg;
  u64 child_pos;
} BrepBsp3DNode;

_Static_assert(sizeof(BrepBsp3DNode) == 64, \"BrepBsp3DNode must be 64 bytes\");
_Static_assert(offsetof(BrepBsp3DNode, a) == 0, \"BrepBsp3DNode.a\");
_Static_assert(offsetof(BrepBsp3DNode, b) == 8, \"BrepBsp3DNode.b\");
_Static_assert(offsetof(BrepBsp3DNode, c) == 16, \"BrepBsp3DNode.c\");
_Static_assert(offsetof(BrepBsp3DNode, d) == 24, \"BrepBsp3DNode.d\");
_Static_assert(offsetof(BrepBsp3DNode, is_leaf) == 32, \"BrepBsp3DNode.is_leaf\");
_Static_assert(offsetof(BrepBsp3DNode, solid) == 40, \"BrepBsp3DNode.solid\");
_Static_assert(offsetof(BrepBsp3DNode, child_neg) == 48, \"BrepBsp3DNode.child_neg\");
_Static_assert(offsetof(BrepBsp3DNode, child_pos) == 56, \"BrepBsp3DNode.child_pos\");

/* 32-byte LP64 ABI-locked output BSP tree buffer descriptor (exact match with Bsp3D). */
typedef struct {
  BrepBsp3DNode *nodes;
  u64            cap;
  u64            count;
  u64            pad;
} BrepBsp3DBuf;

_Static_assert(sizeof(BrepBsp3DBuf) == 32, \"BrepBsp3DBuf must be 32 bytes\");
_Static_assert(offsetof(BrepBsp3DBuf, nodes) == 0, \"BrepBsp3DBuf.nodes\");
_Static_assert(offsetof(BrepBsp3DBuf, cap) == 8, \"BrepBsp3DBuf.cap\");
_Static_assert(offsetof(BrepBsp3DBuf, count) == 16, \"BrepBsp3DBuf.count\");
_Static_assert(offsetof(BrepBsp3DBuf, pad) == 24, \"BrepBsp3DBuf.pad\");

/* 32-byte LP64 ABI-locked 3D integer vertex (exact match with Bsp3D). */
typedef struct {
  i64 x;
  i64 y;
  i64 z;
  u64 pad;
} BrepBsp3DVert;

_Static_assert(sizeof(BrepBsp3DVert) == 32, \"BrepBsp3DVert must be 32 bytes\");
_Static_assert(offsetof(BrepBsp3DVert, x) == 0, \"BrepBsp3DVert.x\");
_Static_assert(offsetof(BrepBsp3DVert, y) == 8, \"BrepBsp3DVert.y\");
_Static_assert(offsetof(BrepBsp3DVert, z) == 16, \"BrepBsp3DVert.z\");
_Static_assert(offsetof(BrepBsp3DVert, pad) == 24, \"BrepBsp3DVert.pad\");
#endif

#endif
"

brep_c0! brepMinkowskiProd "
#include \"brep_minkowski_prod_types.h\"

/* 1. Exact L_inf (|a|+|b|+|c|) or L_1 (max(|a|,|b|,|c|)) support norm; -1 on invalid input. */
i64 brep_minkp_support_norm(const BrepMinkPlane *pl, u64 metric_kind) {
  if (metric_kind > BREP_MINKP_METRIC_L1) return 0LL - 1LL;
  i64 a = pl->a;
  i64 b = pl->b;
  i64 c = pl->c;
  i64 d = pl->d;
  if (((u64)a + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return 0LL - 1LL;
  if (((u64)b + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return 0LL - 1LL;
  if (((u64)c + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return 0LL - 1LL;
  if ((((u64)a | (u64)b) | (u64)c) == 0ULL) return 0LL - 1LL;
  if (((u64)d + BREP_MINKP_PLANE_D_BOUND) > BREP_MINKP_PLANE_D_SPAN) return 0LL - 1LL;
  i64 aa = a;
  if (aa < 0LL) aa = 0LL - aa;
  i64 ab = b;
  if (ab < 0LL) ab = 0LL - ab;
  i64 ac = c;
  if (ac < 0LL) ac = 0LL - ac;
  if (metric_kind == BREP_MINKP_METRIC_LINF) {
    return aa + ab + ac;
  }
  i64 m = aa;
  if (ab > m) m = ab;
  if (ac > m) m = ac;
  return m;
}

/* 2. Exact single-plane L_inf / L_1 erode (dir=0: d+r*h) or dilate (dir=1: d-r*h). */
u64 brep_minkp_offset_plane_linf(const BrepMinkPlane *in_pl, i64 radius,
                                 u64 metric_kind, u64 dir,
                                 BrepMinkPlane *out_pl) {
  if (dir > BREP_MINKP_DIR_DILATE) return BREP_ERR_CERT_FAIL;
  if (radius < 1LL || radius > BREP_MINKP_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  i64 h = brep_minkp_support_norm(in_pl, metric_kind);
  if (h <= 0LL) return BREP_ERR_CERT_FAIL;
  i64 a = in_pl->a;
  i64 b = in_pl->b;
  i64 c = in_pl->c;
  i64 d = in_pl->d;
  i64 shift = radius * h;
  i64 d_new = d + shift;
  if (dir == BREP_MINKP_DIR_DILATE) {
    d_new = d - shift;
  }
  if (((u64)d_new + BREP_MINKP_PLANE_D_BOUND) > BREP_MINKP_PLANE_D_SPAN) {
    return BREP_ERR_CERT_FAIL;
  }
  out_pl->a = a;
  out_pl->b = b;
  out_pl->c = c;
  out_pl->d = d_new;
  return BREP_OK;
}

/* 3. Read-only array validator for masked offset half-space planes. */
u64 brep_minkp_check_offset_planes(const BrepMinkPlane *planes, u64 n_planes,
                                   i64 radius, u64 metric_kind,
                                   u64 dir, u64 open_mask) {
  if (n_planes == 0ULL || n_planes > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  if (dir > BREP_MINKP_DIR_DILATE) return BREP_ERR_CERT_FAIL;
  if (radius < 1LL || radius > BREP_MINKP_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (metric_kind > BREP_MINKP_METRIC_L1) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 h = brep_minkp_support_norm(&planes[i], metric_kind);
    if (h <= 0LL) return BREP_ERR_CERT_FAIL;
    u64 is_open = 0ULL;
    if (i < 64ULL) {
      is_open = (open_mask >> i) & 1ULL;
    }
    if (is_open == 0ULL) {
      i64 d = planes[i].d;
      i64 shift = radius * h;
      i64 d_new = d + shift;
      if (dir == BREP_MINKP_DIR_DILATE) {
        d_new = d - shift;
      }
      if (((u64)d_new + BREP_MINKP_PLANE_D_BOUND) > BREP_MINKP_PLANE_D_SPAN) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 4. Half-space bounds + strict interior Slater non-emptiness witness validator. */
u64 brep_minkp_check_hspace_bounds(const BrepMinkPlane *planes, u64 n_planes,
                                   const BrepBsp3DVert *wit_pt) {
  if (n_planes == 0ULL || n_planes > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  i64 vx = wit_pt->x;
  i64 vy = wit_pt->y;
  i64 vz = wit_pt->z;
  if (((u64)vx + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vy + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vz + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 h = brep_minkp_support_norm(&planes[i], BREP_MINKP_METRIC_LINF);
    if (h <= 0LL) return BREP_ERR_CERT_FAIL;
    i64 val = planes[i].a * vx + planes[i].b * vy + planes[i].c * vz + planes[i].d;
    if (val >= 0LL) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 5. Exact right-linear convex half-space chain Bsp3D builder (n + 2 nodes). */
u64 brep_minkp_build_hspace_bsp(const BrepMinkPlane *planes, u64 n_planes,
                                BrepBsp3DBuf *out) {
  if (n_planes == 0ULL || n_planes > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  u64 k = 0ULL;
  while (k < n_planes) {
    if (brep_minkp_support_norm(&planes[k], BREP_MINKP_METRIC_LINF) <= 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    k = k + 1ULL;
  }
  u64 total = n_planes + 2ULL;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (total > cap) return BREP_ERR_CAPACITY;
  u64 out_leaf = n_planes + 1ULL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 a = planes[i].a;
    i64 b = planes[i].b;
    i64 c = planes[i].c;
    i64 d = planes[i].d;
    dst[i].a = a;
    dst[i].b = b;
    dst[i].c = c;
    dst[i].d = d;
    dst[i].is_leaf = 0ULL;
    dst[i].solid = 0ULL;
    dst[i].child_neg = i + 1ULL;
    dst[i].child_pos = out_leaf;
    i = i + 1ULL;
  }
  dst[n_planes].a = 0LL;
  dst[n_planes].b = 0LL;
  dst[n_planes].c = 0LL;
  dst[n_planes].d = 0LL;
  dst[n_planes].is_leaf = 1ULL;
  dst[n_planes].solid = 1ULL;
  dst[n_planes].child_neg = 0ULL;
  dst[n_planes].child_pos = 0ULL;
  dst[out_leaf].a = 0LL;
  dst[out_leaf].b = 0LL;
  dst[out_leaf].c = 0LL;
  dst[out_leaf].d = 0LL;
  dst[out_leaf].is_leaf = 1ULL;
  dst[out_leaf].solid = 0ULL;
  dst[out_leaf].child_neg = 0ULL;
  dst[out_leaf].child_pos = 0ULL;
  out->count = total;
  return BREP_OK;
}

/* 6. Exact L_inf / L_1 Minkowski erosion Bsp3D producer (A (-) _mask B_r, n + 2 nodes). */
u64 brep_minkp_produce_erode_bsp(const BrepMinkPlane *planes, u64 n_planes,
                                 i64 radius, u64 metric_kind,
                                 u64 open_mask, BrepBsp3DBuf *out) {
  if (brep_minkp_check_offset_planes(planes, n_planes, radius, metric_kind,
                                     BREP_MINKP_DIR_ERODE, open_mask) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 total = n_planes + 2ULL;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (total > cap) return BREP_ERR_CAPACITY;
  u64 out_leaf = n_planes + 1ULL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 a = planes[i].a;
    i64 b = planes[i].b;
    i64 c = planes[i].c;
    i64 d = planes[i].d;
    u64 is_open = 0ULL;
    if (i < 64ULL) {
      is_open = (open_mask >> i) & 1ULL;
    }
    i64 d_eff = d;
    if (is_open == 0ULL) {
      i64 h = brep_minkp_support_norm(&planes[i], metric_kind);
      d_eff = d + radius * h;
    }
    dst[i].a = a;
    dst[i].b = b;
    dst[i].c = c;
    dst[i].d = d_eff;
    dst[i].is_leaf = 0ULL;
    dst[i].solid = 0ULL;
    dst[i].child_neg = i + 1ULL;
    dst[i].child_pos = out_leaf;
    i = i + 1ULL;
  }
  dst[n_planes].a = 0LL;
  dst[n_planes].b = 0LL;
  dst[n_planes].c = 0LL;
  dst[n_planes].d = 0LL;
  dst[n_planes].is_leaf = 1ULL;
  dst[n_planes].solid = 1ULL;
  dst[n_planes].child_neg = 0ULL;
  dst[n_planes].child_pos = 0ULL;
  dst[out_leaf].a = 0LL;
  dst[out_leaf].b = 0LL;
  dst[out_leaf].c = 0LL;
  dst[out_leaf].d = 0LL;
  dst[out_leaf].is_leaf = 1ULL;
  dst[out_leaf].solid = 0ULL;
  dst[out_leaf].child_neg = 0ULL;
  dst[out_leaf].child_pos = 0ULL;
  out->count = total;
  return BREP_OK;
}

/* 7a. Internal helper: validate one axis interval [lo, hi] and dilated [lo - r, hi + r]. */
u64 brep_minkp_check_axis_dilate(i64 lo, i64 hi, i64 radius) {
  if (((u64)lo + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)hi + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (lo >= hi) return BREP_ERR_CERT_FAIL;
  i64 dlo = lo - radius;
  i64 dhi = hi + radius;
  if (((u64)dlo + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)dhi + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 7b. Internal helper: write 2 opposite axis-aligned slab nodes at dst[idx], dst[idx+1]. */
u64 brep_minkp_write_axis_slab(BrepBsp3DNode *dst, u64 idx, u64 axis, i64 lo, i64 hi) {
  i64 na = 0LL;
  i64 nb = 0LL;
  i64 nc = 0LL;
  if (axis == 0ULL) {
    na = 1LL;
  } else {
    if (axis == 1ULL) {
      nb = 1LL;
    } else {
      nc = 1LL;
    }
  }
  u64 idx1 = idx + 1ULL;
  dst[idx].a = 0LL - na;
  dst[idx].b = 0LL - nb;
  dst[idx].c = 0LL - nc;
  dst[idx].d = lo;
  dst[idx].is_leaf = 0ULL;
  dst[idx].solid = 0ULL;
  dst[idx].child_neg = idx1;
  dst[idx].child_pos = 7ULL;
  dst[idx1].a = na;
  dst[idx1].b = nb;
  dst[idx1].c = nc;
  dst[idx1].d = 0LL - hi;
  dst[idx1].is_leaf = 0ULL;
  dst[idx1].solid = 0ULL;
  dst[idx1].child_neg = idx1 + 1ULL;
  dst[idx1].child_pos = 7ULL;
  return BREP_OK;
}

/* 7. Exact rectilinear box dilation A (+) [-r, r]^3 Bsp3D producer (8 canonical nodes). */
u64 brep_minkp_produce_dilate_box_bsp(const BrepMinkBox *box, i64 radius,
                                      BrepBsp3DBuf *out) {
  if (radius < 1LL || radius > BREP_MINKP_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  i64 x0 = box->x0;
  i64 x1 = box->x1;
  if (brep_minkp_check_axis_dilate(x0, x1, radius) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 y0 = box->y0;
  i64 y1 = box->y1;
  if (brep_minkp_check_axis_dilate(y0, y1, radius) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 z0 = box->z0;
  i64 z1 = box->z1;
  if (brep_minkp_check_axis_dilate(z0, z1, radius) != BREP_OK) return BREP_ERR_CERT_FAIL;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (8ULL > cap) return BREP_ERR_CAPACITY;
  brep_minkp_write_axis_slab(dst, 0ULL, 0ULL, x0 - radius, x1 + radius);
  brep_minkp_write_axis_slab(dst, 2ULL, 1ULL, y0 - radius, y1 + radius);
  brep_minkp_write_axis_slab(dst, 4ULL, 2ULL, z0 - radius, z1 + radius);
  dst[6].a = 0LL; dst[6].b = 0LL; dst[6].c = 0LL; dst[6].d = 0LL;
  dst[6].is_leaf = 1ULL; dst[6].solid = 1ULL; dst[6].child_neg = 0ULL; dst[6].child_pos = 0ULL;
  dst[7].a = 0LL; dst[7].b = 0LL; dst[7].c = 0LL; dst[7].d = 0LL;
  dst[7].is_leaf = 1ULL; dst[7].solid = 0ULL; dst[7].child_neg = 0ULL; dst[7].child_pos = 0ULL;
  out->count = 8ULL;
  return BREP_OK;
}

/* 8. Exact convex half-space outer dilation Bsp3D producer (d_i - r*h_i, n + 2 nodes). */
u64 brep_minkp_produce_dilate_conv_bsp(const BrepMinkPlane *planes, u64 n_planes,
                                       i64 radius, u64 metric_kind,
                                       BrepBsp3DBuf *out) {
  if (brep_minkp_check_offset_planes(planes, n_planes, radius, metric_kind,
                                     BREP_MINKP_DIR_DILATE, 0ULL) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 total = n_planes + 2ULL;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (total > cap) return BREP_ERR_CAPACITY;
  u64 out_leaf = n_planes + 1ULL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 h = brep_minkp_support_norm(&planes[i], metric_kind);
    i64 a = planes[i].a;
    i64 b = planes[i].b;
    i64 c = planes[i].c;
    i64 d = planes[i].d;
    i64 d_eff = d - radius * h;
    dst[i].a = a;
    dst[i].b = b;
    dst[i].c = c;
    dst[i].d = d_eff;
    dst[i].is_leaf = 0ULL;
    dst[i].solid = 0ULL;
    dst[i].child_neg = i + 1ULL;
    dst[i].child_pos = out_leaf;
    i = i + 1ULL;
  }
  dst[n_planes].a = 0LL;
  dst[n_planes].b = 0LL;
  dst[n_planes].c = 0LL;
  dst[n_planes].d = 0LL;
  dst[n_planes].is_leaf = 1ULL;
  dst[n_planes].solid = 1ULL;
  dst[n_planes].child_neg = 0ULL;
  dst[n_planes].child_pos = 0ULL;
  dst[out_leaf].a = 0LL;
  dst[out_leaf].b = 0LL;
  dst[out_leaf].c = 0LL;
  dst[out_leaf].d = 0LL;
  dst[out_leaf].is_leaf = 1ULL;
  dst[out_leaf].solid = 0ULL;
  dst[out_leaf].child_neg = 0ULL;
  dst[out_leaf].child_pos = 0ULL;
  out->count = total;
  return BREP_OK;
}

/* 8b. Internal helper: validate bounded non-zero plane (a,b,c,d) and store to *out. */
u64 brep_minkp_store_checked_plane(i64 a, i64 b, i64 c, i64 d, BrepMinkPlane *out) {
  if (((u64)a + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)b + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if ((((u64)a | (u64)b) | (u64)c) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)d + BREP_MINKP_PLANE_D_BOUND) > BREP_MINKP_PLANE_D_SPAN) return BREP_ERR_CERT_FAIL;
  out->a = a;
  out->b = b;
  out->c = c;
  out->d = d;
  return BREP_OK;
}

/* 9. Exact integer edge-chamfer bevel plane s1*p1 + s2*p2 + (0,0,0,setback). */
u64 brep_minkp_make_edge_chamfer_plane(const BrepMinkPlane *p1, const BrepMinkPlane *p2,
                                       i64 s1, i64 s2, i64 setback,
                                       BrepMinkPlane *out) {
  if (s1 < 1LL || s1 > BREP_MINKP_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (s2 < 1LL || s2 > BREP_MINKP_COORD_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (setback < 1LL || setback > BREP_MINKP_PLANE_D_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (brep_minkp_support_norm(p1, BREP_MINKP_METRIC_LINF) <= 0LL) return BREP_ERR_CERT_FAIL;
  if (brep_minkp_support_norm(p2, BREP_MINKP_METRIC_LINF) <= 0LL) return BREP_ERR_CERT_FAIL;
  i64 a = s1 * p1->a + s2 * p2->a;
  i64 b = s1 * p1->b + s2 * p2->b;
  i64 c = s1 * p1->c + s2 * p2->c;
  i64 d = s1 * p1->d + s2 * p2->d + setback;
  return brep_minkp_store_checked_plane(a, b, c, d, out);
}

/* 10. Exact integer corner-chamfer clip plane p1 + p2 + p3 + (0,0,0,setback). */
u64 brep_minkp_make_corner_chamfer_plane(const BrepMinkPlane *p1, const BrepMinkPlane *p2,
                                         const BrepMinkPlane *p3, i64 setback,
                                         BrepMinkPlane *out) {
  if (setback < 1LL || setback > BREP_MINKP_PLANE_D_BOUND_I) return BREP_ERR_CERT_FAIL;
  if (brep_minkp_support_norm(p1, BREP_MINKP_METRIC_LINF) <= 0LL) return BREP_ERR_CERT_FAIL;
  if (brep_minkp_support_norm(p2, BREP_MINKP_METRIC_LINF) <= 0LL) return BREP_ERR_CERT_FAIL;
  if (brep_minkp_support_norm(p3, BREP_MINKP_METRIC_LINF) <= 0LL) return BREP_ERR_CERT_FAIL;
  i64 a = p1->a + p2->a + p3->a;
  i64 b = p1->b + p2->b + p3->b;
  i64 c = p1->c + p2->c + p3->c;
  i64 d = p1->d + p2->d + p3->d + setback;
  return brep_minkp_store_checked_plane(a, b, c, d, out);
}

/* 11. Exact polyhedral chamfer Bsp3D producer (base_planes ++ chamfer_planes, n_b+n_c+2). */
u64 brep_minkp_produce_chamfer_bsp(const BrepMinkPlane *base_planes, u64 n_base,
                                   const BrepMinkPlane *chamfer_planes, u64 n_chamfer,
                                   BrepBsp3DBuf *out) {
  if (n_base == 0ULL || n_base > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  if (n_chamfer > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  u64 n_all = n_base + n_chamfer;
  if (n_all > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  u64 k = 0ULL;
  while (k < n_base) {
    if (brep_minkp_support_norm(&base_planes[k], BREP_MINKP_METRIC_LINF) <= 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    k = k + 1ULL;
  }
  u64 m = 0ULL;
  while (m < n_chamfer) {
    if (brep_minkp_support_norm(&chamfer_planes[m], BREP_MINKP_METRIC_LINF) <= 0LL) {
      return BREP_ERR_CERT_FAIL;
    }
    m = m + 1ULL;
  }
  u64 total = n_all + 2ULL;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (total > cap) return BREP_ERR_CAPACITY;
  u64 out_leaf = n_all + 1ULL;
  u64 i = 0ULL;
  while (i < n_base) {
    i64 a = base_planes[i].a;
    i64 b = base_planes[i].b;
    i64 c = base_planes[i].c;
    i64 d = base_planes[i].d;
    dst[i].a = a;
    dst[i].b = b;
    dst[i].c = c;
    dst[i].d = d;
    dst[i].is_leaf = 0ULL;
    dst[i].solid = 0ULL;
    dst[i].child_neg = i + 1ULL;
    dst[i].child_pos = out_leaf;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < n_chamfer) {
    u64 idx = n_base + j;
    i64 a = chamfer_planes[j].a;
    i64 b = chamfer_planes[j].b;
    i64 c = chamfer_planes[j].c;
    i64 d = chamfer_planes[j].d;
    dst[idx].a = a;
    dst[idx].b = b;
    dst[idx].c = c;
    dst[idx].d = d;
    dst[idx].is_leaf = 0ULL;
    dst[idx].solid = 0ULL;
    dst[idx].child_neg = idx + 1ULL;
    dst[idx].child_pos = out_leaf;
    j = j + 1ULL;
  }
  dst[n_all].a = 0LL;
  dst[n_all].b = 0LL;
  dst[n_all].c = 0LL;
  dst[n_all].d = 0LL;
  dst[n_all].is_leaf = 1ULL;
  dst[n_all].solid = 1ULL;
  dst[n_all].child_neg = 0ULL;
  dst[n_all].child_pos = 0ULL;
  dst[out_leaf].a = 0LL;
  dst[out_leaf].b = 0LL;
  dst[out_leaf].c = 0LL;
  dst[out_leaf].d = 0LL;
  dst[out_leaf].is_leaf = 1ULL;
  dst[out_leaf].solid = 0ULL;
  dst[out_leaf].child_neg = 0ULL;
  dst[out_leaf].child_pos = 0ULL;
  out->count = total;
  return BREP_OK;
}

/* 12. Linear-space O(k) exact polyhedral shelling Bsp3D producer A minus (A (-) _mask B_r). */
u64 brep_minkp_produce_shell_bsp(const BrepMinkPlane *planes, u64 n_planes,
                                 i64 wall_r, u64 metric_kind,
                                 u64 open_mask, BrepBsp3DBuf *out) {
  if (brep_minkp_check_offset_planes(planes, n_planes, wall_r, metric_kind,
                                     BREP_MINKP_DIR_ERODE, open_mask) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 two_n = n_planes + n_planes;
  u64 total = two_n + 2ULL;
  BrepBsp3DNode *dst = out->nodes;
  u64 cap = out->cap;
  if (total > cap) return BREP_ERR_CAPACITY;
  u64 out_leaf = two_n;
  u64 in_leaf = two_n + 1ULL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 a = planes[i].a;
    i64 b = planes[i].b;
    i64 c = planes[i].c;
    i64 d = planes[i].d;
    dst[i].a = a;
    dst[i].b = b;
    dst[i].c = c;
    dst[i].d = d;
    dst[i].is_leaf = 0ULL;
    dst[i].solid = 0ULL;
    dst[i].child_neg = i + 1ULL;
    dst[i].child_pos = out_leaf;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < n_planes) {
    u64 idx = n_planes + j;
    i64 a = planes[j].a;
    i64 b = planes[j].b;
    i64 c = planes[j].c;
    i64 d = planes[j].d;
    u64 is_open = 0ULL;
    if (j < 64ULL) {
      is_open = (open_mask >> j) & 1ULL;
    }
    i64 d_eff = d;
    if (is_open == 0ULL) {
      i64 h = brep_minkp_support_norm(&planes[j], metric_kind);
      d_eff = d + wall_r * h;
    }
    dst[idx].a = a;
    dst[idx].b = b;
    dst[idx].c = c;
    dst[idx].d = d_eff;
    dst[idx].is_leaf = 0ULL;
    dst[idx].solid = 0ULL;
    dst[idx].child_neg = idx + 1ULL;
    dst[idx].child_pos = in_leaf;
    j = j + 1ULL;
  }
  dst[out_leaf].a = 0LL;
  dst[out_leaf].b = 0LL;
  dst[out_leaf].c = 0LL;
  dst[out_leaf].d = 0LL;
  dst[out_leaf].is_leaf = 1ULL;
  dst[out_leaf].solid = 0ULL;
  dst[out_leaf].child_neg = 0ULL;
  dst[out_leaf].child_pos = 0ULL;
  dst[in_leaf].a = 0LL;
  dst[in_leaf].b = 0LL;
  dst[in_leaf].c = 0LL;
  dst[in_leaf].d = 0LL;
  dst[in_leaf].is_leaf = 1ULL;
  dst[in_leaf].solid = 1ULL;
  dst[in_leaf].child_neg = 0ULL;
  dst[in_leaf].child_pos = 0ULL;
  out->count = total;
  return BREP_OK;
}

/* 13. Single-point eroded cavity membership (strict=0) / strict interior witness (strict=1). */
u64 brep_minkp_check_pt_in_eroded(const BrepMinkPlane *planes, u64 n_planes,
                                  const BrepBsp3DVert *v,
                                  const BrepMinkShellParams *params) {
  i64 radius = params->radius;
  u64 mk = params->metric_kind;
  u64 omask = params->open_mask;
  u64 strict = params->strict;
  if (strict > 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_minkp_check_offset_planes(planes, n_planes, radius, mk,
                                     BREP_MINKP_DIR_ERODE, omask) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 vx = v->x;
  i64 vy = v->y;
  i64 vz = v->z;
  if (((u64)vx + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vy + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)vz + BREP_MINKP_COORD_BOUND) > BREP_MINKP_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_planes) {
    i64 a = planes[i].a;
    i64 b = planes[i].b;
    i64 c = planes[i].c;
    i64 d = planes[i].d;
    u64 is_open = 0ULL;
    if (i < 64ULL) {
      is_open = (omask >> i) & 1ULL;
    }
    i64 d_eff = d;
    if (is_open == 0ULL) {
      i64 h = brep_minkp_support_norm(&planes[i], mk);
      d_eff = d + radius * h;
    }
    i64 val = a * vx + b * vy + c * vz + d_eff;
    if (strict == 1ULL) {
      if (val >= 0LL) return BREP_ERR_CERT_FAIL;
    } else {
      if (val > 0LL) return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 14. Batch cavity vertex wall-thickness separation & strict witness checker. */
u64 brep_minkp_check_shell_cavity_sep(const BrepMinkPlane *planes, u64 n_planes,
                                      const BrepBsp3DVert *verts, u64 n_verts,
                                      const BrepMinkShellParams *params) {
  if (n_verts == 0ULL || n_verts > BREP_MINKP_MAX_PLANES) return BREP_ERR_CERT_FAIL;
  u64 j = 0ULL;
  while (j < n_verts) {
    if (brep_minkp_check_pt_in_eroded(planes, n_planes, &verts[j], params) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    j = j + 1ULL;
  }
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Phase-6 P6-4 Minkowski/Chamfer C0 module (`14` fns). -/
def brepMinkowskiProdMod : Module :=
  { fns := brepMinkowskiProd_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.MinkowskiProd
