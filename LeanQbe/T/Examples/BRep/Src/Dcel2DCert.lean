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
# Phase 3b Pure-GPR 2D Line+Conic DCEL & Coplanar Overlay Certificate Checker
  (`BRep/Src/Dcel2DCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, `<= 6` GPR args/fn Extended C0 kernel (`11` fns: `5`
helpers + `6` main certifiers):
1. `brep_dcel2d_angle_lt`: exact overflow-free CCW cyclic angular + signed-curvature tie-breaker
   comparator for outgoing line/conic half-edge tangents (`|tx|, |ty|, |kappa| <= 2^20`).
2. `brep_dcel2d_check_one_cycle`: walks one face-boundary cycle verifying canonical minimum
   `rep_he`, face constancy, `HE_OUTER_CYCLE` parity, exact closure, 2-arc conic digon rule, and
   exact `CYC_HAS_CONIC` flag consistency.
3. `brep_dcel2d_check_vertex_star`: checks one vertex's contiguous CCW outgoing half-edge star
   slice, strict cyclic order, anti-repeat `he != he0`, and exact `prev(e_k) == twin(e_{k+1})`.
4. `brep_dcel2d_check_twins`: full DCEL twin-involution, curve/flag symmetry, and `next`/`prev`
   bijection checker.
5. `brep_dcel2d_check_cycles`: exact canonical-minimum sorted face-cycle partition & outer/hole
   nesting checker (verifying `enclosed_face == hes[hes[rep_he].twin].face_id` on holes).
6. `brep_dcel2d_check_cyclic_order`: full vertex-star cyclic-order & DCEL rotation bijection
   checker across all `n_verts` vertices and `n_he` half-edges.
7. `brep_dcel2d_check_euler_components`: exact planar Euler-Poincaré (`V - E + F = 1 + C`) and
   planar cycle-count (`n_cycles = (F - 1) + C`, `n_ccw = F - 1`, `n_cw = C`) verifier.
   (Scope note: `n_components`, tangent/curvature witnesses `(tx, ty, kappa)`, `in_a`/`in_b`
   flags, and geometric `faceRegion` disjointness are trusted producer witnesses; topological
   planarity `g = 0` follows from `2g = k - C` under producer witness `k <= n_components`.)
8. `brep_dcel2d_check_merge_seams`: symmetric `MERGED_SEAM` cancellation helper across all HEs.
9. `brep_dcel2d_check_coplanar_merge`: total coplanar Boolean overlay (`UNION`/`INTER`/`DIFF`)
   truth-table & symmetric `MERGED_SEAM` cancellation verifier (eliminating `Cond4` naked HEs).
10. `brep_dcel2d_check_face_cycles`: cross-table `cycles[] <-> faces[]` linkage certifying
    `is_unbounded` parity and strict `face_id` monotonicity across all `n_faces - 1` CCW outer
    cycles (proving a 1-to-1 bijection between bounded faces and CCW outer cycles).
11. `brep_dcel2d_check_all`: composite 6-arg end-to-end 2D Line+Conic DCEL arrangement & coplanar
    cap-merge certifier composing all `6` checks.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.Dcel2DCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_dcel2d_cert_types.h" "
#ifndef LEANQBE_BREP_DCEL2D_CERT_TYPES_H
#define LEANQBE_BREP_DCEL2D_CERT_TYPES_H

#include \"brep_types.h\"

/* Half-edge flag bits for 2D Line+Conic DCEL arrangement */
#define BREP_DCEL2D_HE_ACTIVE      1u  /* active half-edge in 2D arrangement */
#define BREP_DCEL2D_HE_CONIC       2u  /* supported on degree-2 algebraic conic arc */
#define BREP_DCEL2D_HE_OUTER_CYCLE 4u  /* belongs to CCW outer boundary cycle */
#define BREP_DCEL2D_HE_MERGED_SEAM 8u  /* interior seam cancelled by coplanar cap merge */

/* Cycle flag bits */
#define BREP_DCEL2D_CYC_HAS_CONIC  1u  /* cycle contains at least one conic arc */
#define BREP_DCEL2D_CYC_UNBOUNDED  2u  /* cycle bounds the unbounded outer face */

/* 32-byte LP64 ABI-locked 2D Line+Conic DCEL half-edge (stride 32 = 2^5). */
typedef struct {
  u32 v_from;   /* offset 0:  origin vertex index (< n_verts) */
  u32 v_to;     /* offset 4:  destination vertex index (< n_verts) */
  u32 twin;     /* offset 8:  opposite half-edge index (< n_he) */
  u32 next;     /* offset 12: next half-edge around face cycle (< n_he) */
  u32 prev;     /* offset 16: prev half-edge around face cycle (< n_he) */
  u32 face_id;  /* offset 20: owning face index (< n_faces) */
  u32 curve_id; /* offset 24: supporting algebraic line/conic curve id */
  u32 flags;    /* offset 28: ACTIVE | CONIC | OUTER_CYCLE | MERGED_SEAM */
} BrepDcel2DHe;

_Static_assert(sizeof(BrepDcel2DHe) == 32, \"BrepDcel2DHe must be 32 bytes\");
_Static_assert(offsetof(BrepDcel2DHe, v_from) == 0, \"BrepDcel2DHe.v_from\");
_Static_assert(offsetof(BrepDcel2DHe, v_to) == 4, \"BrepDcel2DHe.v_to\");
_Static_assert(offsetof(BrepDcel2DHe, twin) == 8, \"BrepDcel2DHe.twin\");
_Static_assert(offsetof(BrepDcel2DHe, next) == 12, \"BrepDcel2DHe.next\");
_Static_assert(offsetof(BrepDcel2DHe, prev) == 16, \"BrepDcel2DHe.prev\");
_Static_assert(offsetof(BrepDcel2DHe, face_id) == 20, \"BrepDcel2DHe.face_id\");
_Static_assert(offsetof(BrepDcel2DHe, curve_id) == 24, \"BrepDcel2DHe.curve_id\");
_Static_assert(offsetof(BrepDcel2DHe, flags) == 28, \"BrepDcel2DHe.flags\");

/* 32-byte LP64 ABI-locked 2D DCEL face-boundary cycle descriptor (stride 32 = 2^5). */
typedef struct {
  u32 face_id;        /* offset 0:  owning face index (< n_faces) */
  u32 rep_he;         /* offset 4:  canonical minimum half-edge index in cycle (< n_he) */
  u32 cycle_len;      /* offset 8:  number of half-edges (>= 2 conic, >= 3 pure line) */
  u32 orient;         /* offset 12: 1 = CCW outer, 0 = CW hole / unbounded outer */
  u32 enclosed_face;  /* offset 16: own face_id (outer/unbounded) or enclosed face across hole */
  u32 flags;          /* offset 20: HAS_CONIC | UNBOUNDED */
  u32 he_offset;      /* offset 24: prefix sum of cycle_len for partition check */
  u32 comp_id;        /* offset 28: connected component id (< n_comp) */
} BrepDcel2DCycle;

_Static_assert(sizeof(BrepDcel2DCycle) == 32, \"BrepDcel2DCycle must be 32 bytes\");
_Static_assert(offsetof(BrepDcel2DCycle, face_id) == 0, \"BrepDcel2DCycle.face_id\");
_Static_assert(offsetof(BrepDcel2DCycle, rep_he) == 4, \"BrepDcel2DCycle.rep_he\");
_Static_assert(offsetof(BrepDcel2DCycle, cycle_len) == 8, \"BrepDcel2DCycle.cycle_len\");
_Static_assert(offsetof(BrepDcel2DCycle, orient) == 12, \"BrepDcel2DCycle.orient\");
_Static_assert(offsetof(BrepDcel2DCycle, enclosed_face) == 16, \"BrepDcel2DCycle.enclosed_face\");
_Static_assert(offsetof(BrepDcel2DCycle, flags) == 20, \"BrepDcel2DCycle.flags\");
_Static_assert(offsetof(BrepDcel2DCycle, he_offset) == 24, \"BrepDcel2DCycle.he_offset\");
_Static_assert(offsetof(BrepDcel2DCycle, comp_id) == 28, \"BrepDcel2DCycle.comp_id\");

/* 64-byte LP64 ABI-locked vertex outgoing star entry (1 cache line, stride 64 = 2^6). */
typedef struct {
  u64 vert_id;    /* offset 0:  origin vertex index (< n_verts) */
  u64 he_id;      /* offset 8:  outgoing half-edge index (< n_he) */
  u64 star_first; /* offset 16: start index of vertex's contiguous CCW star slice */
  u64 star_deg;   /* offset 24: out-degree of this vertex (>= 1) */
  i64 tx;         /* offset 32: exact outgoing tangent dx (|tx| <= 2^20) */
  i64 ty;         /* offset 40: exact outgoing tangent dy (|ty| <= 2^20, (tx,ty) != (0,0)) */
  i64 kappa;      /* offset 48: signed curvature rank for tangent conics (|kappa| <= 2^20) */
  u64 pad;        /* offset 56: reserved */
} BrepDcel2DStarEntry;

_Static_assert(sizeof(BrepDcel2DStarEntry) == 64, \"BrepDcel2DStarEntry must be 64 bytes\");
_Static_assert(offsetof(BrepDcel2DStarEntry, vert_id) == 0, \"BrepDcel2DStarEntry.vert_id\");
_Static_assert(offsetof(BrepDcel2DStarEntry, he_id) == 8, \"BrepDcel2DStarEntry.he_id\");
_Static_assert(offsetof(BrepDcel2DStarEntry, star_first) == 16, \"BrepDcel2DStarEntry.star_first\");
_Static_assert(offsetof(BrepDcel2DStarEntry, star_deg) == 24, \"BrepDcel2DStarEntry.star_deg\");
_Static_assert(offsetof(BrepDcel2DStarEntry, tx) == 32, \"BrepDcel2DStarEntry.tx\");
_Static_assert(offsetof(BrepDcel2DStarEntry, ty) == 40, \"BrepDcel2DStarEntry.ty\");
_Static_assert(offsetof(BrepDcel2DStarEntry, kappa) == 48, \"BrepDcel2DStarEntry.kappa\");
_Static_assert(offsetof(BrepDcel2DStarEntry, pad) == 56, \"BrepDcel2DStarEntry.pad\");

/* 64-byte LP64 ABI-locked planar Euler-Poincare arrangement header (1 cache line). */
typedef struct {
  u64 n_verts;      /* offset 0:  V */
  u64 n_he;         /* offset 8:  2*E (even) */
  u64 n_faces;      /* offset 16: F (including unbounded outer face) */
  u64 n_cycles;     /* offset 24: total cycles == (F - 1) + C */
  u64 n_components; /* offset 32: C >= 1 */
  u64 pad0;         /* offset 40 */
  u64 pad1;         /* offset 48 */
  u64 pad2;         /* offset 56 */
} BrepDcel2DEuler;

_Static_assert(sizeof(BrepDcel2DEuler) == 64, \"BrepDcel2DEuler must be 64 bytes\");
_Static_assert(offsetof(BrepDcel2DEuler, n_verts) == 0, \"BrepDcel2DEuler.n_verts\");
_Static_assert(offsetof(BrepDcel2DEuler, n_he) == 8, \"BrepDcel2DEuler.n_he\");
_Static_assert(offsetof(BrepDcel2DEuler, n_faces) == 16, \"BrepDcel2DEuler.n_faces\");
_Static_assert(offsetof(BrepDcel2DEuler, n_cycles) == 24, \"BrepDcel2DEuler.n_cycles\");
_Static_assert(offsetof(BrepDcel2DEuler, n_components) == 32, \"BrepDcel2DEuler.n_components\");

/* 32-byte LP64 ABI-locked coplanar Boolean overlay & cap-merge face entry (stride 32 = 2^5). */
typedef struct {
  u32 face_id;        /* offset 0:  face index (< n_faces) */
  u32 in_a;           /* offset 4:  0 or 1: lies in coplanar cap A */
  u32 in_b;           /* offset 8:  0 or 1: lies in coplanar cap B */
  u32 kept;           /* offset 12: 0 or 1: survives op (exact truth table) */
  u32 merged_face_id; /* offset 16: canonical merged output face id (< n_faces) */
  u32 is_unbounded;   /* offset 20: 0 or 1 (exactly one unbounded face with in_a=in_b=kept=0) */
  u32 surf_id;        /* offset 24: common supporting plane/surface id */
  u32 orient_bit;     /* offset 28: 0 or 1: common outward normal orientation bit */
} BrepDcel2DMergeEntry;

_Static_assert(sizeof(BrepDcel2DMergeEntry) == 32, \"BrepDcel2DMergeEntry must be 32 bytes\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, face_id) == 0, \"BrepDcel2DMergeEntry.face_id\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, in_a) == 4, \"BrepDcel2DMergeEntry.in_a\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, in_b) == 8, \"BrepDcel2DMergeEntry.in_b\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, kept) == 12, \"BrepDcel2DMergeEntry.kept\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, merged_face_id) == 16,
               \"BrepDcel2DMergeEntry.merged_face_id\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, is_unbounded) == 20,
               \"BrepDcel2DMergeEntry.is_unbounded\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, surf_id) == 24, \"BrepDcel2DMergeEntry.surf_id\");
_Static_assert(offsetof(BrepDcel2DMergeEntry, orient_bit) == 28,
               \"BrepDcel2DMergeEntry.orient_bit\");

#endif
"

brep_c0! brepDcel2DCert "
#include \"brep_dcel2d_cert_types.h\"

/* Helper 1: Exact overflow-free CCW cyclic angular + signed-curvature tie-breaker comparator.
 * Assumes |tx|, |ty|, |kappa| <= 2^20 on both entries (max |tx*ty| <= 2^40 << 2^63). */
u64 brep_dcel2d_angle_lt(const BrepDcel2DStarEntry *a, const BrepDcel2DStarEntry *b) {
  i64 ax = a->tx;
  i64 ay = a->ty;
  i64 ak = a->kappa;
  i64 bx = b->tx;
  i64 by = b->ty;
  i64 bk = b->kappa;
  u64 ha = 1ULL;
  if (ay > 0) {
    ha = 0ULL;
  } else {
    if (ay == 0 && ax > 0) {
      ha = 0ULL;
    }
  }
  u64 hb = 1ULL;
  if (by > 0) {
    hb = 0ULL;
  } else {
    if (by == 0 && bx > 0) {
      hb = 0ULL;
    }
  }
  if (ha < hb) return 1ULL;
  if (ha > hb) return 0ULL;
  i64 cr = ax * by - ay * bx;
  if (cr > 0) return 1ULL;
  if (cr < 0) return 0ULL;
  if (ak < bk) return 1ULL;
  return 0ULL;
}

/* Helper 2: Walk one face cycle of length cycle_len starting from canonical minimum rep_he.
 * Enforces face_id constancy, cur > rep_he on steps 1..len-1, HE_OUTER_CYCLE parity matching
 * orient == 1, exact closure cur == rep_he, conic-arc witness for 2-edge digons, and exact
 * CYC_HAS_CONIC flag consistency. */
u64 brep_dcel2d_check_one_cycle(const BrepDcel2DHe *hes, u64 n_he, const BrepDcel2DCycle *cyc) {
  u64 rep = (u64)cyc->rep_he;
  u64 len = (u64)cyc->cycle_len;
  u64 fid = (u64)cyc->face_id;
  u64 ori = (u64)cyc->orient;
  u32 cfl = cyc->flags;
  if (rep >= n_he || len < 2ULL || len > n_he || ori > 1ULL) return 0ULL;
  u64 cur = rep;
  u64 has_conic = 0ULL;
  u64 step = 0ULL;
  while (step < len) {
    if (cur >= n_he) return 0ULL;
    if ((u64)hes[cur].face_id != fid) return 0ULL;
    if (step > 0ULL && cur <= rep) return 0ULL;
    u32 hfl = hes[cur].flags;
    if ((u64)((hfl & BREP_DCEL2D_HE_OUTER_CYCLE) >> 2u) != ori) return 0ULL;
    if ((hfl & BREP_DCEL2D_HE_CONIC) != 0u) {
      has_conic = 1ULL;
    }
    u64 nxt = (u64)hes[cur].next;
    if (nxt >= n_he) return 0ULL;
    cur = nxt;
    step = step + 1ULL;
  }
  if (cur != rep) return 0ULL;
  if (len == 2ULL && has_conic == 0ULL) return 0ULL;
  if ((u64)(cfl & BREP_DCEL2D_CYC_HAS_CONIC) != has_conic) return 0ULL;
  return 1ULL;
}

/* Helper 3: Verify one vertex's contiguous CCW outgoing star slice stars[pos .. pos+deg-1].
 * Checks tangent bounds, origin vertex match, anti-repeat he != he0, strict CCW angle+kappa
 * order via brep_dcel2d_angle_lt, and exact DCEL star rotation prev(e_k) == twin(e_{k+1}). */
u64 brep_dcel2d_check_vertex_star(const BrepDcel2DHe *hes, u64 n_he,
                                  const BrepDcel2DStarEntry *stars,
                                  u64 pos, u64 deg, u64 v) {
  if (pos > n_he || deg == 0ULL || deg > n_he - pos) return 0ULL;
  u64 he0 = stars[pos].he_id;
  if (he0 >= n_he) return 0ULL;
  u64 k = 0ULL;
  while (k < deg) {
    u64 idx = pos + k;
    if (stars[idx].vert_id != v) return 0ULL;
    if (stars[idx].star_first != pos) return 0ULL;
    if (stars[idx].star_deg != deg) return 0ULL;
    i64 tx = stars[idx].tx;
    i64 ty = stars[idx].ty;
    i64 kp = stars[idx].kappa;
    if (((u64)tx + 1048576ULL) > 2097152ULL) return 0ULL;
    if (((u64)ty + 1048576ULL) > 2097152ULL) return 0ULL;
    if (((u64)tx | (u64)ty) == 0ULL) return 0ULL;
    if (((u64)kp + 1048576ULL) > 2097152ULL) return 0ULL;
    u64 he = stars[idx].he_id;
    if (he >= n_he) return 0ULL;
    if ((u64)hes[he].v_from != v) return 0ULL;
    if (k > 0ULL) {
      if (he == he0) return 0ULL;
      if (brep_dcel2d_angle_lt(&stars[idx - 1ULL], &stars[idx]) != 1ULL) return 0ULL;
    }
    u64 nxt_he = he0;
    if (k + 1ULL < deg) {
      nxt_he = stars[idx + 1ULL].he_id;
      if (nxt_he >= n_he) return 0ULL;
    }
    if (hes[he].prev != hes[nxt_he].twin) return 0ULL;
    k = k + 1ULL;
  }
  return 1ULL;
}

/* 1. Certify full 2D DCEL twin-involution, curve/flag symmetry, and next/prev bijection. */
u64 brep_dcel2d_check_twins(const BrepDcel2DHe *hes, u64 n_he, u64 n_verts, u64 n_faces) {
  if (n_he == 0ULL || n_he > 0x0FFFFFFFULL || (n_he & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_verts == 0ULL || n_verts > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  u64 e = 0ULL;
  while (e < n_he) {
    u64 vf = (u64)hes[e].v_from;
    u64 vt = (u64)hes[e].v_to;
    u64 tw = (u64)hes[e].twin;
    u64 nx = (u64)hes[e].next;
    u64 pr = (u64)hes[e].prev;
    u64 fid = (u64)hes[e].face_id;
    u32 cid = hes[e].curve_id;
    u32 fl = hes[e].flags;
    if (vf >= n_verts || vt >= n_verts || vf == vt || fid >= n_faces) return BREP_ERR_CERT_FAIL;
    if (tw >= n_he || nx >= n_he || pr >= n_he) return BREP_ERR_CERT_FAIL;
    if ((fl & BREP_DCEL2D_HE_ACTIVE) == 0u) return BREP_ERR_CERT_FAIL;
    if (tw == e || (u64)hes[tw].twin != e) return BREP_ERR_CERT_FAIL;
    if ((u64)hes[tw].v_from != vt || (u64)hes[tw].v_to != vf) return BREP_ERR_CERT_FAIL;
    if (hes[tw].curve_id != cid) return BREP_ERR_CERT_FAIL;
    if ((hes[tw].flags & 11u) != (fl & 11u)) return BREP_ERR_CERT_FAIL;
    if (nx == e || pr == e || (u64)hes[nx].prev != e || (u64)hes[pr].next != e) {
      return BREP_ERR_CERT_FAIL;
    }
    if ((u64)hes[nx].v_from != vt || (u64)hes[nx].face_id != fid || (u64)hes[pr].face_id != fid) {
      return BREP_ERR_CERT_FAIL;
    }
    e = e + 1ULL;
  }
  return BREP_OK;
}

/* 2. Certify exact canonical-minimum sorted face-cycle partition & outer/hole nesting. */
u64 brep_dcel2d_check_cycles(const BrepDcel2DHe *hes, u64 n_he,
                             const BrepDcel2DCycle *cycles, u64 n_cycles,
                             u64 n_faces, u64 n_comp) {
  if (n_he == 0ULL || n_he > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_cycles == 0ULL || n_cycles > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_comp == 0ULL || n_comp > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  u64 sum_he = 0ULL;
  u64 prev_rep = 0ULL;
  u64 c = 0ULL;
  while (c < n_cycles) {
    u64 fid = (u64)cycles[c].face_id;
    u64 rep = (u64)cycles[c].rep_he;
    u64 clen = (u64)cycles[c].cycle_len;
    u64 ori = (u64)cycles[c].orient;
    u64 enc = (u64)cycles[c].enclosed_face;
    u32 fl = cycles[c].flags;
    u64 off = (u64)cycles[c].he_offset;
    u64 cid = (u64)cycles[c].comp_id;
    if (fid >= n_faces || cid >= n_comp) return BREP_ERR_CERT_FAIL;
    if (off != sum_he || clen > n_he - sum_he) return BREP_ERR_CERT_FAIL;
    if (ori == 1ULL) {
      if (enc != fid || (fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) return BREP_ERR_CERT_FAIL;
    } else {
      if (ori != 0ULL || enc >= n_faces) return BREP_ERR_CERT_FAIL;
      if ((fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) {
        if (enc != fid) return BREP_ERR_CERT_FAIL;
      } else {
        if (enc == fid || rep >= n_he) return BREP_ERR_CERT_FAIL;
        u64 tw = (u64)hes[rep].twin;
        if (tw >= n_he || (u64)hes[tw].face_id != enc) return BREP_ERR_CERT_FAIL;
      }
    }
    if (c > 0ULL && prev_rep >= rep) return BREP_ERR_CERT_FAIL;
    if (brep_dcel2d_check_one_cycle(hes, n_he, &cycles[c]) != 1ULL) return BREP_ERR_CERT_FAIL;
    prev_rep = rep;
    sum_he = sum_he + clen;
    c = c + 1ULL;
  }
  if (sum_he != n_he) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 3. Certify full vertex-star cyclic angular order & DCEL star-rotation bijection. */
u64 brep_dcel2d_check_cyclic_order(const BrepDcel2DHe *hes, u64 n_he,
                                   const BrepDcel2DStarEntry *stars, u64 n_verts) {
  if (n_he == 0ULL || n_he > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_verts == 0ULL || n_verts > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  u64 pos = 0ULL;
  u64 v = 0ULL;
  while (pos < n_he) {
    if (v >= n_verts) return BREP_ERR_CERT_FAIL;
    u64 deg = stars[pos].star_deg;
    if (deg == 0ULL || deg > n_he - pos) return BREP_ERR_CERT_FAIL;
    if (brep_dcel2d_check_vertex_star(hes, n_he, stars, pos, deg, v) != 1ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    pos = pos + deg;
    v = v + 1ULL;
  }
  if (v != n_verts) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 4. Certify planar Euler-Poincare V - E + F = 1 + C and cycle-count identity n_cyc = F-1+C. */
u64 brep_dcel2d_check_euler_components(const BrepDcel2DEuler *eu,
                                       const BrepDcel2DCycle *cycles, u64 n_cycles) {
  u64 nv = eu->n_verts;
  u64 nhe = eu->n_he;
  u64 nf = eu->n_faces;
  u64 ncyc = eu->n_cycles;
  u64 nc = eu->n_components;
  if (nv == 0ULL || nv > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (nhe == 0ULL || nhe > 0x0FFFFFFFULL || (nhe & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
  if (nf == 0ULL || nf > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (nc == 0ULL || nc > nv) return BREP_ERR_CERT_FAIL;
  if (n_cycles != ncyc) return BREP_ERR_CERT_FAIL;
  if (nv + nf != 1ULL + nc + (nhe >> 1ULL)) return BREP_ERR_CERT_FAIL;
  if (ncyc != (nf - 1ULL) + nc) return BREP_ERR_CERT_FAIL;
  u64 n_ccw = 0ULL;
  u64 n_cw = 0ULL;
  u64 c = 0ULL;
  while (c < n_cycles) {
    u64 fid = (u64)cycles[c].face_id;
    u64 cid = (u64)cycles[c].comp_id;
    u64 ori = (u64)cycles[c].orient;
    if (fid >= nf || cid >= nc || ori > 1ULL) return BREP_ERR_CERT_FAIL;
    if (ori == 1ULL) {
      n_ccw = n_ccw + 1ULL;
    } else {
      n_cw = n_cw + 1ULL;
    }
    c = c + 1ULL;
  }
  if (n_ccw != nf - 1ULL || n_cw != nc) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* Helper 4: Verify symmetric MERGED_SEAM cancellation across all half-edges. */
u64 brep_dcel2d_check_merge_seams(const BrepDcel2DMergeEntry *faces, u64 n_faces,
                                  const BrepDcel2DHe *hes, u64 n_he) {
  u64 e = 0ULL;
  while (e < n_he) {
    u64 tw = (u64)hes[e].twin;
    u64 fa = (u64)hes[e].face_id;
    if (tw >= n_he || fa >= n_faces) return BREP_ERR_CERT_FAIL;
    u64 fb = (u64)hes[tw].face_id;
    if (fb >= n_faces) return BREP_ERR_CERT_FAIL;
    u64 seam = ((hes[e].flags & BREP_DCEL2D_HE_MERGED_SEAM) != 0u) ? 1ULL : 0ULL;
    u64 tw_seam = ((hes[tw].flags & BREP_DCEL2D_HE_MERGED_SEAM) != 0u) ? 1ULL : 0ULL;
    if (seam != tw_seam) return BREP_ERR_CERT_FAIL;
    u64 should_m = 0ULL;
    if (fa != fb && faces[fa].kept == 1u && faces[fb].kept == 1u &&
        faces[fa].merged_face_id == faces[fb].merged_face_id) {
      should_m = 1ULL;
    }
    if (seam != should_m) return BREP_ERR_CERT_FAIL;
    e = e + 1ULL;
  }
  return BREP_OK;
}

/* 5. Certify coplanar Boolean overlay truth-table & symmetric MERGED_SEAM cancellation. */
u64 brep_dcel2d_check_coplanar_merge(const BrepDcel2DMergeEntry *faces, u64 n_faces,
                                     const BrepDcel2DHe *hes, u64 n_he, u64 op) {
  if (op > 2ULL) return BREP_ERR_CERT_FAIL;
  if (n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_he == 0ULL || n_he > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  u64 ref_surf = (u64)faces[0].surf_id;
  u64 ref_ori = (u64)faces[0].orient_bit;
  if (ref_ori > 1ULL) return BREP_ERR_CERT_FAIL;
  u64 unb_cnt = 0ULL;
  u64 f = 0ULL;
  while (f < n_faces) {
    u64 fid = (u64)faces[f].face_id;
    u64 in_a = (u64)faces[f].in_a;
    u64 in_b = (u64)faces[f].in_b;
    u64 kept = (u64)faces[f].kept;
    u64 mf = (u64)faces[f].merged_face_id;
    u64 unb = (u64)faces[f].is_unbounded;
    u64 sid = (u64)faces[f].surf_id;
    u64 ori = (u64)faces[f].orient_bit;
    if (fid != f || sid != ref_surf || ori != ref_ori) return BREP_ERR_CERT_FAIL;
    if (in_a > 1ULL || in_b > 1ULL || kept > 1ULL || unb > 1ULL || mf >= n_faces) {
      return BREP_ERR_CERT_FAIL;
    }
    if (unb == 1ULL) {
      if (in_a != 0ULL || in_b != 0ULL || kept != 0ULL) return BREP_ERR_CERT_FAIL;
      unb_cnt = unb_cnt + 1ULL;
    }
    u64 exp_k = 0ULL;
    if (op == 0ULL) {
      exp_k = in_a | in_b;
    } else {
      if (op == 1ULL) {
        exp_k = in_a & in_b;
      } else {
        exp_k = in_a & (1ULL - in_b);
      }
    }
    if (kept != exp_k) return BREP_ERR_CERT_FAIL;
    if (kept == 0ULL) {
      if (mf != f) return BREP_ERR_CERT_FAIL;
    } else {
      if (faces[mf].kept != 1u || (u64)faces[mf].merged_face_id != mf) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    f = f + 1ULL;
  }
  if (unb_cnt != 1ULL) return BREP_ERR_CERT_FAIL;
  return brep_dcel2d_check_merge_seams(faces, n_faces, hes, n_he);
}

/* Helper 5: Cross-table linkage between cycles[] and faces[].
 * Enforces is_unbounded parity on every cycle, strictly increasing face_id across all
 * orient == 1 cycles (1-to-1 bijection with the n_faces - 1 bounded faces), and >= 1
 * CYC_UNBOUNDED cycle on the unbounded face. */
u64 brep_dcel2d_check_face_cycles(const BrepDcel2DCycle *cycles, u64 n_cycles,
                                  const BrepDcel2DMergeEntry *faces, u64 n_faces) {
  if (n_cycles == 0ULL || n_cycles > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  if (n_faces == 0ULL || n_faces > 0x0FFFFFFFULL) return BREP_ERR_CERT_FAIL;
  u64 n_ccw = 0ULL;
  u64 prev_ccw_fid = 0ULL;
  u64 n_unb_cyc = 0ULL;
  u64 c = 0ULL;
  while (c < n_cycles) {
    u64 fid = (u64)cycles[c].face_id;
    u64 ori = (u64)cycles[c].orient;
    u32 fl = cycles[c].flags;
    if (fid >= n_faces || ori > 1ULL) return BREP_ERR_CERT_FAIL;
    u64 f_unb = (u64)faces[fid].is_unbounded;
    if (f_unb > 1ULL) return BREP_ERR_CERT_FAIL;
    if (ori == 1ULL) {
      if (f_unb != 0ULL || (fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) return BREP_ERR_CERT_FAIL;
      if (n_ccw > 0ULL && prev_ccw_fid >= fid) return BREP_ERR_CERT_FAIL;
      prev_ccw_fid = fid;
      n_ccw = n_ccw + 1ULL;
    } else {
      if ((fl & BREP_DCEL2D_CYC_UNBOUNDED) != 0u) {
        if (f_unb != 1ULL) return BREP_ERR_CERT_FAIL;
        n_unb_cyc = n_unb_cyc + 1ULL;
      } else {
        if (f_unb != 0ULL) return BREP_ERR_CERT_FAIL;
      }
    }
    c = c + 1ULL;
  }
  if (n_ccw + 1ULL != n_faces || n_unb_cyc == 0ULL) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 6. Composite end-to-end 2D Line+Conic DCEL arrangement & coplanar cap-merge certifier. */
u64 brep_dcel2d_check_all(const BrepDcel2DEuler *eu,
                          const BrepDcel2DHe *hes,
                          const BrepDcel2DCycle *cycles,
                          const BrepDcel2DStarEntry *stars,
                          const BrepDcel2DMergeEntry *faces,
                          u64 op) {
  u64 nv = eu->n_verts;
  u64 nhe = eu->n_he;
  u64 nf = eu->n_faces;
  u64 ncyc = eu->n_cycles;
  u64 nc = eu->n_components;
  if (brep_dcel2d_check_euler_components(eu, cycles, ncyc) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_dcel2d_check_twins(hes, nhe, nv, nf) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_dcel2d_check_cycles(hes, nhe, cycles, ncyc, nf, nc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_dcel2d_check_cyclic_order(hes, nhe, stars, nv) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_dcel2d_check_coplanar_merge(faces, nf, hes, nhe, op) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_dcel2d_check_face_cycles(cycles, ncyc, faces, nf) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Phase-3b 2D Line+Conic DCEL C0 module (`11` fns). -/
def brepDcel2DCertMod : Module :=
  { fns := brepDcel2DCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.Dcel2DCert
