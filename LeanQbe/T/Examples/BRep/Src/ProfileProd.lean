/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.BRep.Ref.Set3
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Phase 6 Wave P6-2 Pure-GPR 2D-to-3D Extrude & Revolve Producer (`Src/ProfileProd.lean`)

Pure-GPR (`<= 6` GPR args/fn, 0 floats/externs/exits/malloc/alloca) Extended C0 kernel (`14`
public APIs + `7` internal helpers; `21` functions total) together with its exact `Ref`
mathematical models, `CReal³` `Set3` denotations, and exit-insensitive `Spec.XFree` contracts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.ProfileProd

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src
@[expose] public section

c0_header! "brep_profile_prod_types.h" "
#ifndef LEANQBE_BREP_PROFILE_PROD_TYPES_H
#define LEANQBE_BREP_PROFILE_PROD_TYPES_H
#include \"brep_types.h\"
#define BREP_PROF_MAX_SEGS      65536ULL
#define BREP_PROF_MAX_HES       2097152ULL   /* 32 * 65536 */
#define BREP_PROF_COORD_BOUND   262144ULL    /* 2^18 */
#define BREP_PROF_COORD_SPAN    524288ULL    /* 2^19 */
#define BREP_PROF_CAYLEY_DEN    16384LL      /* 2^14 */
#define BREP_PROF_SEG_LINE      0ULL
#define BREP_PROF_SEG_ARC_CCW   1ULL
#define BREP_PROF_SEG_ARC_CW    2ULL
#define BREP_PROF_SURF_PLANE    1ULL
#define BREP_PROF_SURF_CYLINDER 2ULL
#define BREP_PROF_SURF_CONE     3ULL
#define BREP_PROF_SURF_SPHERE   4ULL
#define BREP_PROF_SURF_TORUS    5ULL
#define BREP_PROF_TAG_CAP0      0ULL
#define BREP_PROF_TAG_CAP1      1ULL
#define BREP_PROF_TAG_WALL      2ULL
#define BREP_PROF_HE_ARC        1ULL
#define BREP_PROF_HE_SEAM       2ULL
#define BREP_PROF_HE_POLE       4ULL
typedef struct {
  u64 kind;      /* offset 0:  0=LINE, 1=ARC_CCW, 2=ARC_CW */
  i64 x0;        /* offset 8:  start x (or r0 for revolve), |x0| <= 2^18 */
  i64 y0;        /* offset 16: start y (or z0 for revolve), |y0| <= 2^18 */
  i64 x1;        /* offset 24: end x   (or r1 for revolve), |x1| <= 2^18 */
  i64 y1;        /* offset 32: end y   (or z1 for revolve), |y1| <= 2^18 */
  i64 cx;        /* offset 40: arc center x (0 for LINE),   |cx| <= 2^18 */
  i64 cy;        /* offset 48: arc center y (0 for LINE),   |cy| <= 2^18 */
  u64 entity_id; /* offset 56: caller CAD provenance entity id */
} BrepProfSeg;
_Static_assert(sizeof(BrepProfSeg) == 64, \"BrepProfSeg must be 64 bytes\");
_Static_assert(offsetof(BrepProfSeg, kind) == 0, \"BrepProfSeg.kind\");
_Static_assert(offsetof(BrepProfSeg, x0) == 8, \"BrepProfSeg.x0\");
_Static_assert(offsetof(BrepProfSeg, y0) == 16, \"BrepProfSeg.y0\");
_Static_assert(offsetof(BrepProfSeg, x1) == 24, \"BrepProfSeg.x1\");
_Static_assert(offsetof(BrepProfSeg, y1) == 32, \"BrepProfSeg.y1\");
_Static_assert(offsetof(BrepProfSeg, cx) == 40, \"BrepProfSeg.cx\");
_Static_assert(offsetof(BrepProfSeg, cy) == 48, \"BrepProfSeg.cy\");
_Static_assert(offsetof(BrepProfSeg, entity_id) == 56, \"BrepProfSeg.entity_id\");
typedef struct {
  u64 seg_start; /* offset 0:  first segment index in segs[] */
  u64 seg_count; /* offset 8:  number of segments in this loop */
  u64 is_hole;   /* offset 16: 0=outer CCW, 1=inner CW hole */
  u64 loop_id;   /* offset 24: caller loop id */
} BrepProfLoop;
_Static_assert(sizeof(BrepProfLoop) == 32, \"BrepProfLoop must be 32 bytes\");
_Static_assert(offsetof(BrepProfLoop, seg_start) == 0, \"BrepProfLoop.seg_start\");
_Static_assert(offsetof(BrepProfLoop, seg_count) == 8, \"BrepProfLoop.seg_count\");
_Static_assert(offsetof(BrepProfLoop, is_hole) == 16, \"BrepProfLoop.is_hole\");
_Static_assert(offsetof(BrepProfLoop, loop_id) == 24, \"BrepProfLoop.loop_id\");
typedef struct {
  const BrepProfLoop *loops;   /* offset 0  */
  u64                 n_loops; /* offset 8  */
  const BrepProfSeg  *segs;    /* offset 16 */
  u64                 n_segs;  /* offset 24 */
} BrepProfInput;
_Static_assert(sizeof(BrepProfInput) == 32, \"BrepProfInput must be 32 bytes\");
_Static_assert(offsetof(BrepProfInput, loops) == 0, \"BrepProfInput.loops\");
_Static_assert(offsetof(BrepProfInput, n_loops) == 8, \"BrepProfInput.n_loops\");
_Static_assert(offsetof(BrepProfInput, segs) == 16, \"BrepProfInput.segs\");
_Static_assert(offsetof(BrepProfInput, n_segs) == 24, \"BrepProfInput.n_segs\");
typedef struct {
  i64 x; /* offset 0  */
  i64 y; /* offset 8  */
  i64 z; /* offset 16 */
  i64 w; /* offset 24 */
} BrepProfVert3;
_Static_assert(sizeof(BrepProfVert3) == 32, \"BrepProfVert3 must be 32 bytes\");
_Static_assert(offsetof(BrepProfVert3, x) == 0, \"BrepProfVert3.x\");
_Static_assert(offsetof(BrepProfVert3, y) == 8, \"BrepProfVert3.y\");
_Static_assert(offsetof(BrepProfVert3, z) == 16, \"BrepProfVert3.z\");
_Static_assert(offsetof(BrepProfVert3, w) == 24, \"BrepProfVert3.w\");
typedef struct {
  u64 kind;   /* offset 0:  1=PLANE, 2=CYLINDER, 3=CONE, 4=SPHERE, 5=TORUS */
  i64 p0;     /* offset 8  */
  i64 p1;     /* offset 16 */
  i64 p2;     /* offset 24 */
  i64 p3;     /* offset 32 */
  i64 orient; /* offset 40: +1 outward, -1 inward/concave */
  u64 tag0;   /* offset 48: origin kind (0=CAP0, 1=CAP1, 2=WALL) */
  u64 tag1;   /* offset 56: entity id */
} BrepProfSurf;
_Static_assert(sizeof(BrepProfSurf) == 64, \"BrepProfSurf must be 64 bytes\");
_Static_assert(offsetof(BrepProfSurf, kind) == 0, \"BrepProfSurf.kind\");
_Static_assert(offsetof(BrepProfSurf, p0) == 8, \"BrepProfSurf.p0\");
_Static_assert(offsetof(BrepProfSurf, p1) == 16, \"BrepProfSurf.p1\");
_Static_assert(offsetof(BrepProfSurf, p2) == 24, \"BrepProfSurf.p2\");
_Static_assert(offsetof(BrepProfSurf, p3) == 32, \"BrepProfSurf.p3\");
_Static_assert(offsetof(BrepProfSurf, orient) == 40, \"BrepProfSurf.orient\");
_Static_assert(offsetof(BrepProfSurf, tag0) == 48, \"BrepProfSurf.tag0\");
_Static_assert(offsetof(BrepProfSurf, tag1) == 56, \"BrepProfSurf.tag1\");
typedef struct {
  u64 surf_id;    /* offset 0  */
  u64 first_he;   /* offset 8  */
  u64 n_loops;    /* offset 16 */
  u64 origin_tag; /* offset 24 */
} BrepProfFace;
_Static_assert(sizeof(BrepProfFace) == 32, \"BrepProfFace must be 32 bytes\");
_Static_assert(offsetof(BrepProfFace, surf_id) == 0, \"BrepProfFace.surf_id\");
_Static_assert(offsetof(BrepProfFace, first_he) == 8, \"BrepProfFace.first_he\");
_Static_assert(offsetof(BrepProfFace, n_loops) == 16, \"BrepProfFace.n_loops\");
_Static_assert(offsetof(BrepProfFace, origin_tag) == 24, \"BrepProfFace.origin_tag\");
typedef struct {
  u64 v0;    /* offset 0  */
  u64 v1;    /* offset 8  */
  u64 twin;  /* offset 16 */
  u64 next;  /* offset 24 */
  u64 prev;  /* offset 32 */
  u64 face;  /* offset 40 */
  u64 loop;  /* offset 48 */
  u64 flags; /* offset 56 */
} BrepProfHe;
_Static_assert(sizeof(BrepProfHe) == 64, \"BrepProfHe must be 64 bytes\");
_Static_assert(offsetof(BrepProfHe, v0) == 0, \"BrepProfHe.v0\");
_Static_assert(offsetof(BrepProfHe, v1) == 8, \"BrepProfHe.v1\");
_Static_assert(offsetof(BrepProfHe, twin) == 16, \"BrepProfHe.twin\");
_Static_assert(offsetof(BrepProfHe, next) == 24, \"BrepProfHe.next\");
_Static_assert(offsetof(BrepProfHe, prev) == 32, \"BrepProfHe.prev\");
_Static_assert(offsetof(BrepProfHe, face) == 40, \"BrepProfHe.face\");
_Static_assert(offsetof(BrepProfHe, loop) == 48, \"BrepProfHe.loop\");
_Static_assert(offsetof(BrepProfHe, flags) == 56, \"BrepProfHe.flags\");
typedef struct {
  BrepProfVert3 *verts;     /* offset 0  */
  u64            verts_cap; /* offset 8  */
  BrepProfSurf  *surfs;     /* offset 16 */
  u64            surfs_cap; /* offset 24 */
  BrepProfFace  *faces;     /* offset 32 */
  u64            faces_cap; /* offset 40 */
  BrepProfHe    *hes;       /* offset 48 */
  u64            hes_cap;   /* offset 56 */
} BrepProfOutBufs;
_Static_assert(sizeof(BrepProfOutBufs) == 64, \"BrepProfOutBufs must be 64 bytes\");
_Static_assert(offsetof(BrepProfOutBufs, verts) == 0, \"BrepProfOutBufs.verts\");
_Static_assert(offsetof(BrepProfOutBufs, verts_cap) == 8, \"BrepProfOutBufs.verts_cap\");
_Static_assert(offsetof(BrepProfOutBufs, surfs) == 16, \"BrepProfOutBufs.surfs\");
_Static_assert(offsetof(BrepProfOutBufs, surfs_cap) == 24, \"BrepProfOutBufs.surfs_cap\");
_Static_assert(offsetof(BrepProfOutBufs, faces) == 32, \"BrepProfOutBufs.faces\");
_Static_assert(offsetof(BrepProfOutBufs, faces_cap) == 40, \"BrepProfOutBufs.faces_cap\");
_Static_assert(offsetof(BrepProfOutBufs, hes) == 48, \"BrepProfOutBufs.hes\");
_Static_assert(offsetof(BrepProfOutBufs, hes_cap) == 56, \"BrepProfOutBufs.hes_cap\");
typedef struct {
  u64 n_verts; /* offset 0  */
  u64 n_surfs; /* offset 8  */
  u64 n_faces; /* offset 16 */
  u64 n_hes;   /* offset 24 */
  u64 n_rings; /* offset 32 */
  i64 euler;   /* offset 40 */
  u64 n_edges; /* offset 48 */
  u64 pad;     /* offset 56 */
} BrepProfCounts;
_Static_assert(sizeof(BrepProfCounts) == 64, \"BrepProfCounts must be 64 bytes\");
_Static_assert(offsetof(BrepProfCounts, n_verts) == 0, \"BrepProfCounts.n_verts\");
_Static_assert(offsetof(BrepProfCounts, n_surfs) == 8, \"BrepProfCounts.n_surfs\");
_Static_assert(offsetof(BrepProfCounts, n_faces) == 16, \"BrepProfCounts.n_faces\");
_Static_assert(offsetof(BrepProfCounts, n_hes) == 24, \"BrepProfCounts.n_hes\");
_Static_assert(offsetof(BrepProfCounts, n_rings) == 32, \"BrepProfCounts.n_rings\");
_Static_assert(offsetof(BrepProfCounts, euler) == 40, \"BrepProfCounts.euler\");
_Static_assert(offsetof(BrepProfCounts, n_edges) == 48, \"BrepProfCounts.n_edges\");
_Static_assert(offsetof(BrepProfCounts, pad) == 56, \"BrepProfCounts.pad\");
typedef struct {
  i64 z0;      /* offset 0  */
  i64 z1;      /* offset 8  */
  u64 bot_tag; /* offset 16 */
  u64 top_tag; /* offset 24 */
} BrepProfExtrudeParams;
_Static_assert(sizeof(BrepProfExtrudeParams) == 32, \"BrepProfExtrudeParams must be 32 bytes\");
_Static_assert(offsetof(BrepProfExtrudeParams, z0) == 0, \"BrepProfExtrudeParams.z0\");
_Static_assert(offsetof(BrepProfExtrudeParams, z1) == 8, \"BrepProfExtrudeParams.z1\");
_Static_assert(offsetof(BrepProfExtrudeParams, bot_tag) == 16, \"BrepProfExtrudeParams.bot_tag\");
_Static_assert(offsetof(BrepProfExtrudeParams, top_tag) == 24, \"BrepProfExtrudeParams.top_tag\");
typedef struct {
  u64 full_360; /* offset 0:  1=full 360 deg (4 quadrants), 0=partial angle */
  u64 q_quads;  /* offset 8:  0..3 full 90-deg quadrants */
  i64 t_num;    /* offset 16: Cayley half-angle tangent numerator (0 <= p < q) */
  i64 t_den;    /* offset 24: Cayley half-angle tangent denominator (1 <= q <= 16384) */
  u64 cap0_tag; /* offset 32: start cap entity id */
  u64 cap1_tag; /* offset 40: end cap entity id */
  u64 pad0;     /* offset 48 */
  u64 pad1;     /* offset 56 */
} BrepProfRevolveParams;
_Static_assert(sizeof(BrepProfRevolveParams) == 64, \"BrepProfRevolveParams must be 64 bytes\");
_Static_assert(offsetof(BrepProfRevolveParams, full_360) == 0, \"BrepProfRevolveParams.full_360\");
_Static_assert(offsetof(BrepProfRevolveParams, q_quads) == 8, \"BrepProfRevolveParams.q_quads\");
_Static_assert(offsetof(BrepProfRevolveParams, t_num) == 16, \"BrepProfRevolveParams.t_num\");
_Static_assert(offsetof(BrepProfRevolveParams, t_den) == 24, \"BrepProfRevolveParams.t_den\");
_Static_assert(offsetof(BrepProfRevolveParams, cap0_tag) == 32, \"BrepProfRevolveParams.cap0_tag\");
_Static_assert(offsetof(BrepProfRevolveParams, cap1_tag) == 40, \"BrepProfRevolveParams.cap1_tag\");
_Static_assert(offsetof(BrepProfRevolveParams, pad0) == 48, \"BrepProfRevolveParams.pad0\");
_Static_assert(offsetof(BrepProfRevolveParams, pad1) == 56, \"BrepProfRevolveParams.pad1\");
#endif
"
brep_c0! brepProfileProd "
#include \"brep_profile_prod_types.h\"
/* 1. Validate one exact 2D line/arc segment (|coord| <= 2^18, equal positive arc radius). */
u64 brep_prof_check_seg_2d(const BrepProfSeg *seg, u64 is_revolve) {
  if (is_revolve > 1ULL) return BREP_ERR_CERT_FAIL;
  u64 kind = seg->kind;
  i64 x0 = seg->x0;
  i64 y0 = seg->y0;
  i64 x1 = seg->x1;
  i64 y1 = seg->y1;
  i64 cx = seg->cx;
  i64 cy = seg->cy;
  if (kind > 2ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)x0 + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y0 + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)x1 + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y1 + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cx + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)(x1 - x0) | (u64)(y1 - y0)) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (is_revolve == 1ULL) {
    if (x0 < 0LL) return BREP_ERR_CERT_FAIL;
    if (x1 < 0LL) return BREP_ERR_CERT_FAIL;
    if (kind != 0ULL) {
      if (cx < 0LL) return BREP_ERR_CERT_FAIL;
      if (((u64)x0 | (u64)x1) == 0ULL) return BREP_ERR_CERT_FAIL;
    }
  }
  if (kind != 0ULL) {
    i64 dx0 = x0 - cx;
    i64 dy0 = y0 - cy;
    i64 dx1 = x1 - cx;
    i64 dy1 = y1 - cy;
    i64 r0sq = dx0 * dx0 + dy0 * dy0;
    i64 r1sq = dx1 * dx1 + dy1 * dy1;
    if (r0sq <= 0LL) return BREP_ERR_CERT_FAIL;
    if (r0sq != r1sq) return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
/* 2. Validate one closed 2D loop (chain closure, non-degeneracy, CCW/CW area, r>0 witness). */
u64 brep_prof_check_loop_2d(const BrepProfSeg *segs, u64 n_segs,
                            const BrepProfLoop *lp, u64 is_revolve) {
  if (is_revolve > 1ULL) return BREP_ERR_CERT_FAIL;
  if (n_segs > BREP_PROF_MAX_SEGS) return BREP_ERR_CERT_FAIL;
  u64 st = lp->seg_start;
  u64 cnt = lp->seg_count;
  u64 hole = lp->is_hole;
  if (hole > 1ULL) return BREP_ERR_CERT_FAIL;
  if (cnt < 2ULL) return BREP_ERR_CERT_FAIL;
  if (st > n_segs) return BREP_ERR_CERT_FAIL;
  if (cnt > n_segs - st) return BREP_ERR_CERT_FAIL;
  u64 has_arc = 0ULL;
  u64 has_pos_r = 0ULL;
  i64 area2 = 0LL;
  u64 j = 0ULL;
  while (j < cnt) {
    u64 s = st + j;
    if (brep_prof_check_seg_2d(&segs[s], is_revolve) != BREP_OK) return BREP_ERR_CERT_FAIL;
    u64 j_next = j + 1ULL;
    if (j_next == cnt) {
      j_next = 0ULL;
    }
    u64 sn = st + j_next;
    i64 sx0 = segs[s].x0;
    i64 sy0 = segs[s].y0;
    i64 sx1 = segs[s].x1;
    i64 sy1 = segs[s].y1;
    if (sx1 != segs[sn].x0) return BREP_ERR_CERT_FAIL;
    if (sy1 != segs[sn].y0) return BREP_ERR_CERT_FAIL;
    if (segs[s].kind != 0ULL) {
      has_arc = 1ULL;
    }
    if (sx0 > 0LL) {
      has_pos_r = 1ULL;
    }
    area2 = area2 + (sx0 * sy1 - sx1 * sy0);
    j = j + 1ULL;
  }
  if (has_arc == 0ULL) {
    if (cnt < 3ULL) return BREP_ERR_CERT_FAIL;
    if (hole == 0ULL) {
      if (area2 <= 0LL) return BREP_ERR_CERT_FAIL;
    } else { if (area2 >= 0LL) return BREP_ERR_CERT_FAIL; }
  }
  if (is_revolve == 1ULL) {
    if (has_pos_r == 0ULL) return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
/* 3. Validate contiguous multi-loop 2D profile (1 outer CCW + n_holes CW holes). */
u64 brep_prof_check_profile_2d(const BrepProfInput *inp, u64 is_revolve) {
  if (is_revolve > 1ULL) return BREP_ERR_CERT_FAIL;
  const BrepProfLoop *loops = inp->loops;
  u64 n_loops = inp->n_loops;
  const BrepProfSeg *segs = inp->segs;
  u64 n_segs = inp->n_segs;
  if (n_loops == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_loops > BREP_PROF_MAX_SEGS) return BREP_ERR_CERT_FAIL;
  if (n_segs < 2ULL) return BREP_ERR_CERT_FAIL;
  if (n_segs > BREP_PROF_MAX_SEGS) return BREP_ERR_CERT_FAIL;
  u64 cursor = 0ULL;
  u64 l = 0ULL;
  while (l < n_loops) {
    u64 st = loops[l].seg_start;
    u64 cnt = loops[l].seg_count;
    u64 hole = loops[l].is_hole;
    if (st != cursor) return BREP_ERR_CERT_FAIL;
    if (l == 0ULL) {
      if (hole != 0ULL) return BREP_ERR_CERT_FAIL;
    } else { if (hole != 1ULL) return BREP_ERR_CERT_FAIL; }
    if (brep_prof_check_loop_2d(segs, n_segs, &loops[l], is_revolve) != BREP_OK) {
      return BREP_ERR_CERT_FAIL;
    }
    cursor = cursor + cnt;
    l = l + 1ULL;
  }
  if (cursor != n_segs) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}
/* 4a. Emit the 4 CCW side-quad half-edges for extruded segment s (qbase .. qbase+3). */
u64 brep_prof_extrude_emit_quad(BrepProfHe *hes, u64 m_total, u64 s,
                                u64 s_prev, u64 s_next, u64 is_arc) {
  u64 qbase = 2ULL * m_total + 4ULL * s;
  u64 sf_idx = 2ULL + s;
  u64 t0 = m_total + s;
  u64 t1 = m_total + s_next;
  BrepProfHe *h0 = &hes[qbase];
  h0->v0 = s;
  h0->v1 = s_next;
  h0->twin = s;
  h0->next = qbase + 1ULL;
  h0->prev = qbase + 3ULL;
  h0->face = sf_idx;
  h0->loop = 0ULL;
  h0->flags = is_arc;
  BrepProfHe *h1 = &hes[qbase + 1ULL];
  h1->v0 = s_next;
  h1->v1 = t1;
  h1->twin = 2ULL * m_total + 4ULL * s_next + 3ULL;
  h1->next = qbase + 2ULL;
  h1->prev = qbase;
  h1->face = sf_idx;
  h1->loop = 0ULL;
  h1->flags = 0ULL;
  BrepProfHe *h2 = &hes[qbase + 2ULL];
  h2->v0 = t1;
  h2->v1 = t0;
  h2->twin = t0;
  h2->next = qbase + 3ULL;
  h2->prev = qbase + 1ULL;
  h2->face = sf_idx;
  h2->loop = 0ULL;
  h2->flags = is_arc;
  BrepProfHe *h3 = &hes[qbase + 3ULL];
  h3->v0 = t0;
  h3->v1 = s;
  h3->twin = 2ULL * m_total + 4ULL * s_prev + 1ULL;
  h3->next = qbase;
  h3->prev = qbase + 2ULL;
  h3->face = sf_idx;
  h3->loop = 0ULL;
  h3->flags = 0ULL;
  return BREP_OK;
}
/* 4. Emit bottom/top vertices, side surfs/faces, & 6*seg_count watertight HEs for one loop. */
u64 brep_prof_extrude_emit_loop(const BrepProfSeg *segs, const BrepProfLoop *lp,
                                const BrepProfExtrudeParams *ext,
                                const BrepProfOutBufs *bufs,
                                u64 m_total, u64 loop_idx) {
  BrepProfVert3 *verts = bufs->verts;
  BrepProfSurf *surfs = bufs->surfs;
  BrepProfFace *faces = bufs->faces;
  BrepProfHe *hes = bufs->hes;
  i64 z0 = ext->z0;
  i64 z1 = ext->z1;
  u64 st = lp->seg_start;
  u64 cnt = lp->seg_count;
  u64 lid = lp->loop_id & 16777215ULL;
  u64 j = 0ULL;
  while (j < cnt) {
    u64 s = st + j;
    u64 j_prev = cnt - 1ULL;
    if (j > 0ULL) {
      j_prev = j - 1ULL;
    }
    u64 j_next = j + 1ULL;
    if (j_next == cnt) {
      j_next = 0ULL;
    }
    u64 s_prev = st + j_prev;
    u64 s_next = st + j_next;
    const BrepProfSeg *sg = &segs[s];
    u64 kind = sg->kind;
    i64 x0 = sg->x0;
    i64 y0 = sg->y0;
    i64 x1 = sg->x1;
    i64 y1 = sg->y1;
    i64 cx = sg->cx;
    i64 cy = sg->cy;
    u64 eid = sg->entity_id;
    BrepProfVert3 *vb = &verts[s];
    vb->x = x0;
    vb->y = y0;
    vb->z = z0;
    vb->w = 1LL;
    u64 t0 = m_total + s;
    BrepProfVert3 *vt = &verts[t0];
    vt->x = x0;
    vt->y = y0;
    vt->z = z1;
    vt->w = 1LL;
    u64 sf_idx = 2ULL + s;
    BrepProfSurf *sf = &surfs[sf_idx];
    u64 is_arc = 0ULL;
    if (kind == 0ULL) {
      i64 dx = x1 - x0;
      i64 dy = y1 - y0;
      sf->kind = BREP_PROF_SURF_PLANE;
      sf->p0 = dy;
      sf->p1 = -dx;
      sf->p2 = 0LL;
      sf->p3 = dx * y0 - dy * x0;
      sf->orient = 1LL;
      sf->tag0 = BREP_PROF_TAG_WALL;
      sf->tag1 = eid;
    } else {
      is_arc = BREP_PROF_HE_ARC;
      i64 dx0 = x0 - cx;
      i64 dy0 = y0 - cy;
      i64 r2 = dx0 * dx0 + dy0 * dy0;
      i64 ori = -1LL;
      if (kind == 1ULL) {
        ori = 1LL;
      }
      sf->kind = BREP_PROF_SURF_CYLINDER;
      sf->p0 = cx;
      sf->p1 = cy;
      sf->p2 = z0;
      sf->p3 = r2;
      sf->orient = ori;
      sf->tag0 = BREP_PROF_TAG_WALL;
      sf->tag1 = eid;
    }
    u64 qbase = 2ULL * m_total + 4ULL * s;
    BrepProfFace *fa = &faces[sf_idx];
    fa->surf_id = sf_idx;
    fa->first_he = qbase;
    fa->n_loops = 1ULL;
    fa->origin_tag = (BREP_PROF_TAG_WALL << 48ULL) | (lid << 24ULL) | (s & 16777215ULL);
    BrepProfHe *hb = &hes[s];
    hb->v0 = s_next;
    hb->v1 = s;
    hb->twin = qbase;
    hb->next = s_prev;
    hb->prev = s_next;
    hb->face = 0ULL;
    hb->loop = loop_idx;
    hb->flags = is_arc;
    u64 t1 = m_total + s_next;
    u64 tp = m_total + s_prev;
    BrepProfHe *ht = &hes[t0];
    ht->v0 = t0;
    ht->v1 = t1;
    ht->twin = qbase + 2ULL;
    ht->next = t1;
    ht->prev = tp;
    ht->face = 1ULL;
    ht->loop = loop_idx;
    ht->flags = is_arc;
    brep_prof_extrude_emit_quad(hes, m_total, s, s_prev, s_next, is_arc);
    j = j + 1ULL;
  }
  return BREP_OK;
}
/* 5. Total capacity-checked single & multi-loop exact 3D linear extrude producer. */
u64 brep_prof_produce_extrude(const BrepProfInput *inp, const BrepProfExtrudeParams *ext,
                              const BrepProfOutBufs *bufs,
                              BrepProfCounts *counts) {
  if (brep_prof_check_profile_2d(inp, 0ULL) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 z0 = ext->z0;
  i64 z1 = ext->z1;
  if (((u64)z0 + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z1 + BREP_PROF_COORD_BOUND) > BREP_PROF_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (z0 >= z1) return BREP_ERR_CERT_FAIL;
  const BrepProfLoop *loops = inp->loops;
  u64 n_loops = inp->n_loops;
  const BrepProfSeg *segs = inp->segs;
  u64 m = inp->n_segs;
  u64 need_v = 2ULL * m;
  u64 need_s = 2ULL + m;
  u64 need_f = 2ULL + m;
  u64 need_h = 6ULL * m;
  u64 n_holes = n_loops - 1ULL;
  counts->n_verts = need_v;
  counts->n_surfs = need_s;
  counts->n_faces = need_f;
  counts->n_hes = need_h;
  counts->n_rings = 2ULL * n_holes;
  counts->euler = 2LL - 2LL * (i64)n_holes;
  counts->n_edges = 3ULL * m;
  counts->pad = 0ULL;
  if (bufs->verts_cap < need_v) return BREP_ERR_CAPACITY;
  if (bufs->surfs_cap < need_s) return BREP_ERR_CAPACITY;
  if (bufs->faces_cap < need_f) return BREP_ERR_CAPACITY;
  if (bufs->hes_cap < need_h) return BREP_ERR_CAPACITY;
  BrepProfSurf *surfs = bufs->surfs;
  BrepProfFace *faces = bufs->faces;
  surfs[0].kind = BREP_PROF_SURF_PLANE;
  surfs[0].p0 = 0LL;
  surfs[0].p1 = 0LL;
  surfs[0].p2 = -1LL;
  surfs[0].p3 = z0;
  surfs[0].orient = 1LL;
  surfs[0].tag0 = BREP_PROF_TAG_CAP0;
  surfs[0].tag1 = ext->bot_tag;
  surfs[1].kind = BREP_PROF_SURF_PLANE;
  surfs[1].p0 = 0LL;
  surfs[1].p1 = 0LL;
  surfs[1].p2 = 1LL;
  surfs[1].p3 = -z1;
  surfs[1].orient = 1LL;
  surfs[1].tag0 = BREP_PROF_TAG_CAP1;
  surfs[1].tag1 = ext->top_tag;
  faces[0].surf_id = 0ULL;
  faces[0].first_he = 0ULL;
  faces[0].n_loops = n_loops;
  faces[0].origin_tag = BREP_PROF_TAG_CAP0 << 48ULL;
  faces[1].surf_id = 1ULL;
  faces[1].first_he = m;
  faces[1].n_loops = n_loops;
  faces[1].origin_tag = BREP_PROF_TAG_CAP1 << 48ULL;
  u64 l = 0ULL;
  while (l < n_loops) {
    brep_prof_extrude_emit_loop(segs, &loops[l], ext, bufs, m, l);
    l = l + 1ULL;
  }
  return BREP_OK;
}
/* 6. Validate 360-deg or partial Cayley revolve parameters. */
u64 brep_prof_check_revolve_params(const BrepProfRevolveParams *rev) {
  u64 f360 = rev->full_360;
  if (f360 > 1ULL) return BREP_ERR_CERT_FAIL;
  if (f360 == 0ULL) {
    u64 qq = rev->q_quads;
    i64 tn = rev->t_num;
    i64 td = rev->t_den;
    if (qq > 3ULL) return BREP_ERR_CERT_FAIL;
    if (td < 1LL || td > BREP_PROF_CAYLEY_DEN) return BREP_ERR_CERT_FAIL;
    if (tn < 0LL || tn >= td) return BREP_ERR_CERT_FAIL;
    if ((qq | (u64)tn) == 0ULL) return BREP_ERR_CERT_FAIL;
  }
  return BREP_OK;
}
/* 7. Exact cardinal / Cayley rational 3D revolved station vertex emitter (r=0 pole collapse). */
u64 brep_prof_revolve_station_xy(const BrepProfRevolveParams *rev, u64 k,
                                 i64 r, i64 z, BrepProfVert3 *out_v) {
  if (r == 0LL) {
    out_v->x = 0LL;
    out_v->y = 0LL;
    out_v->z = z;
    out_v->w = 1LL;
    return BREP_OK;
  }
  u64 f360 = rev->full_360;
  u64 qq = rev->q_quads;
  u64 is_card = 0ULL;
  if (f360 == 1ULL) {
    is_card = 1ULL;
  } else if (k <= qq) { is_card = 1ULL; }
  if (is_card == 1ULL) {
    i64 vx = 0LL;
    i64 vy = -r;
    if (k == 0ULL) {
      vx = r;
      vy = 0LL;
    } else if (k == 1ULL) {
      vx = 0LL;
      vy = r;
    } else if (k == 2ULL) {
      vx = -r;
      vy = 0LL;
    }
    out_v->x = vx;
    out_v->y = vy;
    out_v->z = z;
    out_v->w = 1LL;
    return BREP_OK;
  }
  i64 tn = rev->t_num;
  i64 td = rev->t_den;
  i64 cn = td * td - tn * tn;
  i64 sn = 2LL * tn * td;
  i64 dn = td * td + tn * tn;
  i64 rc = sn;
  i64 rs = -cn;
  if (qq == 0ULL) {
    rc = cn;
    rs = sn;
  } else if (qq == 1ULL) {
    rc = -sn;
    rs = cn;
  } else if (qq == 2ULL) {
    rc = -cn;
    rs = -sn;
  }
  out_v->x = r * rc;
  out_v->y = r * rs;
  out_v->z = z * dn;
  out_v->w = dn;
  return BREP_OK;
}
/* 8. Classify one meridian segment into exact analytic PLANE/CYLINDER/CONE/SPHERE/TORUS. */
u64 brep_prof_revolve_classify_seg(const BrepProfSeg *seg, BrepProfSurf *out_surf) {
  u64 kind = seg->kind;
  i64 r0 = seg->x0;
  i64 z0 = seg->y0;
  i64 r1 = seg->x1;
  i64 z1 = seg->y1;
  i64 cr = seg->cx;
  i64 cz = seg->cy;
  u64 eid = seg->entity_id;
  if (((u64)r0 | (u64)r1) == 0ULL) return 0ULL;
  if (kind == 0ULL) {
    if (z0 == z1) {
      i64 nz = -1LL;
      if (r1 < r0) {
        nz = 1LL;
      }
      out_surf->kind = BREP_PROF_SURF_PLANE;
      out_surf->p0 = 0LL;
      out_surf->p1 = 0LL;
      out_surf->p2 = nz;
      out_surf->p3 = -(nz * z0);
      out_surf->orient = 1LL;
      out_surf->tag0 = BREP_PROF_TAG_WALL;
      out_surf->tag1 = eid;
      return 1ULL;
    }
    if (r0 == r1) {
      i64 ori = -1LL;
      if (z0 < z1) {
        ori = 1LL;
      }
      out_surf->kind = BREP_PROF_SURF_CYLINDER;
      out_surf->p0 = 0LL;
      out_surf->p1 = 0LL;
      out_surf->p2 = z0;
      out_surf->p3 = r0 * r0;
      out_surf->orient = ori;
      out_surf->tag0 = BREP_PROF_TAG_WALL;
      out_surf->tag1 = eid;
      return 1ULL;
    }
    i64 ori = -1LL;
    if (z0 < z1) {
      ori = 1LL;
    }
    out_surf->kind = BREP_PROF_SURF_CONE;
    out_surf->p0 = r0;
    out_surf->p1 = z0;
    out_surf->p2 = r1 - r0;
    out_surf->p3 = z1 - z0;
    out_surf->orient = ori;
    out_surf->tag0 = BREP_PROF_TAG_WALL;
    out_surf->tag1 = eid;
    return 1ULL;
  }
  i64 dr0 = r0 - cr;
  i64 dz0 = z0 - cz;
  i64 r2 = dr0 * dr0 + dz0 * dz0;
  i64 ori = -1LL;
  if (kind == 1ULL) {
    ori = 1LL;
  }
  if (cr == 0LL) {
    out_surf->kind = BREP_PROF_SURF_SPHERE;
    out_surf->p0 = cz;
    out_surf->p1 = r2;
    out_surf->p2 = 0LL;
    out_surf->p3 = 0LL;
    out_surf->orient = ori;
    out_surf->tag0 = BREP_PROF_TAG_WALL;
    out_surf->tag1 = eid;
    return 1ULL;
  }
  out_surf->kind = BREP_PROF_SURF_TORUS;
  out_surf->p0 = cr;
  out_surf->p1 = cz;
  out_surf->p2 = r2;
  out_surf->p3 = 0LL;
  out_surf->orient = ori;
  out_surf->tag0 = BREP_PROF_TAG_WALL;
  out_surf->tag1 = eid;
  return 1ULL;
}
/* 9. Validate revolve profile + params and compute exact counts & Euler-Poincare invariant. */
u64 brep_prof_revolve_measure(const BrepProfInput *inp, const BrepProfRevolveParams *rev,
                              BrepProfCounts *counts) {
  if (brep_prof_check_profile_2d(inp, 1ULL) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_prof_check_revolve_params(rev) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 n_loops = inp->n_loops;
  const BrepProfSeg *segs = inp->segs;
  u64 m = inp->n_segs;
  u64 f360 = rev->full_360;
  u64 n_sec = 4ULL;
  u64 n_st = 4ULL;
  u64 cap_cnt = 0ULL;
  u64 cap_hes = 0ULL;
  u64 n_rings = 0ULL;
  if (f360 == 0ULL) {
    n_sec = rev->q_quads;
    if (rev->t_num > 0LL) {
      n_sec = n_sec + 1ULL;
    }
    n_st = n_sec + 1ULL;
    cap_cnt = 2ULL;
    cap_hes = 2ULL * m;
    n_rings = 2ULL * (n_loops - 1ULL);
  }
  u64 n_verts = 0ULL;
  u64 n_act = 0ULL;
  u64 band_hes = 0ULL;
  u64 s = 0ULL;
  while (s < m) {
    i64 r0 = segs[s].x0;
    i64 r1 = segs[s].x1;
    if (r0 == 0LL) {
      n_verts = n_verts + 1ULL;
    } else { n_verts = n_verts + n_st; }
    if (((u64)r0 | (u64)r1) != 0ULL) {
      n_act = n_act + 1ULL;
      u64 hc = 4ULL;
      if (r0 == 0LL) {
        hc = 3ULL;
      } else if (r1 == 0LL) { hc = 3ULL; }
      band_hes = band_hes + n_sec * hc;
    }
    s = s + 1ULL;
  }
  u64 n_surfs = cap_cnt + n_act;
  u64 n_faces = cap_cnt + n_sec * n_act;
  u64 n_hes = cap_hes + band_hes;
  u64 n_edges = n_hes >> 1ULL;
  i64 euler = (i64)n_verts - (i64)n_edges + (i64)n_faces - (i64)n_rings;
  counts->n_verts = n_verts;
  counts->n_surfs = n_surfs;
  counts->n_faces = n_faces;
  counts->n_hes = n_hes;
  counts->n_rings = n_rings;
  counts->euler = euler;
  counts->n_edges = n_edges;
  counts->pad = 0ULL;
  return BREP_OK;
}
/* 10. Sequentially emit all exact 3D revolved vertices (collapsing r=0 poles cleanly). */
u64 brep_prof_revolve_emit_verts(const BrepProfInput *inp, const BrepProfRevolveParams *rev,
                                 BrepProfVert3 *verts_out) {
  const BrepProfSeg *segs = inp->segs;
  u64 m = inp->n_segs;
  u64 n_st = 4ULL;
  if (rev->full_360 == 0ULL) {
    u64 n_sec = rev->q_quads;
    if (rev->t_num > 0LL) {
      n_sec = n_sec + 1ULL;
    }
    n_st = n_sec + 1ULL;
  }
  u64 v_cur = 0ULL;
  u64 s = 0ULL;
  while (s < m) {
    i64 r0 = segs[s].x0;
    i64 z0 = segs[s].y0;
    if (r0 == 0LL) {
      verts_out[v_cur].x = 0LL;
      verts_out[v_cur].y = 0LL;
      verts_out[v_cur].z = z0;
      verts_out[v_cur].w = 1LL;
      v_cur = v_cur + 1ULL;
    } else {
      u64 k = 0ULL;
      while (k < n_st) {
        brep_prof_revolve_station_xy(rev, k, r0, z0, &verts_out[v_cur + k]);
        k = k + 1ULL;
      }
      v_cur = v_cur + n_st;
    }
    s = s + 1ULL;
  }
  return v_cur;
}
/* 11a. Emit start/end planar meridian cap surfaces & faces for partial revolve; returns n_sec. */
u64 brep_prof_revolve_emit_cap_surfs(const BrepProfRevolveParams *rev,
                                     const BrepProfOutBufs *bufs, u64 n_loops, u64 m) {
  BrepProfSurf *surfs = bufs->surfs;
  BrepProfFace *faces = bufs->faces;
  u64 qq = rev->q_quads; i64 tn = rev->t_num; i64 td = rev->t_den;
  u64 n_sec = qq;
  if (tn > 0LL) { n_sec = n_sec + 1ULL; }
  surfs[0].kind = BREP_PROF_SURF_PLANE; surfs[0].p0 = 0LL;
  surfs[0].p1 = -1LL; surfs[0].p2 = 0LL;
  surfs[0].p3 = 0LL; surfs[0].orient = 1LL;
  surfs[0].tag0 = BREP_PROF_TAG_CAP0; surfs[0].tag1 = rev->cap0_tag;
  i64 rc = 0LL; i64 rs = -1LL;
  if (tn > 0LL) {
    i64 cn = td * td - tn * tn; i64 sn = 2LL * tn * td;
    rc = sn; rs = -cn;
    if (qq == 0ULL) { rc = cn; rs = sn; }
    else if (qq == 1ULL) { rc = -sn; rs = cn; }
    else if (qq == 2ULL) { rc = -cn; rs = -sn; }
  } else {
    if (qq == 1ULL) { rc = 0LL; rs = 1LL; }
    else if (qq == 2ULL) { rc = -1LL; rs = 0LL; }
  }
  surfs[1].kind = BREP_PROF_SURF_PLANE; surfs[1].p0 = -rs;
  surfs[1].p1 = rc; surfs[1].p2 = 0LL;
  surfs[1].p3 = 0LL; surfs[1].orient = 1LL;
  surfs[1].tag0 = BREP_PROF_TAG_CAP1; surfs[1].tag1 = rev->cap1_tag;
  faces[0].surf_id = 0ULL; faces[0].first_he = 0ULL;
  faces[0].n_loops = n_loops; faces[0].origin_tag = BREP_PROF_TAG_CAP0 << 48ULL;
  faces[1].surf_id = 1ULL; faces[1].first_he = m;
  faces[1].n_loops = n_loops; faces[1].origin_tag = BREP_PROF_TAG_CAP1 << 48ULL;
  return n_sec;
}
/* 11. Emit start/end planar meridian caps & 2*M cap half-edges for partial revolve. */
u64 brep_prof_revolve_emit_caps(const BrepProfInput *inp, const BrepProfRevolveParams *rev,
                                const BrepProfOutBufs *bufs) {
  if (rev->full_360 == 1ULL) return BREP_OK;
  const BrepProfLoop *loops = inp->loops; u64 n_loops = inp->n_loops;
  const BrepProfSeg *segs = inp->segs; u64 m = inp->n_segs;
  BrepProfHe *hes = bufs->hes;
  u64 n_sec = brep_prof_revolve_emit_cap_surfs(rev, bufs, n_loops, m);
  u64 n_st = n_sec + 1ULL;
  u64 v_cur = 0ULL;
  u64 h_cur = 2ULL * m;
  u64 l = 0ULL;
  while (l < n_loops) {
    u64 st = loops[l].seg_start;
    u64 cnt = loops[l].seg_count;
    u64 loop_v_base = v_cur;
    u64 j = 0ULL;
    while (j < cnt) {
      u64 s = st + j;
      u64 j_prev = cnt - 1ULL;
      if (j > 0ULL) {
        j_prev = j - 1ULL;
      }
      u64 j_next = j + 1ULL;
      if (j_next == cnt) {
        j_next = 0ULL;
      }
      u64 s_prev = st + j_prev;
      u64 s_next = st + j_next;
      i64 r0 = segs[s].x0;
      i64 r1 = segs[s].x1;
      u64 is_arc = 0ULL;
      if (segs[s].kind != 0ULL) {
        is_arc = BREP_PROF_HE_ARC;
      }
      u64 v_stride = n_st;
      if (r0 == 0LL) {
        v_stride = 1ULL;
      }
      u64 v_next = v_cur + v_stride;
      if (j + 1ULL == cnt) {
        v_next = loop_v_base;
      }
      u64 hc = 4ULL;
      if (((u64)r0 | (u64)r1) == 0ULL) {
        hc = 0ULL;
      } else if (r0 == 0LL) {
        hc = 3ULL;
      } else if (r1 == 0LL) { hc = 3ULL; }
      u64 tw0 = m + s;
      if (hc > 0ULL) {
        tw0 = h_cur + (hc - 1ULL);
      }
      BrepProfHe *hs0 = &hes[s];
      hs0->v0 = v_cur;
      hs0->v1 = v_next;
      hs0->twin = tw0;
      hs0->next = s_next;
      hs0->prev = s_prev;
      hs0->face = 0ULL;
      hs0->loop = l;
      hs0->flags = is_arc;
      u64 ve0 = v_next + n_sec;
      if (r1 == 0LL) {
        ve0 = v_next;
      }
      u64 ve1 = v_cur + n_sec;
      if (r0 == 0LL) {
        ve1 = v_cur;
      }
      u64 tw1 = s;
      if (hc > 0ULL) {
        u64 roff = 1ULL;
        if (r0 == 0LL) {
          roff = 0ULL;
        }
        tw1 = h_cur + (n_sec - 1ULL) * hc + roff;
      }
      BrepProfHe *hs1 = &hes[m + s];
      hs1->v0 = ve0;
      hs1->v1 = ve1;
      hs1->twin = tw1;
      hs1->next = m + s_prev;
      hs1->prev = m + s_next;
      hs1->face = 1ULL;
      hs1->loop = l;
      hs1->flags = is_arc;
      v_cur = v_cur + v_stride;
      h_cur = h_cur + n_sec * hc;
      j = j + 1ULL;
    }
    l = l + 1ULL;
  }
  return BREP_OK;
}
/* 12a. Compute total revolved band half-edges in loop [st, st + cnt) for wrap-around twin. */
u64 brep_prof_revolve_loop_he_span(const BrepProfSeg *segs, u64 st, u64 cnt, u64 n_sec) {
  u64 span = 0ULL;
  u64 pj = 0ULL;
  while (pj < cnt) {
    i64 pr0 = segs[st + pj].x0;
    i64 pr1 = segs[st + pj].x1;
    if (((u64)pr0 | (u64)pr1) != 0ULL) {
      u64 phc = 4ULL;
      if (pr0 == 0LL) {
        phc = 3ULL;
      } else if (pr1 == 0LL) { phc = 3ULL; }
      span = span + n_sec * phc;
    }
    pj = pj + 1ULL;
  }
  return span;
}
/* 12b. Write one revolved band face descriptor with packed TopoName origin tag. */
u64 brep_prof_revolve_write_band_face(BrepProfFace *faces, u64 fid, u64 sf_id,
                                      u64 hbase, u64 lid, u64 sk) {
  BrepProfFace *fa = &faces[fid];
  fa->surf_id = sf_id; fa->first_he = hbase; fa->n_loops = 1ULL;
  fa->origin_tag = (BREP_PROF_TAG_WALL << 48ULL) | ((lid & 16777215ULL) << 24ULL) |
                   (sk & 16777215ULL);
  return BREP_OK;
}
/* 12c. Write 3 cyclic pole-triangle half-edges at hes[hbase..hbase+2] (packed 32-bit args). */
u64 brep_prof_revolve_write_band_tri(BrepProfHe *hes, u64 hbase, u64 v01,
                                     u64 v2_fid, u64 tw01, u64 tw2_fl) {
  u64 v0 = v01 >> 32ULL; u64 v1 = v01 & 4294967295ULL;
  u64 v2 = v2_fid >> 32ULL; u64 fid = v2_fid & 4294967295ULL;
  u64 tw0 = tw01 >> 32ULL; u64 tw1 = tw01 & 4294967295ULL;
  u64 tw2 = tw2_fl >> 32ULL;
  u64 fl0 = (tw2_fl >> 8ULL) & 15ULL; u64 fl1 = (tw2_fl >> 4ULL) & 15ULL;
  u64 fl2 = tw2_fl & 15ULL;
  BrepProfHe *h0 = &hes[hbase];
  h0->v0 = v0; h0->v1 = v1; h0->twin = tw0; h0->next = hbase + 1ULL;
  h0->prev = hbase + 2ULL; h0->face = fid; h0->loop = 0ULL; h0->flags = fl0;
  BrepProfHe *h1 = &hes[hbase + 1ULL];
  h1->v0 = v1; h1->v1 = v2; h1->twin = tw1; h1->next = hbase + 2ULL;
  h1->prev = hbase; h1->face = fid; h1->loop = 0ULL; h1->flags = fl1;
  BrepProfHe *h2 = &hes[hbase + 2ULL];
  h2->v0 = v2; h2->v1 = v0; h2->twin = tw2; h2->next = hbase;
  h2->prev = hbase + 1ULL; h2->face = fid; h2->loop = 0ULL; h2->flags = fl2;
  return BREP_OK;
}
/* 12d. Write 4 cyclic off-axis quad half-edges at hes[hbase..hbase+3] (packed exact args). */
u64 brep_prof_revolve_write_band_quad(BrepProfHe *hes, u64 hbase, u64 ab0,
                                      u64 ba1, u64 tw_br, u64 tw_tl_fid_fl) {
  u64 a0 = ab0 >> 32ULL; u64 b0 = ab0 & 4294967295ULL;
  u64 b1 = ba1 >> 32ULL; u64 a1 = ba1 & 4294967295ULL;
  u64 tw_bot = tw_br >> 32ULL; u64 tw_right = tw_br & 4294967295ULL;
  u64 tw_top = (tw_tl_fid_fl >> 42ULL) & 2097151ULL;
  u64 tw_left = (tw_tl_fid_fl >> 21ULL) & 2097151ULL;
  u64 fid = (tw_tl_fid_fl >> 1ULL) & 1048575ULL;
  u64 arc_fl = tw_tl_fid_fl & 1ULL;
  BrepProfHe *h0 = &hes[hbase];
  h0->v0 = a0; h0->v1 = b0; h0->twin = tw_bot; h0->next = hbase + 1ULL;
  h0->prev = hbase + 3ULL; h0->face = fid; h0->loop = 0ULL; h0->flags = BREP_PROF_HE_SEAM;
  BrepProfHe *h1 = &hes[hbase + 1ULL];
  h1->v0 = b0; h1->v1 = b1; h1->twin = tw_right; h1->next = hbase + 2ULL;
  h1->prev = hbase; h1->face = fid; h1->loop = 0ULL; h1->flags = arc_fl;
  BrepProfHe *h2 = &hes[hbase + 2ULL];
  h2->v0 = b1; h2->v1 = a1; h2->twin = tw_top; h2->next = hbase + 3ULL;
  h2->prev = hbase + 1ULL; h2->face = fid; h2->loop = 0ULL; h2->flags = BREP_PROF_HE_SEAM;
  BrepProfHe *h3 = &hes[hbase + 3ULL];
  h3->v0 = a1; h3->v1 = a0; h3->twin = tw_left; h3->next = hbase;
  h3->prev = hbase + 2ULL; h3->face = fid; h3->loop = 0ULL; h3->flags = arc_fl;
  return BREP_OK;
}
/* 12e. Emit n_sec band faces & quad/pole-triangle HEs for one active segment (l, j). */
u64 brep_prof_revolve_emit_band_seg(const BrepProfInput *inp, const BrepProfRevolveParams *rev,
                                    const BrepProfOutBufs *bufs, u64 lj_pack,
                                    u64 sf_v_pack, u64 h_pack) {
  const BrepProfLoop *loops = inp->loops;
  const BrepProfSeg *segs = inp->segs; u64 m = inp->n_segs;
  BrepProfFace *faces = bufs->faces; BrepProfHe *hes = bufs->hes;
  u64 f360 = rev->full_360;
  u64 n_sec = 4ULL; u64 cap_cnt = 0ULL;
  if (f360 == 0ULL) {
    n_sec = rev->q_quads;
    if (rev->t_num > 0LL) { n_sec = n_sec + 1ULL; }
    cap_cnt = 2ULL;
  }
  u64 l = lj_pack >> 32ULL; u64 j = lj_pack & 4294967295ULL;
  u64 surf_cur = sf_v_pack >> 38ULL;
  u64 v_cur = (sf_v_pack >> 19ULL) & 524287ULL;
  u64 v_next = sf_v_pack & 524287ULL;
  u64 h_cur = h_pack >> 42ULL;
  u64 h_prev_seg = (h_pack >> 21ULL) & 2097151ULL;
  u64 h_next_seg = h_pack & 2097151ULL;
  u64 face_cur = cap_cnt + (surf_cur - cap_cnt) * n_sec;
  u64 st = loops[l].seg_start; u64 cnt = loops[l].seg_count;
  u64 lid = loops[l].loop_id & 16777215ULL;
  u64 s = st + j;
  u64 j_prev = cnt - 1ULL; if (j > 0ULL) { j_prev = j - 1ULL; }
  u64 j_next = j + 1ULL; if (j_next == cnt) { j_next = 0ULL; }
  u64 s_prev = st + j_prev; u64 s_next = st + j_next;
  i64 r0 = segs[s].x0; i64 r1 = segs[s].x1;
  u64 arc_fl = 0ULL; if (segs[s].kind != 0ULL) { arc_fl = BREP_PROF_HE_ARC; }
  u64 hc = 4ULL; if (r0 == 0LL) { hc = 3ULL; } else if (r1 == 0LL) { hc = 3ULL; }
  u64 roff = 1ULL; if (r0 == 0LL) { roff = 0ULL; }
  u64 hc_prev = 4ULL; u64 prev_top_off = 2ULL;
  if (segs[s_prev].x0 == 0LL) { hc_prev = 3ULL; prev_top_off = 1ULL; }
  u64 hc_next = 4ULL; if (segs[s_next].x1 == 0LL) { hc_next = 3ULL; }
  u64 k = 0ULL;
  while (k < n_sec) {
    u64 k_next = k + 1ULL;
    if (f360 == 1ULL) { if (k_next == n_sec) { k_next = 0ULL; } }
    u64 a0 = v_cur + k; u64 b0 = v_cur + k_next;
    if (r0 == 0LL) { a0 = v_cur; b0 = v_cur; }
    u64 a1 = v_next + k; u64 b1 = v_next + k_next;
    if (r1 == 0LL) { a1 = v_next; b1 = v_next; }
    u64 hbase = h_cur + k * hc; u64 fid = face_cur + k;
    brep_prof_revolve_write_band_face(faces, fid, surf_cur, hbase, lid, s * 4ULL + k);
    u64 tw_right = m + s;
    if (f360 == 1ULL) { tw_right = h_cur + k_next * hc + (hc - 1ULL); }
    else if (k + 1ULL < n_sec) { tw_right = h_cur + (k + 1ULL) * hc + (hc - 1ULL); }
    u64 tw_left = s;
    if (f360 == 1ULL) {
      u64 k_prev = n_sec - 1ULL; if (k > 0ULL) { k_prev = k - 1ULL; }
      tw_left = h_cur + k_prev * hc + roff;
    } else if (k > 0ULL) { tw_left = h_cur + (k - 1ULL) * hc + roff; }
    if (r0 == 0LL) {
      u64 tw_top = h_next_seg + k * hc_next; u64 fp = arc_fl + BREP_PROF_HE_POLE;
      brep_prof_revolve_write_band_tri(hes, hbase, (a0 << 32ULL) | b1, (a1 << 32ULL) | fid,
        (tw_right << 32ULL) | tw_top,
        (tw_left << 32ULL) | (fp << 8ULL) | (BREP_PROF_HE_SEAM << 4ULL) | fp);
    } else if (r1 == 0LL) {
      u64 tw_bot = h_prev_seg + k * hc_prev + prev_top_off; u64 fp = arc_fl + BREP_PROF_HE_POLE;
      brep_prof_revolve_write_band_tri(hes, hbase, (a0 << 32ULL) | b0, (a1 << 32ULL) | fid,
        (tw_bot << 32ULL) | tw_right,
        (tw_left << 32ULL) | (BREP_PROF_HE_SEAM << 8ULL) | (fp << 4ULL) | fp);
    } else {
      u64 tw_bot = h_prev_seg + k * hc_prev + prev_top_off; u64 tw_top = h_next_seg + k * hc_next;
      brep_prof_revolve_write_band_quad(hes, hbase, (a0 << 32ULL) | b0, (b1 << 32ULL) | a1,
        (tw_bot << 32ULL) | tw_right,
        (tw_top << 42ULL) | (tw_left << 21ULL) | (fid << 1ULL) | arc_fl);
    }
    k = k + 1ULL;
  }
  return BREP_OK;
}
/* 12. Emit revolved analytic band surfs, faces, & watertight quad/pole-triangle HEs. */
u64 brep_prof_revolve_emit_bands(const BrepProfInput *inp, const BrepProfRevolveParams *rev,
                                 const BrepProfOutBufs *bufs) {
  const BrepProfLoop *loops = inp->loops; u64 n_loops = inp->n_loops;
  const BrepProfSeg *segs = inp->segs; u64 m = inp->n_segs;
  BrepProfSurf *surfs = bufs->surfs;
  u64 f360 = rev->full_360;
  u64 n_sec = 4ULL; u64 n_st = 4ULL; u64 surf_cur = 0ULL; u64 h_cur = 0ULL;
  if (f360 == 0ULL) {
    n_sec = rev->q_quads;
    if (rev->t_num > 0LL) { n_sec = n_sec + 1ULL; }
    n_st = n_sec + 1ULL; surf_cur = 2ULL; h_cur = 2ULL * m;
  }
  u64 v_cur = 0ULL; u64 l = 0ULL;
  while (l < n_loops) {
    u64 st = loops[l].seg_start; u64 cnt = loops[l].seg_count;
    u64 loop_v_base = v_cur; u64 loop_h_base = h_cur;
    u64 loop_h_end = loop_h_base + brep_prof_revolve_loop_he_span(segs, st, cnt, n_sec);
    u64 j = 0ULL;
    while (j < cnt) {
      u64 s = st + j;
      u64 j_prev = cnt - 1ULL; if (j > 0ULL) { j_prev = j - 1ULL; }
      u64 s_prev = st + j_prev;
      i64 r0 = segs[s].x0; i64 r1 = segs[s].x1;
      u64 v_stride = n_st; if (r0 == 0LL) { v_stride = 1ULL; }
      u64 v_next = v_cur + v_stride; if (j + 1ULL == cnt) { v_next = loop_v_base; }
      if (((u64)r0 | (u64)r1) != 0ULL) {
        brep_prof_revolve_classify_seg(&segs[s], &surfs[surf_cur]);
        u64 hc = 4ULL; if (r0 == 0LL) { hc = 3ULL; } else if (r1 == 0LL) { hc = 3ULL; }
        u64 hc_prev = 4ULL; if (segs[s_prev].x0 == 0LL) { hc_prev = 3ULL; }
        u64 h_prev_seg = 0ULL;
        if (r0 != 0LL) {
          if (j > 0ULL) { h_prev_seg = h_cur - n_sec * hc_prev; }
          else { h_prev_seg = loop_h_end - n_sec * hc_prev; }
        }
        u64 h_next_seg = loop_h_base;
        if (j + 1ULL < cnt) { h_next_seg = h_cur + n_sec * hc; }
        brep_prof_revolve_emit_band_seg(inp, rev, bufs, (l << 32ULL) | j,
          (surf_cur << 38ULL) | (v_cur << 19ULL) | v_next,
          (h_cur << 42ULL) | (h_prev_seg << 21ULL) | h_next_seg);
        surf_cur = surf_cur + 1ULL;
        h_cur = h_cur + n_sec * hc;
      }
      v_cur = v_cur + v_stride;
      j = j + 1ULL;
    }
    l = l + 1ULL;
  }
  return BREP_OK;
}
/* 13. Total capacity-checked 360-deg & partial Cayley lathe/revolve producer. */
u64 brep_prof_produce_revolve(const BrepProfInput *inp, const BrepProfRevolveParams *rev,
                              const BrepProfOutBufs *bufs,
                              BrepProfCounts *counts) {
  if (brep_prof_revolve_measure(inp, rev, counts) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (bufs->verts_cap < counts->n_verts) return BREP_ERR_CAPACITY;
  if (bufs->surfs_cap < counts->n_surfs) return BREP_ERR_CAPACITY;
  if (bufs->faces_cap < counts->n_faces) return BREP_ERR_CAPACITY;
  if (bufs->hes_cap < counts->n_hes) return BREP_ERR_CAPACITY;
  brep_prof_revolve_emit_verts(inp, rev, bufs->verts);
  brep_prof_revolve_emit_caps(inp, rev, bufs);
  brep_prof_revolve_emit_bands(inp, rev, bufs);
  return BREP_OK;
}
/* 14. Self-check half-edge watertightness verifier (twin involution, next/prev, v0/v1, face). */
u64 brep_prof_check_shell_watertight(const BrepProfHe *hes, u64 n_hes, u64 n_verts, u64 n_faces) {
  if (n_hes == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_hes > BREP_PROF_MAX_HES) return BREP_ERR_CERT_FAIL;
  if ((n_hes & 1ULL) != 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_verts == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_faces == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_hes) {
    u64 v0 = hes[i].v0;
    u64 v1 = hes[i].v1;
    u64 tw = hes[i].twin;
    u64 nx = hes[i].next;
    u64 pv = hes[i].prev;
    u64 fa = hes[i].face;
    if (v0 >= n_verts) return BREP_ERR_CERT_FAIL;
    if (v1 >= n_verts) return BREP_ERR_CERT_FAIL;
    if (v0 == v1) return BREP_ERR_CERT_FAIL;
    if (fa >= n_faces) return BREP_ERR_CERT_FAIL;
    if (tw >= n_hes) return BREP_ERR_CERT_FAIL;
    if (tw == i) return BREP_ERR_CERT_FAIL;
    if (nx >= n_hes) return BREP_ERR_CERT_FAIL;
    if (nx == i) return BREP_ERR_CERT_FAIL;
    if (pv >= n_hes) return BREP_ERR_CERT_FAIL;
    if (pv == i) return BREP_ERR_CERT_FAIL;
    u64 tw_tw = hes[tw].twin;
    u64 tw_v0 = hes[tw].v0;
    u64 tw_v1 = hes[tw].v1;
    u64 nx_pv = hes[nx].prev;
    u64 pv_nx = hes[pv].next;
    u64 nx_v0 = hes[nx].v0;
    u64 nx_fa = hes[nx].face;
    if (tw_tw != i) return BREP_ERR_CERT_FAIL;
    if (tw_v0 != v1) return BREP_ERR_CERT_FAIL;
    if (tw_v1 != v0) return BREP_ERR_CERT_FAIL;
    if (nx_pv != i) return BREP_ERR_CERT_FAIL;
    if (pv_nx != i) return BREP_ERR_CERT_FAIL;
    if (nx_v0 != v1) return BREP_ERR_CERT_FAIL;
    if (nx_fa != fa) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}
"
/-- Closed, acyclic, zero-extern, pure-GPR Phase 6 Wave P6-2 2D-to-3D Extrude & Revolve module -/
def brepProfileProdMod : Module :=
  { fns := brepProfileProd_fns, externs := [], exits := [] }
end

end LeanQbe.T.Examples.BRep.Src.ProfileProd

namespace LeanQbe.T.Examples.BRep.Ref

open LeanQbe.T.Examples.Flint.Ref

/-! ## 1. Exact Constants, Overflow Bounds, & Surface / Segment Tags -/
@[expose] public def profMaxSegs : Nat := 65536
@[expose] public def profCoordBound : Int := 262144
@[expose] public def profCayleyDenBound : Int := 16384
@[expose] public def profSegLine : Nat := 0
@[expose] public def profSegArcCcw : Nat := 1
@[expose] public def profSegArcCw : Nat := 2
@[expose] public def profSurfPlane : Nat := 1
@[expose] public def profSurfCylinder : Nat := 2
@[expose] public def profSurfCone : Nat := 3
@[expose] public def profSurfSphere : Nat := 4
@[expose] public def profSurfTorus : Nat := 5
@[expose] public def profTagCap0 : Nat := 0
@[expose] public def profTagCap1 : Nat := 1
@[expose] public def profTagWall : Nat := 2
@[expose] public def profHeFlagArc : Nat := 1
@[expose] public def profHeFlagSeam : Nat := 2
@[expose] public def profHeFlagPole : Nat := 4

/-! ## 2. Exact LP64 Record Models -/
/-- Pure model of 64-byte `BrepProfSeg` (8 × 64-bit words, stride 64). -/
public structure ProfSegModel where
  kind     : Nat
  x0       : Int
  y0       : Int
  x1       : Int
  y1       : Int
  cx       : Int
  cy       : Int
  entityId : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 32-byte `BrepProfLoop` (4 × 64-bit words, stride 32). -/
public structure ProfLoopModel where
  segStart : Nat
  segCount : Nat
  isHole   : Nat
  loopId   : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 32-byte homogeneous exact 3D vertex `BrepProfVert3` (`(x/w, y/w, z/w)`). -/
public structure ProfVert3Model where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 64-byte analytic carrier surface descriptor `BrepProfSurf`. -/
public structure ProfSurfModel where
  kind   : Nat
  p0     : Int
  p1     : Int
  p2     : Int
  p3     : Int
  orient : Int
  tag0   : Nat
  tag1   : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 32-byte `BrepProfFace` (4 × 64-bit words, stride 32). -/
public structure ProfFaceModel where
  surfId    : Nat
  firstHe   : Nat
  nLoops    : Nat
  originTag : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 64-byte watertight half-edge `BrepProfHe` (8 × 64-bit words, stride 64). -/
public structure ProfHeModel where
  v0    : Nat
  v1    : Nat
  twin  : Nat
  next  : Nat
  prev  : Nat
  face  : Nat
  loop  : Nat
  flags : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 64-byte `BrepProfCounts` summary & Euler–Poincaré record. -/
public structure ProfCountsModel where
  nVerts : Nat
  nSurfs : Nat
  nFaces : Nat
  nHes   : Nat
  nRings : Nat
  euler  : Int
  nEdges : Nat
  pad    : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 32-byte `BrepProfExtrudeParams`. -/
public structure ProfExtrudeParamsModel where
  z0     : Int
  z1     : Int
  botTag : Nat
  topTag : Nat
  deriving DecidableEq, Repr, Inhabited
/-- Pure model of 64-byte `BrepProfRevolveParams`. -/
public structure ProfRevolveParamsModel where
  full360 : Nat
  qQuads  : Nat
  tNum    : Int
  tDen    : Int
  cap0Tag : Nat
  cap1Tag : Nat
  pad0    : Nat
  pad1    : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## 3. Exact 2D Multi-Loop Validation Predicates -/
@[expose] public def profCoordOk (v : Int) : Prop := -profCoordBound ≤ v ∧ v ≤ profCoordBound
@[expose] public def profSqDist2D (x y cx cy : Int) : Int :=
  (x - cx) * (x - cx) + (y - cy) * (y - cy)
@[expose] public def ProfSegWf (isRev : Nat) (s : ProfSegModel) : Prop := s.kind ≤ 2 ∧
  profCoordOk s.x0 ∧ profCoordOk s.y0 ∧
  profCoordOk s.x1 ∧ profCoordOk s.y1 ∧
  profCoordOk s.cx ∧ profCoordOk s.cy ∧
  (s.x0 ≠ s.x1 ∨ s.y0 ≠ s.y1) ∧
  (isRev = 1 → 0 ≤ s.x0 ∧ 0 ≤ s.x1 ∧ (s.kind ≠ 0 → 0 ≤ s.cx ∧ (0 < s.x0 ∨ 0 < s.x1))) ∧
  (s.kind ≠ 0 →
    0 < profSqDist2D s.x0 s.y0 s.cx s.cy ∧
    profSqDist2D s.x0 s.y0 s.cx s.cy = profSqDist2D s.x1 s.y1 s.cx s.cy)
@[expose] public def profLoopArea2Prefix (segs : List ProfSegModel) (start : Nat) : Nat → Int
  | 0 => 0
  | k + 1 =>
      let s := segs.getD (start + k) default
      profLoopArea2Prefix segs start k + (s.x0 * s.y1 - s.x1 * s.y0)
@[expose] public def profLoopArea2 (segs : List ProfSegModel) (start count : Nat) : Int :=
  profLoopArea2Prefix segs start count
/-- Whether any segment in `[start, start + k)` is a circular arc (`kind ≠ 0`). -/
@[expose] public def profLoopHasArcPrefix (segs : List ProfSegModel) (start : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
      profLoopHasArcPrefix segs start k || ((segs.getD (start + k) default).kind != 0)
@[expose] public def profLoopHasArc (segs : List ProfSegModel) (start count : Nat) : Bool :=
  profLoopHasArcPrefix segs start count
/-- Whether any segment in `[start, start + k)` starts at strictly positive radius `x0 > 0`. -/
@[expose] public def profLoopHasPosRPrefix (segs : List ProfSegModel) (start : Nat) : Nat → Bool
  | 0 => false
  | k + 1 =>
      profLoopHasPosRPrefix segs start k || decide (0 < (segs.getD (start + k) default).x0)
@[expose] public def profLoopHasPosR (segs : List ProfSegModel) (start count : Nat) : Bool :=
  profLoopHasPosRPrefix segs start count
@[expose] public def profLoopNextIdx (start count j : Nat) : Nat :=
  start + (if j + 1 = count then 0 else j + 1)
@[expose] public def profLoopPrevIdx (start count j : Nat) : Nat :=
  start + (if j = 0 then count - 1 else j - 1)
/-- Exact closed 2D loop well-formedness inside `segs`. -/
@[expose] public def ProfLoopWf (isRev : Nat) (segs : List ProfSegModel) (lp : ProfLoopModel) :
    Prop :=
  isRev ≤ 1 ∧
  segs.length ≤ profMaxSegs ∧
  lp.isHole ≤ 1 ∧
  2 ≤ lp.segCount ∧
  lp.segStart ≤ segs.length ∧
  lp.segCount ≤ segs.length - lp.segStart ∧
  (∀ j, j < lp.segCount →
    let s := segs.getD (lp.segStart + j) default
    let sn := segs.getD (profLoopNextIdx lp.segStart lp.segCount j) default
    ProfSegWf isRev s ∧ s.x1 = sn.x0 ∧ s.y1 = sn.y0) ∧
  (profLoopHasArc segs lp.segStart lp.segCount = false →
    3 ≤ lp.segCount ∧
    (lp.isHole = 0 → 0 < profLoopArea2 segs lp.segStart lp.segCount) ∧
    (lp.isHole = 1 → profLoopArea2 segs lp.segStart lp.segCount < 0)) ∧
  (isRev = 1 → profLoopHasPosR segs lp.segStart lp.segCount = true)
@[expose] public def profLoopsPartition : List ProfLoopModel → Nat → Nat → Prop
  | [], cursor, total => cursor = total
  | lp :: rest, cursor, total =>
      lp.segStart = cursor ∧ profLoopsPartition rest (cursor + lp.segCount) total
@[expose] public def ProfInputWf (isRev : Nat) (loops : List ProfLoopModel) (segs :
    List ProfSegModel) : Prop :=
  isRev ≤ 1 ∧
  1 ≤ loops.length ∧ loops.length ≤ profMaxSegs ∧
  2 ≤ segs.length ∧ segs.length ≤ profMaxSegs ∧
  profLoopsPartition loops 0 segs.length ∧
  ∀ l (hl : l < loops.length),
    let lp := loops[l]'hl
    (l = 0 → lp.isHole = 0) ∧
    (0 < l → lp.isHole = 1) ∧
    ProfLoopWf isRev segs lp
@[expose] public def ProfExtrudeParamsWf (ext : ProfExtrudeParamsModel) : Prop :=
  profCoordOk ext.z0 ∧ profCoordOk ext.z1 ∧ ext.z0 < ext.z1
/-- Revolve parameter well-formedness (`full360 = 1` or Cayley partial angle in `(0°, 360°)`). -/
@[expose] public def ProfRevolveParamsWf (rev : ProfRevolveParamsModel) : Prop := rev.full360 ≤ 1 ∧
  (rev.full360 = 0 →
    rev.qQuads ≤ 3 ∧
    1 ≤ rev.tDen ∧ rev.tDen ≤ profCayleyDenBound ∧
    0 ≤ rev.tNum ∧ rev.tNum < rev.tDen ∧
    (0 < rev.qQuads ∨ 0 < rev.tNum))

/-! ## 4. Exact Half-Edge Shell Watertightness Predicate -/
/-- Full combinatorial 2-manifold watertightness predicate verified both by construction -/
@[expose] public def ProfShellWatertight (nVerts nFaces : Nat) (hes : List ProfHeModel) : Prop :=
  0 < hes.length ∧ hes.length ≤ 32 * profMaxSegs ∧ hes.length % 2 = 0 ∧
  0 < nVerts ∧ 0 < nFaces ∧
  ∀ (i : Nat) (hi : i < hes.length),
    let e := hes[i]'hi
    e.v0 < nVerts ∧ e.v1 < nVerts ∧ e.v0 ≠ e.v1 ∧ e.face < nFaces ∧
    e.twin < hes.length ∧ e.twin ≠ i ∧
    e.next < hes.length ∧ e.next ≠ i ∧
    e.prev < hes.length ∧ e.prev ≠ i ∧
    (hes.getD e.twin default).twin = i ∧
    (hes.getD e.twin default).v0 = e.v1 ∧
    (hes.getD e.twin default).v1 = e.v0 ∧
    (hes.getD e.next default).prev = i ∧
    (hes.getD e.prev default).next = i ∧
    (hes.getD e.next default).v0 = e.v1 ∧
    (hes.getD e.next default).face = e.face

/-! ## 5. Exact Linear Extrude Producer Model (Single & Multi-Loop With Holes) -/
@[expose] public def profPackOriginTag (kind loopId segIdx : Nat) : Nat :=
  kind * 2 ^ 48 + (loopId % 2 ^ 24) * 2 ^ 24 + (segIdx % 2 ^ 24)
@[expose] public def profExtrudeBotVert (z0 : Int) (s : ProfSegModel) : ProfVert3Model :=
  ⟨s.x0, s.y0, z0, 1⟩
@[expose] public def profExtrudeTopVert (z1 : Int) (s : ProfSegModel) : ProfVert3Model :=
  ⟨s.x0, s.y0, z1, 1⟩
@[expose] public def profExtrudeBotCapSurf (ext : ProfExtrudeParamsModel) : ProfSurfModel :=
  ⟨profSurfPlane, 0, 0, -1, ext.z0, 1, profTagCap0, ext.botTag⟩
@[expose] public def profExtrudeTopCapSurf (ext : ProfExtrudeParamsModel) : ProfSurfModel :=
  ⟨profSurfPlane, 0, 0, 1, -ext.z1, 1, profTagCap1, ext.topTag⟩
@[expose] public def profExtrudeSideSurf (z0 : Int) (s : ProfSegModel) : ProfSurfModel :=
  if s.kind = 0 then
    let dx := s.x1 - s.x0
    let dy := s.y1 - s.y0
    ⟨profSurfPlane, dy, -dx, 0, dx * s.y0 - dy * s.x0, 1, profTagWall, s.entityId⟩
  else
    let r2 := profSqDist2D s.x0 s.y0 s.cx s.cy
    ⟨profSurfCylinder, s.cx, s.cy, z0, r2,
      if s.kind = 1 then 1 else -1, profTagWall, s.entityId⟩
@[expose] public def profExtrudeSideFace (mTotal loopId s : Nat) : ProfFaceModel :=
  ⟨2 + s, 2 * mTotal + 4 * s, 1, profPackOriginTag profTagWall loopId s⟩
@[expose] public def profExtrudeBotCapHe (mTotal loopIdx s sPrev sNext : Nat) (isArc : Nat) :
    ProfHeModel :=
  ⟨sNext, s, 2 * mTotal + 4 * s, sPrev, sNext, 0, loopIdx, isArc⟩
@[expose] public def profExtrudeTopCapHe (mTotal loopIdx s sPrev sNext : Nat) (isArc : Nat) :
    ProfHeModel :=
  ⟨mTotal + s, mTotal + sNext, 2 * mTotal + 4 * s + 2,
    mTotal + sNext, mTotal + sPrev, 1, loopIdx, isArc⟩
@[expose] public def profExtrudeSideQuadHes (mTotal s sPrev sNext : Nat) (isArc : Nat) :
    List ProfHeModel :=
  let base := 2 * mTotal + 4 * s
  let f := 2 + s
  [ ⟨s, sNext, s, base + 1, base + 3, f, 0, isArc⟩
  , ⟨sNext, mTotal + sNext, 2 * mTotal + 4 * sNext + 3, base + 2, base, f, 0, 0⟩
  , ⟨mTotal + sNext, mTotal + s, mTotal + s, base + 3, base + 1, f, 0, isArc⟩
  , ⟨mTotal + s, s, 2 * mTotal + 4 * sPrev + 1, base, base + 2, f, 0, 0⟩ ]
@[expose] public def profExtrudeLoopBotHes (segs : List ProfSegModel) (lp : ProfLoopModel)
    (mTotal loopIdx : Nat) : List ProfHeModel :=
  (List.range lp.segCount).map fun j =>
    let s := lp.segStart + j
    let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
    let sNext := profLoopNextIdx lp.segStart lp.segCount j
    let isArc := if (segs.getD s default).kind = 0 then 0 else profHeFlagArc
    profExtrudeBotCapHe mTotal loopIdx s sPrev sNext isArc
@[expose] public def profExtrudeLoopTopHes (segs : List ProfSegModel) (lp : ProfLoopModel)
    (mTotal loopIdx : Nat) : List ProfHeModel :=
  (List.range lp.segCount).map fun j =>
    let s := lp.segStart + j
    let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
    let sNext := profLoopNextIdx lp.segStart lp.segCount j
    let isArc := if (segs.getD s default).kind = 0 then 0 else profHeFlagArc
    profExtrudeTopCapHe mTotal loopIdx s sPrev sNext isArc
@[expose] public def profExtrudeLoopSideHes (segs : List ProfSegModel) (lp : ProfLoopModel)
    (mTotal : Nat) : List ProfHeModel :=
  (List.range lp.segCount).flatMap fun j =>
    let s := lp.segStart + j
    let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
    let sNext := profLoopNextIdx lp.segStart lp.segCount j
    let isArc := if (segs.getD s default).kind = 0 then 0 else profHeFlagArc
    profExtrudeSideQuadHes mTotal s sPrev sNext isArc
@[expose] public def profExtrudeLoopSideFaces (lp : ProfLoopModel) (mTotal : Nat) :
    List ProfFaceModel :=
  (List.range lp.segCount).map fun j =>
    profExtrudeSideFace mTotal lp.loopId (lp.segStart + j)
/-- Full extruded vertex list (`2 * M` vertices: `M` bottom + `M` top). -/
@[expose] public def profExtrudeVerts (segs : List ProfSegModel) (ext : ProfExtrudeParamsModel) :
    List ProfVert3Model :=
  segs.map (profExtrudeBotVert ext.z0) ++ segs.map (profExtrudeTopVert ext.z1)
/-- Full extruded analytic surface list (`2 + M` surfaces). -/
@[expose] public def profExtrudeSurfs (segs : List ProfSegModel) (ext : ProfExtrudeParamsModel) :
    List ProfSurfModel :=
  [profExtrudeBotCapSurf ext, profExtrudeTopCapSurf ext] ++
    segs.map (profExtrudeSideSurf ext.z0)
@[expose] public def profExtrudeFaces (loops : List ProfLoopModel) (mTotal : Nat) :
    List ProfFaceModel :=
  [ ⟨0, 0, loops.length, profPackOriginTag profTagCap0 0 0⟩
  , ⟨1, mTotal, loops.length, profPackOriginTag profTagCap1 0 0⟩ ] ++
  loops.flatMap (fun lp => profExtrudeLoopSideFaces lp mTotal)
@[expose] public def profExtrudeHes (loops : List ProfLoopModel) (segs : List ProfSegModel) :
    List ProfHeModel :=
  let mTotal := segs.length
  let bot := (List.range loops.length).flatMap fun l =>
    profExtrudeLoopBotHes segs (loops.getD l default) mTotal l
  let top := (List.range loops.length).flatMap fun l =>
    profExtrudeLoopTopHes segs (loops.getD l default) mTotal l
  let side := loops.flatMap fun lp => profExtrudeLoopSideHes segs lp mTotal
  bot ++ top ++ side
@[expose] public def profExtrudeCounts (nLoops mTotal : Nat) : ProfCountsModel :=
  let nHoles := nLoops - 1
  { nVerts := 2 * mTotal
    nSurfs := 2 + mTotal
    nFaces := 2 + mTotal
    nHes   := 6 * mTotal
    nRings := 2 * nHoles
    euler  := (2 : Int) - 2 * (nHoles : Int)
    nEdges := 3 * mTotal
    pad    := 0 }

/-! ## 6. Exact `360°` & Partial Cayley Lathe/Revolve Producer Model -/
@[expose] public def profRevNumSectors (rev : ProfRevolveParamsModel) : Nat :=
  if rev.full360 = 1 then 4
  else rev.qQuads + (if 0 < rev.tNum then 1 else 0)
@[expose] public def profRevNumStations (rev : ProfRevolveParamsModel) : Nat :=
  if rev.full360 = 1 then 4 else profRevNumSectors rev + 1
@[expose] public def profRevEndTrig (rev : ProfRevolveParamsModel) : Int × Int × Int :=
  let cn := rev.tDen * rev.tDen - rev.tNum * rev.tNum
  let sn := 2 * rev.tNum * rev.tDen
  let dn := rev.tDen * rev.tDen + rev.tNum * rev.tNum
  match rev.qQuads with
  | 0 => (cn, sn, dn)
  | 1 => (-sn, cn, dn)
  | 2 => (-cn, -sn, dn)
  | _ => (sn, -cn, dn)
@[expose] public def profRevStationVert (rev : ProfRevolveParamsModel) (k : Nat) (r z : Int) :
    ProfVert3Model :=
  if r = 0 then
    ⟨0, 0, z, 1⟩
  else if rev.full360 = 1 ∨ k ≤ rev.qQuads then
    match k with
    | 0 => ⟨r, 0, z, 1⟩
    | 1 => ⟨0, r, z, 1⟩
    | 2 => ⟨-r, 0, z, 1⟩
    | _ => ⟨0, -r, z, 1⟩
  else
    let (rc, rs, dn) := profRevEndTrig rev
    ⟨r * rc, r * rs, z * dn, dn⟩
@[expose] public def profRevSegHeCnt (s : ProfSegModel) : Nat :=
  if s.x0 = 0 ∧ s.x1 = 0 then 0
  else if s.x0 = 0 ∨ s.x1 = 0 then 3
  else 4
@[expose] public def profRevSegActive (s : ProfSegModel) : Nat :=
  if s.x0 = 0 ∧ s.x1 = 0 then 0 else 1
@[expose] public def profRevVertStride (nSt : Nat) (s : ProfSegModel) : Nat :=
  if s.x0 = 0 then 1 else nSt
@[expose] public def profRevClassifySeg (s : ProfSegModel) : ProfSurfModel :=
  if s.kind = 0 then
    if s.y0 = s.y1 then
      let nz : Int := if s.x1 < s.x0 then 1 else -1
      ⟨profSurfPlane, 0, 0, nz, -(nz * s.y0), 1, profTagWall, s.entityId⟩
    else if s.x0 = s.x1 then
      let ori : Int := if s.y0 < s.y1 then 1 else -1
      ⟨profSurfCylinder, 0, 0, s.y0, s.x0 * s.x0, ori, profTagWall, s.entityId⟩
    else
      let ori : Int := if s.y0 < s.y1 then 1 else -1
      ⟨profSurfCone, s.x0, s.y0, s.x1 - s.x0, s.y1 - s.y0, ori, profTagWall, s.entityId⟩
  else
    let r2 := profSqDist2D s.x0 s.y0 s.cx s.cy
    let ori : Int := if s.kind = 1 then 1 else -1
    if s.cx = 0 then
      ⟨profSurfSphere, s.cy, r2, 0, 0, ori, profTagWall, s.entityId⟩
    else
      ⟨profSurfTorus, s.cx, s.cy, r2, 0, ori, profTagWall, s.entityId⟩
@[expose] public def profRevStartCapSurf (rev : ProfRevolveParamsModel) : ProfSurfModel :=
  ⟨profSurfPlane, 0, -1, 0, 0, 1, profTagCap0, rev.cap0Tag⟩
@[expose] public def profRevEndCapSurf (rev : ProfRevolveParamsModel) : ProfSurfModel :=
  let (rc, rs, _) :=
    if 0 < rev.tNum then profRevEndTrig rev
    else
      match rev.qQuads with
      | 1 => (0, 1, 1)
      | 2 => (-1, 0, 1)
      | _ => (0, -1, 1)
  ⟨profSurfPlane, -rs, rc, 0, 0, 1, profTagCap1, rev.cap1Tag⟩
@[expose] public def profRevVertPrefix (nSt : Nat) (segs : List ProfSegModel) : Nat → Nat
  | 0 => 0
  | k + 1 => profRevVertPrefix nSt segs k + profRevVertStride nSt (segs.getD k default)
@[expose] public def profRevActivePrefix (segs : List ProfSegModel) : Nat → Nat
  | 0 => 0
  | k + 1 => profRevActivePrefix segs k + profRevSegActive (segs.getD k default)
@[expose] public def profRevHePrefix (nSec : Nat) (segs : List ProfSegModel) : Nat → Nat
  | 0 => 0
  | k + 1 => profRevHePrefix nSec segs k + nSec * profRevSegHeCnt (segs.getD k default)
@[expose] public def profRevCounts (nLoops : Nat) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) : ProfCountsModel :=
  let nSec := profRevNumSectors rev
  let nSt := profRevNumStations rev
  let capCnt := if rev.full360 = 1 then 0 else 2
  let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
  let nVerts := profRevVertPrefix nSt segs segs.length
  let nAct := profRevActivePrefix segs segs.length
  let nSurfs := capCnt + nAct
  let nFaces := capCnt + nSec * nAct
  let nHes := capHes + profRevHePrefix nSec segs segs.length
  let nEdges := nHes / 2
  let nRings := if rev.full360 = 1 then 0 else 2 * (nLoops - 1)
  let euler : Int := (nVerts : Int) - (nEdges : Int) + (nFaces : Int) - (nRings : Int)
  { nVerts, nSurfs, nFaces, nHes, nRings, euler, nEdges, pad := 0 }
@[expose] public def profRevSegVerts (rev : ProfRevolveParamsModel) (s : ProfSegModel) :
    List ProfVert3Model :=
  if s.x0 = 0 then [⟨0, 0, s.y0, 1⟩]
  else (List.range (profRevNumStations rev)).map fun k => profRevStationVert rev k s.x0 s.y0
@[expose] public def profRevVerts (segs : List ProfSegModel) (rev : ProfRevolveParamsModel) :
    List ProfVert3Model :=
  segs.flatMap (profRevSegVerts rev)
/-- Vertex index of segment `s`'s start point at angular station `st`. -/
@[expose] public def profRevVertAt (nSt : Nat) (segs : List ProfSegModel) (s st : Nat) : Nat :=
  let base := profRevVertPrefix nSt segs s
  if (segs.getD s default).x0 = 0 then base else base + st
@[expose] public def profRevSegHeBase (rev : ProfRevolveParamsModel) (segs :
    List ProfSegModel) (s : Nat) : Nat :=
  let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
  capHes + profRevHePrefix (profRevNumSectors rev) segs s
/-- Start-cap (`θ = 0`) half-edge for segment `s` in loop `lp` (`loopIdx`). -/
@[expose] public def profRevStartCapHe (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (loopIdx s sPrev sNext : Nat) : ProfHeModel :=
  let nSt := profRevNumStations rev
  let seg := segs.getD s default
  let hc := profRevSegHeCnt seg
  let v0 := profRevVertAt nSt segs s 0
  let v1 := profRevVertAt nSt segs sNext 0
  let tw := if hc = 0 then segs.length + s else profRevSegHeBase rev segs s + (hc - 1)
  let isArc := if seg.kind = 0 then 0 else profHeFlagArc
  ⟨v0, v1, tw, sNext, sPrev, 0, loopIdx, isArc⟩
@[expose] public def profRevEndCapHe (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (loopIdx s sPrev sNext : Nat) : ProfHeModel :=
  let nSec := profRevNumSectors rev
  let nSt := profRevNumStations rev
  let mTotal := segs.length
  let seg := segs.getD s default
  let hc := profRevSegHeCnt seg
  let v0 := profRevVertAt nSt segs sNext nSec
  let v1 := profRevVertAt nSt segs s nSec
  let rOff := if seg.x0 = 0 then 0 else 1
  let tw := if hc = 0 then s else profRevSegHeBase rev segs s + (nSec - 1) * hc + rOff
  let isArc := if seg.kind = 0 then 0 else profHeFlagArc
  ⟨v0, v1, tw, mTotal + sPrev, mTotal + sNext, 1, loopIdx, isArc⟩
@[expose] public def profRevCapHes (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) : List ProfHeModel :=
  if rev.full360 = 1 then []
  else
    let startHes := (List.range loops.length).flatMap fun l =>
      let lp := loops.getD l default
      (List.range lp.segCount).map fun j =>
        let s := lp.segStart + j
        profRevStartCapHe rev segs l s
          (profLoopPrevIdx lp.segStart lp.segCount j)
          (profLoopNextIdx lp.segStart lp.segCount j)
    let endHes := (List.range loops.length).flatMap fun l =>
      let lp := loops.getD l default
      (List.range lp.segCount).map fun j =>
        let s := lp.segStart + j
        profRevEndCapHe rev segs l s
          (profLoopPrevIdx lp.segStart lp.segCount j)
          (profLoopNextIdx lp.segStart lp.segCount j)
    startHes ++ endHes
/-- Exact half-edges emitted for one active meridian segment `s` in angular sector `k` -/
@[expose] public def profRevBandSectorHes (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s sPrev sNext k faceId : Nat) : List ProfHeModel :=
  let nSec := profRevNumSectors rev
  let nSt := profRevNumStations rev
  let mTotal := segs.length
  let seg := segs.getD s default
  let hc := profRevSegHeCnt seg
  if hc = 0 then []
  else
    let hSeg := profRevSegHeBase rev segs s
    let hBase := hSeg + k * hc
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let a0 := profRevVertAt nSt segs s k
    let a1 := profRevVertAt nSt segs sNext k
    let b0 := profRevVertAt nSt segs s kNext
    let b1 := profRevVertAt nSt segs sNext kNext
    let rOff := if seg.x0 = 0 then 0 else 1
    let twRight :=
      if rev.full360 = 1 then hSeg + ((k + 1) % nSec) * hc + (hc - 1)
      else if k + 1 < nSec then hSeg + (k + 1) * hc + (hc - 1)
      else mTotal + s
    let twLeft :=
      if rev.full360 = 1 then hSeg + ((k + nSec - 1) % nSec) * hc + rOff
      else if 0 < k then hSeg + (k - 1) * hc + rOff
      else s
    let hcPrev := profRevSegHeCnt (segs.getD sPrev default)
    let prevTopOff := if (segs.getD sPrev default).x0 = 0 then 1 else 2
    let twBot := profRevSegHeBase rev segs sPrev + k * hcPrev + prevTopOff
    let hcNext := profRevSegHeCnt (segs.getD sNext default)
    let twTop := profRevSegHeBase rev segs sNext + k * hcNext
    let arcFl := if seg.kind = 0 then 0 else profHeFlagArc
    if seg.x0 ≠ 0 ∧ seg.x1 ≠ 0 then
      -- Case A: off-axis quad (a0 -> b0 -> b1 -> a1)
      [ ⟨a0, b0, twBot, hBase + 1, hBase + 3, faceId, 0, profHeFlagSeam⟩
      , ⟨b0, b1, twRight, hBase + 2, hBase, faceId, 0, arcFl⟩
      , ⟨b1, a1, twTop, hBase + 3, hBase + 1, faceId, 0, profHeFlagSeam⟩
      , ⟨a1, a0, twLeft, hBase, hBase + 2, faceId, 0, arcFl⟩ ]
    else if seg.x0 = 0 then
      -- Case B: start-pole triangle (a0=b0=pole -> b1 -> a1)
      [ ⟨a0, b1, twRight, hBase + 1, hBase + 2, faceId, 0, arcFl + profHeFlagPole⟩
      , ⟨b1, a1, twTop, hBase + 2, hBase, faceId, 0, profHeFlagSeam⟩
      , ⟨a1, a0, twLeft, hBase, hBase + 1, faceId, 0, arcFl + profHeFlagPole⟩ ]
    else
      -- Case C: end-pole triangle (a0 -> b0 -> a1=b1=pole)
      [ ⟨a0, b0, twBot, hBase + 1, hBase + 2, faceId, 0, profHeFlagSeam⟩
      , ⟨b0, a1, twRight, hBase + 2, hBase, faceId, 0, arcFl + profHeFlagPole⟩
      , ⟨a1, a0, twLeft, hBase, hBase + 1, faceId, 0, arcFl + profHeFlagPole⟩ ]
/-- Face index of active segment `s` in sector `k`. -/
@[expose] public def profRevBandFaceId (rev : ProfRevolveParamsModel) (segs : List ProfSegModel)
    (s k : Nat) : Nat :=
  let capCnt := if rev.full360 = 1 then 0 else 2
  capCnt + profRevActivePrefix segs s * profRevNumSectors rev + k
@[expose] public def profRevBandHes (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) : List ProfHeModel :=
  let nSec := profRevNumSectors rev
  loops.flatMap fun lp =>
    (List.range lp.segCount).flatMap fun j =>
      let s := lp.segStart + j
      let sPrev := profLoopPrevIdx lp.segStart lp.segCount j
      let sNext := profLoopNextIdx lp.segStart lp.segCount j
      (List.range nSec).flatMap fun k =>
        profRevBandSectorHes rev segs s sPrev sNext k (profRevBandFaceId rev segs s k)
@[expose] public def profRevHes (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) : List ProfHeModel :=
  profRevCapHes loops segs rev ++ profRevBandHes loops segs rev
@[expose] public def profRevSurfs (segs : List ProfSegModel) (rev : ProfRevolveParamsModel) :
    List ProfSurfModel :=
  let caps := if rev.full360 = 1 then [] else [profRevStartCapSurf rev, profRevEndCapSurf rev]
  let bands := segs.flatMap fun s =>
    if profRevSegActive s = 0 then [] else [profRevClassifySeg s]
  caps ++ bands
@[expose] public def profRevFaces (loops : List ProfLoopModel) (segs : List ProfSegModel)
    (rev : ProfRevolveParamsModel) : List ProfFaceModel :=
  let nSec := profRevNumSectors rev
  let capCnt := if rev.full360 = 1 then 0 else 2
  let caps :=
    if rev.full360 = 1 then []
    else
      [ ⟨0, 0, loops.length, profPackOriginTag profTagCap0 0 0⟩
      , ⟨1, segs.length, loops.length, profPackOriginTag profTagCap1 0 0⟩ ]
  let bands := loops.flatMap fun lp =>
    (List.range lp.segCount).flatMap fun j =>
      let s := lp.segStart + j
      let seg := segs.getD s default
      let hc := profRevSegHeCnt seg
      if hc = 0 then []
      else
        let sfId := capCnt + profRevActivePrefix segs s
        let hSeg := profRevSegHeBase rev segs s
        (List.range nSec).map fun k =>
          ⟨sfId, hSeg + k * hc, 1, profPackOriginTag profTagWall lp.loopId (s * 4 + k)⟩
  caps ++ bands

/-! ## 7. Exact `CReal³` (`Set3`) Denotations for Extrude, Revolve, & Analytic Surfaces -/
/-- Embed homogeneous exact integer vertex `(x, y, z, w)` (`w > 0`) into `Pt3 = CReal³`. -/
@[expose] public noncomputable def profVert3ToPt3 (v : ProfVert3Model) : Pt3 :=
  ( CReal.ofRat (v.x : Rat) / CReal.ofRat (v.w : Rat)
  , CReal.ofRat (v.y : Rat) / CReal.ofRat (v.w : Rat)
  , CReal.ofRat (v.z : Rat) / CReal.ofRat (v.w : Rat) )
@[expose] public def PointOnProfSurf (p : Pt3) (sf : ProfSurfModel) : Prop :=
  let x := p.1
  let y := p.2.1
  let z := p.2.2
  if sf.kind = profSurfPlane then
    CReal.ofRat (sf.p0 : Rat) * x + CReal.ofRat (sf.p1 : Rat) * y +
      CReal.ofRat (sf.p2 : Rat) * z + CReal.ofRat (sf.p3 : Rat) = (0 : CReal)
  else if sf.kind = profSurfCylinder then
    let dx := x - CReal.ofRat (sf.p0 : Rat)
    let dy := y - CReal.ofRat (sf.p1 : Rat)
    dx * dx + dy * dy = CReal.ofRat (sf.p3 : Rat)
  else if sf.kind = profSurfCone then
    let r0 := CReal.ofRat (sf.p0 : Rat)
    let z0 := CReal.ofRat (sf.p1 : Rat)
    let dr := CReal.ofRat (sf.p2 : Rat)
    let dz := CReal.ofRat (sf.p3 : Rat)
    let rhs := r0 * dz + (z - z0) * dr
    (x * x + y * y) * (dz * dz) = rhs * rhs
  else if sf.kind = profSurfSphere then
    let dz := z - CReal.ofRat (sf.p0 : Rat)
    x * x + y * y + dz * dz = CReal.ofRat (sf.p1 : Rat)
  else if sf.kind = profSurfTorus then
    let rMaj := CReal.ofRat (sf.p0 : Rat)
    let dz := z - CReal.ofRat (sf.p1 : Rat)
    let r2Min := CReal.ofRat (sf.p2 : Rat)
    let q := x * x + y * y + dz * dz + rMaj * rMaj - r2Min
    q * q = CReal.ofRat (4 : Rat) * (rMaj * rMaj) * (x * x + y * y)
  else False
@[expose] public def ExtrudeSet3 (InProfile2D : CReal → CReal → Prop) (z0 z1 : Int) : Set3 :=
  fun p =>
    InProfile2D p.1 p.2.1 ∧
    CReal.ofRat (z0 : Rat) ≤ p.2.2 ∧
    p.2.2 ≤ CReal.ofRat (z1 : Rat)
@[expose] public def RevolveSet3Full (InMeridian2D : CReal → CReal → Prop) : Set3 :=
  fun p =>
    ∃ rho : CReal, (0 : CReal) ≤ rho ∧
      p.1 * p.1 + p.2.1 * p.2.1 = rho * rho ∧
      InMeridian2D rho p.2.2
@[expose] public def RevolveSet3Partial (InMeridian2D : CReal → CReal → Prop)
    (InSector : CReal → CReal → Prop) : Set3 :=
  fun p => RevolveSet3Full InMeridian2D p ∧ InSector p.1 p.2.1
/-- Parametric point along a linear 2D segment extruded to height `z`. -/
@[expose] public noncomputable def extrudeLinePt (s : ProfSegModel) (u z : CReal) : Pt3 :=
  ( CReal.ofRat (s.x0 : Rat) + u * CReal.ofRat ((s.x1 - s.x0) : Rat)
  , CReal.ofRat (s.y0 : Rat) + u * CReal.ofRat ((s.y1 - s.y0) : Rat)
  , z )
/-- Parametric point on a revolved meridian `(rho, z)` at unit circle direction `(c, s)` -/
@[expose] public noncomputable def revolveMeridianPt (rho z c s : CReal) : Pt3 :=
  (rho * c, rho * s, z)

end LeanQbe.T.Examples.BRep.Ref
namespace LeanQbe.T.Examples.BRep.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.BRep.Ref

/-! ## 1. Range, Read-Only, & Separation-Logic Heap Predicates -/
@[expose] public def profProdInI64Range (v : Int) : Prop := -(2 ^ 63 : Int) ≤ v ∧ v < 2 ^ 63
@[expose] public def ProfSegRoAt (p : BitVec 64) (s : ProfSegModel) (m : Mem 64) : Prop :=
  s.kind < 2 ^ 64 ∧
  profProdInI64Range s.x0 ∧ profProdInI64Range s.y0 ∧
  profProdInI64Range s.x1 ∧ profProdInI64Range s.y1 ∧
  profProdInI64Range s.cx ∧ profProdInI64Range s.cy ∧
  s.entityId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 s.kind) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 s.x0) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.y0) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.x1) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.y1) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofInt 64 s.cx) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofInt 64 s.cy) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 s.entityId)
@[expose] public def ProfSegRoArrayAt (base : BitVec 64) (segs : List ProfSegModel)
    (m : Mem 64) : Prop :=
  segs.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < segs.length),
    ProfSegRoAt (base + BitVec.ofNat 64 (64 * i)) (segs[i]'hi) m
@[expose] public def ProfLoopRoAt (p : BitVec 64) (lp : ProfLoopModel) (m : Mem 64) : Prop :=
  lp.segStart < 2 ^ 64 ∧ lp.segCount < 2 ^ 64 ∧
  lp.isHole < 2 ^ 64 ∧ lp.loopId < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 lp.segStart) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 lp.segCount) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 lp.isHole) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 lp.loopId)
@[expose] public def ProfLoopRoArrayAt (base : BitVec 64) (loops : List ProfLoopModel)
    (m : Mem 64) : Prop :=
  loops.length < 2 ^ 58 ∧
  ∀ (i : Nat) (hi : i < loops.length),
    ProfLoopRoAt (base + BitVec.ofNat 64 (32 * i)) (loops[i]'hi) m
@[expose] public def ProfInputRoAt (p : BitVec 64)
    (loops : List ProfLoopModel) (segs : List ProfSegModel) (m : Mem 64) : Prop :=
  ∃ (loopsPtr segsPtr : BitVec 64),
    loadVal m i64 p = some loopsPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 loops.length) ∧
    loadVal m i64 (p + 16#64) = some segsPtr ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 segs.length) ∧
    ProfLoopRoArrayAt loopsPtr loops m ∧
    ProfSegRoArrayAt segsPtr segs m
@[expose] public def ProfExtrudeParamsRoAt (p : BitVec 64) (ext : ProfExtrudeParamsModel)
    (m : Mem 64) : Prop :=
  profProdInI64Range ext.z0 ∧ profProdInI64Range ext.z1 ∧
  ext.botTag < 2 ^ 64 ∧ ext.topTag < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofInt 64 ext.z0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofInt 64 ext.z1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 ext.botTag) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 ext.topTag)
@[expose] public def ProfRevolveParamsRoAt (p : BitVec 64) (rev : ProfRevolveParamsModel)
    (m : Mem 64) : Prop :=
  rev.full360 < 2 ^ 64 ∧ rev.qQuads < 2 ^ 64 ∧
  profProdInI64Range rev.tNum ∧ profProdInI64Range rev.tDen ∧
  rev.cap0Tag < 2 ^ 64 ∧ rev.cap1Tag < 2 ^ 64 ∧
  rev.pad0 < 2 ^ 64 ∧ rev.pad1 < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 rev.full360) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 rev.qQuads) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 rev.tNum) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 rev.tDen) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 rev.cap0Tag) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 rev.cap1Tag) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 rev.pad0) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 rev.pad1)
@[expose] public def ProfOutBufsRoAt (p vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (vCap sCap fCap hCap : Nat) (m : Mem 64) : Prop :=
  vCap < 2 ^ 64 ∧ sCap < 2 ^ 64 ∧ fCap < 2 ^ 64 ∧ hCap < 2 ^ 64 ∧
  loadVal m i64 p = some vertsPtr ∧ loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 vCap) ∧
  loadVal m i64 (p + 16#64) = some surfsPtr ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 sCap) ∧
  loadVal m i64 (p + 32#64) = some facesPtr ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 fCap) ∧
  loadVal m i64 (p + 48#64) = some hesPtr ∧ loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 hCap)
@[expose] public def ProfHeRoAt (p : BitVec 64) (h : ProfHeModel) (m : Mem 64) : Prop :=
  h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
  h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.loop < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
  loadVal m i64 p = some (BitVec.ofNat 64 h.v0) ∧
  loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 h.v1) ∧
  loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 h.twin) ∧
  loadVal m i64 (p + 24#64) = some (BitVec.ofNat 64 h.next) ∧
  loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 h.prev) ∧
  loadVal m i64 (p + 40#64) = some (BitVec.ofNat 64 h.face) ∧
  loadVal m i64 (p + 48#64) = some (BitVec.ofNat 64 h.loop) ∧
  loadVal m i64 (p + 56#64) = some (BitVec.ofNat 64 h.flags)
@[expose] public def ProfHeRoArrayAt (base : BitVec 64) (hes : List ProfHeModel)
    (m : Mem 64) : Prop :=
  hes.length < 2 ^ 57 ∧
  ∀ (i : Nat) (hi : i < hes.length),
    ProfHeRoAt (base + BitVec.ofNat 64 (64 * i)) (hes[i]'hi) m
@[expose] public def ProfVert3At (p : BitVec 64) (v : ProfVert3Model) : Mem 64 → Prop :=
  fun m =>
    profProdInI64Range v.x ∧ profProdInI64Range v.y ∧
    profProdInI64Range v.z ∧ profProdInI64Range v.w ∧
    array64 p [ BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y
      , BitVec.ofInt 64 v.z, BitVec.ofInt 64 v.w ] m
@[expose] public def ProfVert3Slot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m
@[expose] public def ProfVert3ArrayAt (p : BitVec 64) : List ProfVert3Model → Mem 64 → Prop
  | [] => emp
  | v :: rest => ProfVert3At p v ⋆ ProfVert3ArrayAt (p + 32#64) rest
@[expose] public def ProfVert3Slots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ProfVert3Slot p ⋆ ProfVert3Slots (p + 32#64) n
@[expose] public def ProfSurfAt (p : BitVec 64) (sf : ProfSurfModel) : Mem 64 → Prop :=
  fun m =>
    sf.kind < 2 ^ 64 ∧
    profProdInI64Range sf.p0 ∧ profProdInI64Range sf.p1 ∧
    profProdInI64Range sf.p2 ∧ profProdInI64Range sf.p3 ∧
    profProdInI64Range sf.orient ∧ sf.tag0 < 2 ^ 64 ∧ sf.tag1 < 2 ^ 64 ∧
    array64 p [ BitVec.ofNat 64 sf.kind, BitVec.ofInt 64 sf.p0
      , BitVec.ofInt 64 sf.p1, BitVec.ofInt 64 sf.p2
      , BitVec.ofInt 64 sf.p3, BitVec.ofInt 64 sf.orient
      , BitVec.ofNat 64 sf.tag0, BitVec.ofNat 64 sf.tag1 ] m
@[expose] public def ProfSurfSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m
@[expose] public def ProfSurfArrayAt (p : BitVec 64) : List ProfSurfModel → Mem 64 → Prop
  | [] => emp
  | sf :: rest => ProfSurfAt p sf ⋆ ProfSurfArrayAt (p + 64#64) rest
@[expose] public def ProfSurfSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ProfSurfSlot p ⋆ ProfSurfSlots (p + 64#64) n
@[expose] public def ProfFaceAt (p : BitVec 64) (f : ProfFaceModel) : Mem 64 → Prop :=
  fun m =>
    f.surfId < 2 ^ 64 ∧ f.firstHe < 2 ^ 64 ∧ f.nLoops < 2 ^ 64 ∧ f.originTag < 2 ^ 64 ∧
    array64 p [ BitVec.ofNat 64 f.surfId, BitVec.ofNat 64 f.firstHe
      , BitVec.ofNat 64 f.nLoops, BitVec.ofNat 64 f.originTag ] m
@[expose] public def ProfFaceSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m
@[expose] public def ProfFaceArrayAt (p : BitVec 64) : List ProfFaceModel → Mem 64 → Prop
  | [] => emp
  | f :: rest => ProfFaceAt p f ⋆ ProfFaceArrayAt (p + 32#64) rest
@[expose] public def ProfFaceSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ProfFaceSlot p ⋆ ProfFaceSlots (p + 32#64) n
@[expose] public def ProfHeAt (p : BitVec 64) (h : ProfHeModel) : Mem 64 → Prop :=
  fun m =>
    h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
    h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.loop < 2 ^ 64 ∧ h.flags < 2 ^ 64 ∧
    array64 p [ BitVec.ofNat 64 h.v0, BitVec.ofNat 64 h.v1
      , BitVec.ofNat 64 h.twin, BitVec.ofNat 64 h.next
      , BitVec.ofNat 64 h.prev, BitVec.ofNat 64 h.face
      , BitVec.ofNat 64 h.loop, BitVec.ofNat 64 h.flags ] m
@[expose] public def ProfHeSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m
@[expose] public def ProfHeArrayAt (p : BitVec 64) : List ProfHeModel → Mem 64 → Prop
  | [] => emp
  | h :: rest => ProfHeAt p h ⋆ ProfHeArrayAt (p + 64#64) rest
@[expose] public def ProfHeSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ProfHeSlot p ⋆ ProfHeSlots (p + 64#64) n
@[expose] public def ProfCountsAt (p : BitVec 64) (c : ProfCountsModel) : Mem 64 → Prop :=
  fun m =>
    c.nVerts < 2 ^ 64 ∧ c.nSurfs < 2 ^ 64 ∧ c.nFaces < 2 ^ 64 ∧ c.nHes < 2 ^ 64 ∧
    c.nRings < 2 ^ 64 ∧ profProdInI64Range c.euler ∧ c.nEdges < 2 ^ 64 ∧ c.pad < 2 ^ 64 ∧
    array64 p [ BitVec.ofNat 64 c.nVerts, BitVec.ofNat 64 c.nSurfs
      , BitVec.ofNat 64 c.nFaces, BitVec.ofNat 64 c.nHes
      , BitVec.ofNat 64 c.nRings, BitVec.ofInt 64 c.euler
      , BitVec.ofNat 64 c.nEdges, BitVec.ofNat 64 c.pad ] m
@[expose] public def ProfCountsSlot (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m
@[expose] public def ProfOutMem (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (vCap sCap fCap hCap : Nat) : Mem 64 → Prop :=
  ProfVert3Slots vertsPtr vCap ⋆
  ProfSurfSlots surfsPtr sCap ⋆
  ProfFaceSlots facesPtr fCap ⋆
  ProfHeSlots hesPtr hCap
@[expose] public def ProfOutWritten (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
    (vCap sCap fCap hCap : Nat)
    (verts : List ProfVert3Model) (surfs : List ProfSurfModel)
    (faces : List ProfFaceModel) (hes : List ProfHeModel) : Mem 64 → Prop :=
  ProfVert3ArrayAt vertsPtr verts ⋆
    ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * verts.length)) (vCap - verts.length) ⋆
  ProfSurfArrayAt surfsPtr surfs ⋆
    ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * surfs.length)) (sCap - surfs.length) ⋆
  ProfFaceArrayAt facesPtr faces ⋆
    ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * faces.length)) (fCap - faces.length) ⋆
  ProfHeArrayAt hesPtr hes ⋆
    ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * hes.length)) (hCap - hes.length)

/-! ## 2. Phase 6 Wave P6-2 `ProfileProd` `Spec.XFree` Contracts (`14` Functions) -/
/-- 1. `brep_prof_check_seg_2d(seg, is_revolve) -> {1, 6}` certifies `ProfSegWf`. -/
@[expose] public def brepProfCheckSeg2DSpec : Spec [i64, i64] [i64] :=
  fun (segPtr, isRevBv, ()) m Q _ =>
    ∃ (s : ProfSegModel),
      ProfSegRoAt segPtr s m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (isRevBv.toNat ≤ 1 ∧ ProfSegWf isRevBv.toNat s)) →
        Q (rc, ()) m
/-- 2. `brep_prof_check_loop_2d(segs, n_segs, lp, is_revolve) -> {1, 6}` certifies `ProfLoopWf`. -/
@[expose] public def brepProfCheckLoop2DSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (segsPtr, nSegsBv, lpPtr, isRevBv, ()) m Q _ =>
    ∃ (segs : List ProfSegModel) (lp : ProfLoopModel),
      nSegsBv = BitVec.ofNat 64 segs.length ∧
      ProfSegRoArrayAt segsPtr segs m ∧
      ProfLoopRoAt lpPtr lp m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ ProfLoopWf isRevBv.toNat segs lp) →
        Q (rc, ()) m
/-- 3. `brep_prof_check_profile_2d(inp, is_revolve) -> {1, 6}` certifies `ProfInputWf`. -/
@[expose] public def brepProfCheckProfile2DSpec : Spec [i64, i64] [i64] :=
  fun (inpPtr, isRevBv, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel),
      ProfInputRoAt inpPtr loops segs m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ ProfInputWf isRevBv.toNat loops segs) →
        Q (rc, ()) m
/-- 4a. `brep_prof_extrude_emit_quad(hes, m_total, s, s_prev, s_next, is_arc) -> 1` emits the -/
@[expose] public def brepProfExtrudeEmitQuadSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, mBv, sBv, spBv, snBv, isArcBv, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      mBv.toNat ≤ profMaxSegs ∧
      sBv.toNat < mBv.toNat ∧
      spBv.toNat < mBv.toNat ∧
      snBv.toNat < mBv.toNat ∧
      isArcBv.toNat ≤ 1 ∧
      (ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (2 * mBv.toNat + 4 * sBv.toNat))) 4 ⋆ R) m ∧
      ∀ m',
        (ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (2 * mBv.toNat + 4 * sBv.toNat)))
           (profExtrudeSideQuadHes mBv.toNat sBv.toNat spBv.toNat snBv.toNat isArcBv.toNat) ⋆
         R) m' →
        Q (1#64, ()) m'
/-- 4. `brep_prof_extrude_emit_loop(segs, lp, ext, bufs, m_total, loop_idx) -> 1` emits exact -/
@[expose] public def brepProfExtrudeEmitLoopSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (segsPtr, lpPtr, extPtr, bufsPtr, mBv, loopIdxBv, ()) m Q _ =>
    ∃ (segs : List ProfSegModel) (lp : ProfLoopModel) (ext : ProfExtrudeParamsModel)
      (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      mBv = BitVec.ofNat 64 segs.length ∧
      ProfLoopWf 0 segs lp ∧
      ProfExtrudeParamsWf ext ∧
      (ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * lp.segStart)) lp.segCount ⋆
       ProfVert3Slots (vertsPtr + BitVec.ofNat 64 (32 * (segs.length + lp.segStart))) lp.segCount ⋆
       ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * (2 + lp.segStart))) lp.segCount ⋆
       ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * (2 + lp.segStart))) lp.segCount ⋆
       ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * lp.segStart)) lp.segCount ⋆
       ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (segs.length + lp.segStart))) lp.segCount ⋆
       ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * (2 * segs.length + 4 * lp.segStart)))
         (4 * lp.segCount) ⋆ R) m ∧
      (∀ mR, R mR →
        ProfSegRoArrayAt segsPtr segs mR ∧
        ProfLoopRoAt lpPtr lp mR ∧
        ProfExtrudeParamsRoAt extPtr ext mR ∧
        ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
      ∀ m',
        let sl := (segs.drop lp.segStart).take lp.segCount
        (ProfVert3ArrayAt (vertsPtr + BitVec.ofNat 64 (32 * lp.segStart))
           (sl.map (profExtrudeBotVert ext.z0)) ⋆
         ProfVert3ArrayAt (vertsPtr + BitVec.ofNat 64 (32 * (segs.length + lp.segStart)))
           (sl.map (profExtrudeTopVert ext.z1)) ⋆
         ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * (2 + lp.segStart)))
           (sl.map (profExtrudeSideSurf ext.z0)) ⋆
         ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * (2 + lp.segStart)))
           (profExtrudeLoopSideFaces lp segs.length) ⋆
         ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * lp.segStart))
           (profExtrudeLoopBotHes segs lp segs.length loopIdxBv.toNat) ⋆
         ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (segs.length + lp.segStart)))
           (profExtrudeLoopTopHes segs lp segs.length loopIdxBv.toNat) ⋆
         ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * (2 * segs.length + 4 * lp.segStart)))
           (profExtrudeLoopSideHes segs lp segs.length) ⋆ R) m' →
        Q (1#64, ()) m'
/-- 5. `brep_prof_produce_extrude(inp, ext, bufs, counts) -> {1, 5, 6}` emits an exact -/
@[expose] public def brepProfProduceExtrudeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inpPtr, extPtr, bufsPtr, cntPtr, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (ext : ProfExtrudeParamsModel)
      (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      (ProfCountsSlot cntPtr ⋆
       ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m ∧
      (∀ mR, R mR →
        ProfInputRoAt inpPtr loops segs mR ∧
        ProfExtrudeParamsRoAt extPtr ext mR ∧
        ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
      ∀ (rc : BitVec 64) m',
        let cnt := profExtrudeCounts loops.length segs.length
        let valid := ProfInputWf 0 loops segs ∧ ProfExtrudeParamsWf ext
        let capOk := cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
                     cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (valid ∧ capOk)) →
        (rc = 5#64 ↔ (valid ∧ ¬ capOk)) →
        (rc = 6#64 ↔ ¬ valid) →
        (rc = 1#64 →
          (ProfCountsAt cntPtr cnt ⋆
           ProfOutWritten vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap
             (profExtrudeVerts segs ext) (profExtrudeSurfs segs ext)
             (profExtrudeFaces loops segs.length) (profExtrudeHes loops segs) ⋆ R) m') →
        (rc = 5#64 →
          (ProfCountsAt cntPtr cnt ⋆
           ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
        (rc = 6#64 →
          (ProfCountsSlot cntPtr ⋆
           ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
        Q (rc, ()) m'
/-- 6. `brep_prof_check_revolve_params(rev) -> {1, 6}` certifies `ProfRevolveParamsWf`. -/
@[expose] public def brepProfCheckRevolveParamsSpec : Spec [i64] [i64] :=
  fun (revPtr, ()) m Q _ =>
    ∃ (rev : ProfRevolveParamsModel),
      ProfRevolveParamsRoAt revPtr rev m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ ProfRevolveParamsWf rev) →
        Q (rc, ()) m
/-- 7. `brep_prof_revolve_station_xy(rev, k, r, z, out_v) -> 1` emits exact cardinal/Cayley -/
@[expose] public def brepProfRevolveStationXySpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (revPtr, kBv, rBv, zBv, outPtr, ()) m Q _ =>
    ∃ (rev : ProfRevolveParamsModel) (R : Mem 64 → Prop),
      ProfRevolveParamsWf rev ∧
      kBv.toNat < profRevNumStations rev ∧
      0 ≤ rBv.toInt ∧ rBv.toInt ≤ profCoordBound ∧
      profCoordOk zBv.toInt ∧
      (ProfVert3Slot outPtr ⋆ R) m ∧
      (∀ mR, R mR → ProfRevolveParamsRoAt revPtr rev mR) ∧
      ∀ m',
        (ProfVert3At outPtr (profRevStationVert rev kBv.toNat rBv.toInt zBv.toInt) ⋆ R) m' →
        Q (1#64, ()) m'
/-- 8. `brep_prof_revolve_classify_seg(seg, out_surf) -> {0, 1}` classifies an active meridian -/
@[expose] public def brepProfRevolveClassifySegSpec : Spec [i64, i64] [i64] :=
  fun (segPtr, outPtr, ()) m Q _ =>
    ∃ (s : ProfSegModel) (R : Mem 64 → Prop),
      ProfSegWf 1 s ∧
      ((profRevSegActive s = 0 ∧ R m) ∨ (profRevSegActive s = 1 ∧ (ProfSurfSlot outPtr ⋆ R) m)) ∧
      (∀ mR, R mR → ProfSegRoAt segPtr s mR) ∧
      ∀ (rc : BitVec 64) m',
        rc = BitVec.ofNat 64 (profRevSegActive s) →
        (profRevSegActive s = 0 → R m') →
        (profRevSegActive s = 1 → (ProfSurfAt outPtr (profRevClassifySeg s) ⋆ R) m') →
        Q (rc, ()) m'
/-- 9. `brep_prof_revolve_measure(inp, rev, counts) -> {1, 6}` validates revolve inputs and -/
@[expose] public def brepProfRevolveMeasureSpec : Spec [i64, i64, i64] [i64] :=
  fun (inpPtr, revPtr, cntPtr, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
      (R : Mem 64 → Prop),
      (ProfCountsSlot cntPtr ⋆ R) m ∧
      (∀ mR, R mR → ProfInputRoAt inpPtr loops segs mR ∧ ProfRevolveParamsRoAt revPtr rev mR) ∧
      ∀ (rc : BitVec 64) m',
        let valid := ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ valid) →
        (rc = 1#64 → (ProfCountsAt cntPtr (profRevCounts loops.length segs rev) ⋆ R) m') →
        (rc = 6#64 → (ProfCountsSlot cntPtr ⋆ R) m') →
        Q (rc, ()) m'
/-- 10. `brep_prof_revolve_emit_verts(inp, rev, verts_out) -> n_verts` emits exact -/
@[expose] public def brepProfRevolveEmitVertsSpec : Spec [i64, i64, i64] [i64] :=
  fun (inpPtr, revPtr, vertsPtr, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
      (R : Mem 64 → Prop),
      ProfInputWf 1 loops segs ∧
      ProfRevolveParamsWf rev ∧
      (ProfVert3Slots vertsPtr
        (profRevVertPrefix (profRevNumStations rev) segs segs.length) ⋆ R) m ∧
      (∀ mR, R mR → ProfInputRoAt inpPtr loops segs mR ∧ ProfRevolveParamsRoAt revPtr rev mR) ∧
      ∀ m',
        (ProfVert3ArrayAt vertsPtr (profRevVerts segs rev) ⋆ R) m' →
        Q (BitVec.ofNat 64 (profRevVertPrefix (profRevNumStations rev) segs segs.length), ()) m'
/-- 11a. `brep_prof_revolve_emit_cap_surfs(rev, bufs, n_loops, m) -> n_sec` emits partial revolve -/
@[expose] public def brepProfRevolveEmitCapSurfsSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (revPtr, bufsPtr, nLoopsBv, mBv, ()) m Q _ =>
    ∃ (rev : ProfRevolveParamsModel) (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      ProfRevolveParamsWf rev ∧ rev.full360 = 0 ∧
      (ProfSurfSlots surfsPtr 2 ⋆ ProfFaceSlots facesPtr 2 ⋆ R) m ∧
      (∀ mR, R mR → ProfRevolveParamsRoAt revPtr rev mR ∧
        ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
      ∀ m',
        (ProfSurfArrayAt surfsPtr [profRevStartCapSurf rev, profRevEndCapSurf rev] ⋆
         ProfFaceArrayAt facesPtr
           [ ⟨0, 0, nLoopsBv.toNat, profPackOriginTag profTagCap0 0 0⟩
           , ⟨1, mBv.toNat, nLoopsBv.toNat, profPackOriginTag profTagCap1 0 0⟩ ] ⋆ R) m' →
        Q (BitVec.ofNat 64 (profRevNumSectors rev), ()) m'
/-- 11. `brep_prof_revolve_emit_caps(inp, rev, bufs) -> 1` emits start/end meridian cap surfs, -/
@[expose] public def brepProfRevolveEmitCapsSpec : Spec [i64, i64, i64] [i64] :=
  fun (inpPtr, revPtr, bufsPtr, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
      (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      ProfInputWf 1 loops segs ∧
      ProfRevolveParamsWf rev ∧
      (let capCnt := if rev.full360 = 1 then 0 else 2
       let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
       (ProfSurfSlots surfsPtr capCnt ⋆ ProfFaceSlots facesPtr capCnt ⋆
        ProfHeSlots hesPtr capHes ⋆ R) m) ∧
      (∀ mR, R mR →
        ProfInputRoAt inpPtr loops segs mR ∧
        ProfRevolveParamsRoAt revPtr rev mR ∧
        ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
      ∀ m',
        let capSurfs := if rev.full360 = 1 then []
          else [profRevStartCapSurf rev, profRevEndCapSurf rev]
        let capFaces := if rev.full360 = 1 then []
          else [ ⟨0, 0, loops.length, profPackOriginTag profTagCap0 0 0⟩
               , ⟨1, segs.length, loops.length, profPackOriginTag profTagCap1 0 0⟩ ]
        (ProfSurfArrayAt surfsPtr capSurfs ⋆
         ProfFaceArrayAt facesPtr capFaces ⋆
         ProfHeArrayAt hesPtr (profRevCapHes loops segs rev) ⋆ R) m' →
        Q (1#64, ()) m'
/-- 12a. `brep_prof_revolve_loop_he_span(segs, st, cnt, n_sec) -> span` computes the exact -/
@[expose] public def brepProfRevolveLoopHeSpanSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (segsPtr, stBv, cntBv, nSecBv, ()) m Q _ =>
    ∃ (segs : List ProfSegModel),
      segs.length ≤ profMaxSegs ∧
      stBv.toNat + cntBv.toNat ≤ segs.length ∧
      nSecBv.toNat ≤ 4 ∧
      ProfSegRoArrayAt segsPtr segs m ∧
      Q (BitVec.ofNat 64
          (profRevHePrefix nSecBv.toNat segs (stBv.toNat + cntBv.toNat) -
           profRevHePrefix nSecBv.toNat segs stBv.toNat), ()) m
/-- 12b. `brep_prof_revolve_write_band_face(faces, fid, sf_id, hbase, lid, sk) -> 1` writes one -/
@[expose] public def brepProfRevolveWriteBandFaceSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (facesPtr, fidBv, sfIdBv, hbaseBv, lidBv, skBv, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (ProfFaceSlot (facesPtr + fidBv * (32 : BitVec 64)) ⋆ R) m ∧
      ∀ m',
        (ProfFaceAt (facesPtr + fidBv * (32 : BitVec 64))
          ⟨sfIdBv.toNat, hbaseBv.toNat, 1,
           profPackOriginTag profTagWall lidBv.toNat skBv.toNat⟩ ⋆ R) m' →
        Q (1#64, ()) m'
/-- 12c. `brep_prof_revolve_write_band_tri(hes, hbase, v01, v2_fid, tw01, tw2_fl) -> 1` -/
@[expose] public def brepProfRevolveWriteBandTriSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, hbaseBv, v01Bv, v2FidBv, tw01Bv, tw2FlBv, ()) m Q _ =>
    ∃ (v0 v1 v2 fid tw0 tw1 tw2 fl0 fl1 fl2 : Nat) (R : Mem 64 → Prop),
      hbaseBv.toNat + 3 < 2 ^ 64 ∧
      v0 < 2 ^ 32 ∧ v1 < 2 ^ 32 ∧ v2 < 2 ^ 32 ∧ fid < 2 ^ 32 ∧
      tw0 < 2 ^ 32 ∧ tw1 < 2 ^ 32 ∧ tw2 < 2 ^ 32 ∧ fl0 < 16 ∧ fl1 < 16 ∧ fl2 < 16 ∧
      v01Bv = BitVec.ofNat 64 (v0 * 2 ^ 32 + v1) ∧
      v2FidBv = BitVec.ofNat 64 (v2 * 2 ^ 32 + fid) ∧
      tw01Bv = BitVec.ofNat 64 (tw0 * 2 ^ 32 + tw1) ∧
      tw2FlBv = BitVec.ofNat 64 (tw2 * 2 ^ 32 + fl0 * 256 + fl1 * 16 + fl2) ∧
      (ProfHeSlots (hesPtr + hbaseBv * (64 : BitVec 64)) 3 ⋆ R) m ∧
      ∀ m',
        (ProfHeArrayAt (hesPtr + hbaseBv * (64 : BitVec 64))
          [ ⟨v0, v1, tw0, hbaseBv.toNat + 1, hbaseBv.toNat + 2, fid, 0, fl0⟩
          , ⟨v1, v2, tw1, hbaseBv.toNat + 2, hbaseBv.toNat,     fid, 0, fl1⟩
          , ⟨v2, v0, tw2, hbaseBv.toNat,     hbaseBv.toNat + 1, fid, 0, fl2⟩ ] ⋆ R) m' →
        Q (1#64, ()) m'
/-- 12d. `brep_prof_revolve_write_band_quad(hes, hbase, ab0, ba1, tw_br, tw_tl_fid_fl) -> 1` -/
@[expose] public def brepProfRevolveWriteBandQuadSpec :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (hesPtr, hbaseBv, ab0Bv, ba1Bv, twBrBv, twTlBv, ()) m Q _ =>
    ∃ (a0 b0 b1 a1 twB twR twT twL fid arcFl : Nat) (R : Mem 64 → Prop),
      hbaseBv.toNat + 4 < 2 ^ 64 ∧
      a0 < 2 ^ 32 ∧ b0 < 2 ^ 32 ∧ b1 < 2 ^ 32 ∧ a1 < 2 ^ 32 ∧
      twB < 2 ^ 32 ∧ twR < 2 ^ 32 ∧ twT < 2 ^ 21 ∧ twL < 2 ^ 21 ∧ fid < 2 ^ 20 ∧ arcFl < 2 ∧
      ab0Bv = BitVec.ofNat 64 (a0 * 2 ^ 32 + b0) ∧
      ba1Bv = BitVec.ofNat 64 (b1 * 2 ^ 32 + a1) ∧
      twBrBv = BitVec.ofNat 64 (twB * 2 ^ 32 + twR) ∧
      twTlBv = BitVec.ofNat 64 (twT * 2 ^ 42 + twL * 2 ^ 21 + fid * 2 + arcFl) ∧
      (ProfHeSlots (hesPtr + hbaseBv * (64 : BitVec 64)) 4 ⋆ R) m ∧
      ∀ m',
        (ProfHeArrayAt (hesPtr + hbaseBv * (64 : BitVec 64))
          [ ⟨a0, b0, twB, hbaseBv.toNat + 1, hbaseBv.toNat + 3, fid, 0, profHeFlagSeam⟩
          , ⟨b0, b1, twR, hbaseBv.toNat + 2, hbaseBv.toNat,     fid, 0, arcFl⟩
          , ⟨b1, a1, twT, hbaseBv.toNat + 3, hbaseBv.toNat + 1, fid, 0, profHeFlagSeam⟩
          , ⟨a1, a0, twL, hbaseBv.toNat,     hbaseBv.toNat + 2, fid, 0, arcFl⟩ ] ⋆ R) m' →
        Q (1#64, ()) m'
/-- 12e. `brep_prof_revolve_emit_band_seg(inp, rev, bufs, lj, sf_v, h_pack) -> 1` emits the -/
@[expose] public def brepProfRevolveEmitBandSegSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (inpPtr, revPtr, bufsPtr, ljBv, sfVBv, hPackBv, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
      (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64) (vCap sCap fCap hCap l j : Nat)
      (R : Mem 64 → Prop),
      ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev ∧
      (∃ (hl : l < loops.length),
        let lp := loops[l]'hl
        let s := lp.segStart + j
        let sP := profLoopPrevIdx lp.segStart lp.segCount j
        let sN := profLoopNextIdx lp.segStart lp.segCount j
        let nSec := profRevNumSectors rev; let nSt := profRevNumStations rev
        let capCnt := if rev.full360 = 1 then 0 else 2
        let sfCur := capCnt + profRevActivePrefix segs s
        let faCur := capCnt + nSec * profRevActivePrefix segs s
        let hCur := profRevSegHeBase rev segs s
        let hc := profRevSegHeCnt (segs.getD s default)
        let hPrev := if (segs.getD s default).x0 = 0 then 0 else profRevSegHeBase rev segs sP
        j < lp.segCount ∧ profRevSegActive (segs.getD s default) = 1 ∧
        ljBv = BitVec.ofNat 64 (l * 2 ^ 32 + j) ∧
        sfVBv = BitVec.ofNat 64
          (sfCur * 2 ^ 38 + profRevVertPrefix nSt segs s * 2 ^ 19 + profRevVertPrefix nSt segs sN) ∧
        hPackBv = BitVec.ofNat 64 (hCur * 2 ^ 42 + hPrev * 2 ^ 21 + profRevSegHeBase rev segs sN) ∧
        (ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * faCur)) nSec ⋆
         ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * hCur)) (nSec * hc) ⋆ R) m ∧
        (∀ mR, R mR → ProfInputRoAt inpPtr loops segs mR ∧ ProfRevolveParamsRoAt revPtr rev mR ∧
          ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
        ∀ m',
          (ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * faCur))
             ((List.range nSec).map fun k =>
               ⟨sfCur, hCur + k * hc, 1, profPackOriginTag profTagWall lp.loopId (s * 4 + k)⟩) ⋆
           ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * hCur))
             ((List.range nSec).flatMap fun k =>
               profRevBandSectorHes rev segs s sP sN k (profRevBandFaceId rev segs s k)) ⋆ R) m' →
          Q (1#64, ()) m')
/-- 12. `brep_prof_revolve_emit_bands(inp, rev, bufs) -> 1` emits exact revolved band surfaces, -/
@[expose] public def brepProfRevolveEmitBandsSpec : Spec [i64, i64, i64] [i64] :=
  fun (inpPtr, revPtr, bufsPtr, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
      (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      ProfInputWf 1 loops segs ∧
      ProfRevolveParamsWf rev ∧
      (let nSec := profRevNumSectors rev
       let capCnt := if rev.full360 = 1 then 0 else 2
       let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
       let nAct := profRevActivePrefix segs segs.length
       let bandHes := profRevHePrefix nSec segs segs.length
       (ProfSurfSlots (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) nAct ⋆
        ProfFaceSlots (facesPtr + BitVec.ofNat 64 (32 * capCnt)) (nSec * nAct) ⋆
        ProfHeSlots (hesPtr + BitVec.ofNat 64 (64 * capHes)) bandHes ⋆ R) m) ∧
      (∀ mR, R mR →
        ProfInputRoAt inpPtr loops segs mR ∧
        ProfRevolveParamsRoAt revPtr rev mR ∧
        ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
      ∀ m',
        let capCnt := if rev.full360 = 1 then 0 else 2
        let capHes := if rev.full360 = 1 then 0 else 2 * segs.length
        let bandSurfs := segs.flatMap fun s =>
          if profRevSegActive s = 0 then [] else [profRevClassifySeg s]
        let bandFaces := (profRevFaces loops segs rev).drop capCnt
        (ProfSurfArrayAt (surfsPtr + BitVec.ofNat 64 (64 * capCnt)) bandSurfs ⋆
         ProfFaceArrayAt (facesPtr + BitVec.ofNat 64 (32 * capCnt)) bandFaces ⋆
         ProfHeArrayAt (hesPtr + BitVec.ofNat 64 (64 * capHes))
           (profRevBandHes loops segs rev) ⋆ R) m' →
        Q (1#64, ()) m'
/-- 13. `brep_prof_produce_revolve(inp, rev, bufs, counts) -> {1, 5, 6}` emits an exact -/
@[expose] public def brepProfProduceRevolveSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (inpPtr, revPtr, bufsPtr, cntPtr, ()) m Q _ =>
    ∃ (loops : List ProfLoopModel) (segs : List ProfSegModel) (rev : ProfRevolveParamsModel)
      (vertsPtr surfsPtr facesPtr hesPtr : BitVec 64)
      (vCap sCap fCap hCap : Nat) (R : Mem 64 → Prop),
      (ProfCountsSlot cntPtr ⋆
       ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m ∧
      (∀ mR, R mR →
        ProfInputRoAt inpPtr loops segs mR ∧
        ProfRevolveParamsRoAt revPtr rev mR ∧
        ProfOutBufsRoAt bufsPtr vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap mR) ∧
      ∀ (rc : BitVec 64) m',
        let cnt := profRevCounts loops.length segs rev
        let valid := ProfInputWf 1 loops segs ∧ ProfRevolveParamsWf rev
        let capOk := cnt.nVerts ≤ vCap ∧ cnt.nSurfs ≤ sCap ∧
                     cnt.nFaces ≤ fCap ∧ cnt.nHes ≤ hCap
        (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ (valid ∧ capOk)) →
        (rc = 5#64 ↔ (valid ∧ ¬ capOk)) →
        (rc = 6#64 ↔ ¬ valid) →
        (rc = 1#64 →
          (ProfCountsAt cntPtr cnt ⋆
           ProfOutWritten vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap
             (profRevVerts segs rev) (profRevSurfs segs rev)
             (profRevFaces loops segs rev) (profRevHes loops segs rev) ⋆ R) m') →
        (rc = 5#64 →
          (ProfCountsAt cntPtr cnt ⋆
           ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
        (rc = 6#64 →
          (ProfCountsSlot cntPtr ⋆
           ProfOutMem vertsPtr surfsPtr facesPtr hesPtr vCap sCap fCap hCap ⋆ R) m') →
        Q (rc, ()) m'
/-- 14. `brep_prof_check_shell_watertight(hes, n_hes, n_verts, n_faces) -> {1, 6}` certifies -/
@[expose] public def brepProfCheckShellWatertightSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (hesPtr, nHesBv, nVertsBv, nFacesBv, ()) m Q _ =>
    ∃ (hes : List ProfHeModel),
      nHesBv = BitVec.ofNat 64 hes.length ∧
      ProfHeRoArrayAt hesPtr hes m ∧
      ∀ (rc : BitVec 64),
        (rc = 1#64 ∨ rc = 6#64) →
        (rc = 1#64 ↔ ProfShellWatertight nVertsBv.toNat nFacesBv.toNat hes) →
        Q (rc, ()) m

/-! ## 3. Canonical Module Spec Table (`14` Functions) -/
@[expose] public def brepProfileProdSpecs : List SpecEntry :=
  [ ⟨"brep_prof_check_seg_2d", [i64, i64], [i64], brepProfCheckSeg2DSpec, false⟩
  , ⟨"brep_prof_check_loop_2d", [i64, i64, i64, i64], [i64], brepProfCheckLoop2DSpec, false⟩
  , ⟨"brep_prof_check_profile_2d", [i64, i64], [i64], brepProfCheckProfile2DSpec, false⟩
  , ⟨"brep_prof_extrude_emit_quad", [i64, i64, i64, i64, i64, i64], [i64],
      brepProfExtrudeEmitQuadSpec, false⟩
  , ⟨"brep_prof_extrude_emit_loop", [i64, i64, i64, i64, i64, i64], [i64],
      brepProfExtrudeEmitLoopSpec, false⟩
  , ⟨"brep_prof_produce_extrude", [i64, i64, i64, i64], [i64], brepProfProduceExtrudeSpec, false⟩
  , ⟨"brep_prof_check_revolve_params", [i64], [i64], brepProfCheckRevolveParamsSpec, false⟩
  , ⟨"brep_prof_revolve_station_xy", [i64, i64, i64, i64, i64], [i64],
      brepProfRevolveStationXySpec, false⟩
  , ⟨"brep_prof_revolve_classify_seg", [i64, i64], [i64], brepProfRevolveClassifySegSpec, false⟩
  , ⟨"brep_prof_revolve_measure", [i64, i64, i64], [i64], brepProfRevolveMeasureSpec, false⟩
  , ⟨"brep_prof_revolve_emit_verts", [i64, i64, i64], [i64], brepProfRevolveEmitVertsSpec, false⟩
  , ⟨"brep_prof_revolve_emit_cap_surfs", [i64, i64, i64, i64], [i64],
      brepProfRevolveEmitCapSurfsSpec, false⟩
  , ⟨"brep_prof_revolve_emit_caps", [i64, i64, i64], [i64], brepProfRevolveEmitCapsSpec, false⟩
  , ⟨"brep_prof_revolve_loop_he_span", [i64, i64, i64, i64], [i64],
      brepProfRevolveLoopHeSpanSpec, false⟩
  , ⟨"brep_prof_revolve_write_band_face", [i64, i64, i64, i64, i64, i64], [i64],
      brepProfRevolveWriteBandFaceSpec, false⟩
  , ⟨"brep_prof_revolve_write_band_tri", [i64, i64, i64, i64, i64, i64], [i64],
      brepProfRevolveWriteBandTriSpec, false⟩
  , ⟨"brep_prof_revolve_write_band_quad", [i64, i64, i64, i64, i64, i64], [i64],
      brepProfRevolveWriteBandQuadSpec, false⟩
  , ⟨"brep_prof_revolve_emit_band_seg", [i64, i64, i64, i64, i64, i64], [i64],
      brepProfRevolveEmitBandSegSpec, false⟩
  , ⟨"brep_prof_revolve_emit_bands", [i64, i64, i64], [i64], brepProfRevolveEmitBandsSpec, false⟩
  , ⟨"brep_prof_produce_revolve", [i64, i64, i64, i64], [i64], brepProfProduceRevolveSpec, false⟩
  , ⟨"brep_prof_check_shell_watertight", [i64, i64, i64, i64], [i64],
      brepProfCheckShellWatertightSpec, false⟩ ]

end LeanQbe.T.Examples.BRep.Spec
