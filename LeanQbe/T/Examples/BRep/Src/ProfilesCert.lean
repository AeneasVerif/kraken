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
# Phase-2 Pure-GPR Profiles, Mirror Orientation-Flip & Edge-TNP Certificate Checker
  (`BRep/Src/ProfilesCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero floats, zero recursion, `<= 4` GPR args/fn Extended C0 kernel:
* `brep_prof_basis3_bounded`: verifies all 9 integer entries of a `BrepBasis3I64` satisfy
  `|c[i]| <= 4096` (`2^12`), preventing signed 64-bit overflow in 3x3 determinants.
* `brep_prof_basis3_det`: computes exact 3x3 determinant `det(u, v, w)` for a `BrepBasis3I64`.
* `brep_prof_basis3_householder_ok`: verifies exact cleared-denominator Householder reflection
  `||N||^2 * raw_j == ||N||^2 * in_j - 2 * (N . in) * N_j` across `m->normal` on `(u, v, w)`.
* `brep_prof_basis3_restore_ok`: verifies `out_basis` is one of the 3 exact right-handed
  signed-permutation restorations `(raw.u, -raw.v, raw.w)`, `(raw.u, raw.v, -raw.w)`, or
  `(raw.v, raw.u, raw.w)`.
* `brep_prof_check_arc2d_exact`: certifies exact equal-radius positive-radius 2D circular arc
  incidence (`EntityArc2D`) with `|coord| <= 2^20` and `ccw in {0, 1}`.
* `brep_prof_check_revolve_bounds`: certifies `GroupLathe` / `GroupRevolve` closed profiles
  (`n_pts >= 3`, `sweep_flag in {0, 1}`, `0 <= r <= 2^20`, `|z| <= 2^20`, at least one `r > 0`,
  and strictly distinct consecutive & closing vertices).
* `brep_prof_check_mirror_det_flip`: certifies `GroupMirror` (`det = -1` Householder reflection)
  exact reflection across `m->normal`, signed-permutation restoration, handedness flip
  (`det(raw) == -det(in) < 0`), and restored right-handed frame (`det(out) == det(in) > 0`) paired
  with `loop_reversed == 1`.
* `brep_toponame_edge_key_cmp`: total lexicographic 3-way comparator (`0 = <`, `1 = ==`, `2 = >`)
  on canonical edge provenance `(entity_kind, creator_feature, min(face_a, face_b),
  max(face_a, face_b), edge_rank)` ignoring transient `edge_idx`, `kept`, and `orient_bit`.
* `brep_toponame_check_edge_lineage`: companion edge-level TNP (`R02` — Dune 3D `m_edges`)
  table certifier enforcing `n_edges > 0`, `entity_kind == 1`, `face_a != face_b`,
  `orient_bit <= 1`, `kept <= 1`, sequential kept-edge indexing, and strictly sorted keys.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.ProfilesCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_profiles_cert_types.h" "
#ifndef LEANQBE_BREP_PROFILES_CERT_TYPES_H
#define LEANQBE_BREP_PROFILES_CERT_TYPES_H

#include \"brep_types.h\"

/* 64-byte LP64 ABI-locked 2D circular arc certificate (power-of-2 stride 64 = 2^6). */
typedef struct {
  i64 cx;  /* offset 0:  circle center X (|cx| <= 2^20) */
  i64 cy;  /* offset 8:  circle center Y (|cy| <= 2^20) */
  i64 sx;  /* offset 16: arc start X (|sx| <= 2^20) */
  i64 sy;  /* offset 24: arc start Y (|sy| <= 2^20) */
  i64 ex;  /* offset 32: arc end X (|ex| <= 2^20) */
  i64 ey;  /* offset 40: arc end Y (|ey| <= 2^20) */
  i64 ccw; /* offset 48: orientation bit 0=CW, 1=CCW */
  i64 pad; /* offset 56: reserved padding */
} BrepArc2DCert;

_Static_assert(sizeof(BrepArc2DCert) == 64, \"BrepArc2DCert must be 64 bytes\");
_Static_assert(offsetof(BrepArc2DCert, cx) == 0, \"BrepArc2DCert.cx\");
_Static_assert(offsetof(BrepArc2DCert, cy) == 8, \"BrepArc2DCert.cy\");
_Static_assert(offsetof(BrepArc2DCert, sx) == 16, \"BrepArc2DCert.sx\");
_Static_assert(offsetof(BrepArc2DCert, sy) == 24, \"BrepArc2DCert.sy\");
_Static_assert(offsetof(BrepArc2DCert, ex) == 32, \"BrepArc2DCert.ex\");
_Static_assert(offsetof(BrepArc2DCert, ey) == 40, \"BrepArc2DCert.ey\");
_Static_assert(offsetof(BrepArc2DCert, ccw) == 48, \"BrepArc2DCert.ccw\");
_Static_assert(offsetof(BrepArc2DCert, pad) == 56, \"BrepArc2DCert.pad\");

/* 16-byte LP64 ABI-locked GroupLathe / GroupRevolve (r, z) half-plane vertex (stride 16 = 2^4). */
typedef struct {
  i64 r; /* offset 0: radial distance from revolve axis (0 <= r <= 2^20) */
  i64 z; /* offset 8: axial coordinate (|z| <= 2^20) */
} BrepRevolveProfilePt;

_Static_assert(sizeof(BrepRevolveProfilePt) == 16, \"BrepRevolveProfilePt must be 16 bytes\");
_Static_assert(offsetof(BrepRevolveProfilePt, r) == 0, \"BrepRevolveProfilePt.r\");
_Static_assert(offsetof(BrepRevolveProfilePt, z) == 8, \"BrepRevolveProfilePt.z\");

/* 72-byte 3x3 integer frame basis: u=(c[0..2]), v=(c[3..5]), w=(c[6..8]). */
typedef struct {
  i64 c[9]; /* offset 0..71 */
} BrepBasis3I64;

_Static_assert(sizeof(BrepBasis3I64) == 72, \"BrepBasis3I64 must be 72 bytes\");
_Static_assert(offsetof(BrepBasis3I64, c) == 0, \"BrepBasis3I64.c\");

/* 256-byte LP64 ABI-locked GroupMirror (det = -1) Householder reflection certificate
 * (power-of-2 stride 256 = 2^8 = 4 x 64-byte cache lines). */
typedef struct {
  i64           nx;            /* offset 0:   mirror plane normal X (|nx| <= 4096) */
  i64           ny;            /* offset 8:   mirror plane normal Y (|ny| <= 4096) */
  i64           nz;            /* offset 16:  mirror plane normal Z (|nz| <= 4096, ||N||^2 > 0) */
  i64           loop_reversed; /* offset 24:  must be 1 (half-edge / loop winding flipped) */
  BrepBasis3I64 in_basis;      /* offset 32:  input right-handed basis (u, v, w) */
  BrepBasis3I64 raw_basis;     /* offset 104: raw reflected basis (det = -det(in)) */
  BrepBasis3I64 out_basis;     /* offset 176: restored output basis (det = +det(in)) */
  i64           pad;           /* offset 248: reserved padding */
} BrepMirrorFrameCert;

_Static_assert(sizeof(BrepMirrorFrameCert) == 256, \"BrepMirrorFrameCert must be 256 bytes\");
_Static_assert(offsetof(BrepMirrorFrameCert, nx) == 0, \"BrepMirrorFrameCert.nx\");
_Static_assert(offsetof(BrepMirrorFrameCert, ny) == 8, \"BrepMirrorFrameCert.ny\");
_Static_assert(offsetof(BrepMirrorFrameCert, nz) == 16, \"BrepMirrorFrameCert.nz\");
_Static_assert(offsetof(BrepMirrorFrameCert, loop_reversed) == 24,
               \"BrepMirrorFrameCert.loop_reversed\");
_Static_assert(offsetof(BrepMirrorFrameCert, in_basis) == 32, \"BrepMirrorFrameCert.in_basis\");
_Static_assert(offsetof(BrepMirrorFrameCert, raw_basis) == 104, \"BrepMirrorFrameCert.raw_basis\");
_Static_assert(offsetof(BrepMirrorFrameCert, out_basis) == 176, \"BrepMirrorFrameCert.out_basis\");
_Static_assert(offsetof(BrepMirrorFrameCert, pad) == 248, \"BrepMirrorFrameCert.pad\");

/* 32-byte LP64 ABI-locked edge-level TNP lineage entry (stride 32 = 2^5, companion to
 * BrepTopoName for Dune 3D R02 m_edges). */
typedef struct {
  u32 creator_feature; /* offset 0  */
  u32 face_a;          /* offset 4  */
  u32 face_b;          /* offset 8  */
  u32 edge_rank;       /* offset 12 */
  u32 orient_bit;      /* offset 16 */
  u32 entity_kind;     /* offset 20: 1=EDGE matching BrepTopoName */
  u32 edge_idx;        /* offset 24: transient shell edge index (ignored by key cmp) */
  u32 kept;            /* offset 28: 0=dropped, 1=kept */
} BrepEdgeLineageEntry;

_Static_assert(sizeof(BrepEdgeLineageEntry) == 32, \"BrepEdgeLineageEntry must be 32 bytes\");
_Static_assert(offsetof(BrepEdgeLineageEntry, creator_feature) == 0,
               \"BrepEdgeLineageEntry.creator_feature\");
_Static_assert(offsetof(BrepEdgeLineageEntry, face_a) == 4, \"BrepEdgeLineageEntry.face_a\");
_Static_assert(offsetof(BrepEdgeLineageEntry, face_b) == 8, \"BrepEdgeLineageEntry.face_b\");
_Static_assert(offsetof(BrepEdgeLineageEntry, edge_rank) == 12,
               \"BrepEdgeLineageEntry.edge_rank\");
_Static_assert(offsetof(BrepEdgeLineageEntry, orient_bit) == 16,
               \"BrepEdgeLineageEntry.orient_bit\");
_Static_assert(offsetof(BrepEdgeLineageEntry, entity_kind) == 20,
               \"BrepEdgeLineageEntry.entity_kind\");
_Static_assert(offsetof(BrepEdgeLineageEntry, edge_idx) == 24,
               \"BrepEdgeLineageEntry.edge_idx\");
_Static_assert(offsetof(BrepEdgeLineageEntry, kept) == 28, \"BrepEdgeLineageEntry.kept\");

#endif
"

brep_c0! brepProfilesCert "
#include \"brep_profiles_cert_types.h\"

/* Helper 1: Check all 9 components of a 3x3 integer basis satisfy |c[i]| <= 4096 (2^12). */
u64 brep_prof_basis3_bounded(const BrepBasis3I64 *b) {
  u64 i = 0ULL;
  while (i < 9ULL) {
    i64 v = b->c[i];
    if (((u64)v + 4096ULL) > 8192ULL) return 0ULL;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Helper 2: Exact 3x3 determinant det(u, v, w) over i64 (overflow-free when |c[i]| <= 4096). */
i64 brep_prof_basis3_det(const BrepBasis3I64 *b) {
  i64 ux = b->c[0];
  i64 uy = b->c[1];
  i64 uz = b->c[2];
  i64 vx = b->c[3];
  i64 vy = b->c[4];
  i64 vz = b->c[5];
  i64 wx = b->c[6];
  i64 wy = b->c[7];
  i64 wz = b->c[8];
  i64 m0 = vy * wz - vz * wy;
  i64 m1 = vx * wz - vz * wx;
  i64 m2 = vx * wy - vy * wx;
  return ux * m0 - uy * m1 + uz * m2;
}

/* Helper 3: Verify exact cleared-denominator Householder reflection across m->normal on (u,v,w):
 *   ||N||^2 * raw_j == ||N||^2 * in_j - 2 * (N . in) * N_j.
 * Overflow-free whenever |N_j|, |in_j|, |raw_j| <= 4096 (max intermediate < 10^12 << 2^63). */
u64 brep_prof_basis3_householder_ok(const BrepMirrorFrameCert *m) {
  i64 nx = m->nx;
  i64 ny = m->ny;
  i64 nz = m->nz;
  i64 n2 = nx * nx + ny * ny + nz * nz;
  const BrepBasis3I64 *in_b = &m->in_basis;
  const BrepBasis3I64 *raw_b = &m->raw_basis;
  u64 k = 0ULL;
  while (k < 3ULL) {
    u64 off = k * 3ULL;
    i64 vx = in_b->c[off];
    i64 vy = in_b->c[off + 1ULL];
    i64 vz = in_b->c[off + 2ULL];
    i64 rx = raw_b->c[off];
    i64 ry = raw_b->c[off + 1ULL];
    i64 rz = raw_b->c[off + 2ULL];
    i64 nv = nx * vx + ny * vy + nz * vz;
    if (n2 * rx != n2 * vx - 2 * nv * nx) return 0ULL;
    if (n2 * ry != n2 * vy - 2 * nv * ny) return 0ULL;
    if (n2 * rz != n2 * vz - 2 * nv * nz) return 0ULL;
    k = k + 1ULL;
  }
  return 1ULL;
}

/* Helper 4: Verify out is one of the 3 exact right-handed signed-permutation restorations of raw:
 *   (raw.u, -raw.v, raw.w), (raw.u, raw.v, -raw.w), or (raw.v, raw.u, raw.w). */
u64 brep_prof_basis3_restore_ok(const BrepBasis3I64 *raw, const BrepBasis3I64 *out) {
  u64 d0 = 0ULL;
  u64 d1 = 0ULL;
  u64 d2 = 0ULL;
  u64 i = 0ULL;
  while (i < 3ULL) {
    i64 ru = raw->c[i];
    i64 rv = raw->c[i + 3ULL];
    i64 rw = raw->c[i + 6ULL];
    i64 ou = out->c[i];
    i64 ov = out->c[i + 3ULL];
    i64 ow = out->c[i + 6ULL];
    d0 = d0 | (u64)(ou - ru) | (u64)(ov + rv) | (u64)(ow - rw);
    d1 = d1 | (u64)(ou - ru) | (u64)(ov - rv) | (u64)(ow + rw);
    d2 = d2 | (u64)(ou - rv) | (u64)(ov - ru) | (u64)(ow - rw);
    i = i + 1ULL;
  }
  if (d0 == 0ULL) return 1ULL;
  if (d1 == 0ULL) return 1ULL;
  if (d2 == 0ULL) return 1ULL;
  return 0ULL;
}

/* 1. Certify exact equal-radius positive-radius 2D circular arc incidence (EntityArc2D). */
u64 brep_prof_check_arc2d_exact(const BrepArc2DCert *arc) {
  i64 cx = arc->cx;
  i64 cy = arc->cy;
  i64 sx = arc->sx;
  i64 sy = arc->sy;
  i64 ex = arc->ex;
  i64 ey = arc->ey;
  i64 ccw = arc->ccw;
  if (((u64)cx + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)sx + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)sy + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)ex + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)ey + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
  if ((u64)ccw > 1ULL) return BREP_ERR_CERT_FAIL;
  i64 dsx = sx - cx;
  i64 dsy = sy - cy;
  i64 dex = ex - cx;
  i64 dey = ey - cy;
  i64 r2_s = dsx * dsx + dsy * dsy;
  i64 r2_e = dex * dex + dey * dey;
  if (r2_s <= 0) return BREP_ERR_CERT_FAIL;
  if (r2_s != r2_e) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 2. Certify GroupLathe / GroupRevolve (r >= 0, z) half-plane profile bounds & non-degeneracy. */
u64 brep_prof_check_revolve_bounds(const BrepRevolveProfilePt *pts,
                                   u64 n_pts, i64 sweep_flag) {
  if (n_pts < 3ULL) return BREP_ERR_CERT_FAIL;
  if ((u64)sweep_flag > 1ULL) return BREP_ERR_CERT_FAIL;
  u64 r_or = 0ULL;
  u64 i = 0ULL;
  while (i < n_pts) {
    i64 ri = pts[i].r;
    i64 zi = pts[i].z;
    if ((u64)ri > 1048576ULL) return BREP_ERR_CERT_FAIL;
    if (((u64)zi + 1048576ULL) > 2097152ULL) return BREP_ERR_CERT_FAIL;
    r_or = r_or | (u64)ri;
    i = i + 1ULL;
  }
  if (r_or == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 j = 0ULL;
  while (j + 1ULL < n_pts) {
    i64 r0 = pts[j].r;
    i64 z0 = pts[j].z;
    i64 r1 = pts[j + 1ULL].r;
    i64 z1 = pts[j + 1ULL].z;
    if (((u64)(r0 - r1) | (u64)(z0 - z1)) == 0ULL) return BREP_ERR_CERT_FAIL;
    j = j + 1ULL;
  }
  i64 r_last = pts[n_pts - 1ULL].r;
  i64 z_last = pts[n_pts - 1ULL].z;
  i64 r_first = pts[0].r;
  i64 z_first = pts[0].z;
  if (((u64)(r_last - r_first) | (u64)(z_last - z_first)) == 0ULL) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 3. Certify GroupMirror (det = -1) Householder reflection orientation flip & restoration. */
u64 brep_prof_check_mirror_det_flip(const BrepMirrorFrameCert *m) {
  i64 nx = m->nx;
  i64 ny = m->ny;
  i64 nz = m->nz;
  if (((u64)nx + 4096ULL) > 8192ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)ny + 4096ULL) > 8192ULL) return BREP_ERR_CERT_FAIL;
  if (((u64)nz + 4096ULL) > 8192ULL) return BREP_ERR_CERT_FAIL;
  if (nx * nx + ny * ny + nz * nz <= 0) return BREP_ERR_CERT_FAIL;
  if (m->loop_reversed != 1) return BREP_ERR_CERT_FAIL;
  if (brep_prof_basis3_bounded(&m->in_basis) != 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_prof_basis3_bounded(&m->raw_basis) != 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_prof_basis3_bounded(&m->out_basis) != 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_prof_basis3_householder_ok(m) != 1ULL) return BREP_ERR_CERT_FAIL;
  if (brep_prof_basis3_restore_ok(&m->raw_basis, &m->out_basis) != 1ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  i64 d_in = brep_prof_basis3_det(&m->in_basis);
  if (d_in <= 0) return BREP_ERR_CERT_FAIL;
  i64 d_raw = brep_prof_basis3_det(&m->raw_basis);
  if (d_raw + d_in != 0) return BREP_ERR_CERT_FAIL;
  i64 d_out = brep_prof_basis3_det(&m->out_basis);
  if (d_out != d_in) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}

/* 4. Lexicographic 3-way comparator (0=<, 1===, 2=>) on canonicalized edge provenance keys
 *    (entity_kind, creator_feature, min(face_a, face_b), max(face_a, face_b), edge_rank),
 *    deliberately ignoring orient_bit, transient edge_idx, and kept. */
u64 brep_toponame_edge_key_cmp(const BrepEdgeLineageEntry *a, const BrepEdgeLineageEntry *b) {
  u64 va = (u64)a->entity_kind;
  u64 vb = (u64)b->entity_kind;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->creator_feature;
  vb = (u64)b->creator_feature;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  u64 a_lo = (u64)a->face_a;
  u64 a_hi = (u64)a->face_b;
  if (a_lo > a_hi) {
    u64 tmp = a_lo;
    a_lo = a_hi;
    a_hi = tmp;
  }
  u64 b_lo = (u64)b->face_a;
  u64 b_hi = (u64)b->face_b;
  if (b_lo > b_hi) {
    u64 tmp = b_lo;
    b_lo = b_hi;
    b_hi = tmp;
  }
  if (a_lo < b_lo) return 0ULL;
  if (a_lo > b_lo) return 2ULL;
  if (a_hi < b_hi) return 0ULL;
  if (a_hi > b_hi) return 2ULL;
  va = (u64)a->edge_rank;
  vb = (u64)b->edge_rank;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  return 1ULL;
}

/* 5. Certify Dune 3D R02 edge-level TNP lineage table (non-empty, entity_kind == 1,
 *    creator_feature <= expected_feature, face_a != face_b, orient_bit <= 1, kept <= 1,
 *    sequential kept-edge indexing, and strictly sorted provenance keys). */
u64 brep_toponame_check_edge_lineage(const BrepEdgeLineageEntry *edges,
                                     u64 n_edges, u64 expected_feature) {
  if (n_edges == 0ULL || expected_feature >= 0x100000000ULL) return BREP_ERR_CERT_FAIL;
  u64 kept_cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_edges) {
    u64 cf = (u64)edges[i].creator_feature;
    u64 fa = (u64)edges[i].face_a;
    u64 fb = (u64)edges[i].face_b;
    u64 ori = (u64)edges[i].orient_bit;
    u64 kind = (u64)edges[i].entity_kind;
    u64 eidx = (u64)edges[i].edge_idx;
    u64 kept = (u64)edges[i].kept;
    if (kind != 1ULL) return BREP_ERR_CERT_FAIL;
    if (cf > expected_feature) return BREP_ERR_CERT_FAIL;
    if (fa == fb) return BREP_ERR_CERT_FAIL;
    if (ori > 1ULL) return BREP_ERR_CERT_FAIL;
    if (kept > 1ULL) return BREP_ERR_CERT_FAIL;
    if (kept == 1ULL && eidx != kept_cnt) return BREP_ERR_CERT_FAIL;
    kept_cnt = kept_cnt + kept;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j + 1ULL < n_edges) {
    u64 c = brep_toponame_edge_key_cmp(&edges[j], &edges[j + 1ULL]);
    if (c != 0ULL) return BREP_ERR_CERT_FAIL;
    j = j + 1ULL;
  }
  return BREP_OK;
}
"

def brepProfilesCertMod : Module :=
  { fns := brepProfilesCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.ProfilesCert
