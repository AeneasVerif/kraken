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
# Phase 6 Wave P6-1 Pure-GPR Exact Rigid Transform, `det = -1` Mirror, Linear Array,
  & Cayley/Cyclotomic Polar Array B-Rep Producer (`BRep/Src/XformProd.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero stack allocas, `<= 6` GPR args/fn Extended C0
kernel (`17` functions = `11` exported public API + `6` internal helpers):
- Exported public API (`11` symbols):
  1. `brep_xform_check_ortho_mat`: checks `M^T M = s² I` & `det(M) = ±s³`, writes `*det_sign_out`.
  2. `brep_xform_make_cayley_rot_z`: exact Z-axis Cayley rotation about `(cx, cy, cz)`.
  3. `brep_xform_make_cayley_quat`: exact arbitrary-axis Euler-Rodrigues/Cayley quaternion rotation.
  4. `brep_xform_make_mirror_plane`: exact Householder reflection across `nx·x + ny·y + nz·z = d`.
  5. `brep_xform_compose_mat`: exact affine composition `a ∘ b` with overflow/orthogonality guards.
  6. `brep_xform_apply_points`: exact homogeneous rational vertex transform `p' = (M p + t, s)`.
  7. `brep_xform_apply_planes`: exact outward plane + `TopoName` lineage transform.
  8. `brep_xform_check_shell_watertight`: closed 2-manifold half-edge watertightness checker.
  9. `brep_xform_produce_shell`: watertight rigid / `det = -1` cycle-reversed mirror shell producer.
  10. `brep_xform_produce_linear_array`: `n_copies` disjoint-ID linear-array shell producer.
  11. `brep_xform_produce_polar_array`: `n_copies` disjoint-ID polar-array shell producer.
- Internal helpers (`6` fns): `brep_xform_mat_det_sign`, `brep_xform_check_verts_wf`,
  `brep_xform_check_planes_wf`, `brep_xform_emit_he_copy`, `brep_xform_shift_copy_verts`,
  `brep_xform_shift_copy_planes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.XformProd

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_xform_prod_types.h" "
#ifndef LEANQBE_BREP_XFORM_PROD_TYPES_H
#define LEANQBE_BREP_XFORM_PROD_TYPES_H

#include \"brep_types.h\"

/* Exact overflow-free bounds matching Ref/XformProd.lean */
#define BREP_XFORM_MAX_COUNT          0x0FFFFFFFULL
#define BREP_XFORM_MAX_COPIES         4096ULL
#define BREP_XFORM_COORD_BOUND        262144ULL        /* 2^18 */
#define BREP_XFORM_COORD_SPAN         524288ULL        /* 2^19 */
#define BREP_XFORM_CAYLEY_BOUND       256ULL           /* 2^8 */
#define BREP_XFORM_CAYLEY_SPAN        512ULL           /* 2^9 */
#define BREP_XFORM_QUAT_BOUND         128ULL           /* 2^7 */
#define BREP_XFORM_QUAT_SPAN          256ULL           /* 2^8 */
#define BREP_XFORM_MIRROR_N2_MAX      65536LL          /* 2^16 */
#define BREP_XFORM_PLANE_D26_BOUND    67108864ULL      /* 2^26 */
#define BREP_XFORM_PLANE_D26_SPAN     134217728ULL     /* 2^27 */
#define BREP_XFORM_PLANE_D38_BOUND    274877906944ULL  /* 2^38 */
#define BREP_XFORM_PLANE_D38_SPAN     549755813888ULL  /* 2^39 */

/* 128-byte LP64 ABI-locked scaled orthogonal/mirror affine transform: x |-> (M x + t) / s. */
typedef struct {
  i64 m[9];     /* offset 0..71:  row-major 3x3 integer matrix M (|m[i]| <= 2^18) */
  i64 s;        /* offset 72:     positive common scale denominator (1 <= s <= 2^18) */
  i64 tx;       /* offset 80:     translation numerator x (|tx| <= 2^18) */
  i64 ty;       /* offset 88:     translation numerator y (|ty| <= 2^18) */
  i64 tz;       /* offset 96:     translation numerator z (|tz| <= 2^18) */
  i64 det_sign; /* offset 104:    +1 rigid, -1 mirror, 0 unset */
  i64 pad0;     /* offset 112:    reserved */
  i64 pad1;     /* offset 120:    reserved */
} BrepXformMat3;

_Static_assert(sizeof(BrepXformMat3) == 128, \"BrepXformMat3 must be 128 bytes\");
_Static_assert(offsetof(BrepXformMat3, m) == 0, \"BrepXformMat3.m\");
_Static_assert(offsetof(BrepXformMat3, s) == 72, \"BrepXformMat3.s\");
_Static_assert(offsetof(BrepXformMat3, tx) == 80, \"BrepXformMat3.tx\");
_Static_assert(offsetof(BrepXformMat3, ty) == 88, \"BrepXformMat3.ty\");
_Static_assert(offsetof(BrepXformMat3, tz) == 96, \"BrepXformMat3.tz\");
_Static_assert(offsetof(BrepXformMat3, det_sign) == 104, \"BrepXformMat3.det_sign\");
_Static_assert(offsetof(BrepXformMat3, pad0) == 112, \"BrepXformMat3.pad0\");
_Static_assert(offsetof(BrepXformMat3, pad1) == 120, \"BrepXformMat3.pad1\");

/* 32-byte LP64 ABI-locked homogeneous rational 3D vertex (stride 32 = 2^5). */
typedef struct {
  i64 x; /* offset 0  */
  i64 y; /* offset 8  */
  i64 z; /* offset 16 */
  i64 w; /* offset 24: positive denominator (input 1, output mat->s) */
} BrepXformVert;

_Static_assert(sizeof(BrepXformVert) == 32, \"BrepXformVert must be 32 bytes\");
_Static_assert(offsetof(BrepXformVert, x) == 0, \"BrepXformVert.x\");
_Static_assert(offsetof(BrepXformVert, y) == 8, \"BrepXformVert.y\");
_Static_assert(offsetof(BrepXformVert, z) == 16, \"BrepXformVert.z\");
_Static_assert(offsetof(BrepXformVert, w) == 24, \"BrepXformVert.w\");

/* 64-byte LP64 ABI-locked outward plane & TopoName lineage record (stride 64 = 2^6). */
typedef struct {
  i64 a;           /* offset 0  */
  i64 b;           /* offset 8  */
  i64 c;           /* offset 16 */
  i64 d;           /* offset 24 */
  i64 scale;       /* offset 32: input 1, output mat->s */
  u64 instance_id; /* offset 40: TopoName instance index */
  u64 src_face_id; /* offset 48: TopoName source face index */
  u64 mirror_flip; /* offset 56: TopoName mirror flag (0 rigid, 1 mirror) */
} BrepXformPlane;

_Static_assert(sizeof(BrepXformPlane) == 64, \"BrepXformPlane must be 64 bytes\");
_Static_assert(offsetof(BrepXformPlane, a) == 0, \"BrepXformPlane.a\");
_Static_assert(offsetof(BrepXformPlane, b) == 8, \"BrepXformPlane.b\");
_Static_assert(offsetof(BrepXformPlane, c) == 16, \"BrepXformPlane.c\");
_Static_assert(offsetof(BrepXformPlane, d) == 24, \"BrepXformPlane.d\");
_Static_assert(offsetof(BrepXformPlane, scale) == 32, \"BrepXformPlane.scale\");
_Static_assert(offsetof(BrepXformPlane, instance_id) == 40, \"BrepXformPlane.instance_id\");
_Static_assert(offsetof(BrepXformPlane, src_face_id) == 48, \"BrepXformPlane.src_face_id\");
_Static_assert(offsetof(BrepXformPlane, mirror_flip) == 56, \"BrepXformPlane.mirror_flip\");

/* 64-byte LP64 ABI-locked closed 2-manifold half-edge (stride 64 = 2^6). */
typedef struct {
  u64 v0;    /* offset 0  */
  u64 v1;    /* offset 8  */
  u64 twin;  /* offset 16 */
  u64 next;  /* offset 24 */
  u64 prev;  /* offset 32 */
  u64 face;  /* offset 40 */
  u64 edge;  /* offset 48 */
  u64 flags; /* offset 56: 0 rigid, 1 mirror-reversed */
} BrepXformHe;

_Static_assert(sizeof(BrepXformHe) == 64, \"BrepXformHe must be 64 bytes\");
_Static_assert(offsetof(BrepXformHe, v0) == 0, \"BrepXformHe.v0\");
_Static_assert(offsetof(BrepXformHe, v1) == 8, \"BrepXformHe.v1\");
_Static_assert(offsetof(BrepXformHe, twin) == 16, \"BrepXformHe.twin\");
_Static_assert(offsetof(BrepXformHe, next) == 24, \"BrepXformHe.next\");
_Static_assert(offsetof(BrepXformHe, prev) == 32, \"BrepXformHe.prev\");
_Static_assert(offsetof(BrepXformHe, face) == 40, \"BrepXformHe.face\");
_Static_assert(offsetof(BrepXformHe, edge) == 48, \"BrepXformHe.edge\");
_Static_assert(offsetof(BrepXformHe, flags) == 56, \"BrepXformHe.flags\");

/* 64-byte LP64 ABI-locked read-only input B-Rep shell descriptor. */
typedef struct {
  const BrepXformVert  *verts;   /* offset 0  */
  u64                   n_verts; /* offset 8  */
  const BrepXformPlane *planes;  /* offset 16 */
  u64                   n_faces; /* offset 24 */
  const BrepXformHe    *hes;     /* offset 32 */
  u64                   n_he;    /* offset 40 */
  u64                   n_edges; /* offset 48 */
  u64                   pad;     /* offset 56 */
} BrepXformShellIn;

_Static_assert(sizeof(BrepXformShellIn) == 64, \"BrepXformShellIn must be 64 bytes\");
_Static_assert(offsetof(BrepXformShellIn, verts) == 0, \"BrepXformShellIn.verts\");
_Static_assert(offsetof(BrepXformShellIn, n_verts) == 8, \"BrepXformShellIn.n_verts\");
_Static_assert(offsetof(BrepXformShellIn, planes) == 16, \"BrepXformShellIn.planes\");
_Static_assert(offsetof(BrepXformShellIn, n_faces) == 24, \"BrepXformShellIn.n_faces\");
_Static_assert(offsetof(BrepXformShellIn, hes) == 32, \"BrepXformShellIn.hes\");
_Static_assert(offsetof(BrepXformShellIn, n_he) == 40, \"BrepXformShellIn.n_he\");
_Static_assert(offsetof(BrepXformShellIn, n_edges) == 48, \"BrepXformShellIn.n_edges\");
_Static_assert(offsetof(BrepXformShellIn, pad) == 56, \"BrepXformShellIn.pad\");

/* 96-byte LP64 ABI-locked mutable output B-Rep shell buffer descriptor. */
typedef struct {
  BrepXformVert  *verts;     /* offset 0  */
  u64             cap_verts; /* offset 8  */
  u64             n_verts;   /* offset 16 */
  BrepXformPlane *planes;    /* offset 24 */
  u64             cap_faces; /* offset 32 */
  u64             n_faces;   /* offset 40 */
  BrepXformHe    *hes;       /* offset 48 */
  u64             cap_he;    /* offset 56 */
  u64             n_he;      /* offset 64 */
  u64             n_edges;   /* offset 72 */
  i64             det_sign;  /* offset 80: +1 rigid/array, -1 mirror */
  u64             pad;       /* offset 88 */
} BrepXformShellOut;

_Static_assert(sizeof(BrepXformShellOut) == 96, \"BrepXformShellOut must be 96 bytes\");
_Static_assert(offsetof(BrepXformShellOut, verts) == 0, \"BrepXformShellOut.verts\");
_Static_assert(offsetof(BrepXformShellOut, cap_verts) == 8, \"BrepXformShellOut.cap_verts\");
_Static_assert(offsetof(BrepXformShellOut, n_verts) == 16, \"BrepXformShellOut.n_verts\");
_Static_assert(offsetof(BrepXformShellOut, planes) == 24, \"BrepXformShellOut.planes\");
_Static_assert(offsetof(BrepXformShellOut, cap_faces) == 32, \"BrepXformShellOut.cap_faces\");
_Static_assert(offsetof(BrepXformShellOut, n_faces) == 40, \"BrepXformShellOut.n_faces\");
_Static_assert(offsetof(BrepXformShellOut, hes) == 48, \"BrepXformShellOut.hes\");
_Static_assert(offsetof(BrepXformShellOut, cap_he) == 56, \"BrepXformShellOut.cap_he\");
_Static_assert(offsetof(BrepXformShellOut, n_he) == 64, \"BrepXformShellOut.n_he\");
_Static_assert(offsetof(BrepXformShellOut, n_edges) == 72, \"BrepXformShellOut.n_edges\");
_Static_assert(offsetof(BrepXformShellOut, det_sign) == 80, \"BrepXformShellOut.det_sign\");
_Static_assert(offsetof(BrepXformShellOut, pad) == 88, \"BrepXformShellOut.pad\");

#endif
"

brep_c0! brepXformProd "
#include \"brep_xform_prod_types.h\"

/* Helper 1: Classify scaled orthogonal matrix: 1 = rigid (+s^3), 2 = mirror (-s^3), 0 = invalid. */
u64 brep_xform_mat_det_sign(const BrepXformMat3 *mat) {
  i64 s = mat->s;
  if (s < 1LL || s > 262144LL) return 0ULL;
  i64 m00 = mat->m[0];
  i64 m01 = mat->m[1];
  i64 m02 = mat->m[2];
  i64 m10 = mat->m[3];
  i64 m11 = mat->m[4];
  i64 m12 = mat->m[5];
  i64 m20 = mat->m[6];
  i64 m21 = mat->m[7];
  i64 m22 = mat->m[8];
  i64 tx = mat->tx;
  i64 ty = mat->ty;
  i64 tz = mat->tz;
  if (((u64)m00 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m01 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m02 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m10 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m11 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m12 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m20 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m21 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)m22 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)tx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)ty + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  if (((u64)tz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return 0ULL;
  i64 s2 = s * s;
  if (m00 * m00 + m10 * m10 + m20 * m20 != s2) return 0ULL;
  if (m01 * m01 + m11 * m11 + m21 * m21 != s2) return 0ULL;
  if (m02 * m02 + m12 * m12 + m22 * m22 != s2) return 0ULL;
  if (m00 * m01 + m10 * m11 + m20 * m21 != 0LL) return 0ULL;
  if (m00 * m02 + m10 * m12 + m20 * m22 != 0LL) return 0ULL;
  if (m01 * m02 + m11 * m12 + m21 * m22 != 0LL) return 0ULL;
  i64 c0 = m11 * m22 - m12 * m21;
  i64 c1 = m10 * m22 - m12 * m20;
  i64 c2 = m10 * m21 - m11 * m20;
  i64 det = m00 * c0 - m01 * c1 + m02 * c2;
  i64 s3 = s2 * s;
  if (det == s3) return 1ULL;
  if (det == (0LL - s3)) return 2ULL;
  return 0ULL;
}

/* 1. Validate scaled orthogonal/mirror matrix and write *det_sign_out (+1, -1, or 0). */
u64 brep_xform_check_ortho_mat(const BrepXformMat3 *mat, i64 *det_sign_out) {
  u64 kind = brep_xform_mat_det_sign(mat);
  if (kind == 1ULL) {
    *det_sign_out = 1LL;
    return BREP_OK;
  }
  if (kind == 2ULL) {
    *det_sign_out = 0LL - 1LL;
    return BREP_OK;
  }
  *det_sign_out = 0LL;
  return BREP_ERR_CERT_FAIL;
}

/* 2. Exact Z-axis Cayley rational rotation about (cx, cy, cz) with t = p / q. */
u64 brep_xform_make_cayley_rot_z(i64 p, i64 q, i64 cx, i64 cy, i64 cz, BrepXformMat3 *out) {
  if (((u64)p + BREP_XFORM_CAYLEY_BOUND) > BREP_XFORM_CAYLEY_SPAN) return BREP_ERR_CERT_FAIL;
  if (q < 1LL || q > 256LL) return BREP_ERR_CERT_FAIL;
  if (((u64)cx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cy + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 pp = p * p;
  i64 qq = q * q;
  i64 s = pp + qq;
  i64 cn = qq - pp;
  i64 sn = 2LL * p * q;
  i64 tx = s * cx - (cn * cx - sn * cy);
  i64 ty = s * cy - (sn * cx + cn * cy);
  if (((u64)tx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ty + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  out->m[0] = cn;
  out->m[1] = 0LL - sn;
  out->m[2] = 0LL;
  out->m[3] = sn;
  out->m[4] = cn;
  out->m[5] = 0LL;
  out->m[6] = 0LL;
  out->m[7] = 0LL;
  out->m[8] = s;
  out->s = s;
  out->tx = tx;
  out->ty = ty;
  out->tz = 0LL;
  out->det_sign = 1LL;
  out->pad0 = 0LL;
  out->pad1 = 0LL;
  return BREP_OK;
}

/* 3. Exact arbitrary-axis Euler-Rodrigues / Cayley quaternion SO(3) rotation matrix. */
u64 brep_xform_make_cayley_quat(i64 w, i64 x, i64 y, i64 z, BrepXformMat3 *out) {
  if (((u64)w + BREP_XFORM_QUAT_BOUND) > BREP_XFORM_QUAT_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)x + BREP_XFORM_QUAT_BOUND) > BREP_XFORM_QUAT_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)y + BREP_XFORM_QUAT_BOUND) > BREP_XFORM_QUAT_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)z + BREP_XFORM_QUAT_BOUND) > BREP_XFORM_QUAT_SPAN) return BREP_ERR_CERT_FAIL;
  i64 ww = w * w;
  i64 xx = x * x;
  i64 yy = y * y;
  i64 zz = z * z;
  i64 s = ww + xx + yy + zz;
  if (s <= 0LL) return BREP_ERR_CERT_FAIL;
  out->m[0] = ww + xx - yy - zz;
  out->m[1] = 2LL * (x * y - w * z);
  out->m[2] = 2LL * (x * z + w * y);
  out->m[3] = 2LL * (x * y + w * z);
  out->m[4] = ww - xx + yy - zz;
  out->m[5] = 2LL * (y * z - w * x);
  out->m[6] = 2LL * (x * z - w * y);
  out->m[7] = 2LL * (y * z + w * x);
  out->m[8] = ww - xx - yy + zz;
  out->s = s;
  out->tx = 0LL;
  out->ty = 0LL;
  out->tz = 0LL;
  out->det_sign = 1LL;
  out->pad0 = 0LL;
  out->pad1 = 0LL;
  return BREP_OK;
}

/* 4. Exact Householder reflection across nx*x + ny*y + nz*z = d (det = -s^3). */
u64 brep_xform_make_mirror_plane(i64 nx, i64 ny, i64 nz, i64 d, BrepXformMat3 *out) {
  if (((u64)nx + BREP_XFORM_CAYLEY_BOUND) > BREP_XFORM_CAYLEY_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ny + BREP_XFORM_CAYLEY_BOUND) > BREP_XFORM_CAYLEY_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)nz + BREP_XFORM_CAYLEY_BOUND) > BREP_XFORM_CAYLEY_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)d + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 n2 = nx * nx + ny * ny + nz * nz;
  if (n2 <= 0LL || n2 > BREP_XFORM_MIRROR_N2_MAX) return BREP_ERR_CERT_FAIL;
  i64 dnx = d * nx;
  i64 dny = d * ny;
  i64 dnz = d * nz;
  i64 tx = dnx + dnx;
  i64 ty = dny + dny;
  i64 tz = dnz + dnz;
  if (((u64)tx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ty + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)tz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  out->m[0] = n2 - 2LL * nx * nx;
  out->m[1] = 0LL - 2LL * nx * ny;
  out->m[2] = 0LL - 2LL * nx * nz;
  out->m[3] = 0LL - 2LL * ny * nx;
  out->m[4] = n2 - 2LL * ny * ny;
  out->m[5] = 0LL - 2LL * ny * nz;
  out->m[6] = 0LL - 2LL * nz * nx;
  out->m[7] = 0LL - 2LL * nz * ny;
  out->m[8] = n2 - 2LL * nz * nz;
  out->s = n2;
  out->tx = tx;
  out->ty = ty;
  out->tz = tz;
  out->det_sign = 0LL - 1LL;
  out->pad0 = 0LL;
  out->pad1 = 0LL;
  return BREP_OK;
}

/* 5. Exact scaled orthogonal affine composition out = a o b (fail-closed on overflow). */
u64 brep_xform_compose_mat(const BrepXformMat3 *a, const BrepXformMat3 *b, BrepXformMat3 *out) {
  u64 ka = brep_xform_mat_det_sign(a);
  if (ka == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 kb = brep_xform_mat_det_sign(b);
  if (kb == 0ULL) return BREP_ERR_CERT_FAIL;
  i64 as = a->s;
  i64 bs = b->s;
  i64 cs = as * bs;
  if (cs < 1LL || cs > 262144LL) return BREP_ERR_CERT_FAIL;
  i64 a00 = a->m[0ULL];
  i64 a01 = a->m[1ULL];
  i64 a02 = a->m[2ULL];
  i64 a10 = a->m[3ULL];
  i64 a11 = a->m[4ULL];
  i64 a12 = a->m[5ULL];
  i64 a20 = a->m[6ULL];
  i64 a21 = a->m[7ULL];
  i64 a22 = a->m[8ULL];
  i64 b00 = b->m[0ULL];
  i64 b01 = b->m[1ULL];
  i64 b02 = b->m[2ULL];
  i64 b10 = b->m[3ULL];
  i64 b11 = b->m[4ULL];
  i64 b12 = b->m[5ULL];
  i64 b20 = b->m[6ULL];
  i64 b21 = b->m[7ULL];
  i64 b22 = b->m[8ULL];
  i64 btx = b->tx;
  i64 bty = b->ty;
  i64 btz = b->tz;
  i64 c00 = a00 * b00 + a01 * b10 + a02 * b20;
  i64 c01 = a00 * b01 + a01 * b11 + a02 * b21;
  i64 c02 = a00 * b02 + a01 * b12 + a02 * b22;
  i64 c10 = a10 * b00 + a11 * b10 + a12 * b20;
  i64 c11 = a10 * b01 + a11 * b11 + a12 * b21;
  i64 c12 = a10 * b02 + a11 * b12 + a12 * b22;
  i64 c20 = a20 * b00 + a21 * b10 + a22 * b20;
  i64 c21 = a20 * b01 + a21 * b11 + a22 * b21;
  i64 c22 = a20 * b02 + a21 * b12 + a22 * b22;
  i64 ctx = a00 * btx + a01 * bty + a02 * btz + bs * a->tx;
  i64 cty = a10 * btx + a11 * bty + a12 * btz + bs * a->ty;
  i64 ctz = a20 * btx + a21 * bty + a22 * btz + bs * a->tz;
  if (((u64)c00 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c01 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c02 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c10 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c11 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c12 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c20 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c21 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)c22 + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ctx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)cty + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)ctz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  i64 cdet = 1LL;
  if (ka != kb) cdet = 0LL - 1LL;
  out->m[0ULL] = c00;
  out->m[1ULL] = c01;
  out->m[2ULL] = c02;
  out->m[3ULL] = c10;
  out->m[4ULL] = c11;
  out->m[5ULL] = c12;
  out->m[6ULL] = c20;
  out->m[7ULL] = c21;
  out->m[8ULL] = c22;
  out->s = cs;
  out->tx = ctx;
  out->ty = cty;
  out->tz = ctz;
  out->det_sign = cdet;
  out->pad0 = 0LL;
  out->pad1 = 0LL;
  return BREP_OK;
}

/* Helper 2: Validate normalized vertex array (|x,y,z| <= 2^18, w == 1). */
u64 brep_xform_check_verts_wf(const BrepXformVert *verts, u64 n_verts) {
  if (n_verts > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_verts) {
    i64 vx = verts[i].x;
    i64 vy = verts[i].y;
    i64 vz = verts[i].z;
    i64 vw = verts[i].w;
    if (((u64)vx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vy + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)vz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (vw != 1LL) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* Helper 3: Validate normalized plane array (non-zero normal, scale == 1, d bounded). */
u64 brep_xform_check_planes_wf(const BrepXformPlane *planes, u64 n_faces, u64 scaled) {
  if (n_faces > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_faces) {
    i64 pa = planes[i].a;
    i64 pb = planes[i].b;
    i64 pc = planes[i].c;
    i64 pd = planes[i].d;
    i64 psc = planes[i].scale;
    if (((u64)pa + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pb + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pc + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
    if ((((u64)pa | (u64)pb) | (u64)pc) == 0ULL) return BREP_ERR_CERT_FAIL;
    if (psc != 1LL) return BREP_ERR_CERT_FAIL;
    if (scaled == 0ULL) {
      if (((u64)pd + BREP_XFORM_PLANE_D38_BOUND) > BREP_XFORM_PLANE_D38_SPAN) {
        return BREP_ERR_CERT_FAIL;
      }
    } else {
      if (((u64)pd + BREP_XFORM_PLANE_D26_BOUND) > BREP_XFORM_PLANE_D26_SPAN) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 6. Apply validated XformMat3 to n_verts vertices: dst[i] = (M * src[i] + t, s). */
u64 brep_xform_apply_points(const BrepXformMat3 *mat, const BrepXformVert *src,
                            u64 n_verts, BrepXformVert *dst, u64 cap) {
  if (brep_xform_mat_det_sign(mat) == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_verts > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (n_verts > cap) return BREP_ERR_CAPACITY;
  if (brep_xform_check_verts_wf(src, n_verts) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 m00 = mat->m[0];
  i64 m01 = mat->m[1];
  i64 m02 = mat->m[2];
  i64 m10 = mat->m[3];
  i64 m11 = mat->m[4];
  i64 m12 = mat->m[5];
  i64 m20 = mat->m[6];
  i64 m21 = mat->m[7];
  i64 m22 = mat->m[8];
  i64 s = mat->s;
  i64 tx = mat->tx;
  i64 ty = mat->ty;
  i64 tz = mat->tz;
  u64 i = 0ULL;
  while (i < n_verts) {
    i64 vx = src[i].x;
    i64 vy = src[i].y;
    i64 vz = src[i].z;
    dst[i].x = m00 * vx + m01 * vy + m02 * vz + tx;
    dst[i].y = m10 * vx + m11 * vy + m12 * vz + ty;
    dst[i].z = m20 * vx + m21 * vy + m22 * vz + tz;
    dst[i].w = s;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 7. Apply validated XformMat3 to n_faces outward planes + emit TopoName lineage tags. */
u64 brep_xform_apply_planes(const BrepXformMat3 *mat, const BrepXformPlane *src,
                            u64 n_faces, BrepXformPlane *dst, u64 cap, u64 instance_id) {
  u64 kind = brep_xform_mat_det_sign(mat);
  if (kind == 0ULL) return BREP_ERR_CERT_FAIL;
  if (n_faces > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (n_faces > cap) return BREP_ERR_CAPACITY;
  i64 s = mat->s;
  u64 scaled = 0ULL;
  if (s != 1LL) scaled = 1ULL;
  if (brep_xform_check_planes_wf(src, n_faces, scaled) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 m00 = mat->m[0];
  i64 m01 = mat->m[1];
  i64 m02 = mat->m[2];
  i64 m10 = mat->m[3];
  i64 m11 = mat->m[4];
  i64 m12 = mat->m[5];
  i64 m20 = mat->m[6];
  i64 m21 = mat->m[7];
  i64 m22 = mat->m[8];
  i64 s2 = s * s;
  i64 tx = mat->tx;
  i64 ty = mat->ty;
  i64 tz = mat->tz;
  u64 mir = 0ULL;
  if (kind == 2ULL) mir = 1ULL;
  u64 i = 0ULL;
  while (i < n_faces) {
    i64 pa = src[i].a;
    i64 pb = src[i].b;
    i64 pc = src[i].c;
    i64 pd = src[i].d;
    u64 sfid = src[i].src_face_id;
    i64 na = m00 * pa + m01 * pb + m02 * pc;
    i64 nb = m10 * pa + m11 * pb + m12 * pc;
    i64 nc = m20 * pa + m21 * pb + m22 * pc;
    i64 nd = s2 * pd - (na * tx + nb * ty + nc * tz);
    dst[i].a = na;
    dst[i].b = nb;
    dst[i].c = nc;
    dst[i].d = nd;
    dst[i].scale = s;
    dst[i].instance_id = instance_id;
    dst[i].src_face_id = sfid;
    dst[i].mirror_flip = mir;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 8. Verify closed 2-manifold half-edge table watertightness (twins, next/prev, face loops). */
u64 brep_xform_check_shell_watertight(const BrepXformHe *hes, u64 n_he,
                                      u64 n_verts, u64 n_faces, u64 n_edges) {
  if (n_he == 0ULL || n_he > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (n_verts == 0ULL || n_verts > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (n_faces == 0ULL || n_faces > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  if (n_edges == 0ULL || n_edges > BREP_XFORM_MAX_COUNT) return BREP_ERR_CERT_FAIL;
  u64 i = 0ULL;
  while (i < n_he) {
    u64 v0 = hes[i].v0;
    u64 v1 = hes[i].v1;
    u64 tw = hes[i].twin;
    u64 nx = hes[i].next;
    u64 pv = hes[i].prev;
    u64 fc = hes[i].face;
    u64 ed = hes[i].edge;
    if (v0 >= n_verts || v1 >= n_verts || v0 == v1) return BREP_ERR_CERT_FAIL;
    if (fc >= n_faces || ed >= n_edges) return BREP_ERR_CERT_FAIL;
    if (tw >= n_he || tw == i) return BREP_ERR_CERT_FAIL;
    if (nx >= n_he || nx == i) return BREP_ERR_CERT_FAIL;
    if (pv >= n_he || pv == i) return BREP_ERR_CERT_FAIL;
    if (hes[tw].twin != i) return BREP_ERR_CERT_FAIL;
    if (hes[tw].v0 != v1 || hes[tw].v1 != v0) return BREP_ERR_CERT_FAIL;
    if (hes[tw].edge != ed) return BREP_ERR_CERT_FAIL;
    if (hes[nx].prev != i || hes[pv].next != i) return BREP_ERR_CERT_FAIL;
    if (hes[nx].v0 != v1 || hes[nx].face != fc) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* Helper 4: Emit shifted half-edges for copy_idx (reversing face cycles when mirror_flag != 0). */
u64 brep_xform_emit_he_copy(const BrepXformShellIn *src, BrepXformHe *dst,
                            u64 copy_idx, u64 mirror_flag) {
  const BrepXformHe *hes = src->hes;
  u64 n_he = src->n_he;
  u64 v_off = copy_idx * src->n_verts;
  u64 f_off = copy_idx * src->n_faces;
  u64 he_off = copy_idx * n_he;
  u64 e_off = copy_idx * src->n_edges;
  u64 i = 0ULL;
  while (i < n_he) {
    u64 v0 = hes[i].v0;
    u64 v1 = hes[i].v1;
    u64 tw = hes[i].twin;
    u64 nx = hes[i].next;
    u64 pv = hes[i].prev;
    u64 fc = hes[i].face;
    u64 ed = hes[i].edge;
    if (mirror_flag == 0ULL) {
      dst[i].v0 = v0 + v_off;
      dst[i].v1 = v1 + v_off;
      dst[i].twin = tw + he_off;
      dst[i].next = nx + he_off;
      dst[i].prev = pv + he_off;
      dst[i].face = fc + f_off;
      dst[i].edge = ed + e_off;
      dst[i].flags = 0ULL;
    } else {
      dst[i].v0 = v1 + v_off;
      dst[i].v1 = v0 + v_off;
      dst[i].twin = tw + he_off;
      dst[i].next = pv + he_off;
      dst[i].prev = nx + he_off;
      dst[i].face = fc + f_off;
      dst[i].edge = ed + e_off;
      dst[i].flags = 1ULL;
    }
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 9. Produce watertight transformed or det = -1 cycle-reversed mirrored B-Rep shell. */
u64 brep_xform_produce_shell(const BrepXformShellIn *src, const BrepXformMat3 *mat,
                             u64 instance_id, BrepXformShellOut *out) {
  u64 kind = brep_xform_mat_det_sign(mat);
  if (kind == 0ULL) return BREP_ERR_CERT_FAIL;
  u64 n_v = src->n_verts;
  u64 n_f = src->n_faces;
  u64 n_he = src->n_he;
  u64 n_e = src->n_edges;
  if (brep_xform_check_shell_watertight(src->hes, n_he, n_v, n_f, n_e) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (n_v > out->cap_verts || n_f > out->cap_faces || n_he > out->cap_he) {
    return BREP_ERR_CAPACITY;
  }
  if (brep_xform_check_verts_wf(src->verts, n_v) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 scaled = 0ULL;
  if (mat->s != 1LL) scaled = 1ULL;
  if (brep_xform_check_planes_wf(src->planes, n_f, scaled) != BREP_OK) return BREP_ERR_CERT_FAIL;
  u64 rc_v = brep_xform_apply_points(mat, src->verts, n_v, out->verts, out->cap_verts);
  if (rc_v != BREP_OK) return rc_v;
  u64 rc_p = brep_xform_apply_planes(mat, src->planes, n_f, out->planes, out->cap_faces,
                                     instance_id);
  if (rc_p != BREP_OK) return rc_p;
  u64 mir = 0ULL;
  i64 dsign = 1LL;
  if (kind == 2ULL) {
    mir = 1ULL;
    dsign = 0LL - 1LL;
  }
  brep_xform_emit_he_copy(src, out->hes, 0ULL, mir);
  out->n_verts = n_v;
  out->n_faces = n_f;
  out->n_he = n_he;
  out->n_edges = n_e;
  out->det_sign = dsign;
  return BREP_OK;
}

/* Helper 5: Emit translated vertex copy for linear array. */
u64 brep_xform_shift_copy_verts(const BrepXformVert *src, u64 n_verts,
                                BrepXformVert *dst, i64 sx, i64 sy, i64 sz) {
  u64 i = 0ULL;
  while (i < n_verts) {
    dst[i].x = src[i].x + sx;
    dst[i].y = src[i].y + sy;
    dst[i].z = src[i].z + sz;
    dst[i].w = 1LL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* Helper 6: Emit translated plane copy + TopoName tags for linear array copy k. */
u64 brep_xform_shift_copy_planes(const BrepXformShellIn *src, BrepXformPlane *dst,
                                 u64 copy_idx, i64 dx, i64 dy, i64 dz) {
  const BrepXformPlane *pls = src->planes;
  u64 n_f = src->n_faces;
  i64 k = (i64)copy_idx;
  i64 sx = k * dx;
  i64 sy = k * dy;
  i64 sz = k * dz;
  u64 i = 0ULL;
  while (i < n_f) {
    i64 pa = pls[i].a;
    i64 pb = pls[i].b;
    i64 pc = pls[i].c;
    i64 pd = pls[i].d;
    u64 sfid = pls[i].src_face_id;
    dst[i].a = pa;
    dst[i].b = pb;
    dst[i].c = pc;
    dst[i].d = pd - (pa * sx + pb * sy + pc * sz);
    dst[i].scale = 1LL;
    dst[i].instance_id = copy_idx;
    dst[i].src_face_id = sfid;
    dst[i].mirror_flip = 0ULL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 10. Produce watertight n_copies disjoint-ID linear-array B-Rep shell along (dx, dy, dz). */
u64 brep_xform_produce_linear_array(const BrepXformShellIn *src, i64 dx, i64 dy, i64 dz,
                                    u64 n_copies, BrepXformShellOut *out) {
  if (n_copies == 0ULL || n_copies > BREP_XFORM_MAX_COPIES) return BREP_ERR_CERT_FAIL;
  if (((u64)dx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)dy + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)dz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (n_copies > 1ULL && (((u64)dx | (u64)dy) | (u64)dz) == 0ULL) return BREP_ERR_CERT_FAIL;
  i64 nc_i = (i64)n_copies;
  i64 max_dx = nc_i * dx - dx;
  i64 max_dy = nc_i * dy - dy;
  i64 max_dz = nc_i * dz - dz;
  if (((u64)max_dx + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)max_dy + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  if (((u64)max_dz + BREP_XFORM_COORD_BOUND) > BREP_XFORM_COORD_SPAN) return BREP_ERR_CERT_FAIL;
  u64 n_v = src->n_verts;
  u64 n_f = src->n_faces;
  u64 n_he = src->n_he;
  u64 n_e = src->n_edges;
  if (brep_xform_check_shell_watertight(src->hes, n_he, n_v, n_f, n_e) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 tot_v = n_copies * n_v;
  u64 tot_f = n_copies * n_f;
  u64 tot_he = n_copies * n_he;
  u64 tot_e = n_copies * n_e;
  if (tot_v > BREP_XFORM_MAX_COUNT || tot_f > BREP_XFORM_MAX_COUNT ||
      tot_he > BREP_XFORM_MAX_COUNT || tot_e > BREP_XFORM_MAX_COUNT) {
    return BREP_ERR_CAPACITY;
  }
  if (tot_v > out->cap_verts || tot_f > out->cap_faces || tot_he > out->cap_he) {
    return BREP_ERR_CAPACITY;
  }
  if (brep_xform_check_verts_wf(src->verts, n_v) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_xform_check_planes_wf(src->planes, n_f, 0ULL) != BREP_OK) return BREP_ERR_CERT_FAIL;
  BrepXformVert *dst_v = out->verts;
  BrepXformPlane *dst_p = out->planes;
  BrepXformHe *dst_h = out->hes;
  u64 k = 0ULL;
  while (k < n_copies) {
    i64 ki = (i64)k;
    brep_xform_shift_copy_verts(src->verts, n_v, &dst_v[k * n_v], ki * dx, ki * dy, ki * dz);
    brep_xform_shift_copy_planes(src, &dst_p[k * n_f], k, dx, dy, dz);
    brep_xform_emit_he_copy(src, &dst_h[k * n_he], k, 0ULL);
    k = k + 1ULL;
  }
  out->n_verts = tot_v;
  out->n_faces = tot_f;
  out->n_he = tot_he;
  out->n_edges = tot_e;
  out->det_sign = 1LL;
  return BREP_OK;
}

/* 11. Produce watertight n_copies disjoint-ID polar-array B-Rep shell from validated SO(3) mats. */
u64 brep_xform_produce_polar_array(const BrepXformShellIn *src, const BrepXformMat3 *mats,
                                   u64 n_copies, BrepXformShellOut *out) {
  if (n_copies == 0ULL || n_copies > BREP_XFORM_MAX_COPIES) return BREP_ERR_CERT_FAIL;
  u64 n_v = src->n_verts;
  u64 n_f = src->n_faces;
  u64 n_he = src->n_he;
  u64 n_e = src->n_edges;
  if (brep_xform_check_shell_watertight(src->hes, n_he, n_v, n_f, n_e) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 tot_v = n_copies * n_v;
  u64 tot_f = n_copies * n_f;
  u64 tot_he = n_copies * n_he;
  u64 tot_e = n_copies * n_e;
  if (tot_v > BREP_XFORM_MAX_COUNT || tot_f > BREP_XFORM_MAX_COUNT ||
      tot_he > BREP_XFORM_MAX_COUNT || tot_e > BREP_XFORM_MAX_COUNT) {
    return BREP_ERR_CAPACITY;
  }
  if (tot_v > out->cap_verts || tot_f > out->cap_faces || tot_he > out->cap_he) {
    return BREP_ERR_CAPACITY;
  }
  u64 any_scaled = 0ULL;
  u64 k = 0ULL;
  while (k < n_copies) {
    if (brep_xform_mat_det_sign(&mats[k]) != 1ULL) return BREP_ERR_CERT_FAIL;
    if (mats[k].s != 1LL) any_scaled = 1ULL;
    k = k + 1ULL;
  }
  if (brep_xform_check_verts_wf(src->verts, n_v) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_xform_check_planes_wf(src->planes, n_f, any_scaled) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  BrepXformVert *dst_v = out->verts;
  BrepXformPlane *dst_p = out->planes;
  BrepXformHe *dst_h = out->hes;
  k = 0ULL;
  while (k < n_copies) {
    brep_xform_apply_points(&mats[k], src->verts, n_v, &dst_v[k * n_v], n_v);
    brep_xform_apply_planes(&mats[k], src->planes, n_f, &dst_p[k * n_f], n_f, k);
    brep_xform_emit_he_copy(src, &dst_h[k * n_he], k, 0ULL);
    k = k + 1ULL;
  }
  out->n_verts = tot_v;
  out->n_faces = tot_f;
  out->n_he = tot_he;
  out->n_edges = tot_e;
  out->det_sign = 1LL;
  return BREP_OK;
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Phase 6 P6-1 XformProd C0 module (`17` fns). -/
def brepXformProdMod : Module :=
  { fns := brepXformProd_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.XformProd
