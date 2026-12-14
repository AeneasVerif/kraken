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
# Phase-2 Pure-GPR Minkowski Offset, Tangency & Bounds Certificate Checker
  (`BRep/Src/MinkowskiCert.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero floats, zero recursion, `<= 4` GPR args/fn Extended C0 kernel:
* `brep_mink_check_offset_plane`: verifies exact parallel outward offset distance
  `(d1 - d0)^2 * r_den^2 == r_num^2 * ||N||^2` with `d1 > d0`, `||N||^2 > 0`, and overflow-safe
  coordinate bounds `<= 16384`.
* `brep_mink_check_cyl_edge`: verifies cylinder-edge seam foot orthogonality `(P - A) · D == 0`,
  exact radial distance `||P - A||^2 * r_den^2 == r_num^2`, and `G^1` outward tangency
  `(P - A) × N == 0`, `(P - A) · N > 0`.
* `brep_mink_check_sphere_corner`: verifies sphere-corner seam incidence
  `||P - V||^2 * r_den^2 == r_num^2` and `G^1` outward tangency `(P - V) × N == 0`,
  `(P - V) · N > 0`.
* `brep_check_minkowski_offset`: array certifier rejecting empty arrays (`n_certs == 0`) and
  dispatching every entry by `kind` (`0 = OFFSET_PLANE`, `1 = CYL_EDGE`, `2 = SPHERE_CORNER`,
  else fail-closed `0`).
* `brep_mink_check_bounds_monotone`: exact non-empty AABB monotonicity certifier for `DILATE`,
  `ERODE`, `OPEN_CLOSE`, and `SHELL_CAVITY` (wall clearance `>= r` on all 6 axes).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.MinkowskiCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_mink_cert_types.h" "
#ifndef LEANQBE_BREP_MINK_CERT_TYPES_H
#define LEANQBE_BREP_MINK_CERT_TYPES_H

#include \"brep_types.h\"

#define BREP_MINK_KIND_OFFSET_PLANE  0u
#define BREP_MINK_KIND_CYL_EDGE      1u
#define BREP_MINK_KIND_SPHERE_CORNER 2u

#define BREP_MINK_OP_DILATE          0ULL
#define BREP_MINK_OP_ERODE           1ULL
#define BREP_MINK_OP_OPEN_CLOSE      2ULL
#define BREP_MINK_OP_SHELL_CAVITY    3ULL

/* 128-byte LP64 ABI-locked Minkowski offset / seam tangency certificate (stride 128 = 2^7). */
typedef struct {
  u32 kind;  /* offset 0:  0=OFFSET_PLANE, 1=CYL_EDGE, 2=SPHERE_CORNER */
  u32 flags; /* offset 4:  reserved */
  i32 r_num; /* offset 8:  positive rational offset radius numerator (1..16384) */
  i32 r_den; /* offset 12: positive rational offset radius denominator (1..16384) */
  i64 d0;    /* offset 16: base plane offset (OFFSET_PLANE) */
  i64 d1;    /* offset 24: shifted outward plane offset (OFFSET_PLANE) */
  i64 nx;    /* offset 32: outward plane normal X */
  i64 ny;    /* offset 40: outward plane normal Y */
  i64 nz;    /* offset 48: outward plane normal Z */
  i64 ax;    /* offset 56: edge axis foot A.x (CYL_EDGE) / corner vertex V.x (SPHERE_CORNER) */
  i64 ay;    /* offset 64: edge axis foot A.y / corner vertex V.y */
  i64 az;    /* offset 72: edge axis foot A.z / corner vertex V.z */
  i64 dx;    /* offset 80: edge axis direction D.x (CYL_EDGE) */
  i64 dy;    /* offset 88: edge axis direction D.y (CYL_EDGE) */
  i64 dz;    /* offset 96: edge axis direction D.z (CYL_EDGE) */
  i64 px;    /* offset 104: seam contact point P.x */
  i64 py;    /* offset 112: seam contact point P.y */
  i64 pz;    /* offset 120: seam contact point P.z */
} BrepMinkOffsetCert;

_Static_assert(sizeof(BrepMinkOffsetCert) == 128, \"BrepMinkOffsetCert must be 128 bytes\");
_Static_assert(offsetof(BrepMinkOffsetCert, kind) == 0, \"BrepMinkOffsetCert.kind\");
_Static_assert(offsetof(BrepMinkOffsetCert, r_num) == 8, \"BrepMinkOffsetCert.r_num\");
_Static_assert(offsetof(BrepMinkOffsetCert, r_den) == 12, \"BrepMinkOffsetCert.r_den\");
_Static_assert(offsetof(BrepMinkOffsetCert, d0) == 16, \"BrepMinkOffsetCert.d0\");
_Static_assert(offsetof(BrepMinkOffsetCert, d1) == 24, \"BrepMinkOffsetCert.d1\");
_Static_assert(offsetof(BrepMinkOffsetCert, nx) == 32, \"BrepMinkOffsetCert.nx\");
_Static_assert(offsetof(BrepMinkOffsetCert, ax) == 56, \"BrepMinkOffsetCert.ax\");
_Static_assert(offsetof(BrepMinkOffsetCert, dx) == 80, \"BrepMinkOffsetCert.dx\");
_Static_assert(offsetof(BrepMinkOffsetCert, px) == 104, \"BrepMinkOffsetCert.px\");
_Static_assert(offsetof(BrepMinkOffsetCert, pz) == 120, \"BrepMinkOffsetCert.pz\");

/* 112-byte LP64 ABI-locked Minkowski morphological AABB monotonicity certificate. */
typedef struct {
  i64 lo_a[3]; /* offset 0   */
  i64 hi_a[3]; /* offset 24  */
  i64 lo_b[3]; /* offset 48  */
  i64 hi_b[3]; /* offset 72  */
  i64 r;       /* offset 96  */
  u64 op;      /* offset 104: 0=DILATE, 1=ERODE, 2=OPEN_CLOSE, 3=SHELL_CAVITY */
} BrepMinkBoundsCert;

_Static_assert(sizeof(BrepMinkBoundsCert) == 112, \"BrepMinkBoundsCert must be 112 bytes\");
_Static_assert(offsetof(BrepMinkBoundsCert, lo_a) == 0, \"BrepMinkBoundsCert.lo_a\");
_Static_assert(offsetof(BrepMinkBoundsCert, hi_a) == 24, \"BrepMinkBoundsCert.hi_a\");
_Static_assert(offsetof(BrepMinkBoundsCert, lo_b) == 48, \"BrepMinkBoundsCert.lo_b\");
_Static_assert(offsetof(BrepMinkBoundsCert, hi_b) == 72, \"BrepMinkBoundsCert.hi_b\");
_Static_assert(offsetof(BrepMinkBoundsCert, r) == 96, \"BrepMinkBoundsCert.r\");
_Static_assert(offsetof(BrepMinkBoundsCert, op) == 104, \"BrepMinkBoundsCert.op\");

#endif
"

brep_c0! brepMinkowskiCert "
#include \"brep_mink_cert_types.h\"

/* 1. Verify exact outward offset-plane distance (d1 - d0)^2 * r_den^2 == r_num^2 * ||N||^2. */
u64 brep_mink_check_offset_plane(const BrepMinkOffsetCert *c) {
  i64 r_num = (i64)c->r_num;
  i64 r_den = (i64)c->r_den;
  i64 nx = c->nx;
  i64 ny = c->ny;
  i64 nz = c->nz;
  i64 d0 = c->d0;
  i64 d1 = c->d1;
  if (((u64)r_num - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)r_den - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)nx + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)ny + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)nz + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)d0 + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)d1 + 16384ULL) > 32768ULL) return 0ULL;
  i64 n2 = nx * nx + ny * ny + nz * nz;
  if (n2 <= 0) return 0ULL;
  i64 dd = d1 - d0;
  if (dd <= 0) return 0ULL;
  i64 lhs = (dd * dd) * (r_den * r_den);
  i64 rhs = (r_num * r_num) * n2;
  if (lhs != rhs) return 0ULL;
  return 1ULL;
}

/* 2. Verify cylinder-edge seam contact point, foot orthogonality, radius & G^1 tangency. */
u64 brep_mink_check_cyl_edge(const BrepMinkOffsetCert *c) {
  i64 r_num = (i64)c->r_num;
  i64 r_den = (i64)c->r_den;
  i64 ax = c->ax;
  i64 ay = c->ay;
  i64 az = c->az;
  i64 dx = c->dx;
  i64 dy = c->dy;
  i64 dz = c->dz;
  i64 px = c->px;
  i64 py = c->py;
  i64 pz = c->pz;
  i64 nx = c->nx;
  i64 ny = c->ny;
  i64 nz = c->nz;
  if (((u64)r_num - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)r_den - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)ax + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)ay + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)az + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)dx + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)dy + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)dz + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)px + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)py + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)pz + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)nx + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)ny + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)nz + 16384ULL) > 32768ULL) return 0ULL;
  i64 d2 = dx * dx + dy * dy + dz * dz;
  if (d2 <= 0) return 0ULL;
  i64 n2 = nx * nx + ny * ny + nz * nz;
  if (n2 <= 0) return 0ULL;
  i64 ux = px - ax;
  i64 uy = py - ay;
  i64 uz = pz - az;
  i64 ud = ux * dx + uy * dy + uz * dz;
  if (ud != 0) return 0ULL;
  i64 u2 = ux * ux + uy * uy + uz * uz;
  if (u2 * (r_den * r_den) != r_num * r_num) return 0ULL;
  if (uy * nz - uz * ny != 0) return 0ULL;
  if (uz * nx - ux * nz != 0) return 0ULL;
  if (ux * ny - uy * nx != 0) return 0ULL;
  i64 un = ux * nx + uy * ny + uz * nz;
  if (un <= 0) return 0ULL;
  return 1ULL;
}

/* 3. Verify sphere-corner seam incidence & exact G^1 outward corner tangency. */
u64 brep_mink_check_sphere_corner(const BrepMinkOffsetCert *c) {
  i64 r_num = (i64)c->r_num;
  i64 r_den = (i64)c->r_den;
  i64 vx = c->ax;
  i64 vy = c->ay;
  i64 vz = c->az;
  i64 px = c->px;
  i64 py = c->py;
  i64 pz = c->pz;
  i64 nx = c->nx;
  i64 ny = c->ny;
  i64 nz = c->nz;
  if (((u64)r_num - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)r_den - 1ULL) >= 16384ULL) return 0ULL;
  if (((u64)vx + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)vy + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)vz + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)px + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)py + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)pz + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)nx + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)ny + 16384ULL) > 32768ULL) return 0ULL;
  if (((u64)nz + 16384ULL) > 32768ULL) return 0ULL;
  i64 n2 = nx * nx + ny * ny + nz * nz;
  if (n2 <= 0) return 0ULL;
  i64 ux = px - vx;
  i64 uy = py - vy;
  i64 uz = pz - vz;
  i64 u2 = ux * ux + uy * uy + uz * uz;
  if (u2 * (r_den * r_den) != r_num * r_num) return 0ULL;
  if (uy * nz - uz * ny != 0) return 0ULL;
  if (uz * nx - ux * nz != 0) return 0ULL;
  if (ux * ny - uy * nx != 0) return 0ULL;
  i64 un = ux * nx + uy * ny + uz * nz;
  if (un <= 0) return 0ULL;
  return 1ULL;
}

/* 4. Certify an entire non-empty array of Minkowski face/edge/corner certificates. */
u64 brep_check_minkowski_offset(const BrepMinkOffsetCert *certs, u64 n_certs) {
  if (n_certs == 0ULL) return 0ULL;
  u64 i = 0ULL;
  while (i < n_certs) {
    u64 k = (u64)certs[i].kind;
    if (k == 0ULL) {
      if (brep_mink_check_offset_plane(&certs[i]) != 1ULL) return 0ULL;
      i = i + 1ULL;
      continue;
    }
    if (k == 1ULL) {
      if (brep_mink_check_cyl_edge(&certs[i]) != 1ULL) return 0ULL;
      i = i + 1ULL;
      continue;
    }
    if (k == 2ULL) {
      if (brep_mink_check_sphere_corner(&certs[i]) != 1ULL) return 0ULL;
      i = i + 1ULL;
      continue;
    }
    return 0ULL;
  }
  return 1ULL;
}

/* 5. Certify non-empty AABB & morphological monotonicity across DILATE/ERODE/OPEN_CLOSE/SHELL. */
u64 brep_mink_check_bounds_monotone(const BrepMinkBoundsCert *b) {
  u64 op = b->op;
  if (op > 3ULL) return 0ULL;
  i64 r = b->r;
  if (((u64)r - 1ULL) >= 0x1000000000000000ULL) return 0ULL;
  u64 k = 0ULL;
  while (k < 3ULL) {
    i64 la = b->lo_a[k];
    i64 ha = b->hi_a[k];
    i64 lb = b->lo_b[k];
    i64 hb = b->hi_b[k];
    if (((u64)la + 0x1000000000000000ULL) > 0x2000000000000000ULL) return 0ULL;
    if (((u64)ha + 0x1000000000000000ULL) > 0x2000000000000000ULL) return 0ULL;
    if (((u64)lb + 0x1000000000000000ULL) > 0x2000000000000000ULL) return 0ULL;
    if (((u64)hb + 0x1000000000000000ULL) > 0x2000000000000000ULL) return 0ULL;
    if (la >= ha) return 0ULL;
    if (lb >= hb) return 0ULL;
    if (op == 0ULL) {
      if (lb != la - r) return 0ULL;
      if (hb != ha + r) return 0ULL;
      k = k + 1ULL;
      continue;
    }
    if (op == 1ULL) {
      if (lb != la + r) return 0ULL;
      if (hb != ha - r) return 0ULL;
      k = k + 1ULL;
      continue;
    }
    if (op == 2ULL) {
      if (lb != la) return 0ULL;
      if (hb != ha) return 0ULL;
      k = k + 1ULL;
      continue;
    }
    if (la + r > lb) return 0ULL;
    if (hb + r > ha) return 0ULL;
    k = k + 1ULL;
  }
  return 1ULL;
}
"

def brepMinkowskiCertMod : Module :=
  { fns := brepMinkowskiCert_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.MinkowskiCert
