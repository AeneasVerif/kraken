/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live-silicon E2E + mprotect(PROT_NONE) guard-page + ASan/UBSan/LSan test suite
 * for NativeBRepNurbsSsi (all 7 formally verified pure-GPR exports).
 */
#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#include "../runtime/brep_nurbs_ssi_proto.h"

/* ============================================================================
 * Guard-page allocator: places payload flush against a PROT_NONE trailing page
 * so any 1-byte over-read or over-write immediately traps with SIGSEGV.
 * ============================================================================ */
typedef struct {
  void  *base;
  size_t total_len;
  void  *ptr;
} GuardBuf;

static GuardBuf guard_alloc(size_t sz) {
  long ps = sysconf(_SC_PAGESIZE);
  assert(ps > 0);
  size_t page = (size_t)ps;
  size_t data_pages = (sz + page - 1U) / page;
  if (data_pages == 0U) data_pages = 1U;
  size_t total = (data_pages + 1U) * page;
  void *base = mmap(NULL, total, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  assert(base != MAP_FAILED);
  int rc = mprotect((char *)base + data_pages * page, page, PROT_NONE);
  assert(rc == 0);
  /* Align down to 16 bytes while keeping tail flush to guard page. */
  size_t aligned_sz = (sz + 15U) & ~(size_t)15U;
  void *ptr = (char *)base + data_pages * page - aligned_sz;
  memset(ptr, 0, sz);
  GuardBuf g = { base, total, ptr };
  return g;
}

static void guard_free(GuardBuf g) {
  int rc = munmap(g.base, g.total_len);
  assert(rc == 0);
}

/* Exact rational evaluation helper for tensor-product patch (for E2E cross-checks). */
static void eval_patch_exact_d(const BrepNurbsPatch *p, double u, double v,
                               double *ox, double *oy, double *oz) {
  double bu[4] = {0}, bv[4] = {0};
  double s_u = 1.0 - u, s_v = 1.0 - v;
  if (p->deg_u == 1) { bu[0] = s_u; bu[1] = u; }
  else if (p->deg_u == 2) { bu[0] = s_u*s_u; bu[1] = 2*u*s_u; bu[2] = u*u; }
  else { bu[0] = s_u*s_u*s_u; bu[1] = 3*u*s_u*s_u; bu[2] = 3*u*u*s_u; bu[3] = u*u*u; }
  if (p->deg_v == 1) { bv[0] = s_v; bv[1] = v; }
  else if (p->deg_v == 2) { bv[0] = s_v*s_v; bv[1] = 2*v*s_v; bv[2] = v*v; }
  else { bv[0] = s_v*s_v*s_v; bv[1] = 3*v*s_v*s_v; bv[2] = 3*v*v*s_v; bv[3] = v*v*v; }
  double hx = 0, hy = 0, hz = 0, hw = 0;
  for (uint64_t i = 0; i <= p->deg_u; ++i) {
    for (uint64_t j = 0; j <= p->deg_v; ++j) {
      double b = bu[i] * bv[j];
      const BrepNurbsCtrlPt *c = &p->ctrl[i * 4 + j];
      hx += b * (double)c->wx;
      hy += b * (double)c->wy;
      hz += b * (double)c->wz;
      hw += b * (double)c->w;
    }
  }
  assert(hw > 0.0);
  *ox = hx / hw; *oy = hy / hw; *oz = hz / hw;
}

static int approx_eq(double a, double b, double eps) {
  double d = a - b;
  if (d < 0) d = -d;
  return d <= eps;
}

/* ============================================================================
 * Test 1 & 2: Rational B-Spline Evaluation + Exact Bohm Knot Insertion Invariance
 * ============================================================================ */
static void test_eval_and_knot_insert(void) {
  GuardBuf gc_in  = guard_alloc(sizeof(BrepNurbsCurve));
  GuardBuf gc_ins = guard_alloc(sizeof(BrepNurbsCurve));
  GuardBuf go1    = guard_alloc(sizeof(BrepNurbsEvalOut));
  GuardBuf go2    = guard_alloc(sizeof(BrepNurbsEvalOut));
  BrepNurbsCurve *c = (BrepNurbsCurve *)gc_in.ptr;
  BrepNurbsCurve *c_ins = (BrepNurbsCurve *)gc_ins.ptr;
  BrepNurbsEvalOut *o1 = (BrepNurbsEvalOut *)go1.ptr;
  BrepNurbsEvalOut *o2 = (BrepNurbsEvalOut *)go2.ptr;

  /* Cubic clamped multi-span rational B-spline (deg=3, n_ctrl=5, K=2, knots=[0,0,0,0,1,2,2,2,2]). */
  c->deg = 3;
  c->n_ctrl = 5;
  c->knot_scale = 2;
  c->ctrl[0] = (BrepNurbsCtrlPt){  0,   0,  0, 1 };
  c->ctrl[1] = (BrepNurbsCtrlPt){ 20,  60, 10, 2 };
  c->ctrl[2] = (BrepNurbsCtrlPt){ 60,  30, 40, 3 };
  c->ctrl[3] = (BrepNurbsCtrlPt){ 90, -20, 60, 2 };
  c->ctrl[4] = (BrepNurbsCtrlPt){120,  10, 80, 1 };
  int64_t ks[9] = { 0, 0, 0, 0, 1, 2, 2, 2, 2 };
  for (int i = 0; i < 9; ++i) c->knots[i] = ks[i];

  /* Endpoint checks t=0 and t=1. */
  assert(leanqbe_brep_nurbs_eval_rat_curve(c, 0, 1, o1) == BREP_NURBS_OK);
  assert(o1->w > 0);
  assert(o1->x == 0 && o1->y == 0 && o1->z == 0);
  assert(o1->dx > 0 && o1->dy > 0);

  assert(leanqbe_brep_nurbs_eval_rat_curve(c, 1, 1, o1) == BREP_NURBS_OK);
  assert(o1->w > 0);
  assert(o1->x == 120 * o1->w && o1->y == 10 * o1->w && o1->z == 80 * o1->w);

  /* Insert knot t* = 1/3 (strictly inside (0, 1)) via Export 2. */
  assert(leanqbe_brep_nurbs_knot_insert_curve(c, 1, 3, c_ins) == BREP_NURBS_OK);
  assert(c_ins->deg == 3 && c_ins->n_ctrl == 6 && c_ins->knot_scale == 6);
  for (uint64_t i = 0; i < c_ins->n_ctrl; ++i) {
    assert(c_ins->ctrl[i].w > 0);
  }

  /* Verify EXACT geometric invariance at 28 rational sample points across [0, 1]! */
  int checked = 0;
  for (int64_t den = 1; den <= 7; ++den) {
    for (int64_t num = 0; num <= den; ++num) {
      assert(leanqbe_brep_nurbs_eval_rat_curve(c, num, den, o1) == BREP_NURBS_OK);
      assert(leanqbe_brep_nurbs_eval_rat_curve(c_ins, num, den, o2) == BREP_NURBS_OK);
      assert(o1->w > 0 && o2->w > 0);
      assert((__int128)o1->x * (__int128)o2->w == (__int128)o2->x * (__int128)o1->w);
      assert((__int128)o1->y * (__int128)o2->w == (__int128)o2->y * (__int128)o1->w);
      assert((__int128)o1->z * (__int128)o2->w == (__int128)o2->z * (__int128)o1->w);
      ++checked;
    }
  }
  assert(checked >= 25);

  /* Also test degree-1 and degree-2 curves + knot insertion. */
  memset(c, 0, sizeof(*c));
  c->deg = 2; c->n_ctrl = 3; c->knot_scale = 1;
  c->ctrl[0] = (BrepNurbsCtrlPt){ 10, 0, 0, 1 };
  c->ctrl[1] = (BrepNurbsCtrlPt){ 10, 10, 0, 1 };
  c->ctrl[2] = (BrepNurbsCtrlPt){ 0, 20, 0, 2 }; /* exact quarter-circle of radius 10! */
  c->knots[0] = 0; c->knots[1] = 0; c->knots[2] = 0;
  c->knots[3] = 1; c->knots[4] = 1; c->knots[5] = 1;
  assert(leanqbe_brep_nurbs_knot_insert_curve(c, 1, 2, c_ins) == BREP_NURBS_OK);
  for (int64_t num = 0; num <= 10; ++num) {
    assert(leanqbe_brep_nurbs_eval_rat_curve(c, num, 10, o1) == BREP_NURBS_OK);
    assert(leanqbe_brep_nurbs_eval_rat_curve(c_ins, num, 10, o2) == BREP_NURBS_OK);
    assert((__int128)o1->x * (__int128)o2->w == (__int128)o2->x * (__int128)o1->w);
    assert((__int128)o1->y * (__int128)o2->w == (__int128)o2->y * (__int128)o1->w);
    /* Quarter-circle invariant: X^2 + Y^2 == 100 * W^2! */
    assert((__int128)o1->x * o1->x + (__int128)o1->y * o1->y == (__int128)100 * o1->w * o1->w);
  }

  guard_free(gc_in); guard_free(gc_ins); guard_free(go1); guard_free(go2);
  printf("[PASS] Exports 1 & 2: eval_rat_curve + exact Bohm knot_insert invariance (%d samples + quarter-circle)\n",
         checked);
}

/* ============================================================================
 * Test 3: Rational de Casteljau Midpoint Patch Subdivision + Convex-Hull AABB
 * ============================================================================ */
static void test_subdivide_patch(void) {
  GuardBuf gp_in = guard_alloc(sizeof(BrepNurbsPatch));
  GuardBuf gp_lo = guard_alloc(sizeof(BrepNurbsPatch));
  GuardBuf gp_hi = guard_alloc(sizeof(BrepNurbsPatch));
  GuardBuf gbox  = guard_alloc(2 * sizeof(BrepNurbsBox3));
  BrepNurbsPatch *p  = (BrepNurbsPatch *)gp_in.ptr;
  BrepNurbsPatch *lo = (BrepNurbsPatch *)gp_lo.ptr;
  BrepNurbsPatch *hi = (BrepNurbsPatch *)gp_hi.ptr;
  BrepNurbsBox3 *boxes = (BrepNurbsBox3 *)gbox.ptr;

  p->deg_u = 2; p->deg_v = 3;
  for (uint64_t i = 0; i <= 2; ++i) {
    for (uint64_t j = 0; j <= 3; ++j) {
      int64_t w = (int64_t)(1 + ((i + j) % 3));
      p->ctrl[i * 4 + j] = (BrepNurbsCtrlPt){
        w * (int64_t)(10 * i), w * (int64_t)(10 * j),
        w * (int64_t)(i * i + 2 * j), w
      };
    }
  }

  for (uint64_t dir = 0; dir <= 1; ++dir) {
    assert(leanqbe_brep_nurbs_subdivide_patch_uv(p, dir, lo, hi, boxes) == BREP_NURBS_OK);
    assert(lo->deg_u == 2 && lo->deg_v == 3);
    assert(hi->deg_u == 2 && hi->deg_v == 3);
    assert(boxes[0].scale_den == BREP_NURBS_AABB_SCALE);
    assert(boxes[1].scale_den == BREP_NURBS_AABB_SCALE);
    for (int iu = 0; iu <= 4; ++iu) {
      for (int iv = 0; iv <= 4; ++iv) {
        double u = (double)iu / 4.0, v = (double)iv / 4.0;
        double x1, y1, z1, x2, y2, z2;
        eval_patch_exact_d(lo, u, v, &x1, &y1, &z1);
        eval_patch_exact_d(p, dir == 0 ? 0.5 * u : u, dir == 1 ? 0.5 * v : v, &x2, &y2, &z2);
        assert(approx_eq(x1, x2, 1e-9) && approx_eq(y1, y2, 1e-9) && approx_eq(z1, z2, 1e-9));
        assert(x1 >= (double)boxes[0].xmin / 1024.0 - 1e-9 && x1 <= (double)boxes[0].xmax / 1024.0 + 1e-9);
        assert(y1 >= (double)boxes[0].ymin / 1024.0 - 1e-9 && y1 <= (double)boxes[0].ymax / 1024.0 + 1e-9);
        assert(z1 >= (double)boxes[0].zmin / 1024.0 - 1e-9 && z1 <= (double)boxes[0].zmax / 1024.0 + 1e-9);

        eval_patch_exact_d(hi, u, v, &x1, &y1, &z1);
        eval_patch_exact_d(p, dir == 0 ? 0.5 + 0.5 * u : u, dir == 1 ? 0.5 + 0.5 * v : v, &x2, &y2, &z2);
        assert(approx_eq(x1, x2, 1e-9) && approx_eq(y1, y2, 1e-9) && approx_eq(z1, z2, 1e-9));
        assert(x1 >= (double)boxes[1].xmin / 1024.0 - 1e-9 && x1 <= (double)boxes[1].xmax / 1024.0 + 1e-9);
      }
    }
  }

  guard_free(gp_in); guard_free(gp_lo); guard_free(gp_hi); guard_free(gbox);
  printf("[PASS] Export 3: subdivide_patch_uv (u & v midpoint de Casteljau + convex-hull AABB)\n");
}

/* ============================================================================
 * Test 4: Verified 4-Quadrant Rational NURBS Surface of Revolution
 * ============================================================================ */
static void test_revolve_patch(void) {
  GuardBuf gfr   = guard_alloc(sizeof(BrepVkabSurf));
  GuardBuf gprof = guard_alloc(4 * sizeof(BrepNurbsCtrlPt));
  GuardBuf gq    = guard_alloc(4 * sizeof(BrepNurbsPatch));
  BrepVkabSurf *fr = (BrepVkabSurf *)gfr.ptr;
  BrepNurbsCtrlPt *prof = (BrepNurbsCtrlPt *)gprof.ptr;
  BrepNurbsPatch *quads = (BrepNurbsPatch *)gq.ptr;

  /* Tilted 3-4-5 Pythagorean right-handed orthonormal frame (scale = 5)! */
  fr->surf_id = 1; fr->kind = BREP_VKAB_SURF_CYLINDER; fr->frame_scale = 5;
  fr->cx = 7; fr->cy = -3; fr->cz = 2;
  fr->ux = 3; fr->uy = 4; fr->uz = 0;
  fr->vx = -4; fr->vy = 3; fr->vz = 0;
  fr->wx = 0; fr->wy = 0; fr->wz = 5;

  /* Curved rational cubic cup/vase profile (r = wx >= 0, z = wy, w > 0). */
  prof[0] = (BrepNurbsCtrlPt){ 10,  0, 0, 1 };
  prof[1] = (BrepNurbsCtrlPt){ 32, 10, 0, 2 };
  prof[2] = (BrepNurbsCtrlPt){ 24, 24, 0, 2 };
  prof[3] = (BrepNurbsCtrlPt){ 14, 30, 0, 1 };

  assert(leanqbe_brep_nurbs_revolve_curve_patch(fr, prof, 3, quads) == BREP_NURBS_OK);
  for (int q = 0; q < 4; ++q) {
    assert(quads[q].deg_u == 2 && quads[q].deg_v == 3);
    for (int i = 0; i <= 2; ++i)
      for (int j = 0; j <= 3; ++j)
        assert(quads[q].ctrl[i * 4 + j].w > 0);
  }
  /* Check exact radial distance invariance & watertight seam sharing across all 4 quadrants! */
  for (int iv = 0; iv <= 4; ++iv) {
    double v = (double)iv / 4.0;
    double s = 1.0 - v;
    double bv[4] = { s*s*s, 3*v*s*s, 3*v*v*s, v*v*v };
    double nr = 0, nz = 0, nw = 0;
    for (int j = 0; j < 4; ++j) {
      nr += bv[j] * (double)prof[j].wx;
      nz += bv[j] * (double)prof[j].wy;
      nw += bv[j] * (double)prof[j].w;
    }
    double r_v = nr / nw, z_v = nz / nw;
    for (int q = 0; q < 4; ++q) {
      for (int iu = 0; iu <= 4; ++iu) {
        double u = (double)iu / 4.0;
        double x, y, z;
        eval_patch_exact_d(&quads[q], u, v, &x, &y, &z);
        double dx = x - (double)fr->cx, dy = y - (double)fr->cy, dz = z - (double)fr->cz;
        double lx = (dx * fr->ux + dy * fr->uy + dz * fr->uz) / 5.0;
        double ly = (dx * fr->vx + dy * fr->vy + dz * fr->vz) / 5.0;
        double lz = (dx * fr->wx + dy * fr->wy + dz * fr->wz) / 5.0;
        assert(approx_eq(lx * lx + ly * ly, r_v * r_v, 1e-6));
        assert(approx_eq(lz, z_v, 1e-6));
      }
      /* Seam continuity: Q_q(1, v) == Q_{(q+1)%4}(0, v)! */
      double xa, ya, za, xb, yb, zb;
      eval_patch_exact_d(&quads[q], 1.0, v, &xa, &ya, &za);
      eval_patch_exact_d(&quads[(q + 1) % 4], 0.0, v, &xb, &yb, &zb);
      assert(approx_eq(xa, xb, 1e-9) && approx_eq(ya, yb, 1e-9) && approx_eq(za, zb, 1e-9));
    }
  }

  guard_free(gfr); guard_free(gprof); guard_free(gq);
  printf("[PASS] Export 4: revolve_curve_patch (4-quadrant tilted 3-4-5 cup profile + seams)\n");
}

/* ============================================================================
 * Test 5 & 6: Analytic cap NURBS Pruning & NURBS cap NURBS Pair Gate
 * ============================================================================ */
static void make_flat_patch(BrepNurbsPatch *p, int64_t x0, int64_t y0, int64_t z0,
                            int64_t dx, int64_t dy, int64_t dz_u, int64_t dz_v) {
  memset(p, 0, sizeof(*p));
  p->deg_u = 1; p->deg_v = 1;
  p->ctrl[0] = (BrepNurbsCtrlPt){ x0,      y0,      z0,               1 };
  p->ctrl[1] = (BrepNurbsCtrlPt){ x0,      y0 + dy, z0 + dz_v,        1 };
  p->ctrl[4] = (BrepNurbsCtrlPt){ x0 + dx, y0,      z0 + dz_u,        1 };
  p->ctrl[5] = (BrepNurbsCtrlPt){ x0 + dx, y0 + dy, z0 + dz_u + dz_v, 1 };
}

static void test_analytic_and_pair_prune(void) {
  GuardBuf gs  = guard_alloc(sizeof(BrepVkabSurf));
  GuardBuf gp1 = guard_alloc(sizeof(BrepNurbsPatch));
  GuardBuf gp2 = guard_alloc(sizeof(BrepNurbsPatch));
  GuardBuf goc = guard_alloc(sizeof(int64_t));
  GuardBuf gop = guard_alloc(sizeof(BrepNurbsPairOut));
  BrepVkabSurf *s = (BrepVkabSurf *)gs.ptr;
  BrepNurbsPatch *p1 = (BrepNurbsPatch *)gp1.ptr;
  BrepNurbsPatch *p2 = (BrepNurbsPatch *)gp2.ptr;
  int64_t *out_cls = (int64_t *)goc.ptr;
  BrepNurbsPairOut *pair_out = (BrepNurbsPairOut *)gop.ptr;

  /* Standard frame at origin (scale = 1). */
  s->frame_scale = 1;
  s->ux = 1; s->vy = 1; s->wz = 1;

  /* Plane z = 0: strictly above (+1), strictly below (-1), straddling (0). */
  s->kind = BREP_VKAB_SURF_PLANE;
  make_flat_patch(p1, 0, 0, 5, 4, 4, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_POS);

  make_flat_patch(p1, 0, 0, -8, 4, 4, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_NEG);

  make_flat_patch(p1, 0, 0, -2, 4, 4, 5, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_MAY_INTERSECT);

  /* Cylinder radius 10: patch outside [12..16] -> +1; inside [1..4] -> -1. */
  s->kind = BREP_VKAB_SURF_CYLINDER; s->r1 = 10;
  make_flat_patch(p1, 12, 0, 0, 4, 4, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_POS);

  make_flat_patch(p1, 1, 1, 0, 3, 3, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_NEG);

  /* Sphere radius 10: patch inside [1..3]^3 -> -1; outside x in [12..14] -> +1. */
  s->kind = BREP_VKAB_SURF_SPHERE; s->r1 = 10;
  make_flat_patch(p1, 1, 1, 1, 2, 2, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_NEG);

  make_flat_patch(p1, 12, 0, 0, 2, 2, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_POS);

  /* Cone r1=1, r2=1 (x^2+y^2 = z^2): patch at x in [10..12], z=2 -> +1; x in [1..2], z=20 -> -1. */
  s->kind = BREP_VKAB_SURF_CONE; s->r1 = 1; s->r2 = 1;
  make_flat_patch(p1, 10, 0, 2, 2, 2, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_POS);

  make_flat_patch(p1, 1, 0, 20, 1, 1, 0, 0);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(s, p1, out_cls) == BREP_NURBS_OK);
  assert(*out_cls == BREP_NURBS_PRUNE_NEG);

  /* Export 6: Disjoint patches along X, Transverse crossing patches, Parallel INDET. */
  make_flat_patch(p1, 0, 0, 0, 4, 4, 0, 0);
  make_flat_patch(p2, 10, 0, 0, 4, 4, 0, 0);
  assert(leanqbe_brep_nurbs_patch_pair_prune_and_cone(p1, p2, pair_out) == BREP_NURBS_OK);
  assert(pair_out->status == BREP_NURBS_PAIR_DISJOINT && pair_out->axis == 0);

  /* Transverse: p1 horizontal (N=(0,0,16)), p2 tilted in XZ (N=(-16,0,16)) -> N1 x N2 = (0,-256,0) != 0! */
  make_flat_patch(p1, 0, 0, 2, 4, 4, 0, 0);
  make_flat_patch(p2, 0, 0, 0, 4, 4, 4, 0);
  assert(leanqbe_brep_nurbs_patch_pair_prune_and_cone(p1, p2, pair_out) == BREP_NURBS_OK);
  assert(pair_out->status == BREP_NURBS_PAIR_TRANSVERSE);

  /* Parallel overlapping patches -> INDET. */
  make_flat_patch(p2, 1, 1, 2, 4, 4, 0, 0);
  assert(leanqbe_brep_nurbs_patch_pair_prune_and_cone(p1, p2, pair_out) == BREP_NURBS_OK);
  assert(pair_out->status == BREP_NURBS_PAIR_INDET);

  guard_free(gs); guard_free(gp1); guard_free(gp2); guard_free(goc); guard_free(gop);
  printf("[PASS] Exports 5 & 6: analytic_hull_prune (Plane/Cyl/Sphere/Cone) + patch_pair_prune_and_cone\n");
}

/* ============================================================================
 * Test 7: Verified 3D Ray-NURBS AABB Exclusion & Krawczyk Uniqueness Certifier
 * ============================================================================ */
static void test_ray_krawczyk(void) {
  GuardBuf gr   = guard_alloc(sizeof(BrepNurbsRay));
  GuardBuf gp   = guard_alloc(sizeof(BrepNurbsPatch));
  GuardBuf gb   = guard_alloc(sizeof(BrepNurbsRayBox));
  GuardBuf gh   = guard_alloc(sizeof(BrepNurbsKrawczykHint));
  GuardBuf gout = guard_alloc(sizeof(BrepNurbsRayOut));
  BrepNurbsRay *ray = (BrepNurbsRay *)gr.ptr;
  BrepNurbsPatch *p = (BrepNurbsPatch *)gp.ptr;
  BrepNurbsRayBox *box = (BrepNurbsRayBox *)gb.ptr;
  BrepNurbsKrawczykHint *hint = (BrepNurbsKrawczykHint *)gh.ptr;
  BrepNurbsRayOut *out = (BrepNurbsRayOut *)gout.ptr;

  /* Curved rational quadratic patch z = 0..2 over [0, 4] x [0, 4] with weights (1,2,1): */
  p->deg_u = 1; p->deg_v = 1;
  /* Flat patch S(u, v) = (4u, 4v, 0) (w = 1): ray O=(2,2,10), D=(0,0,-2), scale=1 -> hit (0.5, 0.5, 5). */
  make_flat_patch(p, 0, 0, 0, 4, 4, 0, 0);
  ray->ox = 2; ray->oy = 2; ray->oz = 10;
  ray->dx = 0; ray->dy = 0; ray->dz = -2; ray->scale_den = 1;
  box->box_den = 64;
  box->u_lo = 24; box->u_hi = 40;
  box->v_lo = 24; box->v_hi = 40;
  box->t_lo = 256; box->t_hi = 384;
  /* Exact Jacobian J = diag(4, 4, 2) -> Y = diag(1/4, 1/4, 1/2) = diag(1, 1, 2) / 4. */
  memset(hint, 0, sizeof(*hint));
  hint->y[0] = 1; hint->y[4] = 1; hint->y[8] = 2; hint->y_den = 4;

  assert(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(ray, p, box, hint, out) == BREP_NURBS_OK);
  assert(out->status == BREP_NURBS_RAY_UNIQUE_HIT);
  assert(out->norm_num < out->norm_den && out->det_y == 2);

  /* Curved rational saddle patch with non-unit weight w_{1,1}=2!
   * H(u,v) = (4u + 4uv, 4v + 4uv, 2uv), W(u,v) = 1 + uv.
   * At u = 1/2, v = 1/2: H = (3, 3, 1/2), W = 5/4 => S(1/2, 1/2) = (12/5, 12/5, 2/5).
   * With scale_den = 5, ray O = (12, 12, 22), D = (0, 0, -4) hits at t = 5 (R(5) = (12/5, 12/5, 2/5))! */
  memset(p, 0, sizeof(*p));
  p->deg_u = 1; p->deg_v = 1;
  p->ctrl[0] = (BrepNurbsCtrlPt){ 0, 0, 0, 1 };
  p->ctrl[1] = (BrepNurbsCtrlPt){ 0, 4, 0, 1 };
  p->ctrl[4] = (BrepNurbsCtrlPt){ 4, 0, 0, 1 };
  p->ctrl[5] = (BrepNurbsCtrlPt){ 8, 8, 2, 2 }; /* affine (4, 4, 1) with w = 2 */
  ray->ox = 12; ray->oy = 12; ray->oz = 22;
  ray->dx = 0; ray->dy = 0; ray->dz = -4; ray->scale_den = 5;
  box->box_den = 128;
  box->u_lo = 60; box->u_hi = 68;
  box->v_lo = 60; box->v_hi = 68;
  box->t_lo = 636; box->t_hi = 644;
  /* Exact Jacobian of F(u,v,t) = 5*H - W*(O + t*D) at (1/2, 1/2, 5):
   * dH_u = (6, 2, 1), dW_u = 1/2 -> dF_u = (24, 4, 4)
   * dH_v = (2, 6, 1), dW_v = 1/2 -> dF_v = (4, 24, 4)
   * dF_t = -W * D = (0, 0, 5)
   * Exact inverse scaled by y_den = 140: [[6,-1,0],[-1,6,0],[-4,-4,28]]! */
  memset(hint, 0, sizeof(*hint));
  hint->y[0] = 6;  hint->y[1] = -1; hint->y[2] = 0;
  hint->y[3] = -1; hint->y[4] = 6;  hint->y[5] = 0;
  hint->y[6] = -4; hint->y[7] = -4; hint->y[8] = 28;
  hint->y_den = 140;
  assert(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(ray, p, box, hint, out) == BREP_NURBS_OK);
  assert(out->status == BREP_NURBS_RAY_UNIQUE_HIT);
  assert(out->norm_num < out->norm_den && out->det_y != 0);

  /* Ray missing patch AABB completely -> NO_HIT (2)! */
  ray->ox = 200; ray->oy = 200; ray->oz = 20;
  assert(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(ray, p, box, hint, out) == BREP_NURBS_OK);
  assert(out->status == BREP_NURBS_RAY_NO_HIT);

  /* Singular hint det(Y) = 0 -> INDET (0)! */
  ray->ox = 10; ray->oy = 10; ray->oz = 22;
  memset(hint->y, 0, sizeof(hint->y));
  assert(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(ray, p, box, hint, out) == BREP_NURBS_OK);
  assert(out->status == BREP_NURBS_RAY_INDET);

  guard_free(gr); guard_free(gp); guard_free(gb); guard_free(gh); guard_free(gout);
  printf("[PASS] Export 7: ray_patch_krawczyk_cert (NO_HIT + flat & curved rational UNIQUE_HIT + INDET)\n");
}

/* ============================================================================
 * Test 8: Fail-Closed Negative / Degenerate Input Tests across ALL 7 Exports
 * ============================================================================ */
static void test_fail_closed(void) {
  BrepNurbsCurve c = {0}, c_out = {0};
  BrepNurbsEvalOut eo = {0};
  BrepNurbsPatch p = {0}, p_lo = {0}, p_hi = {0}, quads[4] = {{0}};
  BrepNurbsBox3 boxes[2] = {{0}};
  BrepVkabSurf s = {0};
  BrepNurbsCtrlPt prof[4] = {{0}};
  BrepNurbsPairOut po = {0};
  BrepNurbsRay ray = {0};
  BrepNurbsRayBox rbox = {0};
  BrepNurbsKrawczykHint hint = {0};
  BrepNurbsRayOut ro = {0};
  int64_t cls = 0;

  /* Null pointers */
  assert(leanqbe_brep_nurbs_eval_rat_curve(NULL, 0, 1, &eo) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_eval_rat_curve(&c, 0, 1, NULL) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_knot_insert_curve(NULL, 1, 2, &c_out) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_subdivide_patch_uv(NULL, 0, &p_lo, &p_hi, boxes) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_revolve_curve_patch(NULL, prof, 1, quads) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(NULL, &p, &cls) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_patch_pair_prune_and_cone(NULL, &p, &po) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(NULL, &p, &rbox, &hint, &ro) == BREP_NURBS_FAIL);

  /* Invalid degrees / zero weight / out-of-range split_dir / non-orthonormal frame / zero ray dir */
  assert(leanqbe_brep_nurbs_eval_rat_curve(&c, 0, 1, &eo) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_knot_insert_curve(&c, 0, 2, &c_out) == BREP_NURBS_FAIL);
  make_flat_patch(&p, 0, 0, 0, 4, 4, 0, 0);
  assert(leanqbe_brep_nurbs_subdivide_patch_uv(&p, 2, &p_lo, &p_hi, boxes) == BREP_NURBS_FAIL);
  p.ctrl[0].w = 0;
  assert(leanqbe_brep_nurbs_subdivide_patch_uv(&p, 0, &p_lo, &p_hi, boxes) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_revolve_curve_patch(&s, prof, 1, quads) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_analytic_hull_prune(&s, &p, &cls) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_patch_pair_prune_and_cone(&p, &p, &po) == BREP_NURBS_FAIL);
  assert(leanqbe_brep_nurbs_ray_patch_krawczyk_cert(&ray, &p, &rbox, &hint, &ro) == BREP_NURBS_FAIL);

  printf("[PASS] Fail-closed negative/degenerate input tests across all 7 exports\n");
}

int main(void) {
  test_eval_and_knot_insert();
  test_subdivide_patch();
  test_revolve_patch();
  test_analytic_and_pair_prune();
  test_ray_krawczyk();
  test_fail_closed();
  printf("ALL NativeBRepNurbsSsi E2E + GUARD-PAGE TESTS PASSED!\n");
  return 0;
}
