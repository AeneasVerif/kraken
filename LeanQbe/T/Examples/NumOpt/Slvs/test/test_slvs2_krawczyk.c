/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * test_slvs2_krawczyk.c - Comprehensive C11 (-Wall -Wextra -Werror -fsanitize=address,undefined)
 * test suite for verified SLVS2 pure-GPR transcendental Krawczyk + Neumann + #certifyBox checker.
 *
 * Covers:
 *   S01: Certified BrepFb64 trig accuracy & containment across quadrants + large angles
 *   S02: Coupled angular crank-slider mechanism (cos, sin, acos, DOF=2 + #certifyBox)
 *   S03: Coupled angular four-bar linkage using ALL 4 trig ops (SIN, COS, ASIN, ACOS, DOF=4)
 *   S04: Transcendental constraint defect catch (small-angle linearization defect rejected)
 *   S05: Dead-center toggle fold singularity in angular crank-slider (SLVS1_ERR_RANK)
 *   S06: Strict |x| < 1 domain guards on ASIN/ACOS (boundary +/-1, >1, straddling box)
 *   S07: SLVS1 v1 backward compatibility & strict SLVS1/SLVS2 wire version discipline
 *   S08: Performance microbenchmark (us/check)
 */
#define _POSIX_C_SOURCE 199309L
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "slvs2_trig_abi.h"
#include "slvs2_krawczyk_checker.h"

#ifdef SLVS2_LINK_VERIFIED_OBJ
extern uint64_t leanqbe_slvs2_check_krawczyk_iv64(
    const uint8_t *in_buf, uint64_t in_len,
    uint8_t *scr_buf, uint64_t scr_len,
    uint8_t *out_buf, uint64_t out_len);
extern uint64_t leanqbe_slvs2_expected_bytes(
    uint64_t flags, uint64_t n_vars, uint64_t m_eqs,
    uint64_t n_nodes, uint64_t n_consts, uint64_t n_guards);
extern uint64_t leanqbe_slvs2_scratch_bytes(
    uint64_t flags, uint64_t n_vars, uint64_t m_eqs, uint64_t n_nodes);
extern void leanqbe_slvs2_ball_sin_cos(
    BrepFb64 *s_out, BrepFb64 *c_out, const BrepFb64 *a, BrepFb64 *work);
extern void leanqbe_slvs2_ball_asin(
    BrepFb64 *res, const BrepFb64 *a, BrepFb64 *work);
extern void leanqbe_slvs2_ball_acos(
    BrepFb64 *res, const BrepFb64 *a, BrepFb64 *work);
#endif

static int g_pass = 0;
static int g_fail = 0;

static uint64_t run_slvs2_checker(
    const uint8_t *in_buf, uint64_t in_len,
    uint8_t *scr_buf, uint64_t scr_len,
    Slvs1CertOut *out_c, uint64_t out_len) {
  memset(out_c, 0xA5, sizeof(*out_c));
  uint64_t rc_c = slvs2_check_krawczyk_iv64(
      in_buf, in_len, scr_buf, scr_len, (uint8_t *)out_c, out_len);
#ifdef SLVS2_LINK_VERIFIED_OBJ
  uint8_t *scr_q = NULL;
  if (scr_buf != NULL && scr_len > 0ULL) {
    scr_q = (uint8_t *)calloc(1, (size_t)scr_len);
  }
  Slvs1CertOut out_q;
  memset(&out_q, 0xA5, sizeof(out_q));
  uint64_t rc_q = leanqbe_slvs2_check_krawczyk_iv64(
      in_buf, in_len, scr_q, scr_len, (uint8_t *)&out_q, out_len);
  int same_rc = (rc_c == rc_q);
  int same_out = (memcmp(out_c, &out_q, sizeof(Slvs1CertOut)) == 0);
  free(scr_q);
  if (!same_rc || !same_out) {
    g_fail++;
    printf("[FAIL] x86-64 parity mismatch: rc_c=%llu rc_q=%llu same_out=%d\n",
           (unsigned long long)rc_c, (unsigned long long)rc_q, same_out);
  }
#endif
  return rc_c;
}

#define CHECK(name, cond) do { \
  if (cond) { \
    g_pass++; \
    printf("[PASS] %s\n", (name)); \
  } else { \
    g_fail++; \
    printf("[FAIL] %s (line %d)\n", (name), __LINE__); \
  } \
} while (0)

typedef struct {
  Slvs1Node nodes[512];
  uint32_t  n_nodes;
  double    consts[256];
  uint32_t  n_consts;
} DagBuilder;

static void dag_init(DagBuilder *b) {
  b->n_nodes = 0u;
  b->n_consts = 0u;
}

static uint32_t dag_const(DagBuilder *b, double v) {
  uint32_t ci = b->n_consts++;
  b->consts[ci] = v;
  uint32_t ni = b->n_nodes++;
  b->nodes[ni] = (Slvs1Node){ SLVS1_OP_CONST, ci, 0u, 0u };
  return ni;
}

static uint32_t dag_param(DagBuilder *b, uint32_t idx) {
  uint32_t ni = b->n_nodes++;
  b->nodes[ni] = (Slvs1Node){ SLVS1_OP_PARAM, idx, 0u, 0u };
  return ni;
}

static uint32_t dag_bin(DagBuilder *b, uint32_t op, uint32_t a, uint32_t c) {
  uint32_t ni = b->n_nodes++;
  b->nodes[ni] = (Slvs1Node){ op, a, c, 0u };
  return ni;
}

static uint32_t dag_un(DagBuilder *b, uint32_t op, uint32_t a) {
  uint32_t ni = b->n_nodes++;
  b->nodes[ni] = (Slvs1Node){ op, a, 0u, 0u };
  return ni;
}

static uint8_t *pack_slvs(
    uint32_t magic, uint32_t version,
    uint32_t flags, uint32_t n_vars, uint32_t m_eqs,
    const DagBuilder *dag,
    const uint32_t *eq_roots, const uint32_t *free_idx,
    const double *x_star, const double *box_rad,
    const double *R_mat,
    const double *x_rad,
    const uint32_t *guard_roots, uint32_t n_guards,
    double eps_res, double kappa_max,
    uint64_t *len_out) {
  uint64_t expected = slvs2_expected_bytes(
      flags, n_vars, m_eqs, dag->n_nodes, dag->n_consts, n_guards);
  if (expected == 0ULL) {
    return NULL;
  }
  uint8_t *buf = (uint8_t *)calloc(1, (size_t)expected);
  if (buf == NULL) {
    return NULL;
  }
  Slvs1Header hdr;
  memset(&hdr, 0, sizeof(hdr));
  hdr.magic = magic;
  hdr.version = version;
  hdr.flags = flags;
  hdr.n_vars = n_vars;
  hdr.m_eqs = m_eqs;
  hdr.n_nodes = dag->n_nodes;
  hdr.n_consts = dag->n_consts;
  hdr.pad0 = n_guards;
  hdr.eps_res = eps_res;
  hdr.kappa_max = kappa_max;
  hdr.total_bytes = expected;
  hdr.reserved = 0ULL;
  memcpy(buf, &hdr, sizeof(hdr));

  uint64_t off = SLVS1_HDR_BYTES;
  memcpy(buf + off, dag->nodes, (size_t)(16ULL * dag->n_nodes));
  off += 16ULL * dag->n_nodes;
  if (dag->n_consts > 0u) {
    memcpy(buf + off, dag->consts, (size_t)(8ULL * dag->n_consts));
  }
  off += 8ULL * dag->n_consts;
  memcpy(buf + off, eq_roots, (size_t)(4ULL * m_eqs));
  off += slvs1_align8(4ULL * m_eqs);
  memcpy(buf + off, free_idx, (size_t)(4ULL * m_eqs));
  off += slvs1_align8(4ULL * m_eqs);
  memcpy(buf + off, x_star, (size_t)(8ULL * n_vars));
  off += 8ULL * n_vars;
  memcpy(buf + off, box_rad, (size_t)(8ULL * m_eqs));
  off += 8ULL * m_eqs;
  if ((flags & SLVS1_FLAG_RESIDUAL_ONLY) == 0u && R_mat != NULL) {
    memcpy(buf + off, R_mat, (size_t)(8ULL * m_eqs * m_eqs));
    off += 8ULL * m_eqs * m_eqs;
  }
  if ((flags & SLVS1_FLAG_CHECK_BOX_GDT) != 0u) {
    if (x_rad != NULL) {
      memcpy(buf + off, x_rad, (size_t)(8ULL * n_vars));
    }
    off += 8ULL * n_vars;
    if (n_guards > 0u && guard_roots != NULL) {
      memcpy(buf + off, guard_roots, (size_t)(4ULL * n_guards));
      off += slvs1_align8(4ULL * n_guards);
    }
  }
  *len_out = off;
  return buf;
}

static int invert_dense(uint32_t m, const double *J, double *R) {
  double A[16][32];
  for (uint32_t i = 0u; i < m; i++) {
    for (uint32_t j = 0u; j < m; j++) {
      A[i][j] = J[i * m + j];
      A[i][m + j] = (i == j) ? 1.0 : 0.0;
    }
  }
  for (uint32_t col = 0u; col < m; col++) {
    uint32_t piv = col;
    double best = fabs(A[col][col]);
    for (uint32_t r = col + 1u; r < m; r++) {
      if (fabs(A[r][col]) > best) {
        best = fabs(A[r][col]);
        piv = r;
      }
    }
    if (best < 1e-15) {
      return 0;
    }
    if (piv != col) {
      for (uint32_t j = 0u; j < 2u * m; j++) {
        double t = A[col][j];
        A[col][j] = A[piv][j];
        A[piv][j] = t;
      }
    }
    double inv_p = 1.0 / A[col][col];
    for (uint32_t j = 0u; j < 2u * m; j++) {
      A[col][j] *= inv_p;
    }
    for (uint32_t r = 0u; r < m; r++) {
      if (r == col) continue;
      double f = A[r][col];
      for (uint32_t j = 0u; j < 2u * m; j++) {
        A[r][j] -= f * A[col][j];
      }
    }
  }
  for (uint32_t i = 0u; i < m; i++) {
    for (uint32_t j = 0u; j < m; j++) {
      R[i * m + j] = A[i][m + j];
    }
  }
  return 1;
}

static uint64_t f64_to_bits(double v) {
  uint64_t u = 0ULL;
  memcpy(&u, &v, sizeof(u));
  return u;
}

static void ball_to_bounds(const BrepFb64 *b, double *lo, double *hi) {
  double scale = ldexp(1.0, (int)b->exp);
  *lo = ((double)b->mid_m - (double)b->rad_m) * scale;
  *hi = ((double)b->mid_m + (double)b->rad_m) * scale;
}

/* S01: Certified BrepFb64 trig containment & accuracy across quadrants & large angles */
static void test_trig_ball_accuracy(void) {
  BrepFb64 work[24];
  const double angles[] = {
    0.0, 0.1, -0.1, 0.7853981633974483, -0.7853981633974483,
    1.5707963267948966, -1.5707963267948966, 3.141592653589793,
    -3.141592653589793, 4.71238898038469, 10.0, -100.25, 1234.56789
  };
  int sc_ok = 1;
  double max_sc_width = 0.0;
  for (size_t i = 0; i < sizeof(angles) / sizeof(angles[0]); i++) {
    BrepFb64 xb, sb, cb;
    brep_fb64_from_f64_bits(&xb, f64_to_bits(angles[i]));
    slvs2_ball_sin_cos(&sb, &cb, &xb, work);
#ifdef SLVS2_LINK_VERIFIED_OBJ
    {
      BrepFb64 sb_q, cb_q, work_q[24];
      leanqbe_slvs2_ball_sin_cos(&sb_q, &cb_q, &xb, work_q);
      if (memcmp(&sb, &sb_q, sizeof(BrepFb64)) != 0 ||
          memcmp(&cb, &cb_q, sizeof(BrepFb64)) != 0) {
        printf("  x86-64 sin_cos parity mismatch at x=%g\n", angles[i]);
        sc_ok = 0;
      }
    }
#endif
    double slo, shi, clo, chi;
    ball_to_bounds(&sb, &slo, &shi);
    ball_to_bounds(&cb, &clo, &chi);
    double sref = sin(angles[i]);
    double cref = cos(angles[i]);
    /* Allow 1 ULP of libm rounding when checking against double libm */
    double eps = 4e-16;
    if (sb.rad_m == BREP_FB64_INDET || cb.rad_m == BREP_FB64_INDET ||
        !(slo - eps <= sref && sref <= shi + eps) ||
        !(clo - eps <= cref && cref <= chi + eps)) {
      printf("  sin_cos mismatch at x=%g: s=[%.17g, %.17g] ref=%.17g; c=[%.17g, %.17g] ref=%.17g\n",
             angles[i], slo, shi, sref, clo, chi, cref);
      sc_ok = 0;
    }
    if (shi - slo > max_sc_width) max_sc_width = shi - slo;
    if (chi - clo > max_sc_width) max_sc_width = chi - clo;
  }
  CHECK("S01a: Certified pure-GPR sin/cos encloses libm across all quadrants & large angles (width < 1e-14)",
        sc_ok && max_sc_width < 1e-14);

  const double xs[] = { -0.9999, -0.9, -0.5, -0.001, 0.0, 0.001, 0.5, 0.8660254037844386, 0.9999 };
  int inv_ok = 1;
  double max_inv_width = 0.0;
  for (size_t i = 0; i < sizeof(xs) / sizeof(xs[0]); i++) {
    BrepFb64 xb, ab, cb;
    brep_fb64_from_f64_bits(&xb, f64_to_bits(xs[i]));
    slvs2_ball_asin(&ab, &xb, work);
    slvs2_ball_acos(&cb, &xb, work);
#ifdef SLVS2_LINK_VERIFIED_OBJ
    {
      BrepFb64 ab_q, cb_q, work_q[24];
      leanqbe_slvs2_ball_asin(&ab_q, &xb, work_q);
      leanqbe_slvs2_ball_acos(&cb_q, &xb, work_q);
      if (memcmp(&ab, &ab_q, sizeof(BrepFb64)) != 0 ||
          memcmp(&cb, &cb_q, sizeof(BrepFb64)) != 0) {
        printf("  x86-64 asin/acos parity mismatch at x=%g\n", xs[i]);
        inv_ok = 0;
      }
    }
#endif
    double alo, ahi, clo, chi;
    ball_to_bounds(&ab, &alo, &ahi);
    ball_to_bounds(&cb, &clo, &chi);
    double aref = asin(xs[i]);
    double cref = acos(xs[i]);
    double eps = 8e-16;
    if (ab.rad_m == BREP_FB64_INDET || cb.rad_m == BREP_FB64_INDET ||
        !(alo - eps <= aref && aref <= ahi + eps) ||
        !(clo - eps <= cref && cref <= chi + eps)) {
      printf("  asin/acos mismatch at x=%g: as=[%.17g, %.17g] ref=%.17g; ac=[%.17g, %.17g] ref=%.17g\n",
             xs[i], alo, ahi, aref, clo, chi, cref);
      inv_ok = 0;
    }
    if (ahi - alo > max_inv_width) max_inv_width = ahi - alo;
    if (chi - clo > max_inv_width) max_inv_width = chi - clo;
  }
  CHECK("S01b: Certified pure-GPR asin/acos encloses libm on [-0.9999, 0.9999] (width < 1e-14)",
        inv_ok && max_inv_width < 1e-14);
}

/* S02: Coupled Angular Crank-Slider Mechanism (cos, sin, acos, DOF=2 + #certifyBox)
 *   Active y = (theta1, theta2, s) = (x[0], x[1], x[2])
 *   Fixed  p = (L1, L2) = (x[3], x[4]) = (2.0, 5.0)
 *   F0 = L1*cos(theta1) + L2*cos(theta2) - s = 0
 *   F1 = L1*sin(theta1) - L2*sin(theta2) - 0.5 = 0
 *   F2 = theta1 + 0.5 * acos(0.8 * cos(theta2)) - 1.2 = 0
 *   Guard g0 = cos(theta2) - 0.5 > 0 */
static void test_coupled_crank_slider(void) {
  double L1 = 2.0, L2 = 5.0;
  double t1 = 0.8, t2 = 0.2, s = 6.0;
  for (int it = 0; it < 20; it++) {
    double f0 = L1 * cos(t1) + L2 * cos(t2) - s;
    double f1 = L1 * sin(t1) - L2 * sin(t2) - 0.5;
    double u = 0.8 * cos(t2);
    double f2 = t1 + 0.5 * acos(u) - 1.2;
    double du_dt2 = -0.8 * sin(t2);
    double df2_dt2 = -0.5 * du_dt2 / sqrt(1.0 - u * u);
    double J[9] = {
      -L1 * sin(t1), -L2 * sin(t2), -1.0,
       L1 * cos(t1), -L2 * cos(t2),  0.0,
       1.0,           df2_dt2,       0.0
    };
    double R[9];
    invert_dense(3u, J, R);
    double f[3] = { f0, f1, f2 };
    double dx[3] = { 0.0, 0.0, 0.0 };
    for (int r = 0; r < 3; r++) {
      for (int c = 0; c < 3; c++) dx[r] += R[r * 3 + c] * f[c];
    }
    t1 -= dx[0]; t2 -= dx[1]; s -= dx[2];
  }
  double u = 0.8 * cos(t2);
  double du_dt2 = -0.8 * sin(t2);
  double df2_dt2 = -0.5 * du_dt2 / sqrt(1.0 - u * u);
  double J[9] = {
    -L1 * sin(t1), -L2 * sin(t2), -1.0,
     L1 * cos(t1), -L2 * cos(t2),  0.0,
     1.0,           df2_dt2,       0.0
  };
  double R[9];
  invert_dense(3u, J, R);

  DagBuilder d;
  dag_init(&d);
  uint32_t nt1 = dag_param(&d, 0u);
  uint32_t nt2 = dag_param(&d, 1u);
  uint32_t ns  = dag_param(&d, 2u);
  uint32_t nL1 = dag_param(&d, 3u);
  uint32_t nL2 = dag_param(&d, 4u);
  uint32_t c05 = dag_const(&d, 0.5);
  uint32_t c08 = dag_const(&d, 0.8);
  uint32_t c12 = dag_const(&d, 1.2);
  uint32_t ct1_c = dag_un(&d, SLVS2_OP_COS, nt1);
  uint32_t ct1_s = dag_un(&d, SLVS2_OP_SIN, nt1);
  uint32_t ct2_c = dag_un(&d, SLVS2_OP_COS, nt2);
  uint32_t ct2_s = dag_un(&d, SLVS2_OP_SIN, nt2);

  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD,
                                dag_bin(&d, SLVS1_OP_MUL, nL1, ct1_c),
                                dag_bin(&d, SLVS1_OP_MUL, nL2, ct2_c)),
                        ns);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_SUB,
                                dag_bin(&d, SLVS1_OP_MUL, nL1, ct1_s),
                                dag_bin(&d, SLVS1_OP_MUL, nL2, ct2_s)),
                        c05);
  uint32_t ac = dag_un(&d, SLVS2_OP_ACOS, dag_bin(&d, SLVS1_OP_MUL, c08, ct2_c));
  uint32_t f2 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, nt1, dag_bin(&d, SLVS1_OP_MUL, c05, ac)),
                        c12);
  uint32_t g0 = dag_bin(&d, SLVS1_OP_SUB, ct2_c, c05);

  uint32_t eq_roots[3] = { f0, f1, f2 };
  uint32_t free_idx[3] = { 0u, 1u, 2u };
  double x_star[5] = { t1, t2, s, L1, L2 };
  double box_rad[3] = { 1e-6, 1e-6, 1e-6 };

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 5u, 3u, &d,
                           eq_roots, free_idx, x_star, box_rad, R, NULL, NULL, 0u,
                           1e-12, 0.5, &len);
  uint64_t slen = slvs2_scratch_bytes(0u, 5u, 3u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  printf("  [INFO] Crank-slider: theta1=%.9f theta2=%.9f s=%.9f res=%.3e kappa=%.3e\n",
         t1, t2, s, out.max_abs_res, out.kappa_inf);
  CHECK("S02a: Coupled angular crank-slider (cos/sin/acos) certifies unique root & DOF=2",
        rc == SLVS1_OK_KRAWCZYK && out.status == SLVS1_OK_KRAWCZYK &&
        out.dof == 2ULL && out.max_abs_res <= 1e-12 && out.kappa_inf < 1e-4);
  free(buf);

  /* S02b: #certifyBox manufacturing tolerances on (L1, L2) +/- 1e-4 + guard cos(theta2) > 0.5 */
  double box_rad_gdt[3] = { 2e-3, 2e-3, 2e-3 };
  double x_rad[5] = { 0.0, 0.0, 0.0, 1e-4, 1e-4 };
  uint32_t guards[1] = { g0 };
  buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, SLVS1_FLAG_CHECK_BOX_GDT, 5u, 3u, &d,
                  eq_roots, free_idx, x_star, box_rad_gdt, R, x_rad, guards, 1u,
                  5e-3, 0.5, &len);
  rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S02b: Crank-slider #certifyBox GD&T tolerance sheet (L1,L2 +/- 1e-4) + guard certifies",
        rc == SLVS1_OK_KRAWCZYK && out.dof == 2ULL && out.kappa_inf < 0.05);
  free(buf);
  free(scr);
}

/* S03: Coupled Angular Four-Bar Linkage Exercising ALL 4 Trig Ops (SIN, COS, ASIN, ACOS)
 *   Fixed link lengths p = (L0, L1, L2, L3) = (4.0, 2.0, 4.5, 3.0) (indices 3..6)
 *   Active angles y = (theta1, theta2, theta3) (indices 0..2)
 *   F0 = L1*cos(t1) + L2*cos(t2) - L3*cos(t3) - L0 = 0
 *   F1 = L1*sin(t1) + L2*sin(t2) - L3*sin(t3) = 0
 *   F2 = t1 + 0.2 * asin(0.5 * sin(t3)) - 0.9 = 0
 *   Transmission-angle guard using ACOS:
 *     g0 = acos(cos(t2)*cos(t3) + sin(t2)*sin(t3)) - 0.4 > 0 */
static void test_coupled_four_bar_all_trig(void) {
  double L0 = 4.0, L1 = 2.0, L2 = 4.5, L3 = 3.0;
  double t1 = 0.8, t2 = 0.3, t3 = 1.2;
  for (int it = 0; it < 25; it++) {
    double f0 = L1 * cos(t1) + L2 * cos(t2) - L3 * cos(t3) - L0;
    double f1 = L1 * sin(t1) + L2 * sin(t2) - L3 * sin(t3);
    double u = 0.5 * sin(t3);
    double f2 = t1 + 0.2 * asin(u) - 0.9;
    double df2_dt3 = 0.2 * (0.5 * cos(t3)) / sqrt(1.0 - u * u);
    double J[9] = {
      -L1 * sin(t1), -L2 * sin(t2),  L3 * sin(t3),
       L1 * cos(t1),  L2 * cos(t2), -L3 * cos(t3),
       1.0,           0.0,           df2_dt3
    };
    double R[9];
    invert_dense(3u, J, R);
    double f[3] = { f0, f1, f2 };
    double dx[3] = { 0.0, 0.0, 0.0 };
    for (int r = 0; r < 3; r++) {
      for (int c = 0; c < 3; c++) dx[r] += R[r * 3 + c] * f[c];
    }
    t1 -= dx[0]; t2 -= dx[1]; t3 -= dx[2];
  }
  double u = 0.5 * sin(t3);
  double df2_dt3 = 0.2 * (0.5 * cos(t3)) / sqrt(1.0 - u * u);
  double J[9] = {
    -L1 * sin(t1), -L2 * sin(t2),  L3 * sin(t3),
     L1 * cos(t1),  L2 * cos(t2), -L3 * cos(t3),
     1.0,           0.0,           df2_dt3
  };
  double R[9];
  invert_dense(3u, J, R);

  DagBuilder d;
  dag_init(&d);
  uint32_t nt1 = dag_param(&d, 0u);
  uint32_t nt2 = dag_param(&d, 1u);
  uint32_t nt3 = dag_param(&d, 2u);
  uint32_t nL0 = dag_param(&d, 3u);
  uint32_t nL1 = dag_param(&d, 4u);
  uint32_t nL2 = dag_param(&d, 5u);
  uint32_t nL3 = dag_param(&d, 6u);
  uint32_t c02 = dag_const(&d, 0.2);
  uint32_t c05 = dag_const(&d, 0.5);
  uint32_t c09 = dag_const(&d, 0.9);
  uint32_t c04 = dag_const(&d, 0.4);
  uint32_t c25 = dag_const(&d, 2.5);

  uint32_t ct1 = dag_un(&d, SLVS2_OP_COS, nt1);
  uint32_t st1 = dag_un(&d, SLVS2_OP_SIN, nt1);
  uint32_t ct2 = dag_un(&d, SLVS2_OP_COS, nt2);
  uint32_t st2 = dag_un(&d, SLVS2_OP_SIN, nt2);
  uint32_t ct3 = dag_un(&d, SLVS2_OP_COS, nt3);
  uint32_t st3 = dag_un(&d, SLVS2_OP_SIN, nt3);

  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_SUB,
                                dag_bin(&d, SLVS1_OP_ADD,
                                        dag_bin(&d, SLVS1_OP_MUL, nL1, ct1),
                                        dag_bin(&d, SLVS1_OP_MUL, nL2, ct2)),
                                dag_bin(&d, SLVS1_OP_MUL, nL3, ct3)),
                        nL0);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD,
                                dag_bin(&d, SLVS1_OP_MUL, nL1, st1),
                                dag_bin(&d, SLVS1_OP_MUL, nL2, st2)),
                        dag_bin(&d, SLVS1_OP_MUL, nL3, st3));
  uint32_t as_nd = dag_un(&d, SLVS2_OP_ASIN, dag_bin(&d, SLVS1_OP_MUL, c05, st3));
  uint32_t f2 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, nt1, dag_bin(&d, SLVS1_OP_MUL, c02, as_nd)),
                        c09);

  /* Transmission angle mu = acos(cos(t2)*cos(t3) + sin(t2)*sin(t3)) */
  uint32_t dot23 = dag_bin(&d, SLVS1_OP_ADD,
                           dag_bin(&d, SLVS1_OP_MUL, ct2, ct3),
                           dag_bin(&d, SLVS1_OP_MUL, st2, st3));
  uint32_t mu = dag_un(&d, SLVS2_OP_ACOS, dot23);
  uint32_t g_ok  = dag_bin(&d, SLVS1_OP_SUB, mu, c04);
  uint32_t g_bad = dag_bin(&d, SLVS1_OP_SUB, mu, c25);

  uint32_t eq_roots[3] = { f0, f1, f2 };
  uint32_t free_idx[3] = { 0u, 1u, 2u };
  double x_star[7] = { t1, t2, t3, L0, L1, L2, L3 };
  double box_rad[3] = { 2e-3, 2e-3, 2e-3 };
  double x_rad[7] = { 0.0, 0.0, 0.0, 1e-4, 1e-4, 1e-4, 1e-4 };
  uint32_t guards_ok[1] = { g_ok };
  uint32_t guards_bad[1] = { g_bad };

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, SLVS1_FLAG_CHECK_BOX_GDT, 7u, 3u, &d,
                           eq_roots, free_idx, x_star, box_rad, R, x_rad, guards_ok, 1u,
                           5e-3, 0.5, &len);
  uint64_t slen = slvs2_scratch_bytes(SLVS1_FLAG_CHECK_BOX_GDT, 7u, 3u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  double mu_val = acos(cos(t2) * cos(t3) + sin(t2) * sin(t3));
  printf("  [INFO] Four-bar: t1=%.6f t2=%.6f t3=%.6f mu=%.6f rad kappa=%.3e\n",
         t1, t2, t3, mu_val, out.kappa_inf);
  CHECK("S03a: Coupled four-bar (SIN+COS+ASIN+ACOS) #certifyBox + transmission-angle guard certifies (DOF=4)",
        rc == SLVS1_OK_KRAWCZYK && out.dof == 4ULL && out.kappa_inf < 0.05);
  free(buf);

  buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, SLVS1_FLAG_CHECK_BOX_GDT, 7u, 3u, &d,
                  eq_roots, free_idx, x_star, box_rad, R, x_rad, guards_bad, 1u,
                  5e-3, 0.5, &len);
  rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S03b: Four-bar violated ACOS transmission-angle guard rejected fail-closed (SLVS1_ERR_KRAWCZYK)",
        rc == SLVS1_ERR_KRAWCZYK && out.status == SLVS1_ERR_KRAWCZYK);
  free(buf);
  free(scr);
}

/* S04: Transcendental Constraint Defect Catch (Small-Angle Approximation Defect)
 *   Belt-wrap / Kepler constraint: F(theta) = theta + sin(theta) - 1.0 = 0.
 *   Unverified small-angle solver assumes sin(theta) ~ theta -> candidate theta_lin = 0.5
 *   (true residual = -0.020574...). True root: theta* = 0.5109734293885691. */
static void test_transcendental_defect_catch(void) {
  DagBuilder d;
  dag_init(&d);
  uint32_t th = dag_param(&d, 0u);
  uint32_t c1 = dag_const(&d, 1.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, th, dag_un(&d, SLVS2_OP_SIN, th)),
                        c1);
  uint32_t eq[1] = { f0 };
  uint32_t fr[1] = { 0u };
  double br[1] = { 1e-6 };

  double xs_bad[1] = { 0.5 };
  double R_bad[1] = { 1.0 / (1.0 + cos(0.5)) };
  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u, &d,
                           eq, fr, xs_bad, br, R_bad, NULL, NULL, 0u, 1e-6, 0.5, &len);
  uint64_t slen = slvs2_scratch_bytes(0u, 1u, 1u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S04a: Small-angle transcendental defect (theta=0.5) REJECTED with SLVS1_ERR_RESIDUAL",
        rc == SLVS1_ERR_RESIDUAL && out.max_abs_res > 0.02);
  free(buf);

  /* Relaxed eps_res=0.05 still catches wrong box around theta=0.5! */
  buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u, &d,
                  eq, fr, xs_bad, br, R_bad, NULL, NULL, 0u, 0.05, 0.5, &len);
  rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S04b: Small-angle defect with loose eps_res still REJECTED by Krawczyk inclusion",
        rc == SLVS1_ERR_KRAWCZYK);
  free(buf);

  /* True root via Newton */
  double t = 0.5;
  for (int i = 0; i < 15; i++) t -= (t + sin(t) - 1.0) / (1.0 + cos(t));
  double xs_ok[1] = { t };
  double R_ok[1] = { 1.0 / (1.0 + cos(t)) };
  buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u, &d,
                  eq, fr, xs_ok, br, R_ok, NULL, NULL, 0u, 1e-12, 0.5, &len);
  rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S04c: True transcendental root theta*=0.5109734294 CERTIFIED with SLVS1_OK_KRAWCZYK",
        rc == SLVS1_OK_KRAWCZYK && out.max_abs_res <= 1e-13 && out.kappa_inf < 1e-5);
  free(buf);
  free(scr);
}

/* S05: Dead-Center Toggle Fold Singularity in Angular Crank-Slider */
static void test_dead_center_singularity(void) {
  DagBuilder d;
  dag_init(&d);
  uint32_t t1 = dag_param(&d, 0u);
  uint32_t t2 = dag_param(&d, 1u);
  uint32_t c2 = dag_const(&d, 2.0);
  uint32_t c5 = dag_const(&d, 5.0);
  uint32_t c7 = dag_const(&d, 7.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD,
                                dag_bin(&d, SLVS1_OP_MUL, c2, dag_un(&d, SLVS2_OP_COS, t1)),
                                dag_bin(&d, SLVS1_OP_MUL, c5, dag_un(&d, SLVS2_OP_COS, t2))),
                        c7);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_MUL, c2, dag_un(&d, SLVS2_OP_SIN, t1)),
                        dag_bin(&d, SLVS1_OP_MUL, c5, dag_un(&d, SLVS2_OP_SIN, t2)));
  uint32_t eq[2] = { f0, f1 };
  uint32_t fr[2] = { 0u, 1u };
  double xs[2] = { 0.0, 0.0 };
  double br[2] = { 1e-5, 1e-5 };
  double R_fake[4] = { 1.0, 0.0, 0.0, 1.0 };
  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 2u, 2u, &d,
                           eq, fr, xs, br, R_fake, NULL, NULL, 0u, 1e-12, 0.99, &len);
  uint64_t slen = slvs2_scratch_bytes(0u, 2u, 2u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_slvs2_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S05: Dead-center toggle fold singularity (t1=0, t2=0, s=L1+L2) rejected with SLVS1_ERR_RANK",
        rc == SLVS1_ERR_RANK && out.status == SLVS1_ERR_RANK);
  free(buf);
  free(scr);
}

/* S06: Strict |x| < 1 Domain Guards on ASIN & ACOS */
static void test_asin_acos_domain_guards(void) {
  DagBuilder d_as, d_ac;
  dag_init(&d_as);
  uint32_t xa = dag_param(&d_as, 0u);
  uint32_t fa = dag_bin(&d_as, SLVS1_OP_SUB, dag_un(&d_as, SLVS2_OP_ASIN, xa), dag_const(&d_as, 0.0));

  dag_init(&d_ac);
  uint32_t xc = dag_param(&d_ac, 0u);
  uint32_t fc = dag_bin(&d_ac, SLVS1_OP_SUB, dag_un(&d_ac, SLVS2_OP_ACOS, xc),
                        dag_const(&d_ac, acos(0.999)));

  uint32_t eq_a[1] = { fa }, eq_c[1] = { fc }, fr[1] = { 0u };
  double R1[1] = { 1.0 };
  uint64_t len = 0ULL;
  uint64_t slen = slvs2_scratch_bytes(0u, 1u, 1u, 8u);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;

  /* S06a: asin(1.0) and acos(-1.0) rejected fail-closed even in residual-only mode! */
  double x_one[1] = { 1.0 }, x_mone[1] = { -1.0 }, br0[1] = { 0.0 };
  uint8_t *b1 = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, SLVS1_FLAG_RESIDUAL_ONLY, 1u, 1u,
                          &d_as, eq_a, fr, x_one, br0, NULL, NULL, NULL, 0u, 10.0, 0.0, &len);
  uint64_t rc1 = run_slvs2_checker(b1, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(b1);

  uint8_t *b2 = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, SLVS1_FLAG_RESIDUAL_ONLY, 1u, 1u,
                          &d_ac, eq_c, fr, x_mone, br0, NULL, NULL, NULL, 0u, 10.0, 0.0, &len);
  uint64_t rc2 = run_slvs2_checker(b2, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(b2);
  CHECK("S06a: Boundary asin(1.0) & acos(-1.0) fail closed with SLVS1_ERR_DOMAIN",
        rc1 == SLVS1_ERR_DOMAIN && rc2 == SLVS1_ERR_DOMAIN);

  /* S06b: Out-of-domain |x| > 1 rejected fail-closed */
  double x_gt[1] = { 1.001 }, x_lt[1] = { -1.001 }, br_s[1] = { 1e-6 };
  b1 = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u,
                 &d_as, eq_a, fr, x_gt, br_s, R1, NULL, NULL, 0u, 10.0, 0.5, &len);
  rc1 = run_slvs2_checker(b1, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(b1);
  b2 = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u,
                 &d_ac, eq_c, fr, x_lt, br_s, R1, NULL, NULL, 0u, 10.0, 0.5, &len);
  rc2 = run_slvs2_checker(b2, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(b2);
  CHECK("S06b: Out-of-domain asin(1.001) & acos(-1.001) fail closed with SLVS1_ERR_DOMAIN",
        rc1 == SLVS1_ERR_DOMAIN && rc2 == SLVS1_ERR_DOMAIN);

  /* S06c: Box straddling |x|=1 (x*=0.9999, box_rad=2e-4 => hi=1.0001 >= 1) fails closed in box eval! */
  double x_near[1] = { 0.9999 }, br_straddle[1] = { 2e-4 };
  DagBuilder d_str;
  dag_init(&d_str);
  uint32_t xs_n = dag_param(&d_str, 0u);
  uint32_t f_str = dag_bin(&d_str, SLVS1_OP_SUB, dag_un(&d_str, SLVS2_OP_ASIN, xs_n),
                           dag_const(&d_str, asin(0.9999)));
  uint32_t eq_s[1] = { f_str };
  double R_str[1] = { sqrt(1.0 - 0.9999 * 0.9999) };
  b1 = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u,
                 &d_str, eq_s, fr, x_near, br_straddle, R_str, NULL, NULL, 0u, 1e-10, 0.5, &len);
  rc1 = run_slvs2_checker(b1, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(b1);
  CHECK("S06c: Box straddling x=1 ([0.9997, 1.0001]) fails closed with SLVS1_ERR_DOMAIN",
        rc1 == SLVS1_ERR_DOMAIN);

  /* S06d: Strictly interior acos(0.999) with box_rad=1e-5 certifies! */
  double x_in[1] = { 0.999 }, br_in[1] = { 1e-5 };
  double R_in[1] = { -sqrt(1.0 - 0.999 * 0.999) };
  b2 = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u,
                 &d_ac, eq_c, fr, x_in, br_in, R_in, NULL, NULL, 0u, 1e-12, 0.5, &len);
  rc2 = run_slvs2_checker(b2, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(b2);
  CHECK("S06d: Strictly interior acos(0.999) +/- 1e-5 certifies with SLVS1_OK_KRAWCZYK",
        rc2 == SLVS1_OK_KRAWCZYK && out.kappa_inf < 0.05);
  free(scr);
}

/* S07: Backward Compatibility (SLVS1 v1) & Wire Version Discipline */
static void test_wire_compat_and_discipline(void) {
  /* Algebraic circle-circle with SLVS1 v1 header */
  DagBuilder d1;
  dag_init(&d1);
  uint32_t x = dag_param(&d1, 0u), y = dag_param(&d1, 1u), c1 = dag_const(&d1, 1.0);
  uint32_t f0 = dag_bin(&d1, SLVS1_OP_SUB,
                        dag_bin(&d1, SLVS1_OP_ADD, dag_un(&d1, SLVS1_OP_SQUARE, x),
                                dag_un(&d1, SLVS1_OP_SQUARE, y)), c1);
  uint32_t f1 = dag_bin(&d1, SLVS1_OP_SUB,
                        dag_bin(&d1, SLVS1_OP_ADD,
                                dag_un(&d1, SLVS1_OP_SQUARE, dag_bin(&d1, SLVS1_OP_SUB, x, c1)),
                                dag_un(&d1, SLVS1_OP_SQUARE, y)), c1);
  uint32_t eq[2] = { f0, f1 }, fr[2] = { 0u, 1u };
  double xs[2] = { 0.5, sqrt(3.0) * 0.5 }, br[2] = { 1e-6, 1e-6 };
  double J[4] = { 1.0, sqrt(3.0), -1.0, sqrt(3.0) }, R[4];
  invert_dense(2u, J, R);

  uint64_t len = 0ULL;
  uint8_t *b1 = pack_slvs((uint32_t)SLVS1_MAGIC, SLVS1_VERSION, 0u, 2u, 2u, &d1,
                          eq, fr, xs, br, R, NULL, NULL, 0u, 1e-12, 0.5, &len);
  uint64_t slen = slvs2_scratch_bytes(0u, 2u, 2u, d1.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_slvs2_checker(b1, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S07a: SLVS1 v1 algebraic tape backward-compatible in SLVS2 checker",
        rc == SLVS1_OK_KRAWCZYK && out.dof == 0ULL);
  free(b1);
  free(scr);

  /* SLVS1 v1 header smuggling SIN opcode MUST be rejected */
  DagBuilder dt;
  dag_init(&dt);
  uint32_t tx = dag_param(&dt, 0u);
  uint32_t ft = dag_un(&dt, SLVS2_OP_SIN, tx);
  uint32_t eqt[1] = { ft }, frt[1] = { 0u };
  double xst[1] = { 0.0 }, brt[1] = { 1e-6 }, Rt[1] = { 1.0 };
  uint8_t *bsmug = pack_slvs((uint32_t)SLVS1_MAGIC, SLVS1_VERSION, 0u, 1u, 1u, &dt,
                             eqt, frt, xst, brt, Rt, NULL, NULL, 0u, 1e-12, 0.5, &len);
  slen = slvs2_scratch_bytes(0u, 1u, 1u, dt.n_nodes);
  scr = (uint8_t *)calloc(1, (size_t)slen);
  rc = run_slvs2_checker(bsmug, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("S07b: SLVS1 v1 header with SIN opcode rejected with SLVS1_ERR_BAD_WIRE",
        rc == SLVS1_ERR_BAD_WIRE);
  free(bsmug);

  /* Invalid opcode 13 and nonzero b operand on unary SIN rejected */
  dt.nodes[1].op = 13u;
  uint8_t *bbad = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u, &dt,
                            eqt, frt, xst, brt, Rt, NULL, NULL, 0u, 1e-12, 0.5, &len);
  uint64_t rc_op = run_slvs2_checker(bbad, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(bbad);
  dt.nodes[1].op = SLVS2_OP_SIN;
  dt.nodes[1].b = 1u;
  bbad = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 1u, 1u, &dt,
                   eqt, frt, xst, brt, Rt, NULL, NULL, 0u, 1e-12, 0.5, &len);
  uint64_t rc_b = run_slvs2_checker(bbad, len, scr, slen, &out, SLVS1_OUT_BYTES);
  free(bbad);
  CHECK("S07c: Unknown opcode 13 & nonzero unary b rejected with SLVS1_ERR_BAD_WIRE",
        rc_op == SLVS1_ERR_BAD_WIRE && rc_b == SLVS1_ERR_BAD_WIRE);
  free(scr);
}

/* S08: Microbenchmark (algebraic circle-circle vs transcendental crank-slider) */
static double now_us(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static void bench_slvs2(void) {
  double L1 = 2.0, L2 = 5.0, t1 = 0.8, t2 = 0.2, s = 6.0;
  for (int it = 0; it < 20; it++) {
    double f0 = L1 * cos(t1) + L2 * cos(t2) - s;
    double f1 = L1 * sin(t1) - L2 * sin(t2) - 0.5;
    double u = 0.8 * cos(t2);
    double f2 = t1 + 0.5 * acos(u) - 1.2;
    double df2_dt2 = -0.5 * (-0.8 * sin(t2)) / sqrt(1.0 - u * u);
    double J[9] = {
      -L1 * sin(t1), -L2 * sin(t2), -1.0,
       L1 * cos(t1), -L2 * cos(t2),  0.0,
       1.0,           df2_dt2,       0.0
    };
    double R[9];
    invert_dense(3u, J, R);
    double f[3] = { f0, f1, f2 }, dx[3] = {0, 0, 0};
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) dx[r] += R[r * 3 + c] * f[c];
    t1 -= dx[0]; t2 -= dx[1]; s -= dx[2];
  }
  double u = 0.8 * cos(t2);
  double J[9] = {
    -L1 * sin(t1), -L2 * sin(t2), -1.0,
     L1 * cos(t1), -L2 * cos(t2),  0.0,
     1.0, -0.5 * (-0.8 * sin(t2)) / sqrt(1.0 - u * u), 0.0
  };
  double R[9];
  invert_dense(3u, J, R);

  DagBuilder d;
  dag_init(&d);
  uint32_t nt1 = dag_param(&d, 0u), nt2 = dag_param(&d, 1u), ns = dag_param(&d, 2u);
  uint32_t nL1 = dag_param(&d, 3u), nL2 = dag_param(&d, 4u);
  uint32_t c05 = dag_const(&d, 0.5), c08 = dag_const(&d, 0.8), c12 = dag_const(&d, 1.2);
  uint32_t ct1_c = dag_un(&d, SLVS2_OP_COS, nt1), ct1_s = dag_un(&d, SLVS2_OP_SIN, nt1);
  uint32_t ct2_c = dag_un(&d, SLVS2_OP_COS, nt2), ct2_s = dag_un(&d, SLVS2_OP_SIN, nt2);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, dag_bin(&d, SLVS1_OP_MUL, nL1, ct1_c),
                                dag_bin(&d, SLVS1_OP_MUL, nL2, ct2_c)), ns);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_SUB, dag_bin(&d, SLVS1_OP_MUL, nL1, ct1_s),
                                dag_bin(&d, SLVS1_OP_MUL, nL2, ct2_s)), c05);
  uint32_t f2 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, nt1,
                                dag_bin(&d, SLVS1_OP_MUL, c05,
                                        dag_un(&d, SLVS2_OP_ACOS, dag_bin(&d, SLVS1_OP_MUL, c08, ct2_c)))),
                        c12);
  uint32_t eq[3] = { f0, f1, f2 }, fr[3] = { 0u, 1u, 2u };
  double xs[5] = { t1, t2, s, L1, L2 }, br[3] = { 1e-6, 1e-6, 1e-6 };
  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs((uint32_t)SLVS2_MAGIC, SLVS2_VERSION, 0u, 5u, 3u, &d,
                           eq, fr, xs, br, R, NULL, NULL, 0u, 1e-12, 0.5, &len);
  uint64_t slen = slvs2_scratch_bytes(0u, 5u, 3u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  const int iters = 200;
  double t0 = now_us();
  uint64_t ok_cnt = 0ULL;
#ifdef SLVS2_LINK_VERIFIED_OBJ
  for (int i = 0; i < iters; i++) {
    if (leanqbe_slvs2_check_krawczyk_iv64(buf, len, scr, slen, (uint8_t *)&out, SLVS1_OUT_BYTES) == SLVS1_OK_KRAWCZYK) {
      ok_cnt++;
    }
  }
#else
  for (int i = 0; i < iters; i++) {
    if (slvs2_check_krawczyk_iv64(buf, len, scr, slen, (uint8_t *)&out, SLVS1_OUT_BYTES) == SLVS1_OK_KRAWCZYK) {
      ok_cnt++;
    }
  }
#endif
  double dt = (now_us() - t0) / (double)iters;
  printf("  [BENCH] SLVS2 coupled crank-slider (m=3, n_nodes=%u, cos/sin/acos): %.2f us/check\n",
         d.n_nodes, dt);
  CHECK("S08: Microbenchmark 200/200 SLVS2 crank-slider checks certified", ok_cnt == (uint64_t)iters);
  free(buf);
  free(scr);
}

int main(void) {
  test_trig_ball_accuracy();
  test_coupled_crank_slider();
  test_coupled_four_bar_all_trig();
  test_transcendental_defect_catch();
  test_dead_center_singularity();
  test_asin_acos_domain_guards();
  test_wire_compat_and_discipline();
  bench_slvs2();
  printf("== test_slvs2_krawczyk: %d passed, %d failed ==\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
