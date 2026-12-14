/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * test_slvs1_krawczyk.c - Comprehensive C11 (-Wall -Wextra -Werror -fsanitize=address,undefined)
 * test suite for SLVS1 pure-GPR SlvsBall Krawczyk + Neumann + #certifyBox checker.
 *
 * When compiled with -DSLVS1_LINK_VERIFIED_OBJ, runs EVERY test against BOTH the C11
 * reference header AND the LeanQbe kernel-verified SysV x86-64 object (`leanqbe_slvs1_*`)
 * and checks 100% bit-for-bit parity on status and 48-byte Slvs1CertOut!
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "slvs1_krawczyk_abi.h"
#include "slvs1_krawczyk_checker.h"

#ifdef SLVS1_LINK_VERIFIED_OBJ
extern uint64_t leanqbe_slvs1_check_krawczyk_iv64(
    const uint8_t *in_buf, uint64_t in_len,
    uint8_t *scr_buf, uint64_t scr_len,
    uint8_t *out_buf, uint64_t out_len);
#endif

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(name, cond) do { \
  if (cond) { \
    g_pass++; \
    printf("[PASS] %s\n", (name)); \
  } else { \
    g_fail++; \
    printf("[FAIL] %s (line %d)\n", (name), __LINE__); \
  } \
} while (0)

static uint64_t run_checker(const uint8_t *in_buf, uint64_t in_len,
                            uint8_t *scr_buf, uint64_t scr_len,
                            Slvs1CertOut *out_c, uint64_t out_len) {
  memset(out_c, 0xA5, sizeof(*out_c));
  uint64_t rc_c = slvs1_check_krawczyk_iv64(
      in_buf, in_len, scr_buf, scr_len, (uint8_t *)out_c, out_len);
#ifdef SLVS1_LINK_VERIFIED_OBJ
  uint8_t *scr_q = NULL;
  if (scr_buf != NULL && scr_len > 0ULL) {
    scr_q = (uint8_t *)calloc(1, (size_t)scr_len);
  }
  Slvs1CertOut out_q;
  memset(&out_q, 0xA5, sizeof(out_q));
  uint64_t rc_q = leanqbe_slvs1_check_krawczyk_iv64(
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

/* Simple dynamic SLVS1 wire builder */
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

static uint8_t *pack_slvs1(
    uint32_t flags, uint32_t n_vars, uint32_t m_eqs,
    const DagBuilder *dag,
    const uint32_t *eq_roots, const uint32_t *free_idx,
    const double *x_star, const double *box_rad,
    const double *R_mat,
    const double *x_rad,
    const uint32_t *guard_roots, uint32_t n_guards,
    double eps_res, double kappa_max,
    uint64_t *len_out) {
  uint64_t expected = slvs1_expected_bytes(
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
  hdr.magic = (uint32_t)SLVS1_MAGIC;
  hdr.version = SLVS1_VERSION;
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

/* Dense m x m Gaussian elimination with partial pivoting to compute approximate R ~ J^{-1}. */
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
      if (r == col) {
        continue;
      }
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

/* T01 & T02: 2D circle-circle intersection: x^2 + y^2 - 1 = 0, (x-1)^2 + y^2 - 1 = 0 */
static void test_circle_circle(void) {
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t y = dag_param(&d, 1u);
  uint32_t c1 = dag_const(&d, 1.0);
  uint32_t x2 = dag_un(&d, SLVS1_OP_SQUARE, x);
  uint32_t y2 = dag_un(&d, SLVS1_OP_SQUARE, y);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB, dag_bin(&d, SLVS1_OP_ADD, x2, y2), c1);
  uint32_t xm1 = dag_bin(&d, SLVS1_OP_SUB, x, c1);
  uint32_t xm1_2 = dag_un(&d, SLVS1_OP_SQUARE, xm1);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB, dag_bin(&d, SLVS1_OP_ADD, xm1_2, y2), c1);

  uint32_t eq_roots[2] = { f0, f1 };
  uint32_t free_idx[2] = { 0u, 1u };
  double x_star[2] = { 0.5, sqrt(3.0) * 0.5 };
  double box_rad[2] = { 1e-6, 1e-6 };
  /* J = [[2x, 2y], [2(x-1), 2y]] = [[1, sqrt(3)], [-1, sqrt(3)]] */
  double J[4] = { 1.0, sqrt(3.0), -1.0, sqrt(3.0) };
  double R[4];
  invert_dense(2u, J, R);

  /* T01: Residual-only mode */
  double zero_rad[2] = { 0.0, 0.0 };
  uint64_t len1 = 0ULL;
  uint8_t *buf1 = pack_slvs1(SLVS1_FLAG_RESIDUAL_ONLY, 2u, 2u, &d, eq_roots, free_idx,
                             x_star, zero_rad, NULL, NULL, NULL, 0u, 1e-12, 0.0, &len1);
  uint64_t slen1 = slvs1_scratch_bytes(SLVS1_FLAG_RESIDUAL_ONLY, 2u, 2u, d.n_nodes);
  uint8_t *scr1 = (uint8_t *)calloc(1, (size_t)slen1);
  Slvs1CertOut out1;
  uint64_t rc1 = run_checker(buf1, len1, scr1, slen1, &out1, SLVS1_OUT_BYTES);
  CHECK("T01: Circle-circle residual-only certifies",
        rc1 == SLVS1_OK_RESIDUAL && out1.status == SLVS1_OK_RESIDUAL &&
        out1.max_abs_res <= 1e-12);
  free(buf1);
  free(scr1);

  /* T02: Full Krawczyk + Neumann rank/DOF */
  uint64_t len2 = 0ULL;
  uint8_t *buf2 = pack_slvs1(0u, 2u, 2u, &d, eq_roots, free_idx,
                             x_star, box_rad, R, NULL, NULL, 0u, 1e-12, 0.99, &len2);
  uint64_t slen2 = slvs1_scratch_bytes(0u, 2u, 2u, d.n_nodes);
  uint8_t *scr2 = (uint8_t *)calloc(1, (size_t)slen2);
  Slvs1CertOut out2;
  uint64_t rc2 = run_checker(buf2, len2, scr2, slen2, &out2, SLVS1_OUT_BYTES);
  CHECK("T02: Circle-circle full Krawczyk certifies unique root & DOF=0",
        rc2 == SLVS1_OK_KRAWCZYK && out2.status == SLVS1_OK_KRAWCZYK &&
        out2.dof == 0ULL && out2.max_abs_res <= 1e-12 &&
        out2.kappa_inf > 0.0 && out2.kappa_inf < 1e-4 &&
        out2.cert_radius == 1e-6 && out2.reserved == 0ULL);
  free(buf2);
  free(scr2);
}

/* T03: Underdetermined linkage (n_vars=4, m_eqs=2 => DOF=2) */
static void test_underdetermined_linkage(void) {
  /* Fixed params: x[0] = 3.0, x[2] = 4.0; Active vars: x[1] (y1), x[3] (y2).
   * F0 = sqrt(x[0]^2 + x[1]^2) - 5.0 = 0  => y1 = 4.0
   * F1 = x[1] * x[3] - x[2] - 4.0 = 0     => y2 = 2.0 */
  DagBuilder d;
  dag_init(&d);
  uint32_t v0 = dag_param(&d, 0u);
  uint32_t v1 = dag_param(&d, 1u);
  uint32_t v2 = dag_param(&d, 2u);
  uint32_t v3 = dag_param(&d, 3u);
  uint32_t c5 = dag_const(&d, 5.0);
  uint32_t c4 = dag_const(&d, 4.0);
  uint32_t s0 = dag_un(&d, SLVS1_OP_SQRT,
                       dag_bin(&d, SLVS1_OP_ADD,
                               dag_un(&d, SLVS1_OP_SQUARE, v0),
                               dag_un(&d, SLVS1_OP_SQUARE, v1)));
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB, s0, c5);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_SUB, dag_bin(&d, SLVS1_OP_MUL, v1, v3), v2), c4);

  uint32_t eq_roots[2] = { f0, f1 };
  uint32_t free_idx[2] = { 1u, 3u };
  double x_star[4] = { 3.0, 4.0, 4.0, 2.0 };
  double box_rad[2] = { 1e-5, 1e-5 };
  /* dF/d(v1,v3) = [[v1/5, 0], [v3, v1]] = [[0.8, 0], [2.0, 4.0]] */
  double J[4] = { 0.8, 0.0, 2.0, 4.0 };
  double R[4];
  invert_dense(2u, J, R);

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(0u, 4u, 2u, &d, eq_roots, free_idx,
                            x_star, box_rad, R, NULL, NULL, 0u, 1e-12, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 4u, 2u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T03: Underdetermined linkage certifies exact DOF=2",
        rc == SLVS1_OK_KRAWCZYK && out.status == SLVS1_OK_KRAWCZYK &&
        out.dof == 2ULL && out.kappa_inf < 1e-3);
  free(buf);
  free(scr);
}

/* T04: 3D algebraic sketch exercising ALL 9 opcodes (CONST..SQUARE) */
static void test_3d_all_opcodes(void) {
  /* x=1, y=2, z=3:
   * F0 = 1 / (x + 1) - 0.5 = 0
   * F1 = sqrt(y^2 + z^2 + 3) - 4 = 0
   * F2 = (-x) * y + z - 1 = 0 */
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t y = dag_param(&d, 1u);
  uint32_t z = dag_param(&d, 2u);
  uint32_t c1 = dag_const(&d, 1.0);
  uint32_t c_half = dag_const(&d, 0.5);
  uint32_t c3 = dag_const(&d, 3.0);
  uint32_t c4 = dag_const(&d, 4.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_DIV, c1, dag_bin(&d, SLVS1_OP_ADD, x, c1)),
                        c_half);
  uint32_t rad = dag_bin(&d, SLVS1_OP_ADD,
                         dag_bin(&d, SLVS1_OP_ADD,
                                 dag_un(&d, SLVS1_OP_SQUARE, y),
                                 dag_un(&d, SLVS1_OP_SQUARE, z)),
                         c3);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB, dag_un(&d, SLVS1_OP_SQRT, rad), c4);
  uint32_t f2 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD,
                                dag_bin(&d, SLVS1_OP_MUL, dag_un(&d, SLVS1_OP_NEG, x), y),
                                z),
                        c1);

  uint32_t eq_roots[3] = { f0, f1, f2 };
  uint32_t free_idx[3] = { 0u, 1u, 2u };
  double x_star[3] = { 1.0, 2.0, 3.0 };
  double box_rad[3] = { 1e-5, 2e-5, 3e-5 };
  /* J = [[-1/4, 0, 0], [0, 2/4, 3/4], [-2, -1, 1]] */
  double J[9] = {
    -0.25, 0.0,  0.0,
     0.0,  0.5,  0.75,
    -2.0, -1.0,  1.0
  };
  double R[9];
  invert_dense(3u, J, R);

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(0u, 3u, 3u, &d, eq_roots, free_idx,
                            x_star, box_rad, R, NULL, NULL, 0u, 1e-12, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 3u, 3u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T04: 3D sketch exercises all 9 opcodes and certifies",
        rc == SLVS1_OK_KRAWCZYK && out.dof == 0ULL &&
        out.cert_radius == 3e-5 && out.kappa_inf < 1e-3);
  free(buf);
  free(scr);
}

/* T05 & T06 & T07: Singular rank rejection, Krawczyk box failure, residual failure */
static void test_rejections(void) {
  /* T05: Tangent circles x^2 + y^2 - 1 = 0, (x-2)^2 + y^2 - 1 = 0 at (1, 0):
   * J = [[2, 0], [-2, 0]] (rank 1, singular!). */
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t y = dag_param(&d, 1u);
  uint32_t c1 = dag_const(&d, 1.0);
  uint32_t c2 = dag_const(&d, 2.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD,
                                dag_un(&d, SLVS1_OP_SQUARE, x),
                                dag_un(&d, SLVS1_OP_SQUARE, y)),
                        c1);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD,
                                dag_un(&d, SLVS1_OP_SQUARE, dag_bin(&d, SLVS1_OP_SUB, x, c2)),
                                dag_un(&d, SLVS1_OP_SQUARE, y)),
                        c1);
  uint32_t eq_roots[2] = { f0, f1 };
  uint32_t free_idx[2] = { 0u, 1u };
  double x_star[2] = { 1.0, 0.0 };
  double box_rad[2] = { 1e-5, 1e-5 };
  double R_fake[4] = { 0.5, 0.0, 0.0, 1.0 };

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(0u, 2u, 2u, &d, eq_roots, free_idx,
                            x_star, box_rad, R_fake, NULL, NULL, 0u, 1e-12, 0.99, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 2u, 2u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T05: Tangent circles singular Jacobian rejected with SLVS1_ERR_RANK",
        rc == SLVS1_ERR_RANK && out.status == SLVS1_ERR_RANK);
  free(buf);
  free(scr);

  /* T06: Nonsingular x - 1 = 0 with x* = 1.0 + 1e-4, box_rad = 1e-5 (true root outside box!) */
  DagBuilder d6;
  dag_init(&d6);
  uint32_t vx = dag_param(&d6, 0u);
  uint32_t vc1 = dag_const(&d6, 1.0);
  uint32_t vf0 = dag_bin(&d6, SLVS1_OP_SUB, vx, vc1);
  uint32_t eq6[1] = { vf0 };
  uint32_t fr6[1] = { 0u };
  double xs6[1] = { 1.0001 };
  double br6[1] = { 1e-5 };
  double R6[1] = { 1.0 };
  buf = pack_slvs1(0u, 1u, 1u, &d6, eq6, fr6, xs6, br6, R6, NULL, NULL, 0u, 1e-3, 0.5, &len);
  slen = slvs1_scratch_bytes(0u, 1u, 1u, d6.n_nodes);
  scr = (uint8_t *)calloc(1, (size_t)slen);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T06: Box missing true root rejected with SLVS1_ERR_KRAWCZYK",
        rc == SLVS1_ERR_KRAWCZYK && out.status == SLVS1_ERR_KRAWCZYK);
  free(buf);
  free(scr);

  /* T07: Residual exceeds eps_res */
  buf = pack_slvs1(0u, 1u, 1u, &d6, eq6, fr6, xs6, br6, R6, NULL, NULL, 0u, 1e-6, 0.5, &len);
  slen = slvs1_scratch_bytes(0u, 1u, 1u, d6.n_nodes);
  scr = (uint8_t *)calloc(1, (size_t)slen);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T07: Residual > eps_res rejected with SLVS1_ERR_RESIDUAL",
        rc == SLVS1_ERR_RESIDUAL && out.status == SLVS1_ERR_RESIDUAL &&
        out.max_abs_res >= 9e-5);
  free(buf);
  free(scr);
}

/* T08: Domain failures (div by 0, sqrt < 0, sqrt at 0 in AD) */
static void test_domain_failures(void) {
  /* T08a: DIV by 0 */
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t c1 = dag_const(&d, 1.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_DIV, c1, x);
  uint32_t eq[1] = { f0 };
  uint32_t fr[1] = { 0u };
  double xs[1] = { 0.0 };
  double br[1] = { 1e-4 };
  double R[1] = { 1.0 };
  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R, NULL, NULL, 0u, 1.0, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 1u, 1u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T08a: Division by 0 fails closed with SLVS1_ERR_DOMAIN",
        rc == SLVS1_ERR_DOMAIN && out.status == SLVS1_ERR_DOMAIN);
  free(buf);
  free(scr);

  /* T08b: SQRT of negative */
  dag_init(&d);
  x = dag_param(&d, 0u);
  f0 = dag_un(&d, SLVS1_OP_SQRT, x);
  eq[0] = f0;
  xs[0] = -1.0;
  buf = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R, NULL, NULL, 0u, 1.0, 0.5, &len);
  slen = slvs1_scratch_bytes(0u, 1u, 1u, d.n_nodes);
  scr = (uint8_t *)calloc(1, (size_t)slen);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T08b: Sqrt of negative fails closed with SLVS1_ERR_DOMAIN",
        rc == SLVS1_ERR_DOMAIN && out.status == SLVS1_ERR_DOMAIN);
  free(buf);
  free(scr);

  /* T08c: SQRT(0.0) passes residual-only eval, fails closed in Krawczyk AD! */
  xs[0] = 0.0;
  double br0[1] = { 0.0 };
  buf = pack_slvs1(SLVS1_FLAG_RESIDUAL_ONLY, 1u, 1u, &d, eq, fr, xs, br0,
                   NULL, NULL, NULL, 0u, 1e-12, 0.0, &len);
  slen = slvs1_scratch_bytes(SLVS1_FLAG_RESIDUAL_ONLY, 1u, 1u, d.n_nodes);
  scr = (uint8_t *)calloc(1, (size_t)slen);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T08c: Sqrt(0.0) passes residual-only eval",
        rc == SLVS1_OK_RESIDUAL);
  free(buf);
  free(scr);

  /* Full Krawczyk on sqrt(x) at x = 1e-6 with box_rad = 1e-6 -> 0 in [x], AD fails closed! */
  xs[0] = 1e-6;
  br[0] = 1e-6;
  buf = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R, NULL, NULL, 0u, 1.0, 0.5, &len);
  slen = slvs1_scratch_bytes(0u, 1u, 1u, d.n_nodes);
  scr = (uint8_t *)calloc(1, (size_t)slen);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T08d: Sqrt touching 0 in Krawczyk AD fails closed with SLVS1_ERR_DOMAIN",
        rc == SLVS1_ERR_DOMAIN && out.status == SLVS1_ERR_DOMAIN);
  free(buf);
  free(scr);
}

/* T09 & T10: Wire validation (cycles, duplicate free_idx, pad0, out_len<48) & scratch check */
static void test_wire_and_scratch(void) {
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t y = dag_param(&d, 1u);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB, x, y);
  uint32_t eq[2] = { f0, f0 };
  uint32_t fr_dup[2] = { 0u, 0u };
  double xs[2] = { 1.0, 1.0 };
  double br[2] = { 1e-4, 1e-4 };
  double R[4] = { 1.0, 0.0, 0.0, 1.0 };

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(0u, 2u, 2u, &d, eq, fr_dup, xs, br, R, NULL, NULL, 0u, 1e-6, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 2u, 2u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;

  /* T09a: out_len < 48 returns BAD_WIRE without modifying out_buf (C11 + verified .o parity) */
  uint64_t rc_short = run_checker(buf, len, scr, slen, &out, 47ULL);
  Slvs1CertOut sentinel;
  memset(&sentinel, 0xA5, sizeof(sentinel));
  CHECK("T09a: out_len < 48 returns SLVS1_ERR_BAD_WIRE without writing out_buf",
        rc_short == SLVS1_ERR_BAD_WIRE && memcmp(&out, &sentinel, sizeof(out)) == 0);

  /* T09b: Duplicate free_idx */
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T09b: Duplicate free_idx rejected with SLVS1_ERR_BAD_WIRE",
        rc == SLVS1_ERR_BAD_WIRE && out.status == SLVS1_ERR_BAD_WIRE);

  /* T10: Scratch too small */
  uint32_t fr_ok[2] = { 0u, 1u };
  uint8_t *buf_ok = pack_slvs1(0u, 2u, 2u, &d, eq, fr_ok, xs, br, R,
                               NULL, NULL, 0u, 1e-6, 0.5, &len);
  rc = run_checker(buf_ok, len, scr, slen - 1ULL, &out, SLVS1_OUT_BYTES);
  CHECK("T10: Scratch buffer 1 byte too small rejected with SLVS1_ERR_SCRATCH",
        rc == SLVS1_ERR_SCRATCH && out.status == SLVS1_ERR_SCRATCH);

  /* T09c: Self-referential / cyclic DAG node (a == i) */
  uint8_t *buf_cyc = (uint8_t *)malloc((size_t)len);
  memcpy(buf_cyc, buf_ok, (size_t)len);
  Slvs1Node bad_node = { SLVS1_OP_NEG, 2u, 0u, 0u }; /* node 2 references node 2! */
  memcpy(buf_cyc + SLVS1_HDR_BYTES + 2ULL * 16ULL, &bad_node, sizeof(bad_node));
  rc = run_checker(buf_cyc, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T09c: Non-topological/cyclic DAG rejected with SLVS1_ERR_BAD_WIRE",
        rc == SLVS1_ERR_BAD_WIRE);

  /* T09d: Nonzero pad0 when CHECK_BOX_GDT == 0 */
  memcpy(buf_cyc, buf_ok, (size_t)len);
  uint32_t bad_pad = 1u;
  memcpy(buf_cyc + 28ULL, &bad_pad, 4u);
  rc = run_checker(buf_cyc, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T09d: Nonzero pad0 without CHECK_BOX_GDT rejected with SLVS1_ERR_BAD_WIRE",
        rc == SLVS1_ERR_BAD_WIRE);

  free(buf);
  free(buf_ok);
  free(buf_cyc);
  free(scr);
}

/* T11: #certifyBox parametric GD&T box (m = 8 active vars, 4 fixed toleranced params, 2 guards) */
static void test_certify_box_gdt_m8(void) {
  /* Variables:
   *   active y_0..y_7 at indices 0..7
   *   fixed  p_0..p_3 at indices 8..11 (toleranced with x_rad = 1e-4)
   * Coupled nonlinear assembly chain (m = 8):
   *   y_0^2 + p_0 - 5.0 = 0                         (p_0 = 1.0 => y_0 = 2.0)
   *   y_i^2 - 0.1 * y_{i-1} - p_{i%4} - 3.0 = 0     (i = 1..7)
   * GD&T guards:
   *   g_0 = y_0 - 1.9 > 0   (always > 0.09 on tolerance box!)
   *   g_1 = y_7 - 1.5 > 0   (passes), or y_7 - 2.15 > 0 (fails!) */
  const uint32_t m = 8u;
  const uint32_t n_vars = 12u;
  double p_nom[4] = { 1.0, 1.2, 1.4, 1.6 };
  double y_star[8];
  y_star[0] = sqrt(5.0 - p_nom[0]);
  for (uint32_t i = 1u; i < m; i++) {
    y_star[i] = sqrt(3.0 + p_nom[i % 4u] + 0.1 * y_star[i - 1u]);
  }
  double x_star[12];
  double x_rad[12];
  for (uint32_t i = 0u; i < m; i++) {
    x_star[i] = y_star[i];
    x_rad[i] = 0.0;
  }
  for (uint32_t j = 0u; j < 4u; j++) {
    x_star[m + j] = p_nom[j];
    x_rad[m + j] = 1e-4;
  }

  DagBuilder d;
  dag_init(&d);
  uint32_t y_nd[8], p_nd[4];
  for (uint32_t i = 0u; i < m; i++) {
    y_nd[i] = dag_param(&d, i);
  }
  for (uint32_t j = 0u; j < 4u; j++) {
    p_nd[j] = dag_param(&d, m + j);
  }
  uint32_t c5 = dag_const(&d, 5.0);
  uint32_t c3 = dag_const(&d, 3.0);
  uint32_t c01 = dag_const(&d, 0.1);
  uint32_t cg0 = dag_const(&d, 1.9);
  uint32_t cg1_ok = dag_const(&d, 1.5);
  uint32_t cg1_bad = dag_const(&d, 2.5);

  uint32_t eq_roots[8];
  eq_roots[0] = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, dag_un(&d, SLVS1_OP_SQUARE, y_nd[0]), p_nd[0]),
                        c5);
  for (uint32_t i = 1u; i < m; i++) {
    uint32_t term = dag_bin(&d, SLVS1_OP_MUL, c01, y_nd[i - 1u]);
    uint32_t rhs = dag_bin(&d, SLVS1_OP_ADD,
                           dag_bin(&d, SLVS1_OP_ADD, term, p_nd[i % 4u]), c3);
    eq_roots[i] = dag_bin(&d, SLVS1_OP_SUB, dag_un(&d, SLVS1_OP_SQUARE, y_nd[i]), rhs);
  }
  uint32_t g0 = dag_bin(&d, SLVS1_OP_SUB, y_nd[0], cg0);
  uint32_t g1_ok = dag_bin(&d, SLVS1_OP_SUB, y_nd[7], cg1_ok);
  uint32_t g1_bad = dag_bin(&d, SLVS1_OP_SUB, y_nd[7], cg1_bad);

  /* Lower-bidiagonal Jacobian at nominal point */
  double J[64];
  memset(J, 0, sizeof(J));
  J[0] = 2.0 * y_star[0];
  for (uint32_t i = 1u; i < m; i++) {
    J[i * m + (i - 1u)] = -0.1;
    J[i * m + i] = 2.0 * y_star[i];
  }
  double R[64];
  invert_dense(m, J, R);

  uint32_t free_idx[8] = { 0u, 1u, 2u, 3u, 4u, 5u, 6u, 7u };
  double box_rad[8] = { 1e-3, 1e-3, 1e-3, 1e-3, 1e-3, 1e-3, 1e-3, 1e-3 };
  uint32_t guards_ok[2] = { g0, g1_ok };
  uint32_t guards_bad[2] = { g0, g1_bad };

  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(SLVS1_FLAG_CHECK_BOX_GDT, n_vars, m, &d, eq_roots, free_idx,
                            x_star, box_rad, R, x_rad, guards_ok, 2u, 1e-3, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(SLVS1_FLAG_CHECK_BOX_GDT, n_vars, m, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T11a: #certifyBox m=8 parametric GD&T box + 2 guards certifies (DOF=4)",
        rc == SLVS1_OK_KRAWCZYK && out.dof == 4ULL &&
        out.kappa_inf < 0.05 && out.max_abs_res <= 1e-3);
  free(buf);

  /* T11b: Violated GD&T guard must fail closed */
  buf = pack_slvs1(SLVS1_FLAG_CHECK_BOX_GDT, n_vars, m, &d, eq_roots, free_idx,
                   x_star, box_rad, R, x_rad, guards_bad, 2u, 1e-3, 0.5, &len);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T11b: #certifyBox violated GD&T guard rejected with SLVS1_ERR_KRAWCZYK",
        rc == SLVS1_ERR_KRAWCZYK && out.status == SLVS1_ERR_KRAWCZYK);
  free(buf);

  /* T11c: Nonzero x_rad on active variable rejected with BAD_WIRE */
  x_rad[0] = 1e-5;
  buf = pack_slvs1(SLVS1_FLAG_CHECK_BOX_GDT, n_vars, m, &d, eq_roots, free_idx,
                   x_star, box_rad, R, x_rad, guards_ok, 2u, 1e-3, 0.5, &len);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T11c: Nonzero x_rad on active var rejected with SLVS1_ERR_BAD_WIRE",
        rc == SLVS1_ERR_BAD_WIRE);
  free(buf);
  free(scr);
}

/* T12: Explicit upstream SolveSpace FoldConstants Tol = 0.001 regression test! */
static void test_solvespace_foldconstants_regression(void) {
  /* System:
   *   F0(x, y) = 0.0005 * x + y - 1.0 = 0
   *   F1(x, y) = x - 10.0 = 0
   * Upstream SolveSpace FoldConstants drops 0.0005 (|0.0005| < Tol=0.001) to 0,
   * returning false candidate (x*, y*) = (10.0, 1.0) with true residual 0.005!
   * True root is (10.0, 0.995). */
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t y = dag_param(&d, 1u);
  uint32_t c_small = dag_const(&d, 0.0005);
  uint32_t c1 = dag_const(&d, 1.0);
  uint32_t c10 = dag_const(&d, 10.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB,
                        dag_bin(&d, SLVS1_OP_ADD, dag_bin(&d, SLVS1_OP_MUL, c_small, x), y),
                        c1);
  uint32_t f1 = dag_bin(&d, SLVS1_OP_SUB, x, c10);

  uint32_t eq_roots[2] = { f0, f1 };
  uint32_t free_idx[2] = { 0u, 1u };
  double box_rad[2] = { 1e-9, 1e-9 };
  double J[4] = { 0.0005, 1.0, 1.0, 0.0 };
  double R[4];
  invert_dense(2u, J, R);

  /* T12a: Folded SolveSpace candidate (10.0, 1.0) MUST be rejected! */
  double x_folded[2] = { 10.0, 1.0 };
  uint64_t len = 0ULL;
  uint8_t *buf = pack_slvs1(0u, 2u, 2u, &d, eq_roots, free_idx,
                            x_folded, box_rad, R, NULL, NULL, 0u, 1e-6, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 2u, 2u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  Slvs1CertOut out;
  uint64_t rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T12a: SolveSpace FoldConstants (Tol=0.001) folded candidate REJECTED (SLVS1_ERR_RESIDUAL)",
        rc == SLVS1_ERR_RESIDUAL && out.status == SLVS1_ERR_RESIDUAL &&
        out.max_abs_res >= 0.00499);
  free(buf);

  /* T12b: True root (10.0, 0.995) MUST certify with SLVS1_OK_KRAWCZYK! */
  double x_true[2] = { 10.0, 0.995 };
  buf = pack_slvs1(0u, 2u, 2u, &d, eq_roots, free_idx,
                   x_true, box_rad, R, NULL, NULL, 0u, 1e-12, 0.5, &len);
  rc = run_checker(buf, len, scr, slen, &out, SLVS1_OUT_BYTES);
  CHECK("T12b: SolveSpace FoldConstants true root (10.0, 0.995) CERTIFIED (SLVS1_OK_KRAWCZYK)",
        rc == SLVS1_OK_KRAWCZYK && out.status == SLVS1_OK_KRAWCZYK &&
        out.dof == 0ULL && out.max_abs_res <= 1e-12 && out.kappa_inf < 1e-12);
  free(buf);
  free(scr);
}

/* T13: Adversarial wire, NULL-pointer, header, NaN/Inf, -0.0/subnormal, & flags=3 edge cases */
static double f64_from_bits(uint64_t bits) {
  double v = 0.0;
  memcpy(&v, &bits, sizeof(v));
  return v;
}

static void test_adversarial_fp_and_headers(void) {
  DagBuilder d;
  dag_init(&d);
  uint32_t x = dag_param(&d, 0u);
  uint32_t c2 = dag_const(&d, 2.0);
  uint32_t f0 = dag_bin(&d, SLVS1_OP_SUB, x, c2);
  uint32_t eq[1] = { f0 };
  uint32_t fr[1] = { 0u };
  double xs[1] = { 2.0 };
  double br[1] = { 1e-4 };
  double R[1] = { 1.0 };

  uint64_t len = 0ULL;
  uint8_t *buf_ok = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R,
                               NULL, NULL, 0u, 1e-6, 0.5, &len);
  uint64_t slen = slvs1_scratch_bytes(0u, 1u, 1u, d.n_nodes);
  uint8_t *scr = (uint8_t *)calloc(1, (size_t)slen);
  uint8_t *tmp = (uint8_t *)malloc((size_t)len + 16u);
  Slvs1CertOut out;

  /* T13a: NaN, +Inf, -Inf in eps_res, kappa_max, consts, x_star, box_rad, R_mat, x_rad */
  const double nonfinites[3] = {
    f64_from_bits(0x7FF8000000000000ULL), /* quiet NaN */
    f64_from_bits(0x7FF0000000000000ULL), /* +Inf */
    f64_from_bits(0xFFF0000000000000ULL)  /* -Inf */
  };
  int nf_all_rejected = 1;
  for (int k = 0; k < 3; k++) {
    double nf = nonfinites[k];
    /* eps_res */
    uint8_t *b = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R, NULL, NULL, 0u, nf, 0.5, &len);
    uint64_t rc = run_checker(b, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(b);
    /* kappa_max */
    b = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R, NULL, NULL, 0u, 1e-6, nf, &len);
    rc = run_checker(b, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(b);
    /* consts */
    DagBuilder d_nf = d;
    d_nf.consts[0] = nf;
    b = pack_slvs1(0u, 1u, 1u, &d_nf, eq, fr, xs, br, R, NULL, NULL, 0u, 1e-6, 0.5, &len);
    rc = run_checker(b, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(b);
    /* x_star */
    double xs_nf[1] = { nf };
    b = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs_nf, br, R, NULL, NULL, 0u, 1e-6, 0.5, &len);
    rc = run_checker(b, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(b);
    /* box_rad */
    double br_nf[1] = { nf };
    b = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br_nf, R, NULL, NULL, 0u, 1e-6, 0.5, &len);
    rc = run_checker(b, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(b);
    /* R_mat */
    double R_nf[1] = { nf };
    b = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br, R_nf, NULL, NULL, 0u, 1e-6, 0.5, &len);
    rc = run_checker(b, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(b);
    /* x_rad (in CHECK_BOX_GDT mode with 1 fixed param) */
    double xs2[2] = { 2.0, 0.0 };
    double xr2[2] = { 0.0, nf };
    uint64_t len2 = 0ULL;
    b = pack_slvs1(SLVS1_FLAG_CHECK_BOX_GDT, 2u, 1u, &d, eq, fr, xs2, br, R,
                   xr2, NULL, 0u, 1e-6, 0.5, &len2);
    uint64_t slen2 = slvs1_scratch_bytes(SLVS1_FLAG_CHECK_BOX_GDT, 2u, 1u, d.n_nodes);
    uint8_t *scr2 = (uint8_t *)calloc(1, (size_t)slen2);
    rc = run_checker(b, len2, scr2, slen2, &out, SLVS1_OUT_BYTES);
    if (rc == SLVS1_OK_RESIDUAL || rc == SLVS1_OK_KRAWCZYK) nf_all_rejected = 0;
    free(scr2);
    free(b);
  }
  CHECK("T13a: NaN/+Inf/-Inf in all 7 payload fields rejected fail-closed (21/21)",
        nf_all_rejected == 1);

  /* T13b: Truncated & oversized tapes (in_len=0, 63, expected-1, expected+1, bad total_bytes) */
  int len_all_rejected = 1;
  uint64_t rc = run_checker(buf_ok, 0ULL, scr, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_BAD_WIRE) len_all_rejected = 0;
  rc = run_checker(buf_ok, 63ULL, scr, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_BAD_WIRE) len_all_rejected = 0;
  rc = run_checker(buf_ok, len - 1ULL, scr, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_BAD_WIRE) len_all_rejected = 0;
  memcpy(tmp, buf_ok, (size_t)len);
  tmp[len] = 0u;
  rc = run_checker(tmp, len + 1ULL, scr, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_BAD_WIRE) len_all_rejected = 0;
  uint64_t bad_tot = len + 8ULL;
  memcpy(tmp + 56ULL, &bad_tot, 8u);
  rc = run_checker(tmp, len, scr, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_BAD_WIRE) len_all_rejected = 0;
  CHECK("T13b: Truncated, oversized, & total_bytes-mismatch tapes rejected (BAD_WIRE)",
        len_all_rejected == 1);

  /* T13c: NULL pointer inputs (in_buf, scr_buf, out_buf) with verified .o parity */
  int null_all_rejected = 1;
  rc = run_checker(NULL, len, scr, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_BAD_WIRE) null_all_rejected = 0;
  rc = run_checker(buf_ok, len, NULL, slen, &out, SLVS1_OUT_BYTES);
  if (rc != SLVS1_ERR_SCRATCH || out.status != SLVS1_ERR_SCRATCH) null_all_rejected = 0;
  uint64_t rc_out_null_c = slvs1_check_krawczyk_iv64(buf_ok, len, scr, slen, NULL, SLVS1_OUT_BYTES);
  if (rc_out_null_c != SLVS1_ERR_BAD_WIRE) null_all_rejected = 0;
#ifdef SLVS1_LINK_VERIFIED_OBJ
  uint64_t rc_out_null_q =
      leanqbe_slvs1_check_krawczyk_iv64(buf_ok, len, scr, slen, NULL, SLVS1_OUT_BYTES);
  if (rc_out_null_q != SLVS1_ERR_BAD_WIRE) null_all_rejected = 0;
#endif
  CHECK("T13c: NULL in_buf/out_buf (BAD_WIRE) & NULL scr_buf (SCRATCH) rejected cleanly",
        null_all_rejected == 1);

  /* T13d: Malformed header fields & negative/out-of-range scalar parameters */
  int hdr_all_rejected = 1;
  struct { uint64_t off; uint32_t val; } bad_u32s[] = {
    { 0ULL,  0xDEADBEEFu }, /* bad magic */
    { 4ULL,  2u },          /* bad version */
    { 8ULL,  4u },          /* unknown flags */
    { 12ULL, 0u },          /* n_vars == 0 */
    { 16ULL, 0u },          /* m_eqs == 0 */
    { 16ULL, 2u },          /* m_eqs > n_vars */
  };
  for (size_t i = 0; i < sizeof(bad_u32s) / sizeof(bad_u32s[0]); i++) {
    memcpy(tmp, buf_ok, (size_t)len);
    memcpy(tmp + bad_u32s[i].off, &bad_u32s[i].val, 4u);
    rc = run_checker(tmp, len, scr, slen, &out, SLVS1_OUT_BYTES);
    if (rc != SLVS1_ERR_BAD_WIRE) hdr_all_rejected = 0;
  }
  /* kappa_max >= 1.0, kappa_max < 0, eps_res < 0, box_rad < 0 */
  double bad_k1 = 1.0, bad_kneg = -0.1, bad_eneg = -1e-6;
  memcpy(tmp, buf_ok, (size_t)len);
  memcpy(tmp + 40ULL, &bad_k1, 8u);
  if (run_checker(tmp, len, scr, slen, &out, SLVS1_OUT_BYTES) != SLVS1_ERR_BAD_WIRE)
    hdr_all_rejected = 0;
  memcpy(tmp, buf_ok, (size_t)len);
  memcpy(tmp + 40ULL, &bad_kneg, 8u);
  if (run_checker(tmp, len, scr, slen, &out, SLVS1_OUT_BYTES) != SLVS1_ERR_BAD_WIRE)
    hdr_all_rejected = 0;
  memcpy(tmp, buf_ok, (size_t)len);
  memcpy(tmp + 32ULL, &bad_eneg, 8u);
  if (run_checker(tmp, len, scr, slen, &out, SLVS1_OUT_BYTES) != SLVS1_ERR_BAD_WIRE)
    hdr_all_rejected = 0;
  double br_neg[1] = { -1e-4 };
  uint8_t *b_brneg = pack_slvs1(0u, 1u, 1u, &d, eq, fr, xs, br_neg, R,
                                NULL, NULL, 0u, 1e-6, 0.5, &len);
  if (run_checker(b_brneg, len, scr, slen, &out, SLVS1_OUT_BYTES) != SLVS1_ERR_BAD_WIRE)
    hdr_all_rejected = 0;
  free(b_brneg);
  CHECK("T13d: Bad magic/version/flags/n_vars=0/m_eqs=0/m>n/kappa>=1/neg eps&rad rejected",
        hdr_all_rejected == 1);

  /* T13e: IEEE-754 -0.0 and subnormal double (min positive subnormal 0x1ULL) */
  DagBuilder d_sub;
  dag_init(&d_sub);
  uint32_t xs_nd = dag_param(&d_sub, 0u);
  double sub_min = f64_from_bits(0x0000000000000001ULL); /* 2^-1074 */
  double neg_zero = f64_from_bits(0x8000000000000000ULL); /* -0.0 */
  uint32_t c_sub = dag_const(&d_sub, sub_min);
  uint32_t c_nz = dag_const(&d_sub, neg_zero);
  uint32_t f_sub = dag_bin(&d_sub, SLVS1_OP_SUB,
                           dag_bin(&d_sub, SLVS1_OP_ADD, xs_nd, c_nz), c_sub);
  uint32_t eq_sub[1] = { f_sub };
  double xs_sub[1] = { neg_zero };
  double br_sub[1] = { 1e-100 };
  uint64_t len_sub = 0ULL;
  uint8_t *b_sub = pack_slvs1(0u, 1u, 1u, &d_sub, eq_sub, fr, xs_sub, br_sub, R,
                              NULL, NULL, 0u, 1e-100, 0.5, &len_sub);
  uint64_t slen_sub = slvs1_scratch_bytes(0u, 1u, 1u, d_sub.n_nodes);
  uint8_t *scr_sub = (uint8_t *)calloc(1, (size_t)slen_sub);
  rc = run_checker(b_sub, len_sub, scr_sub, slen_sub, &out, SLVS1_OUT_BYTES);
  CHECK("T13e: IEEE-754 -0.0 & min positive subnormal (2^-1074) certify bit-for-bit",
        rc == SLVS1_OK_KRAWCZYK && out.status == SLVS1_OK_KRAWCZYK);
  free(b_sub);
  free(scr_sub);

  /* T13f: Combined flags = SLVS1_FLAG_RESIDUAL_ONLY | SLVS1_FLAG_CHECK_BOX_GDT (3) */
  DagBuilder d_f3;
  dag_init(&d_f3);
  uint32_t v0 = dag_param(&d_f3, 0u);
  uint32_t p0 = dag_param(&d_f3, 1u);
  uint32_t c3 = dag_const(&d_f3, 3.0);
  uint32_t c1 = dag_const(&d_f3, 1.0);
  uint32_t c9 = dag_const(&d_f3, 9.0);
  uint32_t eq_f3[1] = { dag_bin(&d_f3, SLVS1_OP_SUB, dag_bin(&d_f3, SLVS1_OP_ADD, v0, p0), c3) };
  uint32_t gd_ok[1] = { dag_bin(&d_f3, SLVS1_OP_SUB, v0, c1) };
  uint32_t gd_bad[1] = { dag_bin(&d_f3, SLVS1_OP_SUB, v0, c9) };
  double xs_f3[2] = { 2.0, 1.0 };
  double xr_f3[2] = { 0.0, 1e-4 };
  uint32_t flags3 = SLVS1_FLAG_RESIDUAL_ONLY | SLVS1_FLAG_CHECK_BOX_GDT;
  uint64_t len3 = 0ULL;
  uint8_t *b3_ok = pack_slvs1(flags3, 2u, 1u, &d_f3, eq_f3, fr, xs_f3, br, NULL,
                              xr_f3, gd_ok, 1u, 1e-2, 0.5, &len3);
  uint64_t slen3 = slvs1_scratch_bytes(flags3, 2u, 1u, d_f3.n_nodes);
  uint8_t *scr3 = (uint8_t *)calloc(1, (size_t)slen3);
  uint64_t rc3_ok = run_checker(b3_ok, len3, scr3, slen3, &out, SLVS1_OUT_BYTES);
  uint8_t *b3_bad = pack_slvs1(flags3, 2u, 1u, &d_f3, eq_f3, fr, xs_f3, br, NULL,
                               xr_f3, gd_bad, 1u, 1e-2, 0.5, &len3);
  uint64_t rc3_bad = run_checker(b3_bad, len3, scr3, slen3, &out, SLVS1_OUT_BYTES);
  CHECK("T13f: Combined flags=3 (RESIDUAL_ONLY | CHECK_BOX_GDT) passes valid & rejects bad guard",
        rc3_ok == SLVS1_OK_RESIDUAL && rc3_bad == SLVS1_ERR_KRAWCZYK);
  free(b3_ok);
  free(b3_bad);
  free(scr3);

  free(tmp);
  free(buf_ok);
  free(scr);
}

int main(void) {
  test_circle_circle();
  test_underdetermined_linkage();
  test_3d_all_opcodes();
  test_rejections();
  test_domain_failures();
  test_wire_and_scratch();
  test_certify_box_gdt_m8();
  test_solvespace_foldconstants_regression();
  test_adversarial_fp_and_headers();

  printf("== test_slvs1_krawczyk: %d passed, %d failed ==\n", g_pass, g_fail);
  return (g_fail == 0) ? 0 : 1;
}
