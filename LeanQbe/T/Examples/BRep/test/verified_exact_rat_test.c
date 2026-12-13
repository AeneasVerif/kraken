/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live SysV x86-64 silicon test for NativeBRepExactRat (47 functions:
 * 40 Std.BigNum BigInt/BigRat/QDelta + 7 arbitrary-precision BigRat B-Rep
 * geometry & pool-transfer functions; Realization byteSem, <= std3, 0 sorry).
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef int64_t i64;
typedef uint8_t u8;

#define BI_OOM     0ULL
#define BI_ZERO    1ULL
#define BI_ONE     3ULL
#define BI_TWO     5ULL

#define BREP_ERR_OOM        0ULL
#define BREP_OK             1ULL
#define BREP_ERR_DEGENERATE 3ULL
#define BREP_ERR_CERT_FAIL  6ULL

typedef struct {
  u64 limbs;
  u64 len;
  u64 cap;
  u64 scratch;
  u64 scratch_cap;
} BiPool;

typedef struct {
  u64 num;
  u64 den;
} BigRat;

typedef struct {
  u8 *buf;
  u64 top;
  u64 cap;
} FlintArena;

typedef struct {
  BigRat x;
  BigRat y;
  BigRat z;
} BrepVec3Rat;

typedef struct {
  BrepVec3Rat orig;
  BrepVec3Rat ax_u;
  BrepVec3Rat ax_v;
} BrepPlaneFrameRat;

typedef struct {
  BrepVec3Rat center;
  BigRat R_maj;
  BigRat r_min;
} BrepTorusGeomRat;

_Static_assert(sizeof(BiPool) == 40, "BiPool size");
_Static_assert(sizeof(BigRat) == 16, "BigRat size");
_Static_assert(sizeof(FlintArena) == 24, "FlintArena size");
_Static_assert(sizeof(BrepVec3Rat) == 48, "BrepVec3Rat size");
_Static_assert(sizeof(BrepPlaneFrameRat) == 144, "BrepPlaneFrameRat size");
_Static_assert(sizeof(BrepTorusGeomRat) == 80, "BrepTorusGeomRat size");

extern u64 leanqbe_bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 leanqbe_bi_from_i64(BiPool *pool, i64 v);
extern u64 leanqbe_bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 leanqbe_bi_add(BiPool *pool, u64 a, u64 b);
extern u64 leanqbe_bi_gcd(BiPool *pool, u64 a, u64 b);
extern u64 leanqbe_br_from_i64_pair(BiPool *pool, BigRat *res, i64 num, i64 den);
extern i64 leanqbe_br_cmp(BiPool *pool, const BigRat *a, const BigRat *b);
extern u64 leanqbe_br_add(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);
extern u64 leanqbe_br_mul(BiPool *pool, BigRat *res, const BigRat *a, const BigRat *b);

extern u64 leanqbe_brep_bi_transfer(BiPool *dst, const BiPool *src, u64 h);
extern u64 leanqbe_brep_br_transfer(BigRat *dst_r, BiPool *dst_p, const BigRat *src_r,
                                    const BiPool *src_p);
extern void leanqbe_brep_scr_reset(BiPool *scr_pool, FlintArena *scr_arena);
extern u64 leanqbe_brep_stereo_arc90_eval_rat(BiPool *pool, BigRat *x_out, BigRat *y_out,
                                              const BigRat *r, const BigRat *t, BigRat *scr);
extern u64 leanqbe_brep_plane_eval_rat(BiPool *pool, BrepVec3Rat *out,
                                       const BrepPlaneFrameRat *frame, const BigRat *u,
                                       const BigRat *v, BigRat *scr);
extern u64 leanqbe_brep_torus_inv_rho_rat(BiPool *pool, BigRat *rho_out,
                                          const BrepTorusGeomRat *tor, const BrepVec3Rat *pt,
                                          BigRat *scr);
extern u64 leanqbe_brep_ray_plane_exact(BiPool *pool, BigRat *t_out, i64 *sgn_out,
                                        const BigRat *plane4, const BigRat *orig3, BigRat *scr);

static int g_pass = 0, g_fail = 0;

static void check(int ok, const char *label) {
  if (ok) {
    printf("[PASS] %s\n", label);
    g_pass++;
  } else {
    printf("[FAIL] %s\n", label);
    g_fail++;
  }
}

static BigRat mk_rat(BiPool *p, i64 num, i64 den) {
  BigRat r = {BI_ZERO, BI_ONE};
  if (leanqbe_br_from_i64_pair(p, &r, num, den) != 1ULL) {
    fprintf(stderr, "br_from_i64_pair OOM\n");
    exit(2);
  }
  return r;
}

int main(void) {
  static u64 buf_scr[16384];
  static u64 buf_out[16384];
  static u8 arena_mem[4096];
  BiPool scr_pool, out_pool;
  FlintArena scr_arena = {arena_mem, 512ULL, sizeof(arena_mem)};
  BigRat scr[8];

  check(leanqbe_bi_pool_init(&scr_pool, buf_scr, 16384ULL, 4096ULL) == 1ULL &&
            leanqbe_bi_pool_init(&out_pool, buf_out, 16384ULL, 4096ULL) == 1ULL,
        "ER01: bi_pool_init dual pools");

  /* ER02: Stereographic (1,1,2) arc eval: r = 10, t = 1/3 => x = 10*(8/9)/(10/9) = 8, y = 6. */
  BigRat r = mk_rat(&scr_pool, 10, 1);
  BigRat t = mk_rat(&scr_pool, 1, 3);
  BigRat x = {0, 0}, y = {0, 0};
  u64 rc = leanqbe_brep_stereo_arc90_eval_rat(&scr_pool, &x, &y, &r, &t, scr);
  BigRat exp_x = mk_rat(&scr_pool, 8, 1);
  BigRat exp_y = mk_rat(&scr_pool, 6, 1);
  /* Also verify x^2 + y^2 == r^2 on an exact non-Pythagorean t = 3/7 -> 10*(40/58, 42/58). */
  BigRat t2 = mk_rat(&scr_pool, 3, 7);
  BigRat x2 = {0, 0}, y2 = {0, 0}, xx = {0, 0}, yy = {0, 0}, sum = {0, 0}, rr = {0, 0};
  u64 rc2 = leanqbe_brep_stereo_arc90_eval_rat(&scr_pool, &x2, &y2, &r, &t2, scr);
  (void)leanqbe_br_mul(&scr_pool, &xx, &x2, &x2);
  (void)leanqbe_br_mul(&scr_pool, &yy, &y2, &y2);
  (void)leanqbe_br_add(&scr_pool, &sum, &xx, &yy);
  (void)leanqbe_br_mul(&scr_pool, &rr, &r, &r);
  check(rc == BREP_OK && rc2 == BREP_OK &&
            leanqbe_br_cmp(&scr_pool, &x, &exp_x) == 0 &&
            leanqbe_br_cmp(&scr_pool, &y, &exp_y) == 0 &&
            leanqbe_br_cmp(&scr_pool, &sum, &rr) == 0,
        "ER02: brep_stereo_arc90_eval_rat exact (8,6) & x^2+y^2==r^2 at t=3/7");

  /* ER03: Exact rational plane frame evaluation O + u*U + v*V. */
  BrepPlaneFrameRat frame = {
      {mk_rat(&scr_pool, 1, 2), mk_rat(&scr_pool, -3, 4), mk_rat(&scr_pool, 5, 1)},
      {mk_rat(&scr_pool, 2, 1), mk_rat(&scr_pool, 0, 1), mk_rat(&scr_pool, 1, 3)},
      {mk_rat(&scr_pool, 0, 1), mk_rat(&scr_pool, 4, 1), mk_rat(&scr_pool, -1, 2)},
  };
  BigRat u = mk_rat(&scr_pool, 3, 2);
  BigRat v = mk_rat(&scr_pool, 1, 4);
  BrepVec3Rat pout;
  rc = leanqbe_brep_plane_eval_rat(&scr_pool, &pout, &frame, &u, &v, scr);
  /* Expected: x = 1/2 + 3 = 7/2, y = -3/4 + 1 = 1/4, z = 5 + 1/2 - 1/8 = 43/8 */
  BigRat ex = mk_rat(&scr_pool, 7, 2);
  BigRat ey = mk_rat(&scr_pool, 1, 4);
  BigRat ez = mk_rat(&scr_pool, 43, 8);
  check(rc == BREP_OK && leanqbe_br_cmp(&scr_pool, &pout.x, &ex) == 0 &&
            leanqbe_br_cmp(&scr_pool, &pout.y, &ey) == 0 &&
            leanqbe_br_cmp(&scr_pool, &pout.z, &ez) == 0,
        "ER03: brep_plane_eval_rat exact O + u*U + v*V");

  /* ER04: Zero-sqrt exact rational torus pullback rho = (||pt-c||^2 + R^2 - r^2) / (2R).
   * R=10, r=4, pt=(14,0,0) on outer equator => rho = (196 + 100 - 16) / 20 = 14.
   * Also verify R_maj == 0 rejects with BREP_ERR_DEGENERATE (3). */
  BrepTorusGeomRat tor = {
      {mk_rat(&scr_pool, 0, 1), mk_rat(&scr_pool, 0, 1), mk_rat(&scr_pool, 0, 1)},
      mk_rat(&scr_pool, 10, 1),
      mk_rat(&scr_pool, 4, 1),
  };
  BrepVec3Rat tpt = {mk_rat(&scr_pool, 14, 1), mk_rat(&scr_pool, 0, 1), mk_rat(&scr_pool, 0, 1)};
  BigRat rho = {0, 0};
  rc = leanqbe_brep_torus_inv_rho_rat(&scr_pool, &rho, &tor, &tpt, scr);
  BigRat exp_rho = mk_rat(&scr_pool, 14, 1);
  BrepTorusGeomRat deg_tor = tor;
  deg_tor.R_maj.num = BI_ZERO;
  u64 rc_deg = leanqbe_brep_torus_inv_rho_rat(&scr_pool, &rho, &deg_tor, &tpt, scr);
  check(rc == BREP_OK && leanqbe_br_cmp(&scr_pool, &rho, &exp_rho) == 0 &&
            rc_deg == BREP_ERR_DEGENERATE,
        "ER04: brep_torus_inv_rho_rat exact rho=14 & R=0 DEGENERATE guard");

  /* ER05: Exact moment-curve ray-plane hit along d_k = (1, k+1, (k+1)^2).
   * Plane: 2x + 3y - z - 10 = 0, orig = (1, 1, 1), k = 2 => d = (1, 3, 9),
   * n.d = 2 + 9 - 9 = 2 > 0, n.orig + d = 2 + 3 - 1 - 10 = -6 => t = 6/2 = 3, sgn = +1.
   * Also check k >= 2^28 returns BREP_ERR_CERT_FAIL (6) and parallel ray returns DEGENERATE (3). */
  BigRat plane4[4] = {mk_rat(&scr_pool, 2, 1), mk_rat(&scr_pool, 3, 1),
                      mk_rat(&scr_pool, -1, 1), mk_rat(&scr_pool, -10, 1)};
  BigRat orig3[3] = {mk_rat(&scr_pool, 1, 1), mk_rat(&scr_pool, 1, 1), mk_rat(&scr_pool, 1, 1)};
  BigRat t_hit = {0, 0};
  i64 sgn = 0;
  scr[7].num = 2ULL;
  scr[7].den = BI_ONE;
  rc = leanqbe_brep_ray_plane_exact(&scr_pool, &t_hit, &sgn, plane4, orig3, scr);
  BigRat exp_t = mk_rat(&scr_pool, 3, 1);
  scr[7].num = 268435456ULL;
  u64 rc_kbad = leanqbe_brep_ray_plane_exact(&scr_pool, &t_hit, &sgn, plane4, orig3, scr);
  BigRat par_plane[4] = {mk_rat(&scr_pool, -2, 1), mk_rat(&scr_pool, 1, 1),
                         mk_rat(&scr_pool, 0, 1), mk_rat(&scr_pool, 5, 1)};
  scr[7].num = 1ULL; /* d = (1, 2, 4) => -2*1 + 1*2 = 0 */
  i64 sgn_par = 99;
  u64 rc_par = leanqbe_brep_ray_plane_exact(&scr_pool, &t_hit, &sgn_par, par_plane, orig3, scr);
  check(rc == BREP_OK && sgn == 1 && leanqbe_br_cmp(&scr_pool, &t_hit, &exp_t) == 0 &&
            rc_kbad == BREP_ERR_CERT_FAIL && rc_par == BREP_ERR_DEGENERATE && sgn_par == 0,
        "ER05: brep_ray_plane_exact exact hit t=3, sgn=+1, k>=2^28 guard, & parallel guard");

  /* ER06: Multi-limb promoted (>128-bit) BigInt/BigRat cross-pool transfer + O(1) scr_reset! */
  u64 b60 = leanqbe_bi_from_i64(&scr_pool, 1000000000000000003LL);
  u64 b120 = leanqbe_bi_mul(&scr_pool, b60, b60);
  u64 b180 = leanqbe_bi_mul(&scr_pool, b120, b60);
  u64 bden = leanqbe_bi_add(&scr_pool, b120, BI_ONE);
  BigRat big_src = {b180, bden};
  BigRat big_dst = {0, 0};
  u64 rc_tr = leanqbe_brep_br_transfer(&big_dst, &out_pool, &big_src, &scr_pool);
  /* Reset scratch pool & arena in O(1), then verify out_pool value still matches recomputed! */
  leanqbe_brep_scr_reset(&scr_pool, &scr_arena);
  u64 o60 = leanqbe_bi_from_i64(&out_pool, 1000000000000000003LL);
  u64 o120 = leanqbe_bi_mul(&out_pool, o60, o60);
  u64 o180 = leanqbe_bi_mul(&out_pool, o120, o60);
  u64 oden = leanqbe_bi_add(&out_pool, o120, BI_ONE);
  BigRat big_ref = {o180, oden};
  check(rc_tr == 1ULL && scr_pool.len == 0ULL && scr_arena.top == 0ULL &&
            (b180 & 1ULL) == 0ULL && (big_dst.num & 1ULL) == 0ULL &&
            leanqbe_br_cmp(&out_pool, &big_dst, &big_ref) == 0,
        "ER06: 180-bit promoted brep_br_transfer scr->out survives O(1) brep_scr_reset");

  printf("------------------------------------------------------------------------\n");
  printf("SUMMARY (NativeBRepExactRat 47-fn Arbitrary-Precision Silicon Tests): %d / %d PASS\n",
         g_pass, g_pass + g_fail);
  return g_fail == 0 ? 0 : 1;
}
