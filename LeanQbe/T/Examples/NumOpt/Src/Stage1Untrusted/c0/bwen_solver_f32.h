#ifndef LEANQBE_NUMOPT_BWEN_SOLVER_F32_H
#define LEANQBE_NUMOPT_BWEN_SOLVER_F32_H

/*
 * bwen_solver_f32.h - Strict-C0 Stage-1 f32-storage solver (BWF1 wire format)
 * using verified c0_v4f64_loadu_f32 (vcvtps2pd ymm, [mem_128]) + vfmadd231pd,
 * plus fast f64 active-set polish (bwen_f32_polish_f64_bytes) for exact 1e-10
 * certification under verified f64 Stage-2 bwenDualShardImg.
 *
 * Strictly obeys LeanQbe C0 rules: <= 6 args per fn, 0 recursion, 0 malloc,
 * 0 &local, 0 local arrays, 0 scalar f32 casts (0 cvtss2sd), <= 100 cols.
 */

#include "iv64.h"

#define BWEN_F32_MAGIC       0x31465742ULL /* "BWF1" little-endian */
#define BWEN_F32_VER         1ULL
#define BWEN_F64_MAGIC       0x314E5742ULL /* "BWN1" little-endian */
#define BWEN_F64_VER         1ULL
#define BWEN_F32_HDR_BYTES   64ULL
#define BWEN_F32_OUT_BYTES   64ULL
#define BWEN_F32_MAX_DIM     1048576ULL
#define BWEN_F32_FLAG_SCALE  1ULL

#define BWEN_F32_KIND_BWEN    0u
#define BWEN_F32_KIND_ELITIST 1u
#define BWEN_F32_KIND_SGL     2u

#define BWEN_F32_SCR_ACTIVE  0u
#define BWEN_F32_SCR_ZERO    1u

typedef struct {
  u64 n;
  u64 p;
  u64 n_groups;
  u64 n_pad;
  const f32 *X32;
  const f64 *X64;
  const f64 *y;
  const f64 *lam_pos;
  const f64 *lam_neg;
  const f64 *rho;
  const f64 *lo;
  const f64 *hi;
  const f64 *col_scale;
  const u32 *group_ptr;
  const u32 *group_kind;
  const f64 *group_w;
} BwenF32Prob;

typedef struct {
  f64 *beta;
  f64 *theta;
  u8 *screen;
  f64 *r;
  f64 *r_tmp;
  f64 *col_norm2;
  f64 *col_norm_hi;
  f64 *v_r;
  f64 *v_ext;
  f64 *beta_tmp;
  f64 *grp_lip;
  f64 *grp_frob;
  f64 *r_hist;
  f64 *theta_ext;
  f64 *gram_buf;
  u64 *ws_list;
  u8 *ws_mark;
  u64 gram_cap;
  u64 ws_len;
  u64 iters;
  u32 r_hist_len;
  u32 pad0;
  f64 D_lo;
  f64 P_hi;
  f64 gap_hi;
} BwenF32State;

static inline u64 bf32_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static inline u32 bf32_rd_u32(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u32 *q = (const u32 *)(p + off);
  return q[0ULL];
#else
  u32 v = 0u;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline u64 bf32_rd_u64(const u8 *p, u64 off) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  const u64 *q = (const u64 *)(p + off);
  return q[0ULL];
#else
  u64 v = 0ULL;
  memcpy(&v, p + off, sizeof(v));
  return v;
#endif
}

static inline void bf32_wr_u64(u8 *p, u64 off, u64 v) {
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__)
  u64 *q = (u64 *)(p + off);
  q[0ULL] = v;
#else
  memcpy(p + off, &v, sizeof(v));
#endif
}

static inline f64 bf32_rd_f64(const u8 *p, u64 off) {
  return c0_bits_to_f64(bf32_rd_u64(p, off));
}

static inline void bf32_wr_f64(u8 *p, u64 off, f64 v) {
  bf32_wr_u64(p, off, c0_f64_to_bits(v));
}

static inline u64 bf32_eff_ng(const BwenF32Prob *pr) {
  return (pr->n_groups == 0ULL) ? 1ULL : pr->n_groups;
}

static inline u64 bf32_grp_start(const BwenF32Prob *pr, u64 g) {
  if (pr->n_groups == 0ULL) { return 0ULL; }
  return (u64)pr->group_ptr[g];
}

static inline u64 bf32_grp_end(const BwenF32Prob *pr, u64 g) {
  if (pr->n_groups == 0ULL) { return pr->p; }
  return (u64)pr->group_ptr[g + 1ULL];
}

static inline u32 bf32_grp_kind(const BwenF32Prob *pr, u64 g) {
  if (pr->n_groups == 0ULL) { return BWEN_F32_KIND_BWEN; }
  return pr->group_kind[g];
}

static inline f64 bf32_grp_weight(const BwenF32Prob *pr, u64 g) {
  if (pr->n_groups == 0ULL) { return 0.0; }
  return pr->group_w[g];
}

static inline f64 bf32_col_scale(const BwenF32Prob *pr, u64 j) {
  return (pr->col_scale != NULL) ? pr->col_scale[j] : 1.0;
}

/* ========================================================================= */
/* 1. Fused vcvtps2pd [mem_128] + vfmadd231pd kernels (0 scalar cvtss2sd)    */
/* ========================================================================= */

/* <x32[0..n_pad), v[0..n_pad)> where n_pad is a multiple of 4 */
static inline f64 bf32_dot(const f32 *x32, const f64 *v, u64 n_pad) {
  v4f64 a0 = c0_v4f64_zero();
  v4f64 a1 = c0_v4f64_zero();
  u64 i = 0ULL;
  u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    v4f64 x0 = c0_v4f64_loadu_f32(x32 + i);
    a0 = c0_v4f64_fma(x0, c0_v4f64_loadu(v + i), a0);
    v4f64 x1 = c0_v4f64_loadu_f32(x32 + i + 4ULL);
    a1 = c0_v4f64_fma(x1, c0_v4f64_loadu(v + i + 4ULL), a1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    v4f64 x0 = c0_v4f64_loadu_f32(x32 + i);
    a0 = c0_v4f64_fma(x0, c0_v4f64_loadu(v + i), a0);
    i = i + 4ULL;
  }
  return c0_v4f64_hsum(c0_v4f64_add(a0, a1));
}

/* Fused 2-vector dot: reads x32 ONCE via vcvtps2pd for both v0 and v1 */
static inline void bf32_dot2(const f32 *x32, const f64 *v0, const f64 *v1,
                             u64 n_pad, f64 *o0, f64 *o1) {
  v4f64 s0 = c0_v4f64_zero();
  v4f64 s1 = c0_v4f64_zero();
  v4f64 t0 = c0_v4f64_zero();
  v4f64 t1 = c0_v4f64_zero();
  u64 i = 0ULL;
  u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    v4f64 x0 = c0_v4f64_loadu_f32(x32 + i);
    s0 = c0_v4f64_fma(x0, c0_v4f64_loadu(v0 + i), s0);
    t0 = c0_v4f64_fma(x0, c0_v4f64_loadu(v1 + i), t0);
    v4f64 x1 = c0_v4f64_loadu_f32(x32 + i + 4ULL);
    s1 = c0_v4f64_fma(x1, c0_v4f64_loadu(v0 + i + 4ULL), s1);
    t1 = c0_v4f64_fma(x1, c0_v4f64_loadu(v1 + i + 4ULL), t1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    v4f64 x0 = c0_v4f64_loadu_f32(x32 + i);
    s0 = c0_v4f64_fma(x0, c0_v4f64_loadu(v0 + i), s0);
    t0 = c0_v4f64_fma(x0, c0_v4f64_loadu(v1 + i), t0);
    i = i + 4ULL;
  }
  o0[0ULL] = c0_v4f64_hsum(c0_v4f64_add(s0, s1));
  o1[0ULL] = c0_v4f64_hsum(c0_v4f64_add(t0, t1));
}

/* 4-column register-blocked f32 dot: out4[k] = <X32 + k*n_pad, v> */
static inline void bf32_dot4(const f32 *X32_base, u64 n_pad, const f64 *v,
                             f64 *out4) {
  const f32 *x0 = X32_base;
  const f32 *x1 = X32_base + n_pad;
  const f32 *x2 = X32_base + 2ULL * n_pad;
  const f32 *x3 = X32_base + 3ULL * n_pad;
  v4f64 a0 = c0_v4f64_zero();
  v4f64 a1 = c0_v4f64_zero();
  v4f64 a2 = c0_v4f64_zero();
  v4f64 a3 = c0_v4f64_zero();
  u64 i = 0ULL;
  while (i < n_pad) {
    v4f64 vv = c0_v4f64_loadu(v + i);
    a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(x0 + i), vv, a0);
    a1 = c0_v4f64_fma(c0_v4f64_loadu_f32(x1 + i), vv, a1);
    a2 = c0_v4f64_fma(c0_v4f64_loadu_f32(x2 + i), vv, a2);
    a3 = c0_v4f64_fma(c0_v4f64_loadu_f32(x3 + i), vv, a3);
    i = i + 4ULL;
  }
  out4[0ULL] = c0_v4f64_hsum(a0);
  out4[1ULL] = c0_v4f64_hsum(a1);
  out4[2ULL] = c0_v4f64_hsum(a2);
  out4[3ULL] = c0_v4f64_hsum(a3);
}

/* 1-pass fused 4-col norm2 + <X32_j, r> */
static inline void bf32_norm2_dot4(const f32 *X32_base, const f64 *r,
                                   u64 n_pad, f64 *n2_out, f64 *dot_out) {
  const f32 *x0 = X32_base;
  const f32 *x1 = X32_base + n_pad;
  const f32 *x2 = X32_base + 2ULL * n_pad;
  const f32 *x3 = X32_base + 3ULL * n_pad;
  v4f64 q0 = c0_v4f64_zero();
  v4f64 q1 = c0_v4f64_zero();
  v4f64 q2 = c0_v4f64_zero();
  v4f64 q3 = c0_v4f64_zero();
  v4f64 s0 = c0_v4f64_zero();
  v4f64 s1 = c0_v4f64_zero();
  v4f64 s2 = c0_v4f64_zero();
  v4f64 s3 = c0_v4f64_zero();
  u64 i = 0ULL;
  while (i < n_pad) {
    v4f64 vr = c0_v4f64_loadu(r + i);
    v4f64 vx0 = c0_v4f64_loadu_f32(x0 + i);
    q0 = c0_v4f64_fma(vx0, vx0, q0);
    s0 = c0_v4f64_fma(vx0, vr, s0);
    v4f64 vx1 = c0_v4f64_loadu_f32(x1 + i);
    q1 = c0_v4f64_fma(vx1, vx1, q1);
    s1 = c0_v4f64_fma(vx1, vr, s1);
    v4f64 vx2 = c0_v4f64_loadu_f32(x2 + i);
    q2 = c0_v4f64_fma(vx2, vx2, q2);
    s2 = c0_v4f64_fma(vx2, vr, s2);
    v4f64 vx3 = c0_v4f64_loadu_f32(x3 + i);
    q3 = c0_v4f64_fma(vx3, vx3, q3);
    s3 = c0_v4f64_fma(vx3, vr, s3);
    i = i + 4ULL;
  }
  n2_out[0ULL] = c0_v4f64_hsum(q0);
  n2_out[1ULL] = c0_v4f64_hsum(q1);
  n2_out[2ULL] = c0_v4f64_hsum(q2);
  n2_out[3ULL] = c0_v4f64_hsum(q3);
  dot_out[0ULL] = c0_v4f64_hsum(s0);
  dot_out[1ULL] = c0_v4f64_hsum(s1);
  dot_out[2ULL] = c0_v4f64_hsum(s2);
  dot_out[3ULL] = c0_v4f64_hsum(s3);
}

/* AXPY: dst[0..n_pad) += scale * x32[0..n_pad) via fused vcvtps2pd + fma */
static inline void bf32_axpy(f64 *dst, const f32 *x32, f64 scale, u64 n_pad) {
  v4f64 vsc = c0_v4f64_splat(scale);
  u64 i = 0ULL;
  u64 n8 = n_pad & ~7ULL;
  while (i < n8) {
    v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu_f32(x32 + i),
                            c0_v4f64_loadu(dst + i));
    v4f64 d1 = c0_v4f64_fma(vsc, c0_v4f64_loadu_f32(x32 + i + 4ULL),
                            c0_v4f64_loadu(dst + i + 4ULL));
    c0_v4f64_storeu(dst + i, d0);
    c0_v4f64_storeu(dst + i + 4ULL, d1);
    i = i + 8ULL;
  }
  while (i < n_pad) {
    v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu_f32(x32 + i),
                            c0_v4f64_loadu(dst + i));
    c0_v4f64_storeu(dst + i, d0);
    i = i + 4ULL;
  }
}

/* 2x4 register-blocked f32 Gram micro-kernel */
static inline void bf32_gram_2x4(const f32 *X32, const u64 *f_idx, u64 n_pad,
                                 u64 a, u64 b, f64 *out8) {
  const f32 *xa0 = X32 + f_idx[a] * n_pad;
  const f32 *xa1 = X32 + f_idx[a + 1ULL] * n_pad;
  const f32 *xb0 = X32 + f_idx[b] * n_pad;
  const f32 *xb1 = X32 + f_idx[b + 1ULL] * n_pad;
  const f32 *xb2 = X32 + f_idx[b + 2ULL] * n_pad;
  const f32 *xb3 = X32 + f_idx[b + 3ULL] * n_pad;
  v4f64 c00 = c0_v4f64_zero();
  v4f64 c01 = c0_v4f64_zero();
  v4f64 c02 = c0_v4f64_zero();
  v4f64 c03 = c0_v4f64_zero();
  v4f64 c10 = c0_v4f64_zero();
  v4f64 c11 = c0_v4f64_zero();
  v4f64 c12 = c0_v4f64_zero();
  v4f64 c13 = c0_v4f64_zero();
  u64 i = 0ULL;
  while (i < n_pad) {
    v4f64 va0 = c0_v4f64_loadu_f32(xa0 + i);
    v4f64 va1 = c0_v4f64_loadu_f32(xa1 + i);
    v4f64 vb0 = c0_v4f64_loadu_f32(xb0 + i);
    c00 = c0_v4f64_fma(va0, vb0, c00);
    c10 = c0_v4f64_fma(va1, vb0, c10);
    v4f64 vb1 = c0_v4f64_loadu_f32(xb1 + i);
    c01 = c0_v4f64_fma(va0, vb1, c01);
    c11 = c0_v4f64_fma(va1, vb1, c11);
    v4f64 vb2 = c0_v4f64_loadu_f32(xb2 + i);
    c02 = c0_v4f64_fma(va0, vb2, c02);
    c12 = c0_v4f64_fma(va1, vb2, c12);
    v4f64 vb3 = c0_v4f64_loadu_f32(xb3 + i);
    c03 = c0_v4f64_fma(va0, vb3, c03);
    c13 = c0_v4f64_fma(va1, vb3, c13);
    i = i + 4ULL;
  }
  out8[0ULL] = c0_v4f64_hsum(c00);
  out8[1ULL] = c0_v4f64_hsum(c01);
  out8[2ULL] = c0_v4f64_hsum(c02);
  out8[3ULL] = c0_v4f64_hsum(c03);
  out8[4ULL] = c0_v4f64_hsum(c10);
  out8[5ULL] = c0_v4f64_hsum(c11);
  out8[6ULL] = c0_v4f64_hsum(c12);
  out8[7ULL] = c0_v4f64_hsum(c13);
}

/* f64 AVX2 dot/axpy/gram for active-set-only f64 polish & small n vectors */
static inline f64 bf64_dot(const f64 *a, const f64 *b, u64 n) {
  u64 i = 0ULL;
  f64 s = 0.0;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 8ULL) {
    v4f64 a0 = c0_v4f64_zero();
    v4f64 a1 = c0_v4f64_zero();
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      a0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), a0);
      a1 = c0_v4f64_fma(c0_v4f64_loadu(a + i + 4ULL),
                        c0_v4f64_loadu(b + i + 4ULL), a1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      a0 = c0_v4f64_fma(c0_v4f64_loadu(a + i), c0_v4f64_loadu(b + i), a0);
      i = i + 4ULL;
    }
    s = c0_v4f64_hsum(c0_v4f64_add(a0, a1));
  }
#endif
  while (i < n) {
    s = s + a[i] * b[i];
    i = i + 1ULL;
  }
  return s;
}

static inline void bf64_axpy(f64 *dst, const f64 *src, f64 scale, u64 n) {
  u64 i = 0ULL;
#if defined(LEANQBE_C0) || defined(__LEANQBE_C0__) || (defined(__AVX2__) && defined(__FMA__))
  if (n >= 8ULL) {
    v4f64 vsc = c0_v4f64_splat(scale);
    u64 n8 = n & ~7ULL;
    while (i < n8) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i),
                              c0_v4f64_loadu(dst + i));
      v4f64 d1 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i + 4ULL),
                              c0_v4f64_loadu(dst + i + 4ULL));
      c0_v4f64_storeu(dst + i, d0);
      c0_v4f64_storeu(dst + i + 4ULL, d1);
      i = i + 8ULL;
    }
    u64 n4 = n & ~3ULL;
    while (i < n4) {
      v4f64 d0 = c0_v4f64_fma(vsc, c0_v4f64_loadu(src + i),
                              c0_v4f64_loadu(dst + i));
      c0_v4f64_storeu(dst + i, d0);
      i = i + 4ULL;
    }
  }
#endif
  while (i < n) {
    dst[i] = dst[i] + scale * src[i];
    i = i + 1ULL;
  }
}

/* Unified column dot/axpy dispatching X32 (BWF1) or X64 (BWN1 active polish) */
static inline f64 bf32_col_dot(const BwenF32Prob *pr, u64 j, const f64 *v) {
  if (pr->X32 != NULL) {
    f64 s = bf32_dot(pr->X32 + j * pr->n_pad, v, pr->n_pad);
    return (pr->col_scale != NULL) ? (s * pr->col_scale[j]) : s;
  }
  return bf64_dot(pr->X64 + j * pr->n, v, pr->n);
}

static inline void bf32_col_axpy(const BwenF32Prob *pr, f64 *dst, u64 j,
                                 f64 scale) {
  if (pr->X32 != NULL) {
    f64 sc = (pr->col_scale != NULL) ? (scale * pr->col_scale[j]) : scale;
    bf32_axpy(dst, pr->X32 + j * pr->n_pad, sc, pr->n_pad);
  } else {
    bf64_axpy(dst, pr->X64 + j * pr->n, scale, pr->n);
  }
}

static inline f64 bf32_col_col_dot(const BwenF32Prob *pr, u64 ja, u64 jb) {
  if (pr->X32 != NULL) {
    const f32 *xa = pr->X32 + ja * pr->n_pad;
    const f32 *xb = pr->X32 + jb * pr->n_pad;
    v4f64 a0 = c0_v4f64_zero();
    v4f64 a1 = c0_v4f64_zero();
    u64 i = 0ULL;
    u64 n8 = pr->n_pad & ~7ULL;
    while (i < n8) {
      a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(xa + i),
                        c0_v4f64_loadu_f32(xb + i), a0);
      a1 = c0_v4f64_fma(c0_v4f64_loadu_f32(xa + i + 4ULL),
                        c0_v4f64_loadu_f32(xb + i + 4ULL), a1);
      i = i + 8ULL;
    }
    while (i < pr->n_pad) {
      a0 = c0_v4f64_fma(c0_v4f64_loadu_f32(xa + i),
                        c0_v4f64_loadu_f32(xb + i), a0);
      i = i + 4ULL;
    }
    f64 s = c0_v4f64_hsum(c0_v4f64_add(a0, a1));
    if (pr->col_scale != NULL) {
      s = s * pr->col_scale[ja] * pr->col_scale[jb];
    }
    return s;
  }
  return bf64_dot(pr->X64 + ja * pr->n, pr->X64 + jb * pr->n, pr->n);
}

/* ========================================================================= */
/* 2. Wire parsers & work-buffer sizing                                      */
/* ========================================================================= */

BWEN_FN u64 bwen_f32_prob_bytes_size(u64 n, u64 p, u64 ng, u64 flags) {
  if (n == 0ULL || p == 0ULL || n > BWEN_F32_MAX_DIM ||
      p > BWEN_F32_MAX_DIM || ng > p) {
    return 0ULL;
  }
  u64 n_pad = (n + 3ULL) & ~3ULL;
  u64 np = n_pad * p;
  if (np / n_pad != p) { return 0ULL; }
  u64 sz = BWEN_F32_HDR_BYTES;
  sz = sz + bf32_align8(np * 4ULL); /* X_f32 */
  sz = sz + n * 8ULL;               /* y */
  sz = sz + 5ULL * p * 8ULL;        /* lam_pos, lam_neg, rho, lo, hi */
  if ((flags & BWEN_F32_FLAG_SCALE) != 0ULL) {
    sz = sz + p * 8ULL;             /* col_scale */
  }
  if (ng > 0ULL) {
    sz = sz + bf32_align8((ng + 1ULL) * 4ULL);
    sz = sz + bf32_align8(ng * 4ULL);
    sz = sz + ng * 8ULL;
  }
  return sz;
}

BWEN_FN u64 bwen_f32_solver_work_bytes(u64 n, u64 p, u64 ng) {
  if (n == 0ULL || p == 0ULL || n > BWEN_F32_MAX_DIM ||
      p > BWEN_F32_MAX_DIM || ng > p) {
    return 0ULL;
  }
  u64 n_pad = (n + 3ULL) & ~3ULL;
  u64 ng_e = (ng == 0ULL) ? 1ULL : ng;
  u64 gram_m = 192ULL;
  if (p < gram_m) { gram_m = p; }
  u64 sz = BWEN_F32_OUT_BYTES;
  sz = sz + p * 8ULL;                           /* beta */
  sz = sz + n * 8ULL;                           /* theta */
  sz = sz + bf32_align8(p);                     /* screen */
  sz = sz + bf32_align8((u64)sizeof(BwenF32Prob));
  sz = sz + bf32_align8((u64)sizeof(BwenF32State));
  sz = sz + n_pad * 8ULL;                       /* r */
  sz = sz + n_pad * 8ULL;                       /* r_tmp */
  sz = sz + 5ULL * p * 8ULL;                    /* col_norm2,hi,v_r,v_ext,beta_tmp */
  sz = sz + 2ULL * ng_e * 8ULL;                 /* grp_lip, grp_frob */
  sz = sz + 6ULL * n_pad * 8ULL;                /* r_hist (6 x n_pad) */
  sz = sz + n_pad * 8ULL;                       /* theta_ext */
  sz = sz + (gram_m * gram_m + 6ULL * gram_m) * 8ULL; /* gram_buf */
  sz = sz + p * 8ULL;                           /* ws_list */
  sz = sz + bf32_align8(p);                     /* ws_mark */
  return sz;
}

BWEN_FN bool bf32_validate_meta(const BwenF32Prob *pr) {
  u64 n = pr->n;
  u64 p = pr->p;
  if (n == 0ULL || p == 0ULL || n > BWEN_F32_MAX_DIM || p > BWEN_F32_MAX_DIM) {
    return false;
  }
  if (n >= IV64_DOT_MAX_N || p >= IV64_DOT_MAX_N - 2ULL) { return false; }
  u64 i = 0ULL;
  while (i < n) {
    if (!iv_is_finite(pr->y[i])) { return false; }
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < p) {
    f64 lp = pr->lam_pos[j];
    f64 ln = pr->lam_neg[j];
    f64 rj = pr->rho[j];
    f64 lj = pr->lo[j];
    f64 hj = pr->hi[j];
    if (!iv_is_finite(lp) || !(lp >= 0.0) || !iv_is_finite(ln) || !(ln >= 0.0) ||
        !iv_is_finite(rj) || !(rj >= 0.0) || iv_is_nan(lj) || iv_is_nan(hj) ||
        !(lj <= hj) || lj == iv_pinf() || hj == iv_ninf()) {
      return false;
    }
    if (pr->col_scale != NULL) {
      f64 sj = pr->col_scale[j];
      if (!iv_is_finite(sj) || !(sj > 0.0)) { return false; }
    }
    j = j + 1ULL;
  }
  if (pr->n_groups > 0ULL) {
    if (pr->n_groups > p || (u64)pr->group_ptr[0ULL] != 0ULL) { return false; }
    u64 g = 0ULL;
    while (g < pr->n_groups) {
      u64 g0 = (u64)pr->group_ptr[g];
      u64 g1 = (u64)pr->group_ptr[g + 1ULL];
      if (!(g0 < g1) || g1 > p || pr->group_kind[g] > BWEN_F32_KIND_SGL) {
        return false;
      }
      f64 gw = pr->group_w[g];
      if (!iv_is_finite(gw) || !(gw >= 0.0)) { return false; }
      g = g + 1ULL;
    }
    if ((u64)pr->group_ptr[pr->n_groups] != p) { return false; }
  }
  return true;
}

BWEN_FN bool bf32_parse_bwf1(const u8 *buf, u64 len, BwenF32Prob *pr) {
  if (buf == NULL || pr == NULL || len < BWEN_F32_HDR_BYTES ||
      (((u64)buf | len) & 7ULL) != 0ULL) {
    return false;
  }
  if (bf32_rd_u64(buf, 0ULL) != BWEN_F32_MAGIC ||
      bf32_rd_u64(buf, 8ULL) != BWEN_F32_VER) {
    return false;
  }
  u64 n = bf32_rd_u64(buf, 16ULL);
  u64 p = bf32_rd_u64(buf, 24ULL);
  u64 ng = bf32_rd_u64(buf, 32ULL);
  u64 n_pad = bf32_rd_u64(buf, 40ULL);
  u64 flags = bf32_rd_u64(buf, 48ULL);
  u64 total = bf32_rd_u64(buf, 56ULL);
  if ((flags & ~BWEN_F32_FLAG_SCALE) != 0ULL || n_pad != ((n + 3ULL) & ~3ULL)) {
    return false;
  }
  u64 expect = bwen_f32_prob_bytes_size(n, p, ng, flags);
  if (expect == 0ULL || total != expect || len < expect) { return false; }
  if (n < n_pad) {
    const u8 *xb = buf + BWEN_F32_HDR_BYTES;
    u64 j = 0ULL;
    while (j < p) {
      u64 base = j * n_pad;
      u64 i = n;
      while (i < n_pad) {
        if ((bf32_rd_u32(xb, (base + i) * 4ULL) & 0x7FFFFFFFu) != 0u) {
          return false;
        }
        i = i + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  u64 off = BWEN_F32_HDR_BYTES;
  pr->n = n;
  pr->p = p;
  pr->n_groups = ng;
  pr->n_pad = n_pad;
  pr->X32 = (const f32 *)(buf + off);
  pr->X64 = NULL;
  off = off + bf32_align8(n_pad * p * 4ULL);
  pr->y = (const f64 *)(buf + off);
  off = off + n * 8ULL;
  pr->lam_pos = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->lam_neg = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->rho = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->lo = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->hi = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  if ((flags & BWEN_F32_FLAG_SCALE) != 0ULL) {
    pr->col_scale = (const f64 *)(buf + off);
    off = off + p * 8ULL;
  } else {
    pr->col_scale = NULL;
  }
  if (ng > 0ULL) {
    pr->group_ptr = (const u32 *)(buf + off);
    off = off + bf32_align8((ng + 1ULL) * 4ULL);
    pr->group_kind = (const u32 *)(buf + off);
    off = off + bf32_align8(ng * 4ULL);
    pr->group_w = (const f64 *)(buf + off);
  } else {
    pr->group_ptr = NULL;
    pr->group_kind = NULL;
    pr->group_w = NULL;
  }
  return bf32_validate_meta(pr);
}

BWEN_FN bool bf32_parse_bwn1(const u8 *buf, u64 len, BwenF32Prob *pr) {
  if (buf == NULL || pr == NULL || len < BWEN_F32_HDR_BYTES ||
      (((u64)buf | len) & 7ULL) != 0ULL) {
    return false;
  }
  if (bf32_rd_u64(buf, 0ULL) != BWEN_F64_MAGIC ||
      bf32_rd_u64(buf, 8ULL) != BWEN_F64_VER) {
    return false;
  }
  u64 n = bf32_rd_u64(buf, 16ULL);
  u64 p = bf32_rd_u64(buf, 24ULL);
  u64 ng = bf32_rd_u64(buf, 32ULL);
  if (n == 0ULL || p == 0ULL || n > BWEN_F32_MAX_DIM || p > BWEN_F32_MAX_DIM ||
      ng > p || bf32_rd_u64(buf, 40ULL) != 0ULL || bf32_rd_u64(buf, 48ULL) != 0ULL) {
    return false;
  }
  u64 np = n * p;
  if (np / n != p) { return false; }
  u64 expect = BWEN_F32_HDR_BYTES + np * 8ULL + n * 8ULL + 5ULL * p * 8ULL;
  if (ng > 0ULL) {
    expect = expect + bf32_align8((ng + 1ULL) * 4ULL) +
             bf32_align8(ng * 4ULL) + ng * 8ULL;
  }
  if (bf32_rd_u64(buf, 56ULL) != expect || len < expect) { return false; }
  u64 off = BWEN_F32_HDR_BYTES;
  pr->n = n;
  pr->p = p;
  pr->n_groups = ng;
  pr->n_pad = (n + 3ULL) & ~3ULL;
  pr->X32 = NULL;
  pr->X64 = (const f64 *)(buf + off);
  off = off + np * 8ULL;
  pr->y = (const f64 *)(buf + off);
  off = off + n * 8ULL;
  pr->lam_pos = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->lam_neg = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->rho = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->lo = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->hi = (const f64 *)(buf + off);
  off = off + p * 8ULL;
  pr->col_scale = NULL;
  if (ng > 0ULL) {
    pr->group_ptr = (const u32 *)(buf + off);
    off = off + bf32_align8((ng + 1ULL) * 4ULL);
    pr->group_kind = (const u32 *)(buf + off);
    off = off + bf32_align8(ng * 4ULL);
    pr->group_w = (const f64 *)(buf + off);
  } else {
    pr->group_ptr = NULL;
    pr->group_kind = NULL;
    pr->group_w = NULL;
  }
  return bf32_validate_meta(pr);
}

BWEN_FN bool bf32_init_state(const BwenF32Prob *pr, u8 *work, u64 wlen,
                             BwenF32State *st) {
  u64 n = pr->n;
  u64 p = pr->p;
  u64 ng = pr->n_groups;
  u64 n_pad = pr->n_pad;
  u64 ng_e = bf32_eff_ng(pr);
  u64 need = bwen_f32_solver_work_bytes(n, p, ng);
  if (need == 0ULL || wlen < need) { return false; }
  u64 gram_m = (p < 192ULL) ? p : 192ULL;
  u64 off = BWEN_F32_OUT_BYTES;
  st->beta = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->theta = (f64 *)(work + off);
  off = off + n * 8ULL;
  st->screen = work + off;
  off = off + bf32_align8(p);
  off = off + bf32_align8((u64)sizeof(BwenF32Prob));
  off = off + bf32_align8((u64)sizeof(BwenF32State));
  st->r = (f64 *)(work + off);
  off = off + n_pad * 8ULL;
  st->r_tmp = (f64 *)(work + off);
  off = off + n_pad * 8ULL;
  st->col_norm2 = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->col_norm_hi = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->v_r = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->v_ext = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->beta_tmp = (f64 *)(work + off);
  off = off + p * 8ULL;
  st->grp_lip = (f64 *)(work + off);
  off = off + ng_e * 8ULL;
  st->grp_frob = (f64 *)(work + off);
  off = off + ng_e * 8ULL;
  st->r_hist = (f64 *)(work + off);
  off = off + 6ULL * n_pad * 8ULL;
  st->theta_ext = (f64 *)(work + off);
  off = off + n_pad * 8ULL;
  st->gram_buf = (f64 *)(work + off);
  off = off + (gram_m * gram_m + 6ULL * gram_m) * 8ULL;
  st->ws_list = (u64 *)(work + off);
  off = off + p * 8ULL;
  st->ws_mark = work + off;
  st->gram_cap = gram_m;
  st->ws_len = 0ULL;
  st->iters = 0ULL;
  st->r_hist_len = 0u;
  st->pad0 = 0u;
  st->D_lo = iv_ninf();
  st->P_hi = iv_pinf();
  st->gap_hi = iv_pinf();
  return true;
}

/* ========================================================================= */
/* 3. Prox, penalty, conjugate, dual rescale, & active-face Cholesky polish  */
/* ========================================================================= */

static inline f64 bf32_scalar_prox(f64 cj, f64 aj, f64 lp, f64 ln,
                                   f64 lo, f64 hi) {
  if (!(aj > 0.0)) { return iv_clamp(0.0, lo, hi); }
  f64 bp = 0.0;
  if (cj > lp) { bp = (cj - lp) / aj; }
  else if (cj < -ln) { bp = (cj + ln) / aj; }
  if (bp >= lo && bp <= hi) { return bp; }
  f64 cand = iv_clamp(bp, lo, hi);
  if (lo > 0.0) {
    return iv_clamp((cj - lp) / aj, lo, hi);
  }
  if (hi < 0.0) {
    return iv_clamp((cj + ln) / aj, lo, hi);
  }
  return cand;
}

static inline f64 bf32_coord_pen(const BwenF32Prob *pr, u64 j, f64 bj) {
  f64 pen = 0.5 * pr->rho[j] * bj * bj;
  if (bj > 0.0) { pen = pen + pr->lam_pos[j] * bj; }
  else if (bj < 0.0) { pen = pen + pr->lam_neg[j] * (-bj); }
  return pen;
}

static inline f64 bf32_half_conj(f64 c, f64 rj, f64 a, f64 b) {
  if (b == 0.0) { return 0.0; }
  if (rj == 0.0) {
    if (!iv_is_finite(b)) {
      if (c > 0.0) { return iv_pinf(); }
      return (a == 0.0) ? 0.0 : c * a;
    }
    if (c >= 0.0) { return c * b; }
    return (a == 0.0) ? 0.0 : c * a;
  }
  if (c <= rj * a) {
    return (a == 0.0) ? 0.0 : (c * a - 0.5 * rj * a * a);
  }
  if (iv_is_finite(b) && c >= rj * b) {
    return c * b - 0.5 * rj * b * b;
  }
  return (c * c) / (2.0 * rj);
}

static inline f64 bf32_coord_conj(const BwenF32Prob *pr, u64 j, f64 v) {
  f64 lp = pr->lam_pos[j];
  f64 ln = pr->lam_neg[j];
  f64 rj = pr->rho[j];
  f64 lj = pr->lo[j];
  f64 hj = pr->hi[j];
  bool hp = (hj >= 0.0);
  bool hn = (lj <= 0.0);
  f64 pp = iv_ninf();
  f64 pn = iv_ninf();
  if (hp) {
    f64 ap = (lj > 0.0) ? lj : 0.0;
    pp = bf32_half_conj(v - lp, rj, ap, hj);
  }
  if (hn) {
    f64 an = (hj < 0.0) ? -hj : 0.0;
    pn = bf32_half_conj(-v - ln, rj, an, -lj);
  }
  if (hp && hn) { return iv_max(pp, pn); }
  return hp ? pp : pn;
}

static inline f64 bf32_grp_l2(const BwenF32Prob *pr, const f64 *beta, u64 g) {
  u64 g0 = bf32_grp_start(pr, g);
  u64 g1 = bf32_grp_end(pr, g);
  f64 mx = 0.0;
  u64 j = g0;
  while (j < g1) {
    f64 aj = iv_abs(beta[j]);
    if (aj > mx) { mx = aj; }
    j = j + 1ULL;
  }
  if (mx == 0.0) { return 0.0; }
  f64 s2 = 0.0;
  j = g0;
  while (j < g1) {
    f64 t = beta[j] / mx;
    s2 = s2 + t * t;
    j = j + 1ULL;
  }
  return mx * c0_f64_sqrt(s2);
}

static inline f64 bf32_primal_obj(const BwenF32Prob *pr, const BwenF32State *st) {
  f64 fit = 0.5 * bf64_dot(st->r, st->r, pr->n);
  f64 reg = 0.0;
  u64 j = 0ULL;
  while (j < pr->p) {
    reg = reg + bf32_coord_pen(pr, j, st->beta[j]);
    j = j + 1ULL;
  }
  if (pr->n_groups > 0ULL) {
    u64 g = 0ULL;
    while (g < pr->n_groups) {
      f64 gw = bf32_grp_weight(pr, g);
      if (gw > 0.0) {
        u32 kd = bf32_grp_kind(pr, g);
        if (kd == BWEN_F32_KIND_ELITIST) {
          u64 g0 = bf32_grp_start(pr, g);
          u64 g1 = bf32_grp_end(pr, g);
          f64 s1 = 0.0;
          j = g0;
          while (j < g1) { s1 = s1 + iv_abs(st->beta[j]); j = j + 1ULL; }
          reg = reg + 0.5 * gw * s1 * s1;
        } else if (kd == BWEN_F32_KIND_SGL) {
          reg = reg + gw * bf32_grp_l2(pr, st->beta, g);
        }
      }
      g = g + 1ULL;
    }
  }
  return fit + reg;
}

/* Compute tight RN-even group conjugate for dual eval (exact at beta*) */
BWEN_FN f64 bf32_grp_conj(const BwenF32Prob *pr, const f64 *v_arr,
                          const f64 *beta, u64 g) {
  u64 g0 = bf32_grp_start(pr, g);
  u64 g1 = bf32_grp_end(pr, g);
  u32 kd = bf32_grp_kind(pr, g);
  f64 gw = bf32_grp_weight(pr, g);
  if (kd == BWEN_F32_KIND_BWEN || gw == 0.0) {
    f64 s = 0.0;
    u64 j = g0;
    while (j < g1) {
      f64 cj = bf32_coord_conj(pr, j, v_arr[j]);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      s = s + cj;
      j = j + 1ULL;
    }
    return s;
  }
  bool pure = true;
  u64 j = g0;
  while (j < g1) {
    if (pr->rho[j] > 0.0 || iv_is_finite(pr->lo[j]) || iv_is_finite(pr->hi[j])) {
      pure = false;
      break;
    }
    j = j + 1ULL;
  }
  if (kd == BWEN_F32_KIND_ELITIST) {
    if (pure) {
      f64 mx = 0.0;
      j = g0;
      while (j < g1) {
        f64 vj = v_arr[j];
        f64 ex = 0.0;
        if (vj > pr->lam_pos[j]) { ex = vj - pr->lam_pos[j]; }
        else if (-vj > pr->lam_neg[j]) { ex = -vj - pr->lam_neg[j]; }
        if (ex > mx) { mx = ex; }
        j = j + 1ULL;
      }
      return (mx * mx) / (2.0 * gw);
    }
    f64 s1 = 0.0;
    j = g0;
    while (j < g1) { s1 = s1 + iv_abs(beta[j]); j = j + 1ULL; }
    f64 t = gw * s1;
    f64 s = 0.5 * t * t / gw;
    j = g0;
    while (j < g1) {
      f64 vj = v_arr[j];
      f64 lp = pr->lam_pos[j] + t;
      f64 ln = pr->lam_neg[j] + t;
      f64 rj = pr->rho[j];
      f64 lj = pr->lo[j];
      f64 hj = pr->hi[j];
      f64 c1 = (hj >= 0.0)
                   ? bf32_half_conj(vj - lp, rj, (lj > 0.0) ? lj : 0.0, hj)
                   : iv_ninf();
      f64 c2 = (lj <= 0.0)
                   ? bf32_half_conj(-vj - ln, rj, (hj < 0.0) ? -hj : 0.0, -lj)
                   : iv_ninf();
      f64 cj = (hj >= 0.0 && lj <= 0.0) ? iv_max(c1, c2) : ((hj >= 0.0) ? c1 : c2);
      if (!iv_is_finite(cj)) { return iv_pinf(); }
      s = s + cj;
      j = j + 1ULL;
    }
    return s;
  }
  /* GROUP_SGL */
  if (pure) {
    f64 s2 = 0.0;
    j = g0;
    while (j < g1) {
      f64 vj = v_arr[j];
      f64 ex = 0.0;
      if (vj > pr->lam_pos[j]) { ex = vj - pr->lam_pos[j]; }
      else if (-vj > pr->lam_neg[j]) { ex = -vj - pr->lam_neg[j]; }
      s2 = s2 + ex * ex;
      j = j + 1ULL;
    }
    return (c0_f64_sqrt(s2) <= gw) ? 0.0 : iv_pinf();
  }
  f64 bn = bf32_grp_l2(pr, beta, g);
  f64 s = 0.0;
  j = g0;
  while (j < g1) {
    f64 uj = (bn > 0.0) ? (gw * (beta[j] / bn)) : 0.0;
    f64 cj = bf32_coord_conj(pr, j, v_arr[j] - uj);
    if (!iv_is_finite(cj)) { return iv_pinf(); }
    s = s + cj;
    j = j + 1ULL;
  }
  return s;
}

/* Compute outward-safe dual scaling alpha <= 1 for feasible theta = alpha * u */
BWEN_FN f64 bf32_dual_scale(const BwenF32Prob *pr, const BwenF32State *st,
                            const f64 *u, const f64 *vu) {
  f64 u_norm = c0_f64_sqrt(bf64_dot(u, u, pr->n));
  f64 c_err = 1.25 * (f64)(pr->n + 2ULL) * iv_u();
  f64 eta_m = 2.0 * (f64)(pr->n + 1ULL) * iv_eta();
  f64 alpha = 1.0;
  u64 ng = bf32_eff_ng(pr);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bf32_grp_start(pr, g);
    u64 g1 = bf32_grp_end(pr, g);
    u32 kd = bf32_grp_kind(pr, g);
    f64 gw = bf32_grp_weight(pr, g);
    if (kd == BWEN_F32_KIND_SGL && gw > 0.0) {
      bool pure = true;
      u64 j = g0;
      while (j < g1) {
        if (pr->rho[j] > 0.0 || iv_is_finite(pr->lo[j]) || iv_is_finite(pr->hi[j])) {
          pure = false;
          break;
        }
        j = j + 1ULL;
      }
      if (pure) {
        f64 s2 = 0.0;
        j = g0;
        while (j < g1) {
          f64 vj = iv_abs(vu[j]) * alpha +
                   alpha * c_err * st->col_norm_hi[j] * u_norm + eta_m;
          f64 lam = (vu[j] >= 0.0) ? pr->lam_pos[j] : pr->lam_neg[j];
          f64 ex = (vj > lam) ? (vj - lam) : 0.0;
          s2 = s2 + ex * ex;
          j = j + 1ULL;
        }
        if (c0_f64_sqrt(s2) > gw * (1.0 - 2.0 * c_err)) {
          f64 lo_a = 0.0;
          f64 hi_a = alpha;
          u32 bi = 0u;
          while (bi < 52u) {
            f64 mid = 0.5 * (lo_a + hi_a);
            f64 m2 = 0.0;
            j = g0;
            while (j < g1) {
              f64 vj = iv_abs(vu[j]) * mid +
                       mid * c_err * st->col_norm_hi[j] * u_norm + eta_m;
              f64 lam = (vu[j] >= 0.0) ? pr->lam_pos[j] : pr->lam_neg[j];
              f64 ex = (vj > lam) ? (vj - lam) : 0.0;
              m2 = m2 + ex * ex;
              j = j + 1ULL;
            }
            if (c0_f64_sqrt(m2) <= gw * (1.0 - 2.0 * c_err)) { lo_a = mid; }
            else { hi_a = mid; }
            bi = bi + 1u;
          }
          alpha = lo_a;
        }
      }
    } else if (kd == BWEN_F32_KIND_BWEN || gw == 0.0) {
      u64 j = g0;
      while (j < g1) {
        if (pr->rho[j] == 0.0) {
          f64 vj = vu[j];
          f64 rad = c_err * st->col_norm_hi[j] * u_norm;
          if (!iv_is_finite(pr->hi[j]) && vj + rad > 0.0) {
            f64 num = pr->lam_pos[j] - eta_m;
            f64 den = vj + rad;
            f64 cap = (num > 0.0 && den > 0.0) ? (num / den) : 0.0;
            if (cap < alpha) { alpha = cap; }
          }
          if (!iv_is_finite(pr->lo[j]) && -vj + rad > 0.0) {
            f64 num = pr->lam_neg[j] - eta_m;
            f64 den = -vj + rad;
            f64 cap = (num > 0.0 && den > 0.0) ? (num / den) : 0.0;
            if (cap < alpha) { alpha = cap; }
          }
        }
        j = j + 1ULL;
      }
    }
    g = g + 1ULL;
  }
  if (alpha < 0.0) { alpha = 0.0; }
  return alpha;
}

BWEN_FN f64 bf32_dual_obj_scaled(const BwenF32Prob *pr, const f64 *u,
                                 const f64 *vu, f64 alpha,
                                 const BwenF32State *st) {
  u64 j = 0ULL;
  while (j < pr->p) {
    st->beta_tmp[j] = alpha * vu[j];
    j = j + 1ULL;
  }
  f64 om = 0.0;
  u64 ng = bf32_eff_ng(pr);
  u64 g = 0ULL;
  while (g < ng) {
    f64 cg = bf32_grp_conj(pr, st->beta_tmp, st->beta, g);
    if (!iv_is_finite(cg)) { return iv_ninf(); }
    om = om + cg;
    g = g + 1ULL;
  }
  f64 yu = bf64_dot(pr->y, u, pr->n);
  f64 uu = bf64_dot(u, u, pr->n);
  return alpha * yu - 0.5 * alpha * alpha * uu - om;
}

BWEN_FN void bf32_refresh_res(const BwenF32Prob *pr, BwenF32State *st) {
  u64 n = pr->n;
  u64 n_pad = pr->n_pad;
  u64 i = 0ULL;
  while (i < n) {
    st->r[i] = pr->y[i];
    i = i + 1ULL;
  }
  while (i < n_pad) {
    st->r[i] = 0.0;
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < pr->p) {
    f64 bj = st->beta[j];
    if (bj != 0.0) {
      bf32_col_axpy(pr, st->r, j, -bj);
    }
    j = j + 1ULL;
  }
}

BWEN_FN bool bf32_precompute_norms(const BwenF32Prob *pr, BwenF32State *st) {
  u64 p = pr->p;
  u64 n_pad = pr->n_pad;
  u64 j = 0ULL;
  if (pr->X32 != NULL) {
    while (j + 4ULL <= p) {
      bf32_norm2_dot4(pr->X32 + j * n_pad, st->r, n_pad,
                      st->col_norm2 + j, st->v_r + j);
      u64 q = 0ULL;
      while (q < 4ULL) {
        u64 jq = j + q;
        f64 sj = bf32_col_scale(pr, jq);
        f64 c2 = st->col_norm2[jq] * sj * sj;
        if (!iv_is_finite(c2) || c2 < 0.0) { return false; }
        st->col_norm2[jq] = c2;
        st->col_norm_hi[jq] = c0_f64_sqrt(c2) * (1.0 + 1e-12);
        st->v_r[jq] = st->v_r[jq] * sj;
        q = q + 1ULL;
      }
      j = j + 4ULL;
    }
  }
  while (j < p) {
    f64 c2 = bf32_col_col_dot(pr, j, j);
    if (!iv_is_finite(c2) || c2 < 0.0) { return false; }
    st->col_norm2[j] = c2;
    st->col_norm_hi[j] = c0_f64_sqrt(c2) * (1.0 + 1e-12);
    st->v_r[j] = bf32_col_dot(pr, j, st->r);
    j = j + 1ULL;
  }
  u64 ng = bf32_eff_ng(pr);
  u64 g = 0ULL;
  while (g < ng) {
    u64 g0 = bf32_grp_start(pr, g);
    u64 g1 = bf32_grp_end(pr, g);
    f64 frob = 0.0;
    j = g0;
    while (j < g1) { frob = frob + st->col_norm2[j]; j = j + 1ULL; }
    st->grp_frob[g] = frob;
    st->grp_lip[g] = -1.0;
    g = g + 1ULL;
  }
  return true;
}

BWEN_FN f64 bf32_ensure_grp_lip(const BwenF32Prob *pr, BwenF32State *st, u64 g) {
  if (st->grp_lip[g] >= 0.0) { return st->grp_lip[g]; }
  f64 frob = st->grp_frob[g];
  u64 g0 = bf32_grp_start(pr, g);
  u64 g1 = bf32_grp_end(pr, g);
  u64 dg = g1 - g0;
  if (dg <= 1ULL || !(frob > 0.0)) {
    st->grp_lip[g] = frob;
    return frob;
  }
  f64 *v = st->beta_tmp + g0;
  f64 *u = st->r_tmp;
  f64 inv_s = 1.0 / c0_f64_sqrt((f64)dg);
  u64 k = 0ULL;
  while (k < dg) { v[k] = inv_s; k = k + 1ULL; }
  f64 eig = frob;
  u32 it = 0u;
  while (it < 14u) {
    u64 i = 0ULL;
    while (i < pr->n_pad) { u[i] = 0.0; i = i + 1ULL; }
    k = 0ULL;
    while (k < dg) {
      if (v[k] != 0.0) { bf32_col_axpy(pr, u, g0 + k, v[k]); }
      k = k + 1ULL;
    }
    f64 u2 = bf64_dot(u, u, pr->n);
    if (!(u2 > 0.0)) { eig = 0.0; break; }
    eig = u2;
    f64 w2 = 0.0;
    k = 0ULL;
    while (k < dg) {
      f64 wk = bf32_col_dot(pr, g0 + k, u);
      v[k] = wk;
      w2 = w2 + wk * wk;
      k = k + 1ULL;
    }
    if (!(w2 > 0.0)) { break; }
    f64 inv_w = 1.0 / c0_f64_sqrt(w2);
    k = 0ULL;
    while (k < dg) { v[k] = v[k] * inv_w; k = k + 1ULL; }
    it = it + 1u;
  }
  f64 est = 1.05 * eig;
  if (!(est > 0.0) || est > frob) { est = frob; }
  st->grp_lip[g] = est;
  return est;
}

static inline f64 bf32_update_coord(const BwenF32Prob *pr, BwenF32State *st,
                                    u64 j) {
  if (st->screen[j] != BWEN_F32_SCR_ACTIVE) { return 0.0; }
  f64 ob = st->beta[j];
  f64 lj2 = st->col_norm2[j];
  f64 aj = lj2 + pr->rho[j];
  f64 cj = bf32_col_dot(pr, j, st->r) + lj2 * ob;
  f64 nb = bf32_scalar_prox(cj, aj, pr->lam_pos[j], pr->lam_neg[j],
                            pr->lo[j], pr->hi[j]);
  f64 diff = nb - ob;
  if (diff != 0.0) {
    st->beta[j] = nb;
    bf32_col_axpy(pr, st->r, j, -diff);
  }
  return iv_abs(diff);
}

BWEN_FN f64 bf32_update_group(const BwenF32Prob *pr, BwenF32State *st, u64 g) {
  u64 g0 = bf32_grp_start(pr, g);
  u64 g1 = bf32_grp_end(pr, g);
  u32 kd = bf32_grp_kind(pr, g);
  f64 gw = bf32_grp_weight(pr, g);
  f64 md = 0.0;
  if (kd == BWEN_F32_KIND_BWEN || gw == 0.0) {
    u64 j = g0;
    while (j < g1) {
      f64 d = bf32_update_coord(pr, st, j);
      if (d > md) { md = d; }
      j = j + 1ULL;
    }
    return md;
  }
  if (kd == BWEN_F32_KIND_ELITIST) {
    f64 sum_abs = 0.0;
    u64 j = g0;
    while (j < g1) { sum_abs = sum_abs + iv_abs(st->beta[j]); j = j + 1ULL; }
    j = g0;
    while (j < g1) {
      if (st->screen[j] == BWEN_F32_SCR_ACTIVE) {
        f64 ob = st->beta[j];
        f64 rest = sum_abs - iv_abs(ob);
        if (rest < 0.0) { rest = 0.0; }
        f64 lj2 = st->col_norm2[j];
        f64 aj = lj2 + pr->rho[j] + gw;
        f64 cj = bf32_col_dot(pr, j, st->r) + lj2 * ob;
        f64 add_l1 = gw * rest;
        f64 nb = bf32_scalar_prox(cj, aj, pr->lam_pos[j] + add_l1,
                                  pr->lam_neg[j] + add_l1,
                                  pr->lo[j], pr->hi[j]);
        f64 diff = nb - ob;
        if (diff != 0.0) {
          st->beta[j] = nb;
          bf32_col_axpy(pr, st->r, j, -diff);
          sum_abs = rest + iv_abs(nb);
          f64 ad = iv_abs(diff);
          if (ad > md) { md = ad; }
        }
      }
      j = j + 1ULL;
    }
    return md;
  }
  /* GROUP_SGL proximal gradient step with Lipschitz Lg */
  f64 Lg = bf32_ensure_grp_lip(pr, st, g);
  if (!(Lg > 0.0)) { return 0.0; }
  bool pure = true;
  u64 j = g0;
  while (j < g1) {
    if (pr->rho[j] > 0.0 || iv_is_finite(pr->lo[j]) || iv_is_finite(pr->hi[j])) {
      pure = false;
    }
    st->beta_tmp[j] = Lg * st->beta[j] + bf32_col_dot(pr, j, st->r);
    j = j + 1ULL;
  }
  if (pure) {
    f64 s2 = 0.0;
    j = g0;
    while (j < g1) {
      f64 zj = st->beta_tmp[j];
      f64 sj = 0.0;
      if (zj > pr->lam_pos[j]) { sj = zj - pr->lam_pos[j]; }
      else if (zj < -pr->lam_neg[j]) { sj = zj + pr->lam_neg[j]; }
      st->beta_tmp[j] = sj;
      s2 = s2 + sj * sj;
      j = j + 1ULL;
    }
    f64 sn = c0_f64_sqrt(s2);
    f64 fac = (sn > gw) ? ((1.0 - gw / sn) / Lg) : 0.0;
    j = g0;
    while (j < g1) {
      f64 nb = fac * st->beta_tmp[j];
      f64 diff = nb - st->beta[j];
      if (diff != 0.0) {
        st->beta[j] = nb;
        bf32_col_axpy(pr, st->r, j, -diff);
        f64 ad = iv_abs(diff);
        if (ad > md) { md = ad; }
      }
      j = j + 1ULL;
    }
    return md;
  }
  /* General SGL: bisection on t = ||beta_g||_2 >= 0 */
  f64 n_inf = 0.0;
  j = g0;
  while (j < g1) {
    f64 xj = bf32_scalar_prox(st->beta_tmp[j], Lg + pr->rho[j],
                              pr->lam_pos[j], pr->lam_neg[j],
                              pr->lo[j], pr->hi[j]);
    n_inf = n_inf + xj * xj;
    j = j + 1ULL;
  }
  f64 t_hi = c0_f64_sqrt(n_inf);
  f64 t_star = 0.0;
  if (t_hi > 0.0) {
    f64 t_lo = 0.0;
    u32 bi = 0u;
    while (bi < 52u) {
      f64 tm = 0.5 * (t_lo + t_hi);
      if (!(tm > 0.0)) { break; }
      f64 g2 = 0.0;
      j = g0;
      while (j < g1) {
        f64 xj = bf32_scalar_prox(st->beta_tmp[j], Lg + pr->rho[j] + gw / tm,
                                  pr->lam_pos[j], pr->lam_neg[j],
                                  pr->lo[j], pr->hi[j]);
        g2 = g2 + xj * xj;
        j = j + 1ULL;
      }
      if (c0_f64_sqrt(g2) > tm) { t_lo = tm; }
      else { t_hi = tm; }
      bi = bi + 1u;
    }
    t_star = 0.5 * (t_lo + t_hi);
  }
  j = g0;
  while (j < g1) {
    f64 nb = (t_star > 0.0)
                 ? bf32_scalar_prox(st->beta_tmp[j],
                                    Lg + pr->rho[j] + gw / t_star,
                                    pr->lam_pos[j], pr->lam_neg[j],
                                    pr->lo[j], pr->hi[j])
                 : iv_clamp(0.0, pr->lo[j], pr->hi[j]);
    f64 diff = nb - st->beta[j];
    if (diff != 0.0) {
      st->beta[j] = nb;
      bf32_col_axpy(pr, st->r, j, -diff);
      f64 ad = iv_abs(diff);
      if (ad > md) { md = ad; }
    }
    j = j + 1ULL;
  }
  return md;
}

/* Cholesky active-face subspace polish (BWEN, uses 2x4 blocked f32 Gram!) */
BWEN_FN bool bf32_chol_solve(f64 *H, const f64 *diag, const f64 *rhs,
                             f64 *delta, u64 m) {
  f64 avg_d = 0.0;
  u64 i = 0ULL;
  while (i < m) { avg_d = avg_d + diag[i]; i = i + 1ULL; }
  avg_d = avg_d / (f64)m;
  f64 reg = 1e-12 * avg_d + 1e-14;
  i = 0ULL;
  while (i < m) {
    u64 j = 0ULL;
    while (j < i) {
      f64 s = H[j * m + i];
      u64 k = 0ULL;
      while (k < j) {
        s = s - H[i * m + k] * H[j * m + k];
        k = k + 1ULL;
      }
      H[i * m + j] = s / H[j * m + j];
      j = j + 1ULL;
    }
    f64 d = diag[i] + reg;
    u64 k = 0ULL;
    while (k < i) {
      f64 v = H[i * m + k];
      d = d - v * v;
      k = k + 1ULL;
    }
    if (!iv_is_finite(d) || !(d > 1e-30 * (avg_d + 1.0))) { return false; }
    H[i * m + i] = c0_f64_sqrt(d);
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < m) {
    f64 s = rhs[i];
    u64 k = 0ULL;
    while (k < i) { s = s - H[i * m + k] * delta[k]; k = k + 1ULL; }
    delta[i] = s / H[i * m + i];
    i = i + 1ULL;
  }
  i = m;
  while (i > 0ULL) {
    i = i - 1ULL;
    f64 s = delta[i];
    u64 k = i + 1ULL;
    while (k < m) { s = s - H[k * m + i] * delta[k]; k = k + 1ULL; }
    delta[i] = s / H[i * m + i];
  }
  return true;
}

static inline f64 bf32_grp_hess(const BwenF32Prob *pr, const BwenF32State *st,
                                const u64 *f_idx, u64 ga, u64 a, u64 b) {
  f64 gw = bf32_grp_weight(pr, ga);
  if (bf32_grp_kind(pr, ga) == BWEN_F32_KIND_SGL) {
    f64 ng_a = st->v_ext[ga];
    if (ng_a > 0.0) {
      f64 inv_n = gw / ng_a;
      if (iv_is_finite(inv_n)) {
        f64 ua = st->beta[f_idx[a]] / ng_a;
        f64 ub = st->beta[f_idx[b]] / ng_a;
        return -(inv_n * ua) * ub;
      }
    }
    return 0.0;
  }
  f64 sa = (st->beta[f_idx[a]] > 0.0) ? 1.0 : -1.0;
  f64 sb = (st->beta[f_idx[b]] > 0.0) ? 1.0 : -1.0;
  return gw * sa * sb;
}

BWEN_FN bool bf32_active_face_polish(const BwenF32Prob *pr, BwenF32State *st) {
  bool has_grp = (pr->n_groups != 0ULL);
  u64 m = 0ULL;
  if (!has_grp) {
    u64 k = 0ULL;
    while (k < st->ws_len) {
      u64 j = st->ws_list[k];
      f64 bj = st->beta[j];
      if (st->screen[j] == BWEN_F32_SCR_ACTIVE && bj != 0.0 &&
          bj > pr->lo[j] && bj < pr->hi[j]) {
        m = m + 1ULL;
      }
      k = k + 1ULL;
    }
  } else {
    u64 g = 0ULL;
    while (g < pr->n_groups) {
      u64 g0 = bf32_grp_start(pr, g);
      u64 g1 = bf32_grp_end(pr, g);
      f64 sg = 0.0;
      u64 j = g0;
      while (j < g1) {
        f64 bj = st->beta[j];
        sg = sg + iv_abs(bj);
        if (st->screen[j] == BWEN_F32_SCR_ACTIVE && bj != 0.0 &&
            bj > pr->lo[j] && bj < pr->hi[j]) {
          m = m + 1ULL;
        }
        j = j + 1ULL;
      }
      if (bf32_grp_kind(pr, g) == BWEN_F32_KIND_SGL && bf32_grp_weight(pr, g) > 0.0) {
        st->v_ext[g] = bf32_grp_l2(pr, st->beta, g);
      } else {
        st->v_ext[g] = sg;
      }
      g = g + 1ULL;
    }
  }
  if (m < 2ULL || m > st->gram_cap || (!has_grp && m > pr->n)) { return false; }
  f64 *H = st->gram_buf;
  f64 *rhs = H + m * m;
  f64 *delta = rhs + m;
  f64 *diag = delta + m;
  u64 *f_idx = (u64 *)(diag + m);
  u64 *f_grp = f_idx + m;
  u64 a = 0ULL;
  if (!has_grp) {
    u64 k = 0ULL;
    while (k < st->ws_len && a < m) {
      u64 j = st->ws_list[k];
      f64 bj = st->beta[j];
      if (st->screen[j] == BWEN_F32_SCR_ACTIVE && bj != 0.0 &&
          bj > pr->lo[j] && bj < pr->hi[j]) {
        f_idx[a] = j;
        f_grp[a] = 0xFFFFFFFFFFFFFFFFULL;
        f64 lam_s = (bj > 0.0) ? pr->lam_pos[j] : (-pr->lam_neg[j]);
        rhs[a] = bf32_col_dot(pr, j, st->r) - pr->rho[j] * bj - lam_s;
        diag[a] = st->col_norm2[j] + pr->rho[j];
        a = a + 1ULL;
      }
      k = k + 1ULL;
    }
  } else {
    u64 g = 0ULL;
    while (g < pr->n_groups && a < m) {
      u32 kd = bf32_grp_kind(pr, g);
      f64 gw = bf32_grp_weight(pr, g);
      bool gp = ((kd == BWEN_F32_KIND_ELITIST || kd == BWEN_F32_KIND_SGL) && gw > 0.0);
      u64 tag = gp ? g : 0xFFFFFFFFFFFFFFFFULL;
      u64 g0 = bf32_grp_start(pr, g);
      u64 g1 = bf32_grp_end(pr, g);
      u64 j = g0;
      while (j < g1 && a < m) {
        f64 bj = st->beta[j];
        if (st->screen[j] == BWEN_F32_SCR_ACTIVE && bj != 0.0 &&
            bj > pr->lo[j] && bj < pr->hi[j]) {
          f_idx[a] = j;
          f_grp[a] = tag;
          f64 lam_s = (bj > 0.0) ? pr->lam_pos[j] : (-pr->lam_neg[j]);
          f64 gw_a = 0.0;
          f64 eg = 0.0;
          if (gp) {
            if (kd == BWEN_F32_KIND_SGL) {
              f64 ng_a = st->v_ext[g];
              if (ng_a > 0.0) {
                f64 u_a = bj / ng_a;
                eg = gw * u_a;
                f64 inv_n = gw / ng_a;
                if (iv_is_finite(inv_n)) {
                  gw_a = inv_n * (1.0 - u_a * u_a);
                }
              }
            } else {
              f64 s_a = (bj > 0.0) ? 1.0 : -1.0;
              eg = gw * s_a * st->v_ext[g];
              gw_a = gw;
            }
          }
          rhs[a] = bf32_col_dot(pr, j, st->r) - pr->rho[j] * bj - lam_s - eg;
          diag[a] = st->col_norm2[j] + pr->rho[j] + gw_a;
          a = a + 1ULL;
        }
        j = j + 1ULL;
      }
      g = g + 1ULL;
    }
  }
  u64 a0 = 0ULL;
  if (pr->X32 != NULL) {
    while (a0 + 4ULL <= m) {
      u64 b0 = 0ULL;
      while (b0 + 4ULL <= a0) {
        u64 h = 0ULL;
        while (h < 4ULL) {
          bf32_gram_2x4(pr->X32, f_idx, pr->n_pad, a0 + h, b0, delta);
          u64 r = 0ULL;
          while (r < 2ULL) {
            u64 ar = a0 + h + r;
            u64 ga = f_grp[ar];
            f64 sa = bf32_col_scale(pr, f_idx[ar]);
            u64 c = 0ULL;
            while (c < 4ULL) {
              u64 bc = b0 + c;
              f64 sb = bf32_col_scale(pr, f_idx[bc]);
              f64 val = delta[r * 4ULL + c] * sa * sb;
              if (ga != 0xFFFFFFFFFFFFFFFFULL && f_grp[bc] == ga) {
                val = val + bf32_grp_hess(pr, st, f_idx, ga, ar, bc);
              }
              H[bc * m + ar] = val;
              c = c + 1ULL;
            }
            r = r + 1ULL;
          }
          h = h + 2ULL;
        }
        b0 = b0 + 4ULL;
      }
      u64 r = 1ULL;
      while (r < 4ULL) {
        u64 ar = a0 + r;
        u64 ga = f_grp[ar];
        u64 c = 0ULL;
        while (c < r) {
          u64 bc = a0 + c;
          f64 val = bf32_col_col_dot(pr, f_idx[ar], f_idx[bc]);
          if (ga != 0xFFFFFFFFFFFFFFFFULL && f_grp[bc] == ga) {
            val = val + bf32_grp_hess(pr, st, f_idx, ga, ar, bc);
          }
          H[bc * m + ar] = val;
          c = c + 1ULL;
        }
        r = r + 1ULL;
      }
      a0 = a0 + 4ULL;
    }
  }
  while (a0 < m) {
    u64 ga = f_grp[a0];
    u64 b = 0ULL;
    while (b < a0) {
      f64 val = bf32_col_col_dot(pr, f_idx[a0], f_idx[b]);
      if (ga != 0xFFFFFFFFFFFFFFFFULL && f_grp[b] == ga) {
        val = val + bf32_grp_hess(pr, st, f_idx, ga, a0, b);
      }
      H[b * m + a0] = val;
      b = b + 1ULL;
    }
    a0 = a0 + 1ULL;
  }
  if (!bf32_chol_solve(H, diag, rhs, delta, m)) { return false; }
  f64 old_p = bf32_primal_obj(pr, st);
  u32 ls = 0u;
  while (ls < 5u) {
    f64 step = 1.0;
    if (ls == 1u) { step = 0.5; }
    else if (ls == 2u) { step = 0.25; }
    else if (ls == 3u) { step = 0.125; }
    else if (ls == 4u) { step = 0.0625; }
    u64 i = 0ULL;
    while (i < pr->n_pad) { st->r_tmp[i] = st->r[i]; i = i + 1ULL; }
    bool ok = true;
    a = 0ULL;
    while (a < m) {
      u64 ja = f_idx[a];
      f64 ob = st->beta[ja];
      f64 cj = ob + step * delta[a];
      if (!iv_is_finite(cj)) { ok = false; break; }
      if (ob > 0.0) {
        f64 lo_o = (pr->lo[ja] > 0.0) ? pr->lo[ja] : 0.0;
        cj = iv_clamp(cj, lo_o, pr->hi[ja]);
      } else {
        f64 hi_o = (pr->hi[ja] < 0.0) ? pr->hi[ja] : 0.0;
        cj = iv_clamp(cj, pr->lo[ja], hi_o);
      }
      st->beta_tmp[a] = ob;
      f64 diff = cj - ob;
      if (diff != 0.0) {
        st->beta[ja] = cj;
        bf32_col_axpy(pr, st->r, ja, -diff);
      }
      a = a + 1ULL;
    }
    if (ok) {
      f64 new_p = bf32_primal_obj(pr, st);
      if (iv_is_finite(new_p) && new_p < old_p) {
        return true;
      }
    }
    u64 ra = 0ULL;
    while (ra < a) { st->beta[f_idx[ra]] = st->beta_tmp[ra]; ra = ra + 1ULL; }
    i = 0ULL;
    while (i < pr->n_pad) { st->r[i] = st->r_tmp[i]; i = i + 1ULL; }
    ls = ls + 1u;
  }
  return false;
}

/* ========================================================================= */
/* 4. Core Solver (works identically on BWF1 f32 X or BWN1 f64 active set)   */
/* ========================================================================= */

BWEN_FN void bf32_compute_xtr(const BwenF32Prob *pr, const f64 *u, f64 *out) {
  u64 p = pr->p;
  u64 n_pad = pr->n_pad;
  u64 j = 0ULL;
  if (pr->X32 != NULL) {
    while (j + 4ULL <= p) {
      bf32_dot4(pr->X32 + j * n_pad, n_pad, u, out + j);
      if (pr->col_scale != NULL) {
        out[j] = out[j] * pr->col_scale[j];
        out[j + 1ULL] = out[j + 1ULL] * pr->col_scale[j + 1ULL];
        out[j + 2ULL] = out[j + 2ULL] * pr->col_scale[j + 2ULL];
        out[j + 3ULL] = out[j + 3ULL] * pr->col_scale[j + 3ULL];
      }
      j = j + 4ULL;
    }
  }
  while (j < p) {
    out[j] = bf32_col_dot(pr, j, u);
    j = j + 1ULL;
  }
}

BWEN_FN void bf32_expand_ws(const BwenF32Prob *pr, BwenF32State *st,
                            u64 outer) {
  u64 p = pr->p;
  u64 n_act = 0ULL;
  u64 j = 0ULL;
  while (j < p) {
    if (st->beta[j] != 0.0) {
      st->ws_mark[j] = 1u;
      n_act = n_act + 1ULL;
    }
    j = j + 1ULL;
  }
  u64 k_add = (n_act > 64ULL) ? n_act : 64ULL;
  if (outer == 0ULL) {
    u64 ik = pr->n / 4ULL;
    if (ik < 64ULL) { ik = 64ULL; }
    if (ik > 256ULL) { ik = 256ULL; }
    k_add = (ik < p) ? ik : p;
  }
  f64 max_v = 0.0;
  u64 n_cand = 0ULL;
  j = 0ULL;
  while (j < p) {
    f64 vv = 0.0;
    if (st->ws_mark[j] == 0u && st->screen[j] == BWEN_F32_SCR_ACTIVE) {
      f64 bj = st->beta[j];
      f64 lj2 = st->col_norm2[j];
      f64 nb = bf32_scalar_prox(st->v_r[j] + lj2 * bj, lj2 + pr->rho[j],
                                pr->lam_pos[j], pr->lam_neg[j],
                                pr->lo[j], pr->hi[j]);
      vv = iv_abs(nb - bj);
      if (vv > 0.0) {
        n_cand = n_cand + 1ULL;
        if (vv > max_v) { max_v = vv; }
      }
    }
    st->v_ext[j] = vv;
    j = j + 1ULL;
  }
  if (n_cand > 0ULL && max_v > 0.0) {
    f64 thr = 0.0;
    if (n_cand > k_add) {
      f64 lo_t = 0.0;
      f64 hi_t = max_v;
      u32 bi = 0u;
      while (bi < 12u) {
        f64 mid = 0.5 * (lo_t + hi_t);
        u64 cnt = 0ULL;
        j = 0ULL;
        while (j < p) {
          if (st->v_ext[j] >= mid) { cnt = cnt + 1ULL; }
          j = j + 1ULL;
        }
        if (cnt > k_add) { lo_t = mid; }
        else { hi_t = mid; }
        bi = bi + 1u;
      }
      thr = hi_t;
    }
    u64 added = 0ULL;
    j = 0ULL;
    while (j < p && added < k_add) {
      if (st->v_ext[j] > 0.0 && st->v_ext[j] >= thr) {
        st->ws_mark[j] = 1u;
        added = added + 1ULL;
      }
      j = j + 1ULL;
    }
  }
  u64 wl = 0ULL;
  j = 0ULL;
  while (j < p) {
    if (st->ws_mark[j] != 0u && st->screen[j] == BWEN_F32_SCR_ACTIVE) {
      st->ws_list[wl] = j;
      wl = wl + 1ULL;
    }
    j = j + 1ULL;
  }
  st->ws_len = wl;
}

BWEN_FN bool bf32_solve_core(const BwenF32Prob *pr, BwenF32State *st,
                             f64 tol, u64 max_iters, bool warm) {
  u64 n = pr->n;
  u64 p = pr->p;
  u64 j = 0ULL;
  while (j < p) {
    st->screen[j] = BWEN_F32_SCR_ACTIVE;
    st->ws_mark[j] = 0u;
    if (!warm) {
      st->beta[j] = iv_clamp(0.0, pr->lo[j], pr->hi[j]);
    } else {
      f64 bj = st->beta[j];
      st->beta[j] = iv_is_finite(bj) ? iv_clamp(bj, pr->lo[j], pr->hi[j])
                                     : iv_clamp(0.0, pr->lo[j], pr->hi[j]);
    }
    j = j + 1ULL;
  }
  bf32_refresh_res(pr, st);
  if (!bf32_precompute_norms(pr, st)) { return false; }

  f64 target_tol = 0.65 * tol;
  if (target_tol < 1e-13) { target_tol = 1e-13; }

  if (pr->n_groups == 0ULL) {
    /* Fast working-set + active-face polish loop for BWEN */
    if (warm) {
      /* Fast active-set-only warm polish before any full O(np) scan */
      u64 wl = 0ULL;
      j = 0ULL;
      while (j < p) {
        if (st->beta[j] != 0.0 || pr->lo[j] > 0.0 || pr->hi[j] < 0.0) {
          st->ws_mark[j] = 1u;
          st->ws_list[wl] = j;
          wl = wl + 1ULL;
        }
        j = j + 1ULL;
      }
      st->ws_len = wl;
      if (wl > 0ULL) {
        u32 wi = 0u;
        while (wi < 24u && st->iters < max_iters) {
          f64 md = 0.0;
          u64 k = 0ULL;
          while (k < st->ws_len) {
            f64 d = bf32_update_coord(pr, st, st->ws_list[k]);
            if (d > md) { md = d; }
            k = k + 1ULL;
          }
          st->iters = st->iters + 1ULL;
          if ((wi & 3u) == 3u) { bf32_active_face_polish(pr, st); }
          if (md <= 1e-14) { break; }
          wi = wi + 1u;
        }
        bf32_refresh_res(pr, st);
      }
    }

    u64 outer = 0ULL;
    while (st->iters < max_iters) {
      if (outer > 0ULL || warm) {
        bf32_compute_xtr(pr, st->r, st->v_r);
      }
      f64 P_val = bf32_primal_obj(pr, st);
      f64 alpha = bf32_dual_scale(pr, st, st->r, st->v_r);
      f64 D_val = bf32_dual_obj_scaled(pr, st->r, st->v_r, alpha, st);
      f64 gap = P_val - D_val;
      if (iv_is_finite(D_val) && iv_is_finite(P_val) && gap <= target_tol) {
        u64 i = 0ULL;
        while (i < n) { st->theta[i] = alpha * st->r[i]; i = i + 1ULL; }
        st->D_lo = D_val;
        st->P_hi = P_val;
        st->gap_hi = (gap > 0.0) ? gap : 0.0;
        return true;
      }
      bf32_expand_ws(pr, st, outer);
      if (st->ws_len == 0ULL) {
        f64 md = 0.0;
        j = 0ULL;
        while (j < p) {
          f64 d = bf32_update_coord(pr, st, j);
          if (d > md) { md = d; }
          j = j + 1ULL;
        }
        st->iters = st->iters + 1ULL;
        if (md == 0.0) { break; }
      } else {
        u32 inner_cap = (gap < 1e-3) ? 80u : 48u;
        u32 inner = 0u;
        while (inner < inner_cap && st->iters < max_iters) {
          f64 md = 0.0;
          u64 k = 0ULL;
          while (k < st->ws_len) {
            f64 d = bf32_update_coord(pr, st, st->ws_list[k]);
            if (d > md) { md = d; }
            k = k + 1ULL;
          }
          st->iters = st->iters + 1ULL;
          if (md == 0.0) { break; }
          if ((inner & 7u) == 7u) {
            bf32_active_face_polish(pr, st);
          }
          if (md <= 1e-13 * (1.0 + P_val)) { break; }
          inner = inner + 1u;
        }
      }
      if ((outer & 7ULL) == 7ULL) { bf32_refresh_res(pr, st); }
      outer = outer + 1ULL;
    }
  } else {
    /* Tier-2 (ELITIST_L12 / GROUP_SGL_L2) block-CD loop */
    u64 ng = pr->n_groups;
    u64 it = 0ULL;
    while (it < max_iters) {
      f64 md = 0.0;
      u64 g = 0ULL;
      while (g < ng) {
        f64 d = bf32_update_group(pr, st, g);
        if (d > md) { md = d; }
        g = g + 1ULL;
      }
      st->iters = st->iters + 1ULL;
      it = it + 1ULL;
      if ((it & 7ULL) == 7ULL) { bf32_active_face_polish(pr, st); }
      if (md == 0.0 || (it % 10ULL) == 0ULL) {
        bf32_refresh_res(pr, st);
        bf32_compute_xtr(pr, st->r, st->v_r);
        f64 P_val = bf32_primal_obj(pr, st);
        f64 alpha = bf32_dual_scale(pr, st, st->r, st->v_r);
        f64 D_val = bf32_dual_obj_scaled(pr, st->r, st->v_r, alpha, st);
        f64 gap = P_val - D_val;
        if (iv_is_finite(D_val) && iv_is_finite(P_val) && gap <= target_tol) {
          u64 i = 0ULL;
          while (i < n) { st->theta[i] = alpha * st->r[i]; i = i + 1ULL; }
          st->D_lo = D_val;
          st->P_hi = P_val;
          st->gap_hi = (gap > 0.0) ? gap : 0.0;
          return true;
        }
        if (md == 0.0) { break; }
      }
    }
  }

  bf32_refresh_res(pr, st);
  bf32_compute_xtr(pr, st->r, st->v_r);
  f64 P_val = bf32_primal_obj(pr, st);
  f64 alpha = bf32_dual_scale(pr, st, st->r, st->v_r);
  f64 D_val = bf32_dual_obj_scaled(pr, st->r, st->v_r, alpha, st);
  u64 i = 0ULL;
  while (i < n) { st->theta[i] = alpha * st->r[i]; i = i + 1ULL; }
  st->D_lo = D_val;
  st->P_hi = P_val;
  st->gap_hi = (iv_is_finite(P_val) && iv_is_finite(D_val)) ? (P_val - D_val)
                                                            : iv_pinf();
  return iv_is_finite(st->gap_hi) && st->gap_hi <= tol;
}

static inline void bf32_write_out_hdr(u8 *work, bool ok,
                                      const BwenF32Prob *pr,
                                      const BwenF32State *st) {
  bf32_wr_u64(work, 0ULL, ok ? 1ULL : 0ULL);
  bf32_wr_f64(work, 8ULL, st->D_lo);
  bf32_wr_f64(work, 16ULL, st->P_hi);
  bf32_wr_f64(work, 24ULL, st->gap_hi);
  bf32_wr_u64(work, 32ULL, st->iters);
  bf32_wr_u64(work, 40ULL, 0ULL);
  bf32_wr_u64(work, 48ULL, pr->n);
  bf32_wr_u64(work, 56ULL, pr->p);
}

/*
 * Entrypoint 1: Pure BWF1 (f32-storage X, halved memory!) Stage-1 solver.
 * Every X access uses verified c0_v4f64_loadu_f32 (vcvtps2pd ymm, [mem_128]).
 */
BWEN_FN u64 bwen_f32_solve_bytes(const u8 *prob_buf, u64 plen,
                                 const u8 *aux_buf, u64 alen,
                                 u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_F32_OUT_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bf32_wr_u64(work, 0ULL, 0ULL);
  bf32_wr_f64(work, 8ULL, iv_ninf());
  bf32_wr_f64(work, 16ULL, iv_pinf());
  bf32_wr_f64(work, 24ULL, iv_pinf());
  bf32_wr_u64(work, 32ULL, 0ULL);
  bf32_wr_u64(work, 40ULL, 0ULL);
  bf32_wr_u64(work, 48ULL, 0ULL);
  bf32_wr_u64(work, 56ULL, 0ULL);
  if (prob_buf == NULL || plen < BWEN_F32_HDR_BYTES ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  u64 n = bf32_rd_u64(prob_buf, 16ULL);
  u64 p = bf32_rd_u64(prob_buf, 24ULL);
  u64 ng = bf32_rd_u64(prob_buf, 32ULL);
  u64 need = bwen_f32_solver_work_bytes(n, p, ng);
  if (need == 0ULL || wlen < need) { return 0ULL; }
  u64 base = BWEN_F32_OUT_BYTES + p * 8ULL + n * 8ULL + bf32_align8(p);
  BwenF32Prob *pr = (BwenF32Prob *)(work + base);
  BwenF32State *st =
      (BwenF32State *)(work + base + bf32_align8((u64)sizeof(BwenF32Prob)));
  if (!bf32_parse_bwf1(prob_buf, plen, pr)) { return 0ULL; }
  if (!bf32_init_state(pr, work, wlen, st)) { return 0ULL; }
  f64 tol = 1e-10;
  u64 max_iters = 5000ULL;
  if (aux_buf != NULL && alen >= 16ULL && (((u64)aux_buf) & 7ULL) == 0ULL) {
    f64 t = bf32_rd_f64(aux_buf, 0ULL);
    if (iv_is_finite(t) && t >= 0.0) { tol = t; }
    u64 mi = bf32_rd_u64(aux_buf, 8ULL);
    if (mi > 0ULL) { max_iters = mi; }
  }
  bool ok = bf32_solve_core(pr, st, tol, max_iters, false);
  bf32_write_out_hdr(work, ok, pr, st);
  return ok ? 1ULL : 0ULL;
}

/*
 * Entrypoint 2: Fast active-set-only f64 polish on BWN1 starting from warm
 * beta[p] produced by bwen_f32_solve_bytes (guarantees exact 1e-10 dual
 * certification under verified f64 Stage-2 bwenDualShardImg).
 */
BWEN_FN u64 bwen_f32_polish_f64_bytes(const u8 *prob_buf, u64 plen,
                                      const u8 *warm_buf, u64 wmlen,
                                      u8 *work, u64 wlen) {
  if (work == NULL || wlen < BWEN_F32_OUT_BYTES ||
      (((u64)work | wlen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  bf32_wr_u64(work, 0ULL, 0ULL);
  bf32_wr_f64(work, 8ULL, iv_ninf());
  bf32_wr_f64(work, 16ULL, iv_pinf());
  bf32_wr_f64(work, 24ULL, iv_pinf());
  bf32_wr_u64(work, 32ULL, 0ULL);
  bf32_wr_u64(work, 40ULL, 0ULL);
  bf32_wr_u64(work, 48ULL, 0ULL);
  bf32_wr_u64(work, 56ULL, 0ULL);
  if (prob_buf == NULL || plen < BWEN_F32_HDR_BYTES ||
      (((u64)prob_buf | plen) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  u64 n = bf32_rd_u64(prob_buf, 16ULL);
  u64 p = bf32_rd_u64(prob_buf, 24ULL);
  u64 ng = bf32_rd_u64(prob_buf, 32ULL);
  u64 need = bwen_f32_solver_work_bytes(n, p, ng);
  if (need == 0ULL || wlen < need) { return 0ULL; }
  u64 base = BWEN_F32_OUT_BYTES + p * 8ULL + n * 8ULL + bf32_align8(p);
  BwenF32Prob *pr = (BwenF32Prob *)(work + base);
  BwenF32State *st =
      (BwenF32State *)(work + base + bf32_align8((u64)sizeof(BwenF32Prob)));
  if (!bf32_parse_bwn1(prob_buf, plen, pr)) { return 0ULL; }
  if (!bf32_init_state(pr, work, wlen, st)) { return 0ULL; }
  f64 tol = 1e-10;
  u64 max_iters = 5000ULL;
  bool warm = false;
  if (warm_buf != NULL && wmlen >= 24ULL && (((u64)warm_buf) & 7ULL) == 0ULL) {
    f64 t = bf32_rd_f64(warm_buf, 0ULL);
    if (iv_is_finite(t) && t >= 0.0) { tol = t; }
    u64 mi = bf32_rd_u64(warm_buf, 8ULL);
    if (mi > 0ULL) { max_iters = mi; }
    if (wmlen >= 24ULL + p * 8ULL) {
      const f64 *wb = (const f64 *)(warm_buf + 24ULL);
      u64 j = 0ULL;
      while (j < p) { st->beta[j] = wb[j]; j = j + 1ULL; }
      warm = true;
    }
  }
  bool ok = bf32_solve_core(pr, st, tol, max_iters, warm);
  bf32_write_out_hdr(work, ok, pr, st);
  return ok ? 1ULL : 0ULL;
}

#endif /* LEANQBE_NUMOPT_BWEN_SOLVER_F32_H */
