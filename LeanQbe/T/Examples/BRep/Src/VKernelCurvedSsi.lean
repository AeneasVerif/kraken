/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAlgHeader
public import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsiHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAlgHeader
meta import LeanQbe.T.Examples.BRep.Src.Dcel2DCert
meta import LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsiHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage V3 Pure-GPR Exact Curved Analytic SSI & 2D Algebraic DCEL Producer
  (`BRep/Src/VKernelCurvedSsi.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`, `<= 6` GPR args/fn Extended C0 kernel
(`30` functions: `8` exported public API symbols + `22` internal helpers):
- Layer 1 (`VkBigInt` & `VkPoly2` micro-kernel, `8` internal fns): `bi_from_i64`, `bi_cmp_mag`,
  `bi_add_sub`, `bi_mul`, `poly2_zero`, `poly2_trim`, `poly2_add_scale`, `poly2_mul`.
- Layer 2 (Analytic Surface SSI Projection & Exact Derivative Jet, `8` fns: `3` exported + `5`
  internal): `check_surf`, `build_local_chart`, `build_chart_polys`, `eval_local_lin`,
  `eval_implicit_poly`, `project_pair_to_chart`, `eval_deriv_hom`, `eval_poly2_jet`.
- Layer 3 (Critical-Slab Monotone UV Arc Decomposition, `3` fns: `1` exported + `2` internal):
  `rat_lt_i64`, `emit_one_arc`, `decompose_monotone_arcs`.
- Layer 4 (Exact 2D Algebraic DCEL Arrangement Producer, `11` fns: `4` exported + `7` internal):
  `angle_lt`, `right_angle_lt`, `uf_find`, `dcel_init_twins`, `dcel_build_twins_stars`,
  `dcel_sort_wire_stars`, `dcel_cycle_is_ccw`, `dcel_extract_cycles`, `dcel_ray_climb_cw`,
  `dcel_bind_holes`, `arrange_uv_dcel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepVKernelCurvedSsi "
#include \"brep_vkssi_types.h\"

/* ============================================================================
 * Layer 1: Self-Contained Base-2^32 VkBigInt & VkPoly2 Micro-Kernel (8 fns)
 * ABI-identical to Stage V2 BrepVkAlgNum / BrepVkAlgArena / BrepVkAlgPoly2.
 * ============================================================================ */

/* 1. Encode signed i64 into monotonic base-2^32 limb arena (handles INT64_MIN safely). */
u64 brep_vkssi_bi_from_i64(BrepVkAlgArena *arena, i64 val, BrepVkAlgNum *out) {
  if (val == 0LL) {
    out->off = 0ULL; out->len = 0ULL; out->neg = 0ULL; out->pad = 0ULL;
    return BREP_OK;
  }
  u64 neg = 0ULL;
  u64 mag = (u64)val;
  if (val < 0LL) {
    neg = 1ULL;
    mag = (u64)(-(val + 1LL)) + 1ULL;
  }
  u64 lo = mag & BREP_VKALG_LIMB_MASK;
  u64 hi = mag >> 32ULL;
  u64 need = (hi == 0ULL) ? 1ULL : 2ULL;
  u64 base = arena->len;
  if (arena->cap < base || need > arena->cap - base) return BREP_ERR_CAPACITY;
  arena->limbs[base] = lo;
  if (hi != 0ULL) {
    arena->limbs[base + 1ULL] = hi;
  }
  arena->len = base + need;
  out->off = base; out->len = need; out->neg = neg; out->pad = 0ULL;
  return BREP_OK;
}

/* 2. Exact unsigned base-2^32 magnitude comparison (-1 / 0 / +1). */
i64 brep_vkssi_bi_cmp_mag(const u64 *limbs, u64 off_a, u64 len_a, u64 off_b, u64 len_b) {
  if (len_a < len_b) return -1LL;
  if (len_a > len_b) return 1LL;
  u64 i = len_a;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 wa = limbs[off_a + i];
    u64 wb = limbs[off_b + i];
    if (wa < wb) return -1LL;
    if (wa > wb) return 1LL;
  }
  return 0LL;
}

/* 3. Exact signed base-2^32 addition/subtraction (out may alias a or b). */
u64 brep_vkssi_bi_add_sub(BrepVkAlgArena *arena, const BrepVkAlgNum *a,
                          const BrepVkAlgNum *b, u64 flip_b, BrepVkAlgNum *out) {
  u64 oa = a->off; u64 la = a->len; u64 na = a->neg;
  u64 ob = b->off; u64 lb = b->len; u64 nb = b->neg;
  if (lb == 0ULL) {
    out->off = oa; out->len = la; out->neg = (la == 0ULL) ? 0ULL : na; out->pad = 0ULL;
    return BREP_OK;
  }
  if (flip_b != 0ULL) nb = nb ^ 1ULL;
  if (la == 0ULL) {
    out->off = ob; out->len = lb; out->neg = nb; out->pad = 0ULL;
    return BREP_OK;
  }
  u64 base = arena->len;
  u64 *limbs = arena->limbs;
  if (na == nb) {
    u64 mlen = (la >= lb) ? la : lb;
    u64 need = mlen + 1ULL;
    if (arena->cap < base || need > arena->cap - base) return BREP_ERR_CAPACITY;
    u64 carry = 0ULL;
    u64 i = 0ULL;
    while (i < mlen) {
      u64 wa = (i < la) ? limbs[oa + i] : 0ULL;
      u64 wb = (i < lb) ? limbs[ob + i] : 0ULL;
      u64 s = wa + wb + carry;
      limbs[base + i] = s & BREP_VKALG_LIMB_MASK;
      carry = s >> 32ULL;
      i = i + 1ULL;
    }
    u64 rlen = mlen;
    if (carry != 0ULL) {
      limbs[base + mlen] = carry;
      rlen = mlen + 1ULL;
    }
    arena->len = base + rlen;
    out->off = base; out->len = rlen; out->neg = na; out->pad = 0ULL;
    return BREP_OK;
  }
  i64 cmp = brep_vkssi_bi_cmp_mag(limbs, oa, la, ob, lb);
  if (cmp == 0LL) {
    out->off = 0ULL; out->len = 0ULL; out->neg = 0ULL; out->pad = 0ULL;
    return BREP_OK;
  }
  u64 big_o = oa; u64 big_l = la; u64 sml_o = ob; u64 sml_l = lb; u64 rneg = na;
  if (cmp < 0LL) {
    big_o = ob; big_l = lb; sml_o = oa; sml_l = la; rneg = nb;
  }
  if (arena->cap < base || big_l > arena->cap - base) return BREP_ERR_CAPACITY;
  u64 borrow = 0ULL;
  u64 i = 0ULL;
  while (i < big_l) {
    u64 wa = limbs[big_o + i];
    u64 wb = (i < sml_l) ? limbs[sml_o + i] : 0ULL;
    u64 sub_v = wb + borrow;
    if (wa >= sub_v) {
      limbs[base + i] = wa - sub_v;
      borrow = 0ULL;
    } else {
      limbs[base + i] = (wa + BREP_VKALG_LIMB_BASE) - sub_v;
      borrow = 1ULL;
    }
    i = i + 1ULL;
  }
  u64 rlen = big_l;
  while (rlen > 0ULL && limbs[base + rlen - 1ULL] == 0ULL) {
    rlen = rlen - 1ULL;
  }
  arena->len = base + rlen;
  out->off = (rlen == 0ULL) ? 0ULL : base;
  out->len = rlen;
  out->neg = (rlen == 0ULL) ? 0ULL : rneg;
  out->pad = 0ULL;
  return BREP_OK;
}

/* 4. Exact signed base-2^32 schoolbook multiplication (out may alias a or b). */
u64 brep_vkssi_bi_mul(BrepVkAlgArena *arena, const BrepVkAlgNum *a,
                      const BrepVkAlgNum *b, BrepVkAlgNum *out) {
  u64 oa = a->off; u64 la = a->len; u64 na = a->neg;
  u64 ob = b->off; u64 lb = b->len; u64 nb = b->neg;
  if (la == 0ULL || lb == 0ULL) {
    out->off = 0ULL; out->len = 0ULL; out->neg = 0ULL; out->pad = 0ULL;
    return BREP_OK;
  }
  u64 base = arena->len;
  u64 need = la + lb;
  if (arena->cap < base || need > arena->cap - base) return BREP_ERR_CAPACITY;
  u64 *limbs = arena->limbs;
  u64 k = 0ULL;
  while (k < need) {
    limbs[base + k] = 0ULL;
    k = k + 1ULL;
  }
  u64 i = 0ULL;
  while (i < la) {
    u64 wa = limbs[oa + i];
    u64 carry = 0ULL;
    u64 j = 0ULL;
    while (j < lb) {
      u64 prod = wa * limbs[ob + j];
      u64 acc = limbs[base + i + j] + (prod & BREP_VKALG_LIMB_MASK) + carry;
      limbs[base + i + j] = acc & BREP_VKALG_LIMB_MASK;
      carry = (prod >> 32ULL) + (acc >> 32ULL);
      j = j + 1ULL;
    }
    limbs[base + i + lb] = limbs[base + i + lb] + carry;
    i = i + 1ULL;
  }
  u64 rlen = need;
  while (rlen > 0ULL && limbs[base + rlen - 1ULL] == 0ULL) {
    rlen = rlen - 1ULL;
  }
  arena->len = base + rlen;
  out->off = (rlen == 0ULL) ? 0ULL : base;
  out->len = rlen;
  out->neg = (rlen == 0ULL) ? 0ULL : (na ^ nb);
  out->pad = 0ULL;
  return BREP_OK;
}

/* 5. Zero-initialize a 13x13 BrepVkAlgPoly2 buffer. */
u64 brep_vkssi_poly2_zero(BrepVkAlgPoly2 *p, u64 stride_u) {
  p->len_u = 0ULL;
  p->len_v = 0ULL;
  p->stride_u = stride_u;
  u64 total = BREP_VKALG_MAX_BIV_LEN * stride_u;
  u64 k = 0ULL;
  while (k < total) {
    p->c[k].off = 0ULL; p->c[k].len = 0ULL; p->c[k].neg = 0ULL; p->c[k].pad = 0ULL;
    k = k + 1ULL;
  }
  return BREP_OK;
}

/* 6. Canonicalize trimmed (len_u, len_v) of a BrepVkAlgPoly2 (0,0 iff identically zero). */
u64 brep_vkssi_poly2_trim(BrepVkAlgPoly2 *p) {
  u64 max_u = 0ULL;
  u64 max_v = 0ULL;
  u64 su = p->stride_u;
  u64 j = 0ULL;
  while (j < p->len_v) {
    u64 i = 0ULL;
    while (i < p->len_u) {
      if (p->c[j * su + i].len > 0ULL) {
        if (i + 1ULL > max_u) max_u = i + 1ULL;
        if (j + 1ULL > max_v) max_v = j + 1ULL;
      }
      i = i + 1ULL;
    }
    j = j + 1ULL;
  }
  p->len_u = max_u;
  p->len_v = max_v;
  return BREP_OK;
}

/* 7. Exact bivariate polynomial accumulate: dst += (flip ? -scale : +scale) * src. */
u64 brep_vkssi_poly2_add_scale(BrepVkAlgArena *arena, BrepVkAlgPoly2 *dst,
                               const BrepVkAlgPoly2 *src, i64 scale_i64, u64 flip) {
  if (scale_i64 == 0LL || src->len_u == 0ULL || src->len_v == 0ULL) return BREP_OK;
  if (src->len_u > dst->stride_u || src->len_v > BREP_VKALG_MAX_BIV_LEN) {
    return BREP_ERR_CAPACITY;
  }
  BrepVkAlgNum *t = arena->tmp;
  u64 rc = brep_vkssi_bi_from_i64(arena, scale_i64, &t[0]);
  if (rc != BREP_OK) return rc;
  u64 ssu = src->stride_u;
  u64 dsu = dst->stride_u;
  u64 j = 0ULL;
  while (j < src->len_v) {
    u64 i = 0ULL;
    while (i < src->len_u) {
      if (src->c[j * ssu + i].len > 0ULL) {
        rc = brep_vkssi_bi_mul(arena, &src->c[j * ssu + i], &t[0], &t[1]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkssi_bi_add_sub(arena, &dst->c[j * dsu + i], &t[1], flip,
                                   &dst->c[j * dsu + i]);
        if (rc != BREP_OK) return rc;
      }
      i = i + 1ULL;
    }
    j = j + 1ULL;
  }
  if (src->len_u > dst->len_u) dst->len_u = src->len_u;
  if (src->len_v > dst->len_v) dst->len_v = src->len_v;
  return BREP_OK;
}

/* 8. Exact bivariate polynomial multiplication: out = a * b in Z[u, v] (deg <= 12). */
u64 brep_vkssi_poly2_mul(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *a,
                         const BrepVkAlgPoly2 *b, BrepVkAlgPoly2 *out) {
  u64 rc = brep_vkssi_poly2_zero(out, out->stride_u);
  if (rc != BREP_OK) return rc;
  if (a->len_u == 0ULL || a->len_v == 0ULL || b->len_u == 0ULL || b->len_v == 0ULL) {
    return BREP_OK;
  }
  u64 nu = a->len_u + b->len_u - 1ULL;
  u64 nv = a->len_v + b->len_v - 1ULL;
  if (nu > out->stride_u || nu > BREP_VKALG_MAX_BIV_LEN || nv > BREP_VKALG_MAX_BIV_LEN) {
    return BREP_ERR_CAPACITY;
  }
  BrepVkAlgNum *t = arena->tmp;
  u64 asu = a->stride_u;
  u64 bsu = b->stride_u;
  u64 osu = out->stride_u;
  u64 ja = 0ULL;
  while (ja < a->len_v) {
    u64 ia = 0ULL;
    while (ia < a->len_u) {
      if (a->c[ja * asu + ia].len > 0ULL) {
        u64 jb = 0ULL;
        while (jb < b->len_v) {
          u64 ib = 0ULL;
          while (ib < b->len_u) {
            if (b->c[jb * bsu + ib].len > 0ULL) {
              rc = brep_vkssi_bi_mul(arena, &a->c[ja * asu + ia], &b->c[jb * bsu + ib], &t[3]);
              if (rc != BREP_OK) return rc;
              u64 oidx = (ja + jb) * osu + (ia + ib);
              rc = brep_vkssi_bi_add_sub(arena, &out->c[oidx], &t[3], 0ULL, &out->c[oidx]);
              if (rc != BREP_OK) return rc;
            }
            ib = ib + 1ULL;
          }
          jb = jb + 1ULL;
        }
      }
      ia = ia + 1ULL;
    }
    ja = ja + 1ULL;
  }
  out->len_u = nu;
  out->len_v = nv;
  return brep_vkssi_poly2_trim(out);
}

/* ============================================================================
 * Layer 2: Analytic Surface SSI Implicit UV Projection & Derivative Jet (6 fns)
 * ============================================================================ */

/* 9. [EXPORT] Fail-closed exact validator for 128-byte BrepVkSsiSurf. */
u64 brep_vkssi_check_surf(const BrepVkSsiSurf *s) {
  if ((u64)s == 0ULL) return BREP_ERR_DEGENERATE;
  u64 kind = (u64)s->kind;
  u64 sc = s->frame_scale;
  if (kind > BREP_VKSSI_SURF_TORUS) return BREP_ERR_DEGENERATE;
  if (sc == 0ULL || sc > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
  i64 cx = s->cx; i64 cy = s->cy; i64 cz = s->cz;
  i64 ux = s->ux; i64 uy = s->uy; i64 uz = s->uz;
  i64 vx = s->vx; i64 vy = s->vy; i64 vz = s->vz;
  i64 wx = s->wx; i64 wy = s->wy; i64 wz = s->wz;
  i64 r1 = s->r1; i64 r2 = s->r2;
  if (((u64)cx + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cy + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cz + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ux + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)uy + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)uz + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)vx + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)vy + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)vz + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)wx + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)wy + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)wz + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)r1 + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)r2 + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  i64 sci = (i64)sc;
  i64 s2 = sci * sci;
  if (ux * ux + uy * uy + uz * uz != s2) return BREP_ERR_DEGENERATE;
  if (vx * vx + vy * vy + vz * vz != s2) return BREP_ERR_DEGENERATE;
  if (wx * wx + wy * wy + wz * wz != s2) return BREP_ERR_DEGENERATE;
  if (ux * vx + uy * vy + uz * vz != 0LL) return BREP_ERR_DEGENERATE;
  if (vx * wx + vy * wy + vz * wz != 0LL) return BREP_ERR_DEGENERATE;
  if (wx * ux + wy * uy + wz * uz != 0LL) return BREP_ERR_DEGENERATE;
  i64 det = (uy * vz - uz * vy) * wx + (uz * vx - ux * vz) * wy + (ux * vy - uy * vx) * wz;
  if (det != s2 * sci) return BREP_ERR_DEGENERATE;
  if ((kind == BREP_VKSSI_SURF_CYLINDER || kind == BREP_VKSSI_SURF_SPHERE) && r1 <= 0LL) {
    return BREP_ERR_DEGENERATE;
  }
  if (kind == BREP_VKSSI_SURF_CONE && (r1 <= 0LL || r2 <= 0LL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (kind == BREP_VKSSI_SURF_TORUS && (r2 <= 0LL || r2 >= r1)) {
    return BREP_ERR_DEGENERATE;
  }
  return BREP_OK;
}

/* 10a. Build local-frame rational chart polynomials (a1, a2, a3, w0) = scr->polys[4..7]. */
u64 brep_vkssi_build_local_chart(BrepVkAlgArena *arena, const BrepVkSsiSurf *sa,
                                 BrepVkSsiProjScratch *scr) {
  BrepVkAlgPoly2 *a1 = &scr->polys[4];
  BrepVkAlgPoly2 *a2 = &scr->polys[5];
  BrepVkAlgPoly2 *a3 = &scr->polys[6];
  BrepVkAlgPoly2 *w0 = &scr->polys[7];
  u64 rc = brep_vkssi_poly2_zero(a1, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(a2, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(a3, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(w0, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  u64 kind = (u64)sa->kind;
  i64 r1 = sa->r1;
  i64 r2 = sa->r2;
  if (kind == BREP_VKSSI_SURF_PLANE) {
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &a1->c[1]); if (rc != BREP_OK) return rc;
    a1->len_u = 2ULL; a1->len_v = 1ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &a2->c[13]); if (rc != BREP_OK) return rc;
    a2->len_u = 1ULL; a2->len_v = 2ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[0]); if (rc != BREP_OK) return rc;
    w0->len_u = 1ULL; w0->len_v = 1ULL;
    return BREP_OK;
  }
  if (kind == BREP_VKSSI_SURF_CYLINDER) {
    rc = brep_vkssi_bi_from_i64(arena, r1, &a1->c[0]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, -r1, &a1->c[2]); if (rc != BREP_OK) return rc;
    a1->len_u = 3ULL; a1->len_v = 1ULL;
    rc = brep_vkssi_bi_from_i64(arena, 2LL * r1, &a2->c[1]); if (rc != BREP_OK) return rc;
    a2->len_u = 2ULL; a2->len_v = 1ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &a3->c[13]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &a3->c[15]); if (rc != BREP_OK) return rc;
    a3->len_u = 3ULL; a3->len_v = 2ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[0]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[2]); if (rc != BREP_OK) return rc;
    w0->len_u = 3ULL; w0->len_v = 1ULL;
    return BREP_OK;
  }
  if (kind == BREP_VKSSI_SURF_CONE) {
    rc = brep_vkssi_bi_from_i64(arena, r1, &a1->c[13]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, -r1, &a1->c[15]); if (rc != BREP_OK) return rc;
    a1->len_u = 3ULL; a1->len_v = 2ULL;
    rc = brep_vkssi_bi_from_i64(arena, 2LL * r1, &a2->c[14]); if (rc != BREP_OK) return rc;
    a2->len_u = 2ULL; a2->len_v = 2ULL;
    rc = brep_vkssi_bi_from_i64(arena, r2, &a3->c[13]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, r2, &a3->c[15]); if (rc != BREP_OK) return rc;
    a3->len_u = 3ULL; a3->len_v = 2ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[0]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[2]); if (rc != BREP_OK) return rc;
    w0->len_u = 3ULL; w0->len_v = 1ULL;
    return BREP_OK;
  }
  if (kind == BREP_VKSSI_SURF_SPHERE) {
    rc = brep_vkssi_bi_from_i64(arena, 2LL * r1, &a1->c[1]); if (rc != BREP_OK) return rc;
    a1->len_u = 2ULL; a1->len_v = 1ULL;
    rc = brep_vkssi_bi_from_i64(arena, 2LL * r1, &a2->c[13]); if (rc != BREP_OK) return rc;
    a2->len_u = 1ULL; a2->len_v = 2ULL;
    rc = brep_vkssi_bi_from_i64(arena, r1, &a3->c[0]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, -r1, &a3->c[2]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, -r1, &a3->c[26]); if (rc != BREP_OK) return rc;
    a3->len_u = 3ULL; a3->len_v = 3ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[0]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[2]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[26]); if (rc != BREP_OK) return rc;
    w0->len_u = 3ULL; w0->len_v = 3ULL;
    return BREP_OK;
  }
  i64 rp = r1 + r2;
  i64 rm = r1 - r2;
  rc = brep_vkssi_bi_from_i64(arena, rp, &a1->c[0]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, -rp, &a1->c[2]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, rm, &a1->c[26]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, -rm, &a1->c[28]); if (rc != BREP_OK) return rc;
  a1->len_u = 3ULL; a1->len_v = 3ULL;
  rc = brep_vkssi_bi_from_i64(arena, 2LL * rp, &a2->c[1]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, 2LL * rm, &a2->c[27]); if (rc != BREP_OK) return rc;
  a2->len_u = 2ULL; a2->len_v = 3ULL;
  rc = brep_vkssi_bi_from_i64(arena, 2LL * r2, &a3->c[13]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, 2LL * r2, &a3->c[15]); if (rc != BREP_OK) return rc;
  a3->len_u = 3ULL; a3->len_v = 2ULL;
  rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[0]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[2]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[26]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, 1LL, &w0->c[28]); if (rc != BREP_OK) return rc;
  w0->len_u = 3ULL; w0->len_v = 3ULL;
  return BREP_OK;
}

/* 10b. Transform local chart polynomials to global homogeneous (X, Y, Z, W) = scr->polys[0..3]. */
u64 brep_vkssi_build_chart_polys(BrepVkAlgArena *arena, const BrepVkSsiSurf *sa,
                                 BrepVkSsiProjScratch *scr) {
  u64 rc = brep_vkssi_build_local_chart(arena, sa, scr);
  if (rc != BREP_OK) return rc;
  BrepVkAlgPoly2 *pX = &scr->polys[0];
  BrepVkAlgPoly2 *pY = &scr->polys[1];
  BrepVkAlgPoly2 *pZ = &scr->polys[2];
  BrepVkAlgPoly2 *pW = &scr->polys[3];
  BrepVkAlgPoly2 *a1 = &scr->polys[4];
  BrepVkAlgPoly2 *a2 = &scr->polys[5];
  BrepVkAlgPoly2 *a3 = &scr->polys[6];
  BrepVkAlgPoly2 *w0 = &scr->polys[7];
  rc = brep_vkssi_poly2_zero(pX, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(pY, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(pZ, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(pW, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  i64 sc = (i64)sa->frame_scale;
  rc = brep_vkssi_poly2_add_scale(arena, pW, w0, sc, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pX, pW, sa->cx, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pX, a1, sa->ux, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pX, a2, sa->vx, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pX, a3, sa->wx, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pY, pW, sa->cy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pY, a1, sa->uy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pY, a2, sa->vy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pY, a3, sa->wy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pZ, pW, sa->cz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pZ, a1, sa->uz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pZ, a2, sa->vz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, pZ, a3, sa->wz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(pX); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(pY); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(pZ); if (rc != BREP_OK) return rc;
  return brep_vkssi_poly2_trim(pW);
}

/* 11a. Compute shifted local frame polynomials (L1, L2, L3) = scr->polys[7..9] relative to sb. */
u64 brep_vkssi_eval_local_lin(BrepVkAlgArena *arena, const BrepVkSsiSurf *sb,
                              BrepVkSsiProjScratch *scr) {
  BrepVkAlgPoly2 *pX = &scr->polys[0];
  BrepVkAlgPoly2 *pY = &scr->polys[1];
  BrepVkAlgPoly2 *pZ = &scr->polys[2];
  BrepVkAlgPoly2 *pW = &scr->polys[3];
  BrepVkAlgPoly2 *dx = &scr->polys[4];
  BrepVkAlgPoly2 *dy = &scr->polys[5];
  BrepVkAlgPoly2 *dz = &scr->polys[6];
  BrepVkAlgPoly2 *L1 = &scr->polys[7];
  BrepVkAlgPoly2 *L2 = &scr->polys[8];
  BrepVkAlgPoly2 *L3 = &scr->polys[9];
  u64 rc = brep_vkssi_poly2_zero(dx, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(dy, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(dz, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(L1, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(L2, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(L3, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, dx, pX, 1LL, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, dx, pW, sb->cx, 1ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, dy, pY, 1LL, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, dy, pW, sb->cy, 1ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, dz, pZ, 1LL, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, dz, pW, sb->cz, 1ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L1, dx, sb->ux, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L1, dy, sb->uy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L1, dz, sb->uz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L2, dx, sb->vx, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L2, dy, sb->vy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L2, dz, sb->vz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L3, dx, sb->wx, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L3, dy, sb->wy, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, L3, dz, sb->wz, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(L1); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(L2); if (rc != BREP_OK) return rc;
  return brep_vkssi_poly2_trim(L3);
}

/* 11b. Evaluate cleared implicit equation F_sb(X/W, Y/W, Z/W) * s_b^d * W^d into out_poly. */
u64 brep_vkssi_eval_implicit_poly(BrepVkAlgArena *arena, const BrepVkSsiSurf *sb,
                                  BrepVkSsiProjScratch *scr, BrepVkAlgPoly2 *out_poly) {
  u64 rc = brep_vkssi_eval_local_lin(arena, sb, scr);
  if (rc != BREP_OK) return rc;
  BrepVkAlgPoly2 *pW = &scr->polys[3];
  BrepVkAlgPoly2 *dx = &scr->polys[4];
  BrepVkAlgPoly2 *dy = &scr->polys[5];
  BrepVkAlgPoly2 *dz = &scr->polys[6];
  BrepVkAlgPoly2 *L1 = &scr->polys[7];
  BrepVkAlgPoly2 *L2 = &scr->polys[8];
  BrepVkAlgPoly2 *L3 = &scr->polys[9];
  BrepVkAlgPoly2 *tA = &scr->polys[10];
  BrepVkAlgPoly2 *tB = &scr->polys[11];
  rc = brep_vkssi_poly2_zero(out_poly, out_poly->stride_u); if (rc != BREP_OK) return rc;
  u64 kind = (u64)sb->kind;
  if (kind == BREP_VKSSI_SURF_PLANE) {
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, L3, 1LL, 0ULL);
    if (rc != BREP_OK) return rc;
    return brep_vkssi_poly2_trim(out_poly);
  }
  rc = brep_vkssi_poly2_mul(arena, L1, L1, dx); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_mul(arena, L2, L2, dy); if (rc != BREP_OK) return rc;
  i64 sc = (i64)sb->frame_scale;
  i64 s2 = sc * sc;
  i64 r1_2 = sb->r1 * sb->r1;
  i64 r2_2 = sb->r2 * sb->r2;
  if (kind == BREP_VKSSI_SURF_CYLINDER) {
    rc = brep_vkssi_poly2_mul(arena, pW, pW, dz); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_zero(tA, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, tA, dz, s2, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dx, 1LL, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dy, 1LL, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, tA, r1_2, 1ULL); if (rc != BREP_OK) return rc;
    return brep_vkssi_poly2_trim(out_poly);
  }
  if (kind == BREP_VKSSI_SURF_CONE) {
    rc = brep_vkssi_poly2_mul(arena, L3, L3, dz); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dx, r2_2, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dy, r2_2, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dz, r1_2, 1ULL); if (rc != BREP_OK) return rc;
    return brep_vkssi_poly2_trim(out_poly);
  }
  if (kind == BREP_VKSSI_SURF_SPHERE) {
    rc = brep_vkssi_poly2_mul(arena, L3, L3, dz); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_mul(arena, pW, pW, tB); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_zero(tA, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, tA, tB, s2, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dx, 1LL, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dy, 1LL, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, dz, 1LL, 0ULL); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_poly2_add_scale(arena, out_poly, tA, r1_2, 1ULL); if (rc != BREP_OK) return rc;
    return brep_vkssi_poly2_trim(out_poly);
  }
  rc = brep_vkssi_poly2_add_scale(arena, dx, dy, 1LL, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(dx); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_mul(arena, L3, L3, dy); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_mul(arena, pW, pW, dz); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(tA, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, tA, dz, s2, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_zero(tB, BREP_VKALG_MAX_BIV_LEN); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, tB, dx, 1LL, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, tB, dy, 1LL, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, tB, tA, r1_2 - r2_2, 0ULL); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_trim(tB); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_mul(arena, tB, tB, out_poly); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_mul(arena, tA, dx, dy); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_poly2_add_scale(arena, out_poly, dy, 4LL * r1_2, 1ULL);
  if (rc != BREP_OK) return rc;
  return brep_vkssi_poly2_trim(out_poly);
}

/* 12. [EXPORT] Exact Analytic SSI Implicit UV Curve Projection Producer for all 25 pairs. */
u64 brep_vkssi_project_pair_to_chart(BrepVkAlgArena *arena, const BrepVkSsiSurf *sa,
                                     const BrepVkSsiSurf *sb, BrepVkAlgPoly2 *out_poly,
                                     BrepVkSsiProjResult *out_info, BrepVkSsiProjScratch *scr) {
  if ((u64)arena == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)sa == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)sb == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out_poly == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out_info == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)arena->limbs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)arena->tmp == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out_poly->c == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->nums == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->polys == 0ULL) return BREP_ERR_DEGENERATE;
  if (out_poly->stride_u != BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CAPACITY;
  if (scr->nums_cap < BREP_VKSSI_SCR_NUMS_MIN) return BREP_ERR_CAPACITY;
  if (scr->polys_cap < BREP_VKSSI_SCR_POLYS_MIN) return BREP_ERR_CAPACITY;
  if (brep_vkssi_check_surf(sa) != BREP_OK) return BREP_ERR_DEGENERATE;
  if (brep_vkssi_check_surf(sb) != BREP_OK) return BREP_ERR_DEGENERATE;
  u64 k = 0ULL;
  while (k < BREP_VKSSI_SCR_POLYS_MIN) {
    scr->polys[k].c = &scr->nums[k * 169ULL];
    scr->polys[k].len_u = 0ULL;
    scr->polys[k].len_v = 0ULL;
    scr->polys[k].stride_u = BREP_VKALG_MAX_BIV_LEN;
    k = k + 1ULL;
  }
  u64 rc = brep_vkssi_build_chart_polys(arena, sa, scr);
  if (rc != BREP_OK) return rc;
  rc = brep_vkssi_eval_implicit_poly(arena, sb, scr, out_poly);
  if (rc != BREP_OK) return rc;
  u64 lu = out_poly->len_u;
  u64 lv = out_poly->len_v;
  if (lu == 0ULL || lv == 0ULL) {
    out_info->curve_class = BREP_VKSSI_CLASS_COINCIDENT;
    out_info->deg_u = 0ULL;
    out_info->deg_v = 0ULL;
    out_info->flags = 0ULL;
    return BREP_OK;
  }
  u64 du = lu - 1ULL;
  u64 dv = lv - 1ULL;
  u64 bideg = (du >= dv) ? du : dv;
  out_info->deg_u = du;
  out_info->deg_v = dv;
  if (bideg == 0ULL) {
    out_info->curve_class = BREP_VKSSI_CLASS_EMPTY;
    out_info->flags = 0ULL;
  } else if (bideg <= 2ULL) {
    out_info->curve_class = BREP_VKSSI_CLASS_CONIC;
    out_info->flags = (bideg >= 2ULL) ? 3ULL : 2ULL;
  } else if (bideg <= 4ULL) {
    out_info->curve_class = BREP_VKSSI_CLASS_QUARTIC;
    out_info->flags = 3ULL;
  } else {
    out_info->curve_class = BREP_VKSSI_CLASS_HIGHER_ALG;
    out_info->flags = 3ULL;
  }
  return BREP_OK;
}

/* 13. Exact homogeneous bivariate derivative evaluator S * d^(ou+ov)F/du^ou dv^ov(u_n/u_d, v_n/v_d)
 * with common scale S = u_d^du * v_d^dv > 0 (uses arena->tmp[6..15]). */
u64 brep_vkssi_eval_deriv_hom(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                              const BrepVkSsiPt2Rat *pt, u64 ord_u, u64 ord_v,
                              BrepVkAlgNum *out) {
  out->off = 0ULL; out->len = 0ULL; out->neg = 0ULL; out->pad = 0ULL;
  if (f->len_u <= ord_u || f->len_v <= ord_v) return BREP_OK;
  BrepVkAlgNum *t = arena->tmp;
  u64 rc = brep_vkssi_bi_from_i64(arena, pt->u_num, &t[6]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, (i64)pt->u_den, &t[7]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, pt->v_num, &t[8]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_from_i64(arena, (i64)pt->v_den, &t[9]); if (rc != BREP_OK) return rc;
  t[12].off = 0ULL; t[12].len = 0ULL; t[12].neg = 0ULL; t[12].pad = 0ULL;
  rc = brep_vkssi_bi_from_i64(arena, 1LL, &t[13]); if (rc != BREP_OK) return rc;
  u64 su = f->stride_u;
  u64 j = f->len_v;
  while (j > ord_v) {
    j = j - 1ULL;
    u64 fj = 1ULL;
    if (ord_v == 1ULL) fj = j;
    if (ord_v == 2ULL) fj = j * (j - 1ULL);
    t[10].off = 0ULL; t[10].len = 0ULL; t[10].neg = 0ULL; t[10].pad = 0ULL;
    rc = brep_vkssi_bi_from_i64(arena, 1LL, &t[11]); if (rc != BREP_OK) return rc;
    u64 i = f->len_u;
    while (i > ord_u) {
      i = i - 1ULL;
      rc = brep_vkssi_bi_mul(arena, &t[10], &t[6], &t[10]); if (rc != BREP_OK) return rc;
      if (f->c[j * su + i].len > 0ULL) {
        u64 fi = 1ULL;
        if (ord_u == 1ULL) fi = i;
        if (ord_u == 2ULL) fi = i * (i - 1ULL);
        rc = brep_vkssi_bi_from_i64(arena, (i64)(fi * fj), &t[15]); if (rc != BREP_OK) return rc;
        rc = brep_vkssi_bi_mul(arena, &f->c[j * su + i], &t[15], &t[14]);
        if (rc != BREP_OK) return rc;
        rc = brep_vkssi_bi_mul(arena, &t[14], &t[11], &t[14]); if (rc != BREP_OK) return rc;
        rc = brep_vkssi_bi_add_sub(arena, &t[10], &t[14], 0ULL, &t[10]);
        if (rc != BREP_OK) return rc;
      }
      rc = brep_vkssi_bi_mul(arena, &t[11], &t[7], &t[11]); if (rc != BREP_OK) return rc;
    }
    rc = brep_vkssi_bi_mul(arena, &t[12], &t[8], &t[12]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_mul(arena, &t[10], &t[13], &t[14]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_add_sub(arena, &t[12], &t[14], 0ULL, &t[12]); if (rc != BREP_OK) return rc;
    rc = brep_vkssi_bi_mul(arena, &t[13], &t[9], &t[13]); if (rc != BREP_OK) return rc;
  }
  u64 ku = 0ULL;
  while (ku < ord_u) {
    rc = brep_vkssi_bi_mul(arena, &t[12], &t[7], &t[12]); if (rc != BREP_OK) return rc;
    ku = ku + 1ULL;
  }
  u64 kv = 0ULL;
  while (kv < ord_v) {
    rc = brep_vkssi_bi_mul(arena, &t[12], &t[9], &t[12]); if (rc != BREP_OK) return rc;
    kv = kv + 1ULL;
  }
  out->off = t[12].off; out->len = t[12].len; out->neg = t[12].neg; out->pad = 0ULL;
  return BREP_OK;
}

/* 14. [EXPORT] Exact bivariate derivative, monotonicity, tangent & 2nd-order curvature-jet eval. */
u64 brep_vkssi_eval_poly2_jet(BrepVkAlgArena *arena, const BrepVkAlgPoly2 *f,
                              const BrepVkSsiPt2Rat *pt, BrepVkSsiJetOut *out_jet) {
  if ((u64)arena == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)f == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)pt == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out_jet == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)arena->limbs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)arena->tmp == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)f->c == 0ULL) return BREP_ERR_DEGENERATE;
  if (f->len_u > BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CERT_FAIL;
  if (f->len_v > BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CERT_FAIL;
  if (f->stride_u > BREP_VKALG_MAX_BIV_LEN) return BREP_ERR_CERT_FAIL;
  if (f->len_u > f->stride_u) return BREP_ERR_CERT_FAIL;
  if (pt->u_den == 0ULL) return BREP_ERR_DEGENERATE;
  if (pt->v_den == 0ULL) return BREP_ERR_DEGENERATE;
  if (pt->u_den > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
  if (pt->v_den > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
  if (((u64)pt->u_num + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)pt->v_num + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  BrepVkAlgNum *t = arena->tmp;
  u64 rc = brep_vkssi_eval_deriv_hom(arena, f, pt, 0ULL, 0ULL, &t[0]);
  if (rc != BREP_OK) return rc;
  rc = brep_vkssi_eval_deriv_hom(arena, f, pt, 1ULL, 0ULL, &t[1]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_eval_deriv_hom(arena, f, pt, 0ULL, 1ULL, &t[2]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_eval_deriv_hom(arena, f, pt, 2ULL, 0ULL, &t[3]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_eval_deriv_hom(arena, f, pt, 1ULL, 1ULL, &t[4]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_eval_deriv_hom(arena, f, pt, 0ULL, 2ULL, &t[5]); if (rc != BREP_OK) return rc;
  i64 fs = (t[0].len == 0ULL) ? 0LL : ((t[0].neg == 1ULL) ? -1LL : 1LL);
  i64 fus = (t[1].len == 0ULL) ? 0LL : ((t[1].neg == 1ULL) ? -1LL : 1LL);
  i64 fvs = (t[2].len == 0ULL) ? 0LL : ((t[2].neg == 1ULL) ? -1LL : 1LL);
  i64 mono = -(fus * fvs);
  /* Curvature numerator N_k = -(Fuu*Fv^2 - 2*Fuv*Fu*Fv + Fvv*Fu^2). */
  rc = brep_vkssi_bi_mul(arena, &t[2], &t[2], &t[6]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_mul(arena, &t[3], &t[6], &t[7]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_mul(arena, &t[1], &t[2], &t[6]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_mul(arena, &t[4], &t[6], &t[8]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_add_sub(arena, &t[8], &t[8], 0ULL, &t[8]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_add_sub(arena, &t[7], &t[8], 1ULL, &t[7]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_mul(arena, &t[1], &t[1], &t[6]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_mul(arena, &t[5], &t[6], &t[8]); if (rc != BREP_OK) return rc;
  rc = brep_vkssi_bi_add_sub(arena, &t[7], &t[8], 0ULL, &t[7]); if (rc != BREP_OK) return rc;
  i64 nks = (t[7].len == 0ULL) ? 0LL : ((t[7].neg == 1ULL) ? 1LL : -1LL);
  i64 csgn = nks * fvs;
  i64 tx = 0LL;
  i64 ty = 0LL;
  u64 flags = (fs == 0LL) ? BREP_VKSSI_JET_ON_CURVE : 0ULL;
  if (fvs != 0LL) {
    flags = flags | BREP_VKSSI_JET_REGULAR_V;
    u64 lx = t[2].len;
    u64 ly = t[1].len;
    u64 vx = 1ULL;
    u64 vy = 0ULL;
    if (ly != 0ULL) {
      u64 *lim = arena->limbs;
      u64 ox = t[2].off;
      u64 oy = t[1].off;
      u64 k0 = 0ULL;
      while (k0 < lx && k0 < ly && lim[ox + k0] == 0ULL && lim[oy + k0] == 0ULL) {
        k0 = k0 + 1ULL;
      }
      u64 rx = lx - k0;
      u64 ry = ly - k0;
      if ((rx - 1ULL) > 1ULL) return BREP_ERR_CERT_FAIL;
      if ((ry - 1ULL) > 1ULL) return BREP_ERR_CERT_FAIL;
      u64 bx = ox + k0;
      u64 by_i = oy + k0;
      u64 hx = (rx == 2ULL) ? lim[bx + 1ULL] : 0ULL;
      u64 hy = (ry == 2ULL) ? lim[by_i + 1ULL] : 0ULL;
      vx = (hx << 32ULL) | lim[bx];
      vy = (hy << 32ULL) | lim[by_i];
      if (vx == 0ULL) return BREP_ERR_CERT_FAIL;
      if (vy == 0ULL) return BREP_ERR_CERT_FAIL;
      u64 ga = vx;
      u64 gb = vy;
      while (gb != 0ULL) {
        u64 gq = ga / gb;
        u64 gr = ga - gq * gb;
        ga = gb;
        gb = gr;
      }
      vx = vx / ga;
      vy = vy / ga;
      if (vx > BREP_VKSSI_MAX_TAN) return BREP_ERR_CERT_FAIL;
      if (vy > BREP_VKSSI_MAX_TAN) return BREP_ERR_CERT_FAIL;
    }
    tx = (i64)vx;
    ty = (mono < 0LL) ? -(i64)vy : ((mono > 0LL) ? (i64)vy : 0LL);
  }
  out_jet->f_sgn = fs;
  out_jet->fu_sgn = fus;
  out_jet->fv_sgn = fvs;
  out_jet->mono_sgn = mono;
  out_jet->tan_x = tx;
  out_jet->tan_y = ty;
  out_jet->curv_sgn = csgn;
  out_jet->flags = flags;
  return BREP_OK;
}

/* ============================================================================
 * Layer 3: Critical-Slab Smooth Monotone UV Arc Decomposition (2 fns)
 * ============================================================================ */

/* 15. Exact overflow-free rational strict comparison n1/d1 < n2/d2 (|n|, d <= 2^20). */
u64 brep_vkssi_rat_lt_i64(i64 n1, u64 d1, i64 n2, u64 d2) {
  i64 lhs = n1 * (i64)d2;
  i64 rhs = n2 * (i64)d1;
  return (lhs < rhs) ? 1ULL : 0ULL;
}

/* 16a. Validate one fiber branch sample and emit its monotone BrepVkSsiArc. */
u64 brep_vkssi_emit_one_arc(const BrepVkSsiBranchSample *cur, const BrepVkSsiBranchSample *prev,
                            u64 s, u64 b, u64 nv, BrepVkSsiArc *out_arc) {
  u64 vlo = cur->v_lo_id;
  u64 vhi = cur->v_hi_id;
  if (cur->slab_id != s) return BREP_ERR_DEGENERATE;
  if (cur->branch_rank != b) return BREP_ERR_DEGENERATE;
  if (vlo >= nv) return BREP_ERR_DEGENERATE;
  if (vhi >= nv) return BREP_ERR_DEGENERATE;
  if (vlo == vhi) return BREP_ERR_DEGENERATE;
  i64 vm_n = cur->v_mid_num;
  u64 vm_d = cur->v_mid_den;
  if (vm_d == 0ULL) return BREP_ERR_DEGENERATE;
  if (vm_d > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
  if (((u64)vm_n + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (b > 0ULL) {
    if (brep_vkssi_rat_lt_i64(prev->v_mid_num, prev->v_mid_den, vm_n, vm_d) != 1ULL) {
      return BREP_ERR_DEGENERATE;
    }
  }
  i64 dfu = cur->df_du;
  i64 dfv = cur->df_dv;
  if (dfv == 0LL) return BREP_ERR_DEGENERATE;
  if (((u64)dfu + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)dfv + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  i64 tlx = cur->tan_lo_x; i64 tly = cur->tan_lo_y; i64 clo = cur->curv_lo;
  i64 thx = cur->tan_hi_x; i64 thy = cur->tan_hi_y; i64 chi = cur->curv_hi;
  if (((u64)tlx + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)tly + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)clo + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)tlx | (u64)tly) == 0ULL) return BREP_ERR_DEGENERATE;
  if (((u64)thx + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)thy + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)chi + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)thx | (u64)thy) == 0ULL) return BREP_ERR_DEGENERATE;
  i64 su = (dfu < 0LL) ? -1LL : ((dfu > 0LL) ? 1LL : 0LL);
  i64 sv = (dfv < 0LL) ? -1LL : 1LL;
  out_arc->curve_id = cur->curve_id;
  out_arc->u_lo_idx = s;
  out_arc->u_hi_idx = s + 1ULL;
  out_arc->branch_rank = b;
  out_arc->v_lo_id = vlo;
  out_arc->v_hi_id = vhi;
  out_arc->orient = -(su * sv);
  out_arc->tan_x = tlx;
  out_arc->tan_y = tly;
  out_arc->curv_k = clo;
  out_arc->tan_hi_x = thx;
  out_arc->tan_hi_y = thy;
  out_arc->curv_hi_k = chi;
  out_arc->v_mid_num = vm_n;
  out_arc->v_mid_den = vm_d;
  out_arc->flags = cur->flags | BREP_VKSSI_ARC_ACTIVE;
  return BREP_OK;
}

/* 16b. [EXPORT] Decompose certified critical-free slabs into ordered monotone VkSsiArcs. */
u64 brep_vkssi_decompose_monotone_arcs(const BrepVkSsiDecompIn *inp, BrepVkSsiArc *out_arcs,
                                       u64 arcs_cap, u64 *out_n_arcs) {
  if ((u64)inp == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out_arcs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out_n_arcs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)inp->events == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)inp->slabs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)inp->samples == 0ULL) return BREP_ERR_DEGENERATE;
  u64 nev = inp->n_events;
  u64 nsl = inp->n_slabs;
  u64 nsa = inp->n_samples;
  u64 nv = inp->n_verts;
  if (nev < 2ULL) return BREP_ERR_DEGENERATE;
  if (nev > BREP_VKSSI_MAX_EVENTS) return BREP_ERR_DEGENERATE;
  if (nsl != nev - 1ULL) return BREP_ERR_DEGENERATE;
  if (nv < 2ULL) return BREP_ERR_DEGENERATE;
  if (nv > BREP_VKSSI_MAX_VERTS) return BREP_ERR_DEGENERATE;
  if (nsa > BREP_VKSSI_MAX_ARCS) return BREP_ERR_DEGENERATE;
  if (nsa > arcs_cap) return BREP_ERR_CAPACITY;
  const BrepVkSsiCritEvent *evs = inp->events;
  u64 e = 0ULL;
  while (e < nev) {
    if (evs[e].event_idx != e) return BREP_ERR_DEGENERATE;
    if (evs[e].u_den == 0ULL) return BREP_ERR_DEGENERATE;
    if (evs[e].u_den > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
    if (((u64)evs[e].u_num + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) {
      return BREP_ERR_DEGENERATE;
    }
    if (e > 0ULL) {
      if (brep_vkssi_rat_lt_i64(evs[e - 1ULL].u_num, evs[e - 1ULL].u_den,
                                evs[e].u_num, evs[e].u_den) != 1ULL) {
        return BREP_ERR_DEGENERATE;
      }
    }
    e = e + 1ULL;
  }
  const BrepVkSsiCritSlab *sls = inp->slabs;
  const BrepVkSsiBranchSample *smp = inp->samples;
  u64 pos = 0ULL;
  u64 s = 0ULL;
  while (s < nsl) {
    if (sls[s].slab_id != s) return BREP_ERR_DEGENERATE;
    if (sls[s].u_lo_idx != s) return BREP_ERR_DEGENERATE;
    if (sls[s].u_hi_idx != s + 1ULL) return BREP_ERR_DEGENERATE;
    i64 lcs = sls[s].lc_v_sgn;
    i64 dcs = sls[s].disc_v_sgn;
    if (lcs != 1LL && lcs != -1LL) return BREP_ERR_DEGENERATE;
    if (dcs != 1LL && dcs != -1LL) return BREP_ERR_DEGENERATE;
    u64 cnt = sls[s].branch_cnt;
    if (sls[s].branch_first != pos) return BREP_ERR_DEGENERATE;
    if (cnt > nsa - pos) return BREP_ERR_DEGENERATE;
    u64 b = 0ULL;
    while (b < cnt) {
      u64 idx = pos + b;
      const BrepVkSsiBranchSample *prev = (b > 0ULL) ? &smp[idx - 1ULL] : &smp[idx];
      u64 rc = brep_vkssi_emit_one_arc(&smp[idx], prev, s, b, nv, &out_arcs[idx]);
      if (rc != BREP_OK) return rc;
      b = b + 1ULL;
    }
    pos = pos + cnt;
    s = s + 1ULL;
  }
  if (pos != nsa) return BREP_ERR_DEGENERATE;
  *out_n_arcs = pos;
  return BREP_OK;
}

/* ============================================================================
 * Layer 4: Exact 2D Algebraic DCEL Arrangement Producer (8 fns)
 * Emits NativeBRepDcel2D ABI directly (0 floats, 0 atan2, 0 double shoelace!).
 * ============================================================================ */

/* 17. [EXPORT] Exact overflow-free CCW cyclic angular + curvature-jet comparator. */
u64 brep_vkssi_angle_lt(i64 tx1, i64 ty1, i64 k1, i64 tx2, i64 ty2, i64 k2) {
  u64 h1 = (ty1 > 0LL || (ty1 == 0LL && tx1 > 0LL)) ? 0ULL : 1ULL;
  u64 h2 = (ty2 > 0LL || (ty2 == 0LL && tx2 > 0LL)) ? 0ULL : 1ULL;
  if (h1 < h2) return 1ULL;
  if (h1 > h2) return 0ULL;
  i64 cr = tx1 * ty2 - ty1 * tx2;
  if (cr > 0LL) return 1ULL;
  if (cr < 0LL) return 0ULL;
  return (k1 < k2) ? 1ULL : 0ULL;
}

/* 18. [EXPORT] Exact [-pi/2, +pi/2] right-half-plane comparator for leftmost-vertex CCW/CW test. */
u64 brep_vkssi_right_angle_lt(i64 tx1, i64 ty1, i64 k1, i64 tx2, i64 ty2, i64 k2) {
  u64 r1 = (tx1 == 0LL && ty1 < 0LL) ? 0ULL : ((tx1 > 0LL) ? 1ULL : 2ULL);
  u64 r2 = (tx2 == 0LL && ty2 < 0LL) ? 0ULL : ((tx2 > 0LL) ? 1ULL : 2ULL);
  if (r1 < r2) return 1ULL;
  if (r1 > r2) return 0ULL;
  i64 cr = tx1 * ty2 - ty1 * tx2;
  if (cr > 0LL) return 1ULL;
  if (cr < 0LL) return 0ULL;
  return (k1 < k2) ? 1ULL : 0ULL;
}

/* 19. Iterative bounded union-find root lookup (zero recursion). */
u64 brep_vkssi_uf_find(u64 *parent, u64 x, u64 n_verts) {
  if (x >= n_verts) return 0ULL;
  u64 cur = x;
  u64 step = 0ULL;
  while (step < n_verts && parent[cur] != cur) {
    u64 p = parent[cur];
    if (p >= n_verts) return cur;
    cur = p;
    step = step + 1ULL;
  }
  return cur;
}

/* 20a. Validate verts/arcs, emit twins into hes[], accumulate vert_deg[] & union-find. */
u64 brep_vkssi_dcel_init_twins(const BrepVkSsiVert2 *verts, u64 n_verts,
                               const BrepVkSsiArc *arcs, u64 n_arcs,
                               BrepVkSsiArrangeOut *out, BrepVkSsiArrangeScr *scr) {
  u64 v = 0ULL;
  while (v < n_verts) {
    if (verts[v].vert_id != v) return BREP_ERR_DEGENERATE;
    if (verts[v].u_den == 0ULL) return BREP_ERR_DEGENERATE;
    if (verts[v].u_den > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
    if (verts[v].v_den == 0ULL) return BREP_ERR_DEGENERATE;
    if (verts[v].v_den > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
    if (((u64)verts[v].u_num + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) {
      return BREP_ERR_DEGENERATE;
    }
    if (((u64)verts[v].v_num + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) {
      return BREP_ERR_DEGENERATE;
    }
    scr->vert_deg[v] = 0ULL;
    scr->uf_parent[v] = v;
    scr->comp_map[v] = n_verts;
    v = v + 1ULL;
  }
  BrepDcel2DHe *hes = out->hes;
  u64 a = 0ULL;
  while (a < n_arcs) {
    u64 vlo = arcs[a].v_lo_id;
    u64 vhi = arcs[a].v_hi_id;
    if (vlo >= n_verts) return BREP_ERR_DEGENERATE;
    if (vhi >= n_verts) return BREP_ERR_DEGENERATE;
    if (vlo == vhi) return BREP_ERR_DEGENERATE;
    if (arcs[a].u_lo_idx > arcs[a].u_hi_idx) return BREP_ERR_DEGENERATE;
    if (verts[vlo].u_event_idx != arcs[a].u_lo_idx) return BREP_ERR_DEGENERATE;
    if (verts[vhi].u_event_idx != arcs[a].u_hi_idx) return BREP_ERR_DEGENERATE;
    if (arcs[a].u_lo_idx < arcs[a].u_hi_idx) {
      if (brep_vkssi_rat_lt_i64(verts[vlo].u_num, verts[vlo].u_den,
                                verts[vhi].u_num, verts[vhi].u_den) != 1ULL) {
        return BREP_ERR_DEGENERATE;
      }
      /* orient == 0 allows multi-slab straight horizontal arcs; others span 1 slab. */
      if (arcs[a].orient != 0LL && arcs[a].u_hi_idx != arcs[a].u_lo_idx + 1ULL) {
        return BREP_ERR_DEGENERATE;
      }
      if (arcs[a].v_mid_den == 0ULL) return BREP_ERR_DEGENERATE;
      if (arcs[a].v_mid_den > BREP_VKSSI_MAX_COORD) return BREP_ERR_DEGENERATE;
      if (((u64)arcs[a].v_mid_num + BREP_VKSSI_MAX_COORD) > BREP_VKSSI_COORD_SPAN) {
        return BREP_ERR_DEGENERATE;
      }
    } else {
      i64 lu = verts[vlo].u_num * (i64)verts[vhi].u_den;
      i64 ru = verts[vhi].u_num * (i64)verts[vlo].u_den;
      if (lu != ru) return BREP_ERR_DEGENERATE;
      i64 lv = verts[vlo].v_num * (i64)verts[vhi].v_den;
      i64 rv = verts[vhi].v_num * (i64)verts[vlo].v_den;
      if (lv == rv) return BREP_ERR_DEGENERATE;
    }
    i64 tlx = arcs[a].tan_x; i64 tly = arcs[a].tan_y; i64 clo = arcs[a].curv_k;
    i64 thx = arcs[a].tan_hi_x; i64 thy = arcs[a].tan_hi_y; i64 chi = arcs[a].curv_hi_k;
    if (((u64)tlx + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)tly + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)clo + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)tlx | (u64)tly) == 0ULL) return BREP_ERR_DEGENERATE;
    if (((u64)thx + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)thy + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)chi + BREP_VKSSI_MAX_TAN) > BREP_VKSSI_TAN_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)thx | (u64)thy) == 0ULL) return BREP_ERR_DEGENERATE;
    u64 hf = a * 2ULL;
    u64 hb = hf + 1ULL;
    u32 hfl = BREP_DCEL2D_HE_ACTIVE;
    if ((arcs[a].flags & BREP_VKSSI_ARC_CONIC) != 0ULL) {
      hfl = hfl | BREP_DCEL2D_HE_CONIC;
    }
    hes[hf].v_from = (u32)vlo; hes[hf].v_to = (u32)vhi;
    hes[hf].twin = (u32)hb; hes[hf].next = 0u; hes[hf].prev = 0u;
    hes[hf].face_id = 0u; hes[hf].curve_id = (u32)arcs[a].curve_id; hes[hf].flags = hfl;
    hes[hb].v_from = (u32)vhi; hes[hb].v_to = (u32)vlo;
    hes[hb].twin = (u32)hf; hes[hb].next = 0u; hes[hb].prev = 0u;
    hes[hb].face_id = 0u; hes[hb].curve_id = (u32)arcs[a].curve_id; hes[hb].flags = hfl;
    scr->vert_deg[vlo] = scr->vert_deg[vlo] + 1ULL;
    scr->vert_deg[vhi] = scr->vert_deg[vhi] + 1ULL;
    u64 r1 = brep_vkssi_uf_find(scr->uf_parent, vlo, n_verts);
    u64 r2 = brep_vkssi_uf_find(scr->uf_parent, vhi, n_verts);
    if (r1 != r2) {
      if (r1 < r2) { scr->uf_parent[r2] = r1; } else { scr->uf_parent[r1] = r2; }
    }
    a = a + 1ULL;
  }
  return BREP_OK;
}

/* 20b. Stage 1 of arrange_uv_dcel: build twins, dense components, and contiguous vertex stars. */
u64 brep_vkssi_dcel_build_twins_stars(const BrepVkSsiVert2 *verts, u64 n_verts,
                                      const BrepVkSsiArc *arcs, u64 n_arcs,
                                      BrepVkSsiArrangeOut *out, BrepVkSsiArrangeScr *scr) {
  u64 rc = brep_vkssi_dcel_init_twins(verts, n_verts, arcs, n_arcs, out, scr);
  if (rc != BREP_OK) return rc;
  u64 n_he = n_arcs * 2ULL;
  u64 off = 0ULL;
  u64 n_comp = 0ULL;
  u64 v = 0ULL;
  while (v < n_verts) {
    if (scr->vert_deg[v] == 0ULL) return BREP_ERR_DEGENERATE;
    scr->vert_off[v] = off;
    off = off + scr->vert_deg[v];
    u64 r = brep_vkssi_uf_find(scr->uf_parent, v, n_verts);
    if (scr->comp_map[r] == n_verts) {
      scr->comp_map[r] = n_comp;
      n_comp = n_comp + 1ULL;
    }
    scr->comp_map[v] = scr->comp_map[r];
    v = v + 1ULL;
  }
  if (off != n_he || n_comp == 0ULL) return BREP_ERR_DEGENERATE;
  v = 0ULL;
  while (v < n_verts) {
    scr->uf_parent[v] = scr->vert_off[v];
    v = v + 1ULL;
  }
  BrepDcel2DStarEntry *stars = out->stars;
  u64 a = 0ULL;
  while (a < n_arcs) {
    u64 vlo = arcs[a].v_lo_id;
    u64 vhi = arcs[a].v_hi_id;
    if (vlo >= n_verts || vhi >= n_verts) return BREP_ERR_DEGENERATE;
    u64 pf = scr->uf_parent[vlo];
    if (pf >= n_he) return BREP_ERR_DEGENERATE;
    scr->uf_parent[vlo] = pf + 1ULL;
    stars[pf].vert_id = vlo; stars[pf].he_id = a * 2ULL;
    stars[pf].star_first = scr->vert_off[vlo]; stars[pf].star_deg = scr->vert_deg[vlo];
    stars[pf].tx = arcs[a].tan_x; stars[pf].ty = arcs[a].tan_y;
    stars[pf].kappa = arcs[a].curv_k; stars[pf].pad = 0ULL;
    u64 pb = scr->uf_parent[vhi];
    if (pb >= n_he) return BREP_ERR_DEGENERATE;
    scr->uf_parent[vhi] = pb + 1ULL;
    stars[pb].vert_id = vhi; stars[pb].he_id = a * 2ULL + 1ULL;
    stars[pb].star_first = scr->vert_off[vhi]; stars[pb].star_deg = scr->vert_deg[vhi];
    stars[pb].tx = arcs[a].tan_hi_x; stars[pb].ty = arcs[a].tan_hi_y;
    stars[pb].kappa = arcs[a].curv_hi_k; stars[pb].pad = 0ULL;
    a = a + 1ULL;
  }
  out->eu->n_verts = n_verts;
  out->eu->n_he = n_he;
  out->eu->n_components = n_comp;
  out->eu->pad0 = 0ULL; out->eu->pad1 = 0ULL; out->eu->pad2 = 0ULL;
  return BREP_OK;
}

/* 21. Stage 2 of arrange_uv_dcel: CCW star sort (rejects colliding jets) & next/prev wiring. */
u64 brep_vkssi_dcel_sort_wire_stars(u64 n_verts, u64 n_he, BrepDcel2DHe *hes,
                                    BrepDcel2DStarEntry *stars, const u64 *vert_off,
                                    const u64 *vert_deg) {
  u64 v = 0ULL;
  while (v < n_verts) {
    u64 pos = vert_off[v];
    u64 deg = vert_deg[v];
    if (deg == 0ULL || pos > n_he || deg > n_he - pos) return BREP_ERR_DEGENERATE;
    /* Insertion sort stars[pos .. pos+deg-1] by strict CCW brep_vkssi_angle_lt. */
    u64 i = 1ULL;
    while (i < deg) {
      u64 cur_he = stars[pos + i].he_id;
      i64 cur_tx = stars[pos + i].tx;
      i64 cur_ty = stars[pos + i].ty;
      i64 cur_kp = stars[pos + i].kappa;
      u64 j = i;
      u64 moving = 1ULL;
      while (j > 0ULL && moving == 1ULL) {
        u64 p = pos + j - 1ULL;
        if (brep_vkssi_angle_lt(cur_tx, cur_ty, cur_kp,
                                stars[p].tx, stars[p].ty, stars[p].kappa) == 1ULL) {
          stars[p + 1ULL].he_id = stars[p].he_id;
          stars[p + 1ULL].tx = stars[p].tx;
          stars[p + 1ULL].ty = stars[p].ty;
          stars[p + 1ULL].kappa = stars[p].kappa;
          j = j - 1ULL;
        } else {
          moving = 0ULL;
        }
      }
      stars[pos + j].he_id = cur_he;
      stars[pos + j].tx = cur_tx;
      stars[pos + j].ty = cur_ty;
      stars[pos + j].kappa = cur_kp;
      i = i + 1ULL;
    }
    /* Strict non-collision verification & exact mutual prev/next DCEL wiring. */
    u64 k = 0ULL;
    while (k < deg) {
      u64 idx = pos + k;
      if (k > 0ULL) {
        if (brep_vkssi_angle_lt(stars[idx - 1ULL].tx, stars[idx - 1ULL].ty,
                                stars[idx - 1ULL].kappa,
                                stars[idx].tx, stars[idx].ty, stars[idx].kappa) != 1ULL) {
          return BREP_ERR_DEGENERATE;
        }
      }
      u64 he = stars[idx].he_id;
      u64 nxt_he = (k + 1ULL < deg) ? stars[idx + 1ULL].he_id : stars[pos].he_id;
      if (he >= n_he || nxt_he >= n_he) return BREP_ERR_DEGENERATE;
      u64 tw_nxt = (u64)hes[nxt_he].twin;
      if (tw_nxt >= n_he || tw_nxt == he) return BREP_ERR_DEGENERATE;
      hes[he].prev = (u32)tw_nxt;
      hes[tw_nxt].next = (u32)he;
      k = k + 1ULL;
    }
    v = v + 1ULL;
  }
  return BREP_OK;
}

/* 22a. Exact extreme-vertex CCW/CW orientation check along cycle starting at start. */
u64 brep_vkssi_dcel_cycle_is_ccw(const BrepDcel2DHe *hes, const BrepVkSsiArc *arcs,
                                 u64 start, u64 clen, u64 v_min, u64 n_he) {
  u64 is_ccw = 1ULL;
  u64 cur = start;
  u64 s2 = 0ULL;
  while (s2 < clen) {
    if (cur >= n_he) return 2ULL;
    if ((u64)hes[cur].v_from == v_min) {
      u64 pr = (u64)hes[cur].prev;
      if (pr >= n_he) return 2ULL;
      u64 twp = (u64)hes[pr].twin;
      if (twp >= n_he) return 2ULL;
      u64 a_out = cur >> 1ULL;
      i64 tx_o = ((cur & 1ULL) == 0ULL) ? arcs[a_out].tan_x : arcs[a_out].tan_hi_x;
      i64 ty_o = ((cur & 1ULL) == 0ULL) ? arcs[a_out].tan_y : arcs[a_out].tan_hi_y;
      i64 kp_o = ((cur & 1ULL) == 0ULL) ? arcs[a_out].curv_k : arcs[a_out].curv_hi_k;
      u64 a_in = twp >> 1ULL;
      i64 tx_i = ((twp & 1ULL) == 0ULL) ? arcs[a_in].tan_x : arcs[a_in].tan_hi_x;
      i64 ty_i = ((twp & 1ULL) == 0ULL) ? arcs[a_in].tan_y : arcs[a_in].tan_hi_y;
      i64 kp_i = ((twp & 1ULL) == 0ULL) ? arcs[a_in].curv_k : arcs[a_in].curv_hi_k;
      if (brep_vkssi_right_angle_lt(tx_o, ty_o, kp_o, tx_i, ty_i, kp_i) != 1ULL) {
        is_ccw = 0ULL;
      }
    }
    cur = (u64)hes[cur].next;
    s2 = s2 + 1ULL;
  }
  return is_ccw;
}

/* 22b. Stage 3 of arrange_uv_dcel: canonical ascending rep_he cycle walk & exact CCW/CW test. */
u64 brep_vkssi_dcel_extract_cycles(const BrepVkSsiVert2 *verts, const BrepVkSsiArc *arcs,
                                   u64 n_he, BrepVkSsiArrangeOut *out,
                                   BrepVkSsiArrangeScr *scr, u64 *out_n_ccw) {
  u64 e = 0ULL;
  while (e < n_he) {
    scr->he_cyc[e] = n_he;
    e = e + 1ULL;
  }
  BrepDcel2DHe *hes = out->hes;
  BrepDcel2DCycle *cycles = out->cycles;
  u64 n_verts = out->eu->n_verts;
  u64 n_cyc = 0ULL;
  u64 n_ccw = 0ULL;
  u64 sum_he = 0ULL;
  u64 start = 0ULL;
  while (start < n_he) {
    if (scr->he_cyc[start] == n_he) {
      if (n_cyc >= out->cyc_cap) return BREP_ERR_CAPACITY;
      u64 cur = start;
      u64 clen = 0ULL;
      u64 has_conic = 0ULL;
      u64 v_min = (u64)hes[start].v_from;
      if (v_min >= n_verts) return BREP_ERR_DEGENERATE;
      u64 done = 0ULL;
      while (clen < n_he && done == 0ULL) {
        if (cur >= n_he || scr->he_cyc[cur] != n_he) return BREP_ERR_DEGENERATE;
        scr->he_cyc[cur] = n_cyc;
        if ((hes[cur].flags & BREP_DCEL2D_HE_CONIC) != 0u) has_conic = 1ULL;
        u64 vc = (u64)hes[cur].v_from;
        if (vc >= n_verts) return BREP_ERR_DEGENERATE;
        if (vc != v_min) {
          i64 u_c = verts[vc].u_num; u64 ud_c = verts[vc].u_den;
          i64 u_m = verts[v_min].u_num; u64 ud_m = verts[v_min].u_den;
          if (brep_vkssi_rat_lt_i64(u_c, ud_c, u_m, ud_m) == 1ULL) {
            v_min = vc;
          } else if (u_c * (i64)ud_m == u_m * (i64)ud_c &&
                     brep_vkssi_rat_lt_i64(verts[vc].v_num, verts[vc].v_den,
                                           verts[v_min].v_num, verts[v_min].v_den) == 1ULL) {
            v_min = vc;
          }
        }
        cur = (u64)hes[cur].next;
        clen = clen + 1ULL;
        if (cur == start) done = 1ULL;
      }
      if (done == 0ULL || clen < 2ULL || (clen == 2ULL && has_conic == 0ULL)) {
        return BREP_ERR_DEGENERATE;
      }
      u64 is_ccw = brep_vkssi_dcel_cycle_is_ccw(hes, arcs, start, clen, v_min, n_he);
      if (is_ccw > 1ULL) return BREP_ERR_DEGENERATE;
      u64 fid = 0ULL;
      if (is_ccw == 1ULL) {
        n_ccw = n_ccw + 1ULL;
        fid = n_ccw;
      }
      cycles[n_cyc].face_id = (u32)fid;
      cycles[n_cyc].rep_he = (u32)start;
      cycles[n_cyc].cycle_len = (u32)clen;
      cycles[n_cyc].orient = (u32)is_ccw;
      cycles[n_cyc].enclosed_face = (u32)fid;
      cycles[n_cyc].flags = (has_conic == 1ULL) ? BREP_DCEL2D_CYC_HAS_CONIC : 0u;
      cycles[n_cyc].he_offset = (u32)sum_he;
      cycles[n_cyc].comp_id = (u32)scr->comp_map[v_min];
      if (is_ccw == 1ULL) {
        cur = start;
        u64 s2 = 0ULL;
        while (s2 < clen) {
          if (cur >= n_he) return BREP_ERR_DEGENERATE;
          hes[cur].face_id = (u32)fid;
          hes[cur].flags = hes[cur].flags | BREP_DCEL2D_HE_OUTER_CYCLE;
          cur = (u64)hes[cur].next;
          s2 = s2 + 1ULL;
        }
      }
      sum_he = sum_he + clen;
      n_cyc = n_cyc + 1ULL;
    }
    start = start + 1ULL;
  }
  if (sum_he != n_he || n_cyc == 0ULL) return BREP_ERR_DEGENERATE;
  out->eu->n_cycles = n_cyc;
  *out_n_ccw = n_ccw;
  return BREP_OK;
}

/* 23a. Exact vertical-ray upward climb from one CW cycle c to its enclosing bounded face (or 0). */
u64 brep_vkssi_dcel_ray_climb_cw(const BrepVkSsiArc *arcs, u64 n_arcs, u64 c, u64 n_cyc,
                                 const BrepDcel2DCycle *cycles, const u64 *he_cyc) {
  u64 seed_a = n_arcs;
  u64 a = 0ULL;
  while (a < n_arcs && seed_a == n_arcs) {
    if (arcs[a].u_lo_idx < arcs[a].u_hi_idx &&
        (he_cyc[a * 2ULL] == c || he_cyc[a * 2ULL + 1ULL] == c)) {
      seed_a = a;
    }
    a = a + 1ULL;
  }
  if (seed_a == n_arcs) return 0xFFFFFFFFFFFFFFFFULL;
  u64 slab = arcs[seed_a].u_lo_idx;
  u64 cur_a = seed_a;
  i64 cur_vn = arcs[seed_a].v_mid_num;
  u64 cur_vd = arcs[seed_a].v_mid_den;
  u64 min_a = seed_a;
  i64 min_vn = cur_vn;
  u64 min_vd = cur_vd;
  a = 0ULL;
  while (a < n_arcs) {
    if (arcs[a].u_lo_idx <= slab && slab < arcs[a].u_hi_idx &&
        (he_cyc[a * 2ULL] == c || he_cyc[a * 2ULL + 1ULL] == c)) {
      if (brep_vkssi_rat_lt_i64(cur_vn, cur_vd,
                                arcs[a].v_mid_num, arcs[a].v_mid_den) == 1ULL) {
        cur_a = a;
        cur_vn = arcs[a].v_mid_num;
        cur_vd = arcs[a].v_mid_den;
      }
      if (brep_vkssi_rat_lt_i64(arcs[a].v_mid_num, arcs[a].v_mid_den,
                                min_vn, min_vd) == 1ULL) {
        min_a = a;
        min_vn = arcs[a].v_mid_num;
        min_vd = arcs[a].v_mid_den;
      }
    }
    a = a + 1ULL;
  }
  u64 step = 0ULL;
  while (step < n_arcs) {
    u64 best_a = n_arcs;
    a = 0ULL;
    while (a < n_arcs) {
      if (arcs[a].u_lo_idx <= slab && slab < arcs[a].u_hi_idx) {
        u64 gt_cur = brep_vkssi_rat_lt_i64(cur_vn, cur_vd,
                                           arcs[a].v_mid_num, arcs[a].v_mid_den);
        if (gt_cur == 1ULL) {
          if (best_a == n_arcs) {
            best_a = a;
          } else if (brep_vkssi_rat_lt_i64(arcs[a].v_mid_num, arcs[a].v_mid_den,
                                           arcs[best_a].v_mid_num,
                                           arcs[best_a].v_mid_den) == 1ULL) {
            best_a = a;
          } else if (brep_vkssi_rat_lt_i64(arcs[best_a].v_mid_num, arcs[best_a].v_mid_den,
                                           arcs[a].v_mid_num, arcs[a].v_mid_den) == 0ULL) {
            return 0xFFFFFFFFFFFFFFFFULL;
          }
        } else {
          if (a != cur_a &&
              brep_vkssi_rat_lt_i64(arcs[a].v_mid_num, arcs[a].v_mid_den,
                                    cur_vn, cur_vd) == 0ULL) {
            return 0xFFFFFFFFFFFFFFFFULL;
          }
        }
        if (a != min_a &&
            brep_vkssi_rat_lt_i64(arcs[a].v_mid_num, arcs[a].v_mid_den,
                                  min_vn, min_vd) == 0ULL &&
            brep_vkssi_rat_lt_i64(min_vn, min_vd,
                                  arcs[a].v_mid_num, arcs[a].v_mid_den) == 0ULL) {
          return 0xFFFFFFFFFFFFFFFFULL;
        }
      }
      a = a + 1ULL;
    }
    if (best_a == n_arcs) return 0ULL;
    u64 c_up = he_cyc[best_a * 2ULL + 1ULL];
    if (c_up >= n_cyc) return 0xFFFFFFFFFFFFFFFFULL;
    if (cycles[c_up].orient == 1u) return (u64)cycles[c_up].face_id;
    cur_a = best_a;
    cur_vn = arcs[best_a].v_mid_num;
    cur_vd = arcs[best_a].v_mid_den;
    a = 0ULL;
    while (a < n_arcs) {
      if (arcs[a].u_lo_idx <= slab && slab < arcs[a].u_hi_idx &&
          (he_cyc[a * 2ULL] == c_up || he_cyc[a * 2ULL + 1ULL] == c_up)) {
        if (brep_vkssi_rat_lt_i64(cur_vn, cur_vd,
                                  arcs[a].v_mid_num, arcs[a].v_mid_den) == 1ULL) {
          cur_a = a;
          cur_vn = arcs[a].v_mid_num;
          cur_vd = arcs[a].v_mid_den;
        }
      }
      a = a + 1ULL;
    }
    step = step + 1ULL;
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

/* 23b. [EXPORT] Stage 4 of arrange_uv_dcel: exact vertical-ray hole binding & Euler finalizer. */
u64 brep_vkssi_dcel_bind_holes(const BrepVkSsiArc *arcs, u64 n_arcs, u64 n_he, u64 n_ccw,
                               BrepVkSsiArrangeOut *out, BrepVkSsiArrangeScr *scr) {
  if ((u64)arcs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->eu == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->hes == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->cycles == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->faces == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->he_cyc == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_arcs == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_arcs > BREP_VKSSI_MAX_ARCS) return BREP_ERR_DEGENERATE;
  if (n_he != n_arcs * 2ULL) return BREP_ERR_DEGENERATE;
  u64 n_cyc = out->eu->n_cycles;
  u64 n_verts = out->eu->n_verts;
  u64 n_comp = out->eu->n_components;
  if (n_he > out->he_cap) return BREP_ERR_CAPACITY;
  if (n_he > scr->he_cap) return BREP_ERR_CAPACITY;
  if (n_cyc > out->cyc_cap) return BREP_ERR_CAPACITY;
  if (n_ccw >= out->face_cap) return BREP_ERR_CAPACITY;
  u64 n_faces = n_ccw + 1ULL;
  BrepDcel2DHe *hes = out->hes;
  BrepDcel2DCycle *cycles = out->cycles;
  u64 n_cw = 0ULL;
  u64 n_unb = 0ULL;
  u64 c = 0ULL;
  while (c < n_cyc) {
    if (cycles[c].orient == 0u) {
      n_cw = n_cw + 1ULL;
      u64 bound_fid = brep_vkssi_dcel_ray_climb_cw(arcs, n_arcs, c, n_cyc, cycles, scr->he_cyc);
      if (bound_fid == 0xFFFFFFFFFFFFFFFFULL) return BREP_ERR_DEGENERATE;
      if (bound_fid == 0ULL) {
        cycles[c].face_id = 0u;
        cycles[c].enclosed_face = 0u;
        cycles[c].flags = cycles[c].flags | BREP_DCEL2D_CYC_UNBOUNDED;
        n_unb = n_unb + 1ULL;
      } else {
        u64 rep = (u64)cycles[c].rep_he;
        if (rep >= n_he) return BREP_ERR_DEGENERATE;
        u64 tw = (u64)hes[rep].twin;
        if (tw >= n_he) return BREP_ERR_DEGENERATE;
        u64 f_in = (u64)hes[tw].face_id;
        if (f_in == 0ULL || f_in == bound_fid || f_in >= n_faces) return BREP_ERR_DEGENERATE;
        cycles[c].face_id = (u32)bound_fid;
        cycles[c].enclosed_face = (u32)f_in;
      }
      u64 cur = (u64)cycles[c].rep_he;
      u64 clen = (u64)cycles[c].cycle_len;
      if (clen > n_he) return BREP_ERR_DEGENERATE;
      u64 s2 = 0ULL;
      while (s2 < clen) {
        if (cur >= n_he) return BREP_ERR_DEGENERATE;
        hes[cur].face_id = cycles[c].face_id;
        cur = (u64)hes[cur].next;
        s2 = s2 + 1ULL;
      }
    }
    c = c + 1ULL;
  }
  if (n_cw != n_comp || n_unb == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_verts + n_faces != 1ULL + n_comp + n_arcs) return BREP_ERR_DEGENERATE;
  if (n_cyc != (n_faces - 1ULL) + n_comp) return BREP_ERR_DEGENERATE;
  out->eu->n_faces = n_faces;
  BrepDcel2DMergeEntry *faces = out->faces;
  u32 sid = (u32)scr->surf_id;
  u64 f = 0ULL;
  while (f < n_faces) {
    faces[f].face_id = (u32)f;
    faces[f].in_a = (f == 0ULL) ? 0u : 1u;
    faces[f].in_b = 0u;
    faces[f].kept = (f == 0ULL) ? 0u : 1u;
    faces[f].merged_face_id = (u32)f;
    faces[f].is_unbounded = (f == 0ULL) ? 1u : 0u;
    faces[f].surf_id = sid;
    faces[f].orient_bit = 0u;
    f = f + 1ULL;
  }
  return BREP_OK;
}

/* 24. [EXPORT] Top-level 2D Algebraic DCEL Arrangement Producer (emits Dcel2DAllOk directly!). */
u64 brep_vkssi_arrange_uv_dcel(const BrepVkSsiVert2 *verts, u64 n_verts,
                               const BrepVkSsiArc *arcs, u64 n_arcs,
                               BrepVkSsiArrangeOut *out, BrepVkSsiArrangeScr *scr) {
  if ((u64)verts == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)arcs == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->eu == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->hes == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->cycles == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->stars == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)out->faces == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->vert_deg == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->vert_off == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->he_cyc == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->uf_parent == 0ULL) return BREP_ERR_DEGENERATE;
  if ((u64)scr->comp_map == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_verts < 2ULL) return BREP_ERR_DEGENERATE;
  if (n_verts > BREP_VKSSI_MAX_VERTS) return BREP_ERR_DEGENERATE;
  if (n_arcs < 2ULL) return BREP_ERR_DEGENERATE;
  if (n_arcs > BREP_VKSSI_MAX_ARCS) return BREP_ERR_DEGENERATE;
  u64 n_he = n_arcs * 2ULL;
  if (out->he_cap < n_he) return BREP_ERR_CAPACITY;
  if (scr->he_cap < n_he) return BREP_ERR_CAPACITY;
  if (scr->vert_cap < n_verts) return BREP_ERR_CAPACITY;
  if (out->cyc_cap == 0ULL) return BREP_ERR_CAPACITY;
  if (out->face_cap < 2ULL) return BREP_ERR_CAPACITY;
  u64 rc = brep_vkssi_dcel_build_twins_stars(verts, n_verts, arcs, n_arcs, out, scr);
  if (rc != BREP_OK) return rc;
  rc = brep_vkssi_dcel_sort_wire_stars(n_verts, n_he, out->hes, out->stars,
                                       scr->vert_off, scr->vert_deg);
  if (rc != BREP_OK) return rc;
  rc = brep_vkssi_dcel_extract_cycles(verts, arcs, n_he, out, scr, &out->eu->pad0);
  if (rc != BREP_OK) return rc;
  u64 n_ccw = out->eu->pad0;
  out->eu->pad0 = 0ULL;
  return brep_vkssi_dcel_bind_holes(arcs, n_arcs, n_he, n_ccw, out, scr);
}
"

/-- Closed, acyclic, zero-extern, pure-GPR Stage V3 Curved SSI & 2D DCEL Producer module
(`30` functions = `8` exported public API symbols + `22` internal helpers). -/
def brepVKernelCurvedSsiMod : Module :=
  { fns := brepVKernelCurvedSsi_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelCurvedSsi
