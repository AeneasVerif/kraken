/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEvalHeader
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBoolHeader
meta import LeanQbe.T.Examples.BRep.Src.VKernelCurvedEvalHeader
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Track C Pure-GPR Curved Boolean Host Evaluation Kernel
  (`BRep/Src/VKernelCurvedEval.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero externs,
zero exits, zero floats, zero recursion, zero `&local`/stack allocas, zero rodata,
every function `<= 5` GPR args, AST depth `< 250` (`17` functions: `6` public exports +
`11` internal helpers):
* Core Exact 128-Bit, `isqrt64`, & Exact Angle/Floor Helpers (`1`–`8`):
  1. `brep_vkce_umul64_hi`
  2. `brep_vkce_mul128_hi`
  3. `brep_vkce_cmp_mul128`
  4. `brep_vkce_add_i128`
  5. `brep_vkce_sub_i128`
  6. `brep_vkce_isqrt64`
  7. `brep_vkce_floor_div`
  8. `brep_vkce_cmp_angle`
* Layer 1 — Exact 2D Periodic-UV Planar Arrangement & Multi-Hole Winding (`9`–`12`):
  9. `brep_vkce_segs_noncrossing`
  10. `brep_vkce_arrange_link_verts`
  11. `brep_vkce_arrange_uv_2d` [EXPORT]
  12. `brep_vkce_uv_point_winding` [EXPORT]
* Layer 2 — Exact 5-Surface SSI Monotone Chain & Cubic Bezier AABB Certifier (`13`–`15`):
  13. `brep_vkce_check_surf` [EXPORT]
  14. `brep_vkce_surf_tol_ok_q`
  15. `brep_vkce_certify_ssi_monotone_chain` [EXPORT]
* Layer 3 — Exact 128-Bit Gauss-Divergence Quadrature & Multi-Shell Merger (`16`–`17`):
  16. `brep_vkce_accumulate_poly_vol_area` [EXPORT]
  17. `brep_vkce_merge_shell_vol_bounds` [EXPORT]
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

brep_c0! brepVKernelCurvedEval "
#include \"brep_vkce_types.h\"

/* ============================================================================
 * Core Exact 128-Bit Arithmetic, isqrt64, Floor Div, & CCW Angle (Fns 1..8)
 * ============================================================================ */

/* 1. Exact unsigned 64x64 -> high 64 bits of floor((ua * ub) / 2^64). */
u64 brep_vkce_umul64_hi(u64 ua, u64 ub) {
  u64 a0 = ua & 0xFFFFFFFFULL;
  u64 a1 = ua >> 32ULL;
  u64 b0 = ub & 0xFFFFFFFFULL;
  u64 b1 = ub >> 32ULL;
  u64 p00 = a0 * b0;
  u64 p01 = a0 * b1;
  u64 p10 = a1 * b0;
  u64 p11 = a1 * b1;
  u64 mid = (p00 >> 32ULL) + (p01 & 0xFFFFFFFFULL) + (p10 & 0xFFFFFFFFULL);
  return p11 + (p01 >> 32ULL) + (p10 >> 32ULL) + (mid >> 32ULL);
}

/* 2. Exact signed 64x64 -> high 64 bits of floor((a * b) / 2^64). */
i64 brep_vkce_mul128_hi(i64 a, i64 b) {
  u64 hi = brep_vkce_umul64_hi((u64)a, (u64)b);
  if (a < 0LL) hi = hi - (u64)b;
  if (b < 0LL) hi = hi - (u64)a;
  return (i64)hi;
}

/* 3. Exact 128-bit comparison sign(a * b - c * d) in {-1, 0, +1}. */
i64 brep_vkce_cmp_mul128(i64 a, i64 b, i64 c, i64 d) {
  i64 h1 = brep_vkce_mul128_hi(a, b);
  i64 h2 = brep_vkce_mul128_hi(c, d);
  if (h1 < h2) return 0LL - 1LL;
  if (h1 > h2) return 1LL;
  u64 l1 = (u64)(a * b);
  u64 l2 = (u64)(c * d);
  if (l1 < l2) return 0LL - 1LL;
  if (l1 > l2) return 1LL;
  return 0LL;
}

/* 4. Exact 128-bit in-place addition *acc += (lo, hi). */
u64 brep_vkce_add_i128(BrepVkabI128 *acc, u64 lo, i64 hi) {
  u64 old_lo = acc->lo;
  u64 new_lo = old_lo + lo;
  i64 carry = 0LL;
  if (new_lo < lo) carry = 1LL;
  acc->lo = new_lo;
  acc->hi = acc->hi + hi + carry;
  return BREP_OK;
}

/* 5. Exact 128-bit in-place subtraction *acc -= (lo, hi). */
u64 brep_vkce_sub_i128(BrepVkabI128 *acc, u64 lo, i64 hi) {
  u64 old_lo = acc->lo;
  u64 new_lo = old_lo - lo;
  i64 brw = 0LL;
  if (old_lo < lo) brw = 1LL;
  acc->lo = new_lo;
  acc->hi = acc->hi - hi - brw;
  return BREP_OK;
}

/* 6. Exact constant-time 32-step floor integer square root: res^2 <= n < (res+1)^2. */
u64 brep_vkce_isqrt64(u64 n) {
  u64 res = 0ULL;
  u64 rem = n;
  u64 bit = 4611686018427387904ULL;
  u64 k = 0ULL;
  while (k < 32ULL) {
    u64 t = res + bit;
    if (rem >= t) {
      rem = rem - t;
      res = (res >> 1ULL) + bit;
    } else {
      res = res >> 1ULL;
    }
    bit = bit >> 2ULL;
    k = k + 1ULL;
  }
  return res;
}

/* 7. Exact floor division floor(num / den) for 1 <= den <= 256, |num| < 2^60. */
i64 brep_vkce_floor_div(i64 num, u64 den) {
  if (num >= 0LL) return (i64)((u64)num / den);
  u64 mag = (u64)(0LL - num);
  u64 q = (mag + den - 1ULL) / den;
  return 0LL - (i64)q;
}

/* 8. Exact 128-bit CCW cyclic angle order comparator in {-1, 0, +1} on non-zero vectors. */
i64 brep_vkce_cmp_angle(i64 du1, i64 dv1, i64 du2, i64 dv2) {
  u64 h1 = 1ULL;
  if (dv1 > 0LL || (dv1 == 0LL && du1 > 0LL)) h1 = 0ULL;
  u64 h2 = 1ULL;
  if (dv2 > 0LL || (dv2 == 0LL && du2 > 0LL)) h2 = 0ULL;
  if (h1 < h2) return 0LL - 1LL;
  if (h1 > h2) return 1LL;
  return 0LL - brep_vkce_cmp_mul128(du1, dv2, dv1, du2);
}

/* ============================================================================
 * Layer 1: Exact 2D Periodic-UV Planar Arrangement & Winding (Fns 9..12)
 * ============================================================================ */

/* 9. Exact 128-bit interior non-crossing, non-overlap, & non-duplicate segment check (1/0). */
u64 brep_vkce_segs_noncrossing(const BrepVkceUvSeg *a, const BrepVkceUvSeg *b, i64 u_period) {
  i64 au0 = a->u0; i64 av0 = a->v0; i64 au1 = a->u1; i64 av1 = a->v1;
  i64 bu0 = b->u0; i64 bv0 = b->v0; i64 bu1 = b->u1; i64 bv1 = b->v1;
  if ((au0 == bu0 && av0 == bv0 && au1 == bu1 && av1 == bv1) ||
      (au0 == bu1 && av0 == bv1 && au1 == bu0 && av1 == bv0)) {
    return 0ULL;
  }
  if (u_period > 0LL) {
    i64 au0c = au0; if (au0c == u_period) au0c = 0LL;
    i64 au1c = au1; if (au1c == u_period) au1c = 0LL;
    i64 bu0c = bu0; if (bu0c == u_period) bu0c = 0LL;
    i64 bu1c = bu1; if (bu1c == u_period) bu1c = 0LL;
    if ((au0c == bu0c && av0 == bv0 && au1c == bu1c && av1 == bv1) ||
        (au0c == bu1c && av0 == bv1 && au1c == bu0c && av1 == bv0)) {
      return 0ULL;
    }
  }
  i64 adu = au1 - au0; i64 adv = av1 - av0;
  i64 bdu = bu1 - bu0; i64 bdv = bv1 - bv0;
  i64 o1 = brep_vkce_cmp_mul128(adu, bv0 - av0, adv, bu0 - au0);
  i64 o2 = brep_vkce_cmp_mul128(adu, bv1 - av0, adv, bu1 - au0);
  i64 o3 = brep_vkce_cmp_mul128(bdu, av0 - bv0, bdv, au0 - bu0);
  i64 o4 = brep_vkce_cmp_mul128(bdu, av1 - bv0, bdv, au1 - bu0);
  if (o1 * o2 < 0LL && o3 * o4 < 0LL) return 0ULL;
  i64 amin_u = au0; i64 amax_u = au1;
  if (au1 < au0) { amin_u = au1; amax_u = au0; }
  i64 amin_v = av0; i64 amax_v = av1;
  if (av1 < av0) { amin_v = av1; amax_v = av0; }
  if (o1 == 0LL && !(bu0 == au0 && bv0 == av0) && !(bu0 == au1 && bv0 == av1) &&
      amin_u <= bu0 && bu0 <= amax_u && amin_v <= bv0 && bv0 <= amax_v) {
    return 0ULL;
  }
  if (o2 == 0LL && !(bu1 == au0 && bv1 == av0) && !(bu1 == au1 && bv1 == av1) &&
      amin_u <= bu1 && bu1 <= amax_u && amin_v <= bv1 && bv1 <= amax_v) {
    return 0ULL;
  }
  i64 bmin_u = bu0; i64 bmax_u = bu1;
  if (bu1 < bu0) { bmin_u = bu1; bmax_u = bu0; }
  i64 bmin_v = bv0; i64 bmax_v = bv1;
  if (bv1 < bv0) { bmin_v = bv1; bmax_v = bv0; }
  if (o3 == 0LL && !(au0 == bu0 && av0 == bv0) && !(au0 == bu1 && av0 == bv1) &&
      bmin_u <= au0 && au0 <= bmax_u && bmin_v <= av0 && av0 <= bmax_v) {
    return 0ULL;
  }
  if (o4 == 0LL && !(au1 == bu0 && av1 == bv0) && !(au1 == bu1 && av1 == bv1) &&
      bmin_u <= au1 && au1 <= bmax_u && bmin_v <= av1 && av1 <= bmax_v) {
    return 0ULL;
  }
  return 1ULL;
}

/* 10. Per-vertex CCW cyclic angular sorting & DCEL next/prev linking (1=OK, 7=INTERSECT). */
u64 brep_vkce_arrange_link_verts(const BrepVkceUvSeg *segs, BrepVkceUvHe *out_hes,
                                 u64 n_hes, BrepVkceUvArrScratch *scr) {
  u64 n_verts = scr->n_verts;
  u64 *order = scr->order;
  u64 v = 0ULL;
  while (v < n_verts) {
    u64 deg = 0ULL;
    u64 h = 0ULL;
    while (h < n_hes) {
      if (out_hes[h].v0 == v) {
        order[deg] = h;
        deg = deg + 1ULL;
      }
      h = h + 1ULL;
    }
    u64 i = 1ULL;
    while (i < deg) {
      u64 key_h = order[i];
      u64 ks = out_hes[key_h].seg_id;
      i64 kdu = segs[ks].u1 - segs[ks].u0;
      i64 kdv = segs[ks].v1 - segs[ks].v0;
      if (out_hes[key_h].dir_sense != 0ULL) { kdu = 0LL - kdu; kdv = 0LL - kdv; }
      u64 pos = i;
      while (pos > 0ULL) {
        u64 cmp_h = order[pos - 1ULL];
        u64 cs = out_hes[cmp_h].seg_id;
        i64 cdu = segs[cs].u1 - segs[cs].u0;
        i64 cdv = segs[cs].v1 - segs[cs].v0;
        if (out_hes[cmp_h].dir_sense != 0ULL) { cdu = 0LL - cdu; cdv = 0LL - cdv; }
        i64 c = brep_vkce_cmp_angle(cdu, cdv, kdu, kdv);
        if (c == 0LL) return BREP_VKCE_ERR_INTERSECT;
        if (c > 0LL) {
          order[pos] = cmp_h;
          pos = pos - 1ULL;
        } else {
          break;
        }
      }
      order[pos] = key_h;
      i = i + 1ULL;
    }
    u64 k = 0ULL;
    while (k < deg) {
      u64 e_cur = order[k];
      u64 prev_idx = deg - 1ULL;
      if (k > 0ULL) prev_idx = k - 1ULL;
      u64 e_cw = order[prev_idx];
      u64 in_h = out_hes[e_cur].twin;
      out_hes[in_h].next = e_cw;
      out_hes[e_cw].prev = in_h;
      k = k + 1ULL;
    }
    v = v + 1ULL;
  }
  return BREP_OK;
}

/* 11. [EXPORT] Exact 2D periodic-UV planar half-edge arrangement builder & loop extractor. */
u64 brep_vkce_arrange_uv_2d(const BrepVkceUvArrDesc *desc, const BrepVkceUvSeg *segs,
                            BrepVkceUvHe *out_hes, BrepVkceUvLoop *out_loops,
                            BrepVkceUvArrScratch *scr) {
  if ((u64)desc == 0ULL || (u64)segs == 0ULL || (u64)out_hes == 0ULL ||
      (u64)out_loops == 0ULL || (u64)scr == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if ((u64)scr->verts == 0ULL || (u64)scr->order == 0ULL || (u64)scr->visited == 0ULL) {
    return BREP_ERR_DEGENERATE;
  }
  u64 n_segs = desc->n_segs;
  i64 u_period = desc->u_period;
  if (n_segs == 0ULL || n_segs > BREP_VKCE_MAX_SEGS) return BREP_ERR_DEGENERATE;
  if (u_period < 0LL || (u64)u_period > BREP_VKCE_UV_BOUND) return BREP_ERR_DEGENERATE;
  u64 n_hes = n_segs * 2ULL;
  if (desc->he_cap < n_hes || desc->loop_cap == 0ULL) return BREP_ERR_CAPACITY;
  u64 i = 0ULL;
  while (i < n_segs) {
    i64 u0 = segs[i].u0; i64 v0 = segs[i].v0;
    i64 u1 = segs[i].u1; i64 v1 = segs[i].v1;
    if (((u64)u0 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)v0 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)u1 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)v1 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (u0 == u1 && v0 == v1) return BREP_ERR_DEGENERATE;
    if (u_period > 0LL && (u0 < 0LL || u0 > u_period || u1 < 0LL || u1 > u_period)) {
      return BREP_ERR_DEGENERATE;
    }
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < n_segs) {
    u64 j = i + 1ULL;
    while (j < n_segs) {
      if (brep_vkce_segs_noncrossing(&segs[i], &segs[j], u_period) == 0ULL) {
        return BREP_VKCE_ERR_INTERSECT;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  BrepVkceUvPt *verts = scr->verts;
  u64 vert_cap = scr->vert_cap;
  u64 n_verts = 0ULL;
  i = 0ULL;
  while (i < n_segs) {
    i64 u0c = segs[i].u0; if (u_period > 0LL && u0c == u_period) u0c = 0LL;
    i64 v0c = segs[i].v0;
    i64 u1c = segs[i].u1; if (u_period > 0LL && u1c == u_period) u1c = 0LL;
    i64 v1c = segs[i].v1;
    u64 id0 = n_verts;
    u64 f = 0ULL;
    while (f < n_verts) {
      if (verts[f].u == u0c && verts[f].v == v0c) { id0 = f; break; }
      f = f + 1ULL;
    }
    if (id0 == n_verts) {
      if (n_verts >= vert_cap) return BREP_ERR_CAPACITY;
      verts[n_verts].u = u0c;
      verts[n_verts].v = v0c;
      n_verts = n_verts + 1ULL;
    }
    u64 id1 = n_verts;
    f = 0ULL;
    while (f < n_verts) {
      if (verts[f].u == u1c && verts[f].v == v1c) { id1 = f; break; }
      f = f + 1ULL;
    }
    if (id1 == n_verts) {
      if (n_verts >= vert_cap) return BREP_ERR_CAPACITY;
      verts[n_verts].u = u1c;
      verts[n_verts].v = v1c;
      n_verts = n_verts + 1ULL;
    }
    u64 h0 = i * 2ULL;
    u64 h1 = h0 + 1ULL;
    out_hes[h0].v0 = id0; out_hes[h0].v1 = id1;
    out_hes[h0].twin = h1; out_hes[h0].next = h0; out_hes[h0].prev = h0;
    out_hes[h0].face_loop = 0ULL; out_hes[h0].seg_id = i; out_hes[h0].dir_sense = 0ULL;
    out_hes[h1].v0 = id1; out_hes[h1].v1 = id0;
    out_hes[h1].twin = h0; out_hes[h1].next = h1; out_hes[h1].prev = h1;
    out_hes[h1].face_loop = 0ULL; out_hes[h1].seg_id = i; out_hes[h1].dir_sense = 1ULL;
    i = i + 1ULL;
  }
  scr->n_verts = n_verts;
  scr->n_hes = n_hes;
  u64 lrc = brep_vkce_arrange_link_verts(segs, out_hes, n_hes, scr);
  if (lrc != BREP_OK) return lrc;
  u64 *vis = scr->visited;
  u64 h = 0ULL;
  while (h < n_hes) { vis[h] = 0ULL; h = h + 1ULL; }
  u64 n_loops = 0ULL;
  u64 loop_cap = desc->loop_cap;
  h = 0ULL;
  while (h < n_hes) {
    if (vis[h] == 0ULL) {
      if (n_loops >= loop_cap) return BREP_ERR_CAPACITY;
      out_loops[n_loops].first_he = h;
      out_loops[n_loops].area2.lo = 0ULL;
      out_loops[n_loops].area2.hi = 0LL;
      u64 cur = h;
      u64 cnt = 0ULL;
      while (vis[cur] == 0ULL && cnt < n_hes) {
        vis[cur] = 1ULL;
        out_hes[cur].face_loop = n_loops;
        u64 sidx = out_hes[cur].seg_id;
        i64 ua = segs[sidx].u0; i64 va = segs[sidx].v0;
        i64 ub = segs[sidx].u1; i64 vb = segs[sidx].v1;
        if (out_hes[cur].dir_sense != 0ULL) {
          ua = segs[sidx].u1; va = segs[sidx].v1;
          ub = segs[sidx].u0; vb = segs[sidx].v0;
        }
        i64 dneg = ua - ub;
        i64 vsum = va + vb;
        brep_vkce_add_i128(&out_loops[n_loops].area2, (u64)(dneg * vsum),
                           brep_vkce_mul128_hi(dneg, vsum));
        cnt = cnt + 1ULL;
        cur = out_hes[cur].next;
      }
      out_loops[n_loops].n_edges = cnt;
      i64 ahi = out_loops[n_loops].area2.hi;
      u64 alo = out_loops[n_loops].area2.lo;
      i64 asgn = 0LL;
      if (ahi < 0LL) { asgn = 0LL - 1LL; }
      else if (ahi > 0LL || alo != 0ULL) { asgn = 1LL; }
      out_loops[n_loops].area_sgn = asgn;
      out_loops[n_loops].pad = 0ULL;
      n_loops = n_loops + 1ULL;
    }
    h = h + 1ULL;
  }
  scr->n_loops = n_loops;
  return BREP_OK;
}

/* 12. [EXPORT] Exact 128-bit 2D point-in-UV-loops winding number & strict-boundary test. */
u64 brep_vkce_uv_point_winding(const BrepVkceUvPt *pts, const BrepVkceUvRingSpan *rings,
                               u64 n_rings, const BrepVkceUvPt *query, i64 *out_winding) {
  if ((u64)pts == 0ULL || (u64)rings == 0ULL || (u64)query == 0ULL ||
      (u64)out_winding == 0ULL) {
    return BREP_VKCE_WIND_ERR;
  }
  if (n_rings == 0ULL || n_rings > BREP_VKCE_MAX_RINGS) return BREP_VKCE_WIND_ERR;
  i64 qu = query->u; i64 qv = query->v;
  if (((u64)qu + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_VKCE_WIND_ERR;
  if (((u64)qv + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_VKCE_WIND_ERR;
  u64 r = 0ULL;
  while (r < n_rings) {
    u64 st = rings[r].start;
    u64 cnt = rings[r].count;
    if (cnt < 3ULL || cnt > BREP_VKCE_MAX_POLY_PTS || st > BREP_VKCE_MAX_POLY_PTS ||
        st + cnt > BREP_VKCE_MAX_POLY_PTS) {
      return BREP_VKCE_WIND_ERR;
    }
    u64 k = 0ULL;
    while (k < cnt) {
      i64 pu = pts[st + k].u; i64 pv = pts[st + k].v;
      if (((u64)pu + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_VKCE_WIND_ERR;
      if (((u64)pv + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_VKCE_WIND_ERR;
      k = k + 1ULL;
    }
    r = r + 1ULL;
  }
  i64 winding = 0LL;
  r = 0ULL;
  while (r < n_rings) {
    u64 st = rings[r].start;
    u64 cnt = rings[r].count;
    u64 k = 0ULL;
    while (k < cnt) {
      u64 nxt = k + 1ULL;
      if (nxt == cnt) nxt = 0ULL;
      i64 au = pts[st + k].u; i64 av = pts[st + k].v;
      i64 bu = pts[st + nxt].u; i64 bv = pts[st + nxt].v;
      i64 o = brep_vkce_cmp_mul128(bu - au, qv - av, bv - av, qu - au);
      i64 min_u = au; i64 max_u = bu;
      if (bu < au) { min_u = bu; max_u = au; }
      i64 min_v = av; i64 max_v = bv;
      if (bv < av) { min_v = bv; max_v = av; }
      if (o == 0LL && min_u <= qu && qu <= max_u && min_v <= qv && qv <= max_v) {
        *out_winding = 0LL;
        return BREP_VKCE_WIND_ON_BOUNDARY;
      }
      if (av <= qv) {
        if (bv > qv && o > 0LL) winding = winding + 1LL;
      } else {
        if (bv <= qv && o < 0LL) winding = winding - 1LL;
      }
      k = k + 1ULL;
    }
    r = r + 1ULL;
  }
  *out_winding = winding;
  if (winding != 0LL) return BREP_VKCE_WIND_INSIDE;
  return BREP_VKCE_WIND_OUTSIDE;
}

/* ============================================================================
 * Layer 2: Exact 5-Surface SSI Monotone Chain & Cubic Bezier Certifier (Fns 13..15)
 * ============================================================================ */

/* 13. [EXPORT] Fail-closed exact validator for 128B BrepVkabSurf. */
u64 brep_vkce_check_surf(const BrepVkabSurf *s) {
  if ((u64)s == 0ULL) return BREP_ERR_DEGENERATE;
  u64 kind = (u64)s->kind;
  u64 sc = s->frame_scale;
  if (kind > (u64)BREP_VKAB_SURF_TORUS) return BREP_ERR_DEGENERATE;
  if (sc == 0ULL || sc > BREP_VKAB_FRAME_SCALE_MAX) return BREP_ERR_DEGENERATE;
  i64 cx = s->cx; i64 cy = s->cy; i64 cz = s->cz;
  i64 ux = s->ux; i64 uy = s->uy; i64 uz = s->uz;
  i64 vx = s->vx; i64 vy = s->vy; i64 vz = s->vz;
  i64 wx = s->wx; i64 wy = s->wy; i64 wz = s->wz;
  i64 r1 = s->r1; i64 r2 = s->r2;
  if (((u64)cx + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cy + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)cz + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)ux + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)uz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)vz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wx + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wy + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)wz + BREP_VKAB_FRAME_SCALE_MAX) > 2048ULL) return BREP_ERR_DEGENERATE;
  if (((u64)r1 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN) return BREP_ERR_DEGENERATE;
  if (((u64)r2 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN) return BREP_ERR_DEGENERATE;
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
  if ((kind == (u64)BREP_VKAB_SURF_CYLINDER || kind == (u64)BREP_VKAB_SURF_SPHERE) &&
      r1 <= 0LL) {
    return BREP_ERR_DEGENERATE;
  }
  if (kind == (u64)BREP_VKAB_SURF_CONE && (r1 <= 0LL || r2 <= 0LL)) {
    return BREP_ERR_DEGENERATE;
  }
  if (kind == (u64)BREP_VKAB_SURF_TORUS && (r2 <= 0LL || r2 >= r1)) {
    return BREP_ERR_DEGENERATE;
  }
  return BREP_OK;
}

/* 14. Exact 128-bit 5-surface implicit residual check |F_s(pt)| <= tol_num / tol_den (1/0). */
u64 brep_vkce_surf_tol_ok_q(const BrepVkabSurf *s, const BrepVkceSsiSample *pt,
                            u64 tol_num, u64 tol_den) {
  u64 q = pt->q;
  if (q == 0ULL || q > BREP_VKCE_CURVE_MAX_Q) return 0ULL;
  u64 sc = s->frame_scale;
  if (q * sc > BREP_VKCE_MAX_QS) return 0ULL;
  u64 bnd = BREP_VKCE_COORD_BOUND * q;
  u64 spn = bnd * 2ULL;
  i64 px = pt->x_q; i64 py = pt->y_q; i64 pz = pt->z_q;
  if (((u64)px + bnd) > spn) return 0ULL;
  if (((u64)py + bnd) > spn) return 0ULL;
  if (((u64)pz + bnd) > spn) return 0ULL;
  i64 qi = (i64)q;
  i64 dx = px - qi * s->cx;
  i64 dy = py - qi * s->cy;
  i64 dz = pz - qi * s->cz;
  i64 lx = dx * s->ux + dy * s->uy + dz * s->uz;
  i64 ly = dx * s->vx + dy * s->vy + dz * s->vz;
  i64 lz = dx * s->wx + dy * s->wy + dz * s->wz;
  i64 qsc = qi * (i64)sc;
  u64 kind = (u64)s->kind;
  i64 a = 1LL; i64 b = 0LL; i64 c = 0LL; i64 d = 0LL;
  u64 qscale = q;
  if (kind == (u64)BREP_VKAB_SURF_PLANE) {
    a = 1LL; b = lz; c = 0LL; d = 0LL;
    qscale = q;
  } else if (kind == (u64)BREP_VKAB_SURF_CYLINDER) {
    i64 qsr1 = qsc * s->r1;
    a = 1LL; b = lx * lx + ly * ly; c = qsr1; d = qsr1;
    qscale = q * q;
  } else if (kind == (u64)BREP_VKAB_SURF_CONE) {
    a = s->r2 * s->r2; b = lx * lx + ly * ly;
    c = s->r1 * s->r1; d = lz * lz;
    qscale = q * q;
  } else if (kind == (u64)BREP_VKAB_SURF_SPHERE) {
    i64 qsr1 = qsc * s->r1;
    a = 1LL; b = lx * lx + ly * ly + lz * lz; c = qsr1; d = qsr1;
    qscale = q * q;
  } else {
    i64 rho2 = lx * lx + ly * ly;
    i64 lz2 = lz * lz;
    i64 qsr1 = qsc * s->r1;
    i64 qsr2 = qsc * s->r2;
    i64 qsr1_2 = qsr1 * qsr1;
    i64 qsr2_2 = qsr2 * qsr2;
    i64 qv = rho2 + lz2 + qsr1_2 - qsr2_2;
    a = qv; b = qv; c = 4LL * qsr1_2; d = rho2;
    u64 q2 = q * q;
    qscale = q2 * q2;
  }
  u64 l1 = (u64)(a * b);
  i64 h1 = brep_vkce_mul128_hi(a, b);
  u64 l2 = (u64)(c * d);
  i64 h2 = brep_vkce_mul128_hi(c, d);
  u64 lo = l1 - l2;
  i64 brw = 0LL;
  if (l1 < l2) brw = 1LL;
  i64 hi = h1 - h2 - brw;
  u64 alo = lo;
  u64 ahi = (u64)hi;
  if (hi < 0LL) {
    alo = 0ULL - lo;
    u64 cneg = 0ULL;
    if (lo != 0ULL) cneg = 1ULL;
    ahi = (0ULL - (u64)hi) - cneg;
  }
  u64 rhs = tol_num * qscale;
  if (ahi != 0ULL || alo > rhs) return 0ULL;
  if (brep_vkce_umul64_hi(alo, tol_den) != 0ULL) return 0ULL;
  if (alo * tol_den > rhs) return 0ULL;
  return 1ULL;
}

/* 15. [EXPORT] Exact SSI monotone chain + 5-surface residual + cubic Bezier AABB certifier. */
u64 brep_vkce_certify_ssi_monotone_chain(const BrepVkabSurf *sa, const BrepVkabSurf *sb,
                                         const BrepVkceSsiSample *pts,
                                         const BrepVkceSsiCertCfg *cfg,
                                         BrepVkceSsiCertOut *out) {
  if ((u64)sa == 0ULL || (u64)sb == 0ULL || (u64)pts == 0ULL ||
      (u64)cfg == 0ULL || (u64)out == 0ULL) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 n_pts = cfg->n_pts;
  if (n_pts < 2ULL || n_pts > BREP_VKCE_MAX_SAMPLES) return BREP_ERR_CERT_FAIL;
  if (cfg->tol_a_num > BREP_VKCE_MAX_TOL || cfg->tol_a_den == 0ULL ||
      cfg->tol_a_den > BREP_VKCE_MAX_TOL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (cfg->tol_b_num > BREP_VKCE_MAX_TOL || cfg->tol_b_den == 0ULL ||
      cfg->tol_b_den > BREP_VKCE_MAX_TOL) {
    return BREP_ERR_CERT_FAIL;
  }
  if (cfg->max_step_sq == 0ULL || cfg->max_step_sq > BREP_VKCE_MAX_STEP_SQ) {
    return BREP_ERR_CERT_FAIL;
  }
  if (cfg->has_endpoints > 1ULL || cfg->has_bezier > 1ULL) return BREP_ERR_CERT_FAIL;
  if (cfg->has_endpoints == 1ULL && (u64)cfg->endpoints == 0ULL) return BREP_ERR_CERT_FAIL;
  if (cfg->has_bezier == 1ULL && (u64)cfg->bez_ctrl == 0ULL) return BREP_ERR_CERT_FAIL;
  if (brep_vkce_check_surf(sa) != BREP_OK) return BREP_ERR_CERT_FAIL;
  if (brep_vkce_check_surf(sb) != BREP_OK) return BREP_ERR_CERT_FAIL;
  i64 min_x = 0LL; i64 min_y = 0LL; i64 min_z = 0LL;
  i64 max_x = 0LL; i64 max_y = 0LL; i64 max_z = 0LL;
  u64 k = 0ULL;
  while (k < n_pts) {
    if (((u64)pts[k].u + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pts[k].v + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_CERT_FAIL;
    if (((u64)pts[k].t + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_CERT_FAIL;
    if (brep_vkce_surf_tol_ok_q(sa, &pts[k], cfg->tol_a_num, cfg->tol_a_den) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (brep_vkce_surf_tol_ok_q(sb, &pts[k], cfg->tol_b_num, cfg->tol_b_den) == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    if (k > 0ULL) {
      if (pts[k].t <= pts[k - 1ULL].t) return BREP_ERR_CERT_FAIL;
      i64 q0 = (i64)pts[k - 1ULL].q;
      i64 q1 = (i64)pts[k].q;
      i64 dx = pts[k].x_q * q0 - pts[k - 1ULL].x_q * q1;
      i64 dy = pts[k].y_q * q0 - pts[k - 1ULL].y_q * q1;
      i64 dz = pts[k].z_q * q0 - pts[k - 1ULL].z_q * q1;
      u64 d2 = (u64)(dx * dx) + (u64)(dy * dy) + (u64)(dz * dz);
      u64 qq = pts[k].q * pts[k - 1ULL].q;
      u64 lim = cfg->max_step_sq * (qq * qq);
      if (d2 == 0ULL || d2 > lim) return BREP_ERR_CERT_FAIL;
    }
    i64 fx = brep_vkce_floor_div(pts[k].x_q, pts[k].q);
    i64 fy = brep_vkce_floor_div(pts[k].y_q, pts[k].q);
    i64 fz = brep_vkce_floor_div(pts[k].z_q, pts[k].q);
    i64 cx = 0LL - brep_vkce_floor_div(0LL - pts[k].x_q, pts[k].q);
    i64 cy = 0LL - brep_vkce_floor_div(0LL - pts[k].y_q, pts[k].q);
    i64 cz = 0LL - brep_vkce_floor_div(0LL - pts[k].z_q, pts[k].q);
    if (k == 0ULL) {
      min_x = fx; min_y = fy; min_z = fz;
      max_x = cx; max_y = cy; max_z = cz;
    } else {
      if (fx < min_x) min_x = fx;
      if (fy < min_y) min_y = fy;
      if (fz < min_z) min_z = fz;
      if (cx > max_x) max_x = cx;
      if (cy > max_y) max_y = cy;
      if (cz > max_z) max_z = cz;
    }
    k = k + 1ULL;
  }
  if (cfg->has_endpoints == 1ULL) {
    const BrepVkceSsiSample *ep = cfg->endpoints;
    u64 q0e = ep[0ULL].q; u64 q1e = ep[1ULL].q;
    if (q0e == 0ULL || q0e > BREP_VKCE_CURVE_MAX_Q ||
        q1e == 0ULL || q1e > BREP_VKCE_CURVE_MAX_Q) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 b0 = BREP_VKCE_COORD_BOUND * q0e;
    u64 b1 = BREP_VKCE_COORD_BOUND * q1e;
    if (((u64)ep[0ULL].x_q + b0) > b0 * 2ULL || ((u64)ep[0ULL].y_q + b0) > b0 * 2ULL ||
        ((u64)ep[0ULL].z_q + b0) > b0 * 2ULL || ((u64)ep[1ULL].x_q + b1) > b1 * 2ULL ||
        ((u64)ep[1ULL].y_q + b1) > b1 * 2ULL || ((u64)ep[1ULL].z_q + b1) > b1 * 2ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    u64 last = n_pts - 1ULL;
    if (pts[0ULL].x_q * (i64)q0e != ep[0ULL].x_q * (i64)pts[0ULL].q ||
        pts[0ULL].y_q * (i64)q0e != ep[0ULL].y_q * (i64)pts[0ULL].q ||
        pts[0ULL].z_q * (i64)q0e != ep[0ULL].z_q * (i64)pts[0ULL].q ||
        pts[last].x_q * (i64)q1e != ep[1ULL].x_q * (i64)pts[last].q ||
        pts[last].y_q * (i64)q1e != ep[1ULL].y_q * (i64)pts[last].q ||
        pts[last].z_q * (i64)q1e != ep[1ULL].z_q * (i64)pts[last].q) {
      return BREP_ERR_CERT_FAIL;
    }
  }
  u64 bez_enc = 0ULL;
  if (cfg->has_bezier == 1ULL) {
    const BrepVkceSsiSample *bz = cfg->bez_ctrl;
    i64 bmin_x = 0LL; i64 bmin_y = 0LL; i64 bmin_z = 0LL;
    i64 bmax_x = 0LL; i64 bmax_y = 0LL; i64 bmax_z = 0LL;
    u64 j = 0ULL;
    while (j < 4ULL) {
      u64 qb = bz[j].q;
      if (qb == 0ULL || qb > BREP_VKCE_CURVE_MAX_Q) return BREP_ERR_CERT_FAIL;
      u64 bb = BREP_VKCE_COORD_BOUND * qb;
      if (((u64)bz[j].x_q + bb) > bb * 2ULL || ((u64)bz[j].y_q + bb) > bb * 2ULL ||
          ((u64)bz[j].z_q + bb) > bb * 2ULL) {
        return BREP_ERR_CERT_FAIL;
      }
      i64 fx = brep_vkce_floor_div(bz[j].x_q, qb);
      i64 fy = brep_vkce_floor_div(bz[j].y_q, qb);
      i64 fz = brep_vkce_floor_div(bz[j].z_q, qb);
      i64 cx = 0LL - brep_vkce_floor_div(0LL - bz[j].x_q, qb);
      i64 cy = 0LL - brep_vkce_floor_div(0LL - bz[j].y_q, qb);
      i64 cz = 0LL - brep_vkce_floor_div(0LL - bz[j].z_q, qb);
      if (j == 0ULL) {
        bmin_x = fx; bmin_y = fy; bmin_z = fz;
        bmax_x = cx; bmax_y = cy; bmax_z = cz;
      } else {
        if (fx < bmin_x) bmin_x = fx;
        if (fy < bmin_y) bmin_y = fy;
        if (fz < bmin_z) bmin_z = fz;
        if (cx > bmax_x) bmax_x = cx;
        if (cy > bmax_y) bmax_y = cy;
        if (cz > bmax_z) bmax_z = cz;
      }
      j = j + 1ULL;
    }
    u64 last = n_pts - 1ULL;
    if (pts[0ULL].x_q * (i64)bz[0ULL].q != bz[0ULL].x_q * (i64)pts[0ULL].q ||
        pts[0ULL].y_q * (i64)bz[0ULL].q != bz[0ULL].y_q * (i64)pts[0ULL].q ||
        pts[0ULL].z_q * (i64)bz[0ULL].q != bz[0ULL].z_q * (i64)pts[0ULL].q ||
        pts[last].x_q * (i64)bz[3ULL].q != bz[3ULL].x_q * (i64)pts[last].q ||
        pts[last].y_q * (i64)bz[3ULL].q != bz[3ULL].y_q * (i64)pts[last].q ||
        pts[last].z_q * (i64)bz[3ULL].q != bz[3ULL].z_q * (i64)pts[last].q) {
      return BREP_ERR_CERT_FAIL;
    }
    if (min_x < bmin_x || max_x > bmax_x || min_y < bmin_y || max_y > bmax_y ||
        min_z < bmin_z || max_z > bmax_z) {
      return BREP_ERR_CERT_FAIL;
    }
    min_x = bmin_x; min_y = bmin_y; min_z = bmin_z;
    max_x = bmax_x; max_y = bmax_y; max_z = bmax_z;
    bez_enc = 1ULL;
  }
  out->min_x = min_x; out->min_y = min_y; out->min_z = min_z;
  out->max_x = max_x; out->max_y = max_y; out->max_z = max_z;
  out->n_checked = n_pts;
  out->bez_enclosed = bez_enc;
  return BREP_OK;
}

/* ============================================================================
 * Layer 3: Exact 128-Bit Gauss-Divergence Quadrature & Multi-Shell Merger (Fns 16..17)
 * ============================================================================ */

/* 16. [EXPORT] Exact 128-bit 6*V = sum det(v0,v1,v2) + certified vol/area error brackets. */
u64 brep_vkce_accumulate_poly_vol_area(const BrepVkceTri3 *tris, u64 n_tris,
                                       u64 reset_acc, BrepVkceVolAreaAcc *acc) {
  if ((u64)tris == 0ULL || (u64)acc == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_tris == 0ULL || n_tris > BREP_VKCE_MAX_TRIS || reset_acc > 1ULL) {
    return BREP_ERR_DEGENERATE;
  }
  if (reset_acc == 0ULL) {
    if (acc->n_tris > BREP_VKCE_MAX_TRIS || acc->n_tris + n_tris > BREP_VKCE_MAX_TRIS) {
      return BREP_ERR_CAPACITY;
    }
    if (((u64)acc->vol6.hi + BREP_VKCE_SHELL_HI_MAX) > BREP_VKCE_SHELL_HI_SPAN) {
      return BREP_ERR_DEGENERATE;
    }
    if (acc->vol6_err.hi < 0LL || (u64)acc->vol6_err.hi > BREP_VKCE_SHELL_HI_MAX) {
      return BREP_ERR_DEGENERATE;
    }
    if (acc->area2_sq.hi < 0LL || (u64)acc->area2_sq.hi > BREP_VKCE_SHELL_HI_MAX) {
      return BREP_ERR_DEGENERATE;
    }
    if (acc->area2_lo.hi < 0LL || (u64)acc->area2_lo.hi > BREP_VKCE_SHELL_HI_MAX) {
      return BREP_ERR_DEGENERATE;
    }
    if (acc->area2_hi.hi < 0LL || (u64)acc->area2_hi.hi > BREP_VKCE_SHELL_HI_MAX) {
      return BREP_ERR_DEGENERATE;
    }
  }
  u64 k = 0ULL;
  while (k < n_tris) {
    if (((u64)tris[k].x0 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].y0 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].z0 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].x1 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].y1 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].z1 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].x2 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].y2 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (((u64)tris[k].z2 + BREP_VKCE_COORD_BOUND) > BREP_VKCE_COORD_SPAN)
      return BREP_ERR_DEGENERATE;
    if (tris[k].eps_chord > BREP_VKCE_COORD_BOUND) return BREP_ERR_DEGENERATE;
    k = k + 1ULL;
  }
  if (reset_acc == 1ULL) {
    acc->vol6.lo = 0ULL; acc->vol6.hi = 0LL;
    acc->vol6_lo.lo = 0ULL; acc->vol6_lo.hi = 0LL;
    acc->vol6_hi.lo = 0ULL; acc->vol6_hi.hi = 0LL;
    acc->area2_sq.lo = 0ULL; acc->area2_sq.hi = 0LL;
    acc->area2_lo.lo = 0ULL; acc->area2_lo.hi = 0LL;
    acc->area2_hi.lo = 0ULL; acc->area2_hi.hi = 0LL;
    acc->vol6_err.lo = 0ULL; acc->vol6_err.hi = 0LL;
    acc->n_tris = 0ULL;
    acc->pad = 0ULL;
  }
  k = 0ULL;
  while (k < n_tris) {
    i64 x0 = tris[k].x0; i64 y0 = tris[k].y0; i64 z0 = tris[k].z0;
    i64 x1 = tris[k].x1; i64 y1 = tris[k].y1; i64 z1 = tris[k].z1;
    i64 x2 = tris[k].x2; i64 y2 = tris[k].y2; i64 z2 = tris[k].z2;
    u64 eps = tris[k].eps_chord;
    i64 cx = y1 * z2 - z1 * y2;
    i64 cy = z1 * x2 - x1 * z2;
    i64 cz = x1 * y2 - y1 * x2;
    i64 det = x0 * cx + y0 * cy + z0 * cz;
    i64 det_hi = 0LL;
    if (det < 0LL) det_hi = 0LL - 1LL;
    brep_vkce_add_i128(&acc->vol6, (u64)det, det_hi);
    i64 ax = x1 - x0; i64 ay = y1 - y0; i64 az = z1 - z0;
    i64 bx = x2 - x0; i64 by = y2 - y0; i64 bz = z2 - z0;
    i64 nx = ay * bz - az * by;
    i64 ny = az * bx - ax * bz;
    i64 nz = ax * by - ay * bx;
    u64 n_sq = (u64)(nx * nx) + (u64)(ny * ny) + (u64)(nz * nz);
    brep_vkce_add_i128(&acc->area2_sq, n_sq, 0LL);
    u64 s = brep_vkce_isqrt64(n_sq);
    u64 s_ceil = s;
    if (s * s < n_sq) s_ceil = s + 1ULL;
    u64 dv6 = 3ULL * eps * s_ceil;
    brep_vkce_add_i128(&acc->vol6_err, dv6, 0LL);
    brep_vkce_add_i128(&acc->area2_lo, s, 0LL);
    u64 aax = (u64)ax; if (ax < 0LL) aax = (u64)(0LL - ax);
    u64 aay = (u64)ay; if (ay < 0LL) aay = (u64)(0LL - ay);
    u64 aaz = (u64)az; if (az < 0LL) aaz = (u64)(0LL - az);
    u64 abx = (u64)bx; if (bx < 0LL) abx = (u64)(0LL - bx);
    u64 aby = (u64)by; if (by < 0LL) aby = (u64)(0LL - by);
    u64 abz = (u64)bz; if (bz < 0LL) abz = (u64)(0LL - bz);
    u64 l1 = aax + aay + aaz + abx + aby + abz;
    u64 da2 = s_ceil + 2ULL * eps * l1;
    brep_vkce_add_i128(&acc->area2_hi, da2, 0LL);
    k = k + 1ULL;
  }
  acc->vol6_lo.lo = acc->vol6.lo; acc->vol6_lo.hi = acc->vol6.hi;
  brep_vkce_sub_i128(&acc->vol6_lo, acc->vol6_err.lo, acc->vol6_err.hi);
  acc->vol6_hi.lo = acc->vol6.lo; acc->vol6_hi.hi = acc->vol6.hi;
  brep_vkce_add_i128(&acc->vol6_hi, acc->vol6_err.lo, acc->vol6_err.hi);
  acc->n_tris = acc->n_tris + n_tris;
  return BREP_OK;
}

/* 17. [EXPORT] Multi-shell outer/cavity volume, area, & tight AABB aggregator (BREP_WITH_VOIDS). */
u64 brep_vkce_merge_shell_vol_bounds(const BrepVkceShellDesc *shells, u64 n_shells,
                                     BrepVkceMergedSolid *out) {
  if ((u64)shells == 0ULL || (u64)out == 0ULL) return BREP_ERR_DEGENERATE;
  if (n_shells == 0ULL || n_shells > BREP_VKCE_MAX_SHELLS) return BREP_ERR_DEGENERATE;
  u64 v_lo = 0ULL; i64 v_hi = 0LL;
  u64 e_lo = 0ULL; i64 e_hi = 0LL;
  u64 al_lo = 0ULL; i64 al_hi = 0LL;
  u64 ah_lo = 0ULL; i64 ah_hi = 0LL;
  i64 min_x = 0LL; i64 min_y = 0LL; i64 min_z = 0LL;
  i64 max_x = 0LL; i64 max_y = 0LL; i64 max_z = 0LL;
  u64 n_outer = 0ULL;
  u64 n_cavity = 0ULL;
  u64 k = 0ULL;
  while (k < n_shells) {
    u64 cav = shells[k].is_cavity;
    if (cav > 1ULL) return BREP_ERR_DEGENERATE;
    u64 sv_lo = shells[k].vol6.lo; i64 sv_hi = shells[k].vol6.hi;
    u64 se_lo = shells[k].vol6_err.lo; i64 se_hi = shells[k].vol6_err.hi;
    u64 sal_lo = shells[k].area2_lo.lo; i64 sal_hi = shells[k].area2_lo.hi;
    u64 sah_lo = shells[k].area2_hi.lo; i64 sah_hi = shells[k].area2_hi.hi;
    if (((u64)sv_hi + BREP_VKCE_SHELL_HI_MAX) > BREP_VKCE_SHELL_HI_SPAN) {
      return BREP_ERR_DEGENERATE;
    }
    if (se_hi < 0LL || (u64)se_hi > BREP_VKCE_SHELL_HI_MAX) return BREP_ERR_DEGENERATE;
    if (sal_hi < 0LL || (u64)sal_hi > BREP_VKCE_SHELL_HI_MAX) return BREP_ERR_DEGENERATE;
    if (sah_hi < 0LL || (u64)sah_hi > BREP_VKCE_SHELL_HI_MAX) return BREP_ERR_DEGENERATE;
    if (sah_hi < sal_hi || (sah_hi == sal_hi && sah_lo < sal_lo)) return BREP_ERR_DEGENERATE;
    i64 sx0 = shells[k].min_x; i64 sy0 = shells[k].min_y; i64 sz0 = shells[k].min_z;
    i64 sx1 = shells[k].max_x; i64 sy1 = shells[k].max_y; i64 sz1 = shells[k].max_z;
    if (((u64)sx0 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)sy0 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)sz0 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)sx1 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)sy1 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (((u64)sz1 + BREP_VKCE_UV_BOUND) > BREP_VKCE_UV_SPAN) return BREP_ERR_DEGENERATE;
    if (sx0 > sx1 || sy0 > sy1 || sz0 > sz1) return BREP_ERR_DEGENERATE;
    if (cav == 0ULL) {
      if (sv_hi < 0LL || (sv_hi == 0LL && sv_lo == 0ULL)) return BREP_ERR_CERT_FAIL;
      if (n_outer == 0ULL) {
        min_x = sx0; min_y = sy0; min_z = sz0;
        max_x = sx1; max_y = sy1; max_z = sz1;
      } else {
        if (sx0 < min_x) min_x = sx0;
        if (sy0 < min_y) min_y = sy0;
        if (sz0 < min_z) min_z = sz0;
        if (sx1 > max_x) max_x = sx1;
        if (sy1 > max_y) max_y = sy1;
        if (sz1 > max_z) max_z = sz1;
      }
      n_outer = n_outer + 1ULL;
    } else {
      if (sv_hi >= 0LL) return BREP_ERR_CERT_FAIL;
      n_cavity = n_cavity + 1ULL;
    }
    u64 nv_lo = v_lo + sv_lo; i64 vc = 0LL; if (nv_lo < sv_lo) vc = 1LL;
    v_lo = nv_lo; v_hi = v_hi + sv_hi + vc;
    u64 ne_lo = e_lo + se_lo; i64 ec = 0LL; if (ne_lo < se_lo) ec = 1LL;
    e_lo = ne_lo; e_hi = e_hi + se_hi + ec;
    u64 nal_lo = al_lo + sal_lo; i64 alc = 0LL; if (nal_lo < sal_lo) alc = 1LL;
    al_lo = nal_lo; al_hi = al_hi + sal_hi + alc;
    u64 nah_lo = ah_lo + sah_lo; i64 ahc = 0LL; if (nah_lo < sah_lo) ahc = 1LL;
    ah_lo = nah_lo; ah_hi = ah_hi + sah_hi + ahc;
    k = k + 1ULL;
  }
  if (n_outer == 0ULL) return BREP_ERR_CERT_FAIL;
  if (v_hi < 0LL || (v_hi == 0LL && v_lo == 0ULL)) return BREP_ERR_CERT_FAIL;
  k = 0ULL;
  while (k < n_shells) {
    if (shells[k].is_cavity == 1ULL) {
      if (shells[k].min_x < min_x || shells[k].max_x > max_x ||
          shells[k].min_y < min_y || shells[k].max_y > max_y ||
          shells[k].min_z < min_z || shells[k].max_z > max_z) {
        return BREP_ERR_CERT_FAIL;
      }
    }
    k = k + 1ULL;
  }
  out->total_vol6.lo = v_lo; out->total_vol6.hi = v_hi;
  out->total_vol6_lo.lo = v_lo; out->total_vol6_lo.hi = v_hi;
  brep_vkce_sub_i128(&out->total_vol6_lo, e_lo, e_hi);
  out->total_vol6_hi.lo = v_lo; out->total_vol6_hi.hi = v_hi;
  brep_vkce_add_i128(&out->total_vol6_hi, e_lo, e_hi);
  out->total_area2_lo.lo = al_lo; out->total_area2_lo.hi = al_hi;
  out->total_area2_hi.lo = ah_lo; out->total_area2_hi.hi = ah_hi;
  out->min_x = min_x; out->min_y = min_y; out->min_z = min_z;
  out->max_x = max_x; out->max_y = max_y; out->max_z = max_z;
  out->n_outer = n_outer;
  out->n_cavity = n_cavity;
  return BREP_OK;
}
"

def brepVKernelCurvedEvalMod : Module :=
  { fns := brepVKernelCurvedEval_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
