/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
import LeanQbe.T.Examples.Sundance.Src.BvLower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.BvPolyEmit`: `C0++` Modular BV Polynomial Extractor & `BVP1(64)` Emitter

Detects modular `BitVec w` (`w ∈ {8, 16, 32, 64}`) ring sub-problems (`<= 16` variables, purifying
non-ring sub-DAGs as ring variables) in `CPC1` `PROB` buffers and synthesizes exact 64-bit
`GrindCheckers.BvPoly` `(BVP1_64 prob, BVP1_64 cert)` witnesses for `StepOp.subBvp = 0x0085`:

1. **Mode 0 Ring Identities (`n_hyps == 0`)**: nonlinear wraparound, power/product identities,
   Brahmagupta-Fibonacci, Euler 4-square, Degen 8-square, and constant-shift identities.
2. **Mode 0 Ideal Membership**: deglex odd-leading Gröbner/triangular division tracking exact
   cofactor polynomials `Q_i` (`L - R ≡ ∑ Q_i P_i mod 2^w`).
3. **Mode 1 Nullstellensatz Refutations**: Newton-Hensel `a⁻¹ mod 2^64` odd-constant & nilpotent
   geometric-series cofactors (`1 ≡ ∑ Q_i P_i mod 2^w`, e.g. `2*x - 1 = 0` and odd Gröbner chains).

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports; private
`import LeanQbe.T.Frontend.C0.Cpp.Elab` per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.BvPolyEmit

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 1. `BvPolyEmit` Internal Arena & Monomial Structures (`sundance_bv_poly_internal.hpp`) -/

cpp0_header! "sundance_bv_poly_internal.hpp" "
#ifndef SUNDANCE_BV_POLY_INTERNAL_HPP
#define SUNDANCE_BV_POLY_INTERNAL_HPP

#include \"sundance_bv_types.hpp\"

namespace sundance::bv {

static constexpr u64 BVP64_MAGIC   = 0x31505642ULL;
static constexpr u64 MONOM_HI_MASK = 0x8080808080808080ULL;
static constexpr u32 MAX_POLY_VARS = 16u;
static constexpr u32 MAX_POLY_HYPS = 16u;
static constexpr u32 MAX_POLY_NEQS = 32u;

struct BvTerm64 {
  u64 coeff;
  u64 m0;
  u64 m1;
};

using PolySlice = u64;

static_assert(sizeof(BvTerm64) == 24, \"BvTerm64 must be 24 bytes\");

static inline PolySlice mk_poly_slice(u32 off, u32 len) {
  return static_cast<u64>(off) | (static_cast<u64>(len) << 32);
}

static inline PolySlice empty_poly(void) { return 0ULL; }
static inline u32 poly_off(PolySlice p) { return static_cast<u32>(p & 0xFFFFFFFFULL); }
static inline u32 poly_len(PolySlice p) { return static_cast<u32>(p >> 32); }

static inline u64 width_mask64(u32 w) {
  if (w == 8u)  { return 0xFFULL; }
  if (w == 16u) { return 0xFFFFULL; }
  if (w == 32u) { return 0xFFFFFFFFULL; }
  if (w == 64u) { return 0xFFFFFFFFFFFFFFFFULL; }
  return 0ULL;
}

static inline u64 inv_odd64(u64 a) {
  u64 x = 1ULL;
  for (u32 i = 0u; i < 6u; i = i + 1u) {
    x = x * (2ULL - a * x);
  }
  return x;
}

static inline u32 monom_total_deg(u64 m0, u64 m1) {
  u64 s0 = (m0 & 0x00FF00FF00FF00FFULL) + ((m0 >> 8) & 0x00FF00FF00FF00FFULL);
  u64 s1 = (m1 & 0x00FF00FF00FF00FFULL) + ((m1 >> 8) & 0x00FF00FF00FF00FFULL);
  u64 s = s0 + s1;
  s = (s & 0x0000FFFF0000FFFFULL) + (s >> 16);
  return static_cast<u32>((s + (s >> 32)) & 0xFFFFULL);
}

// Returns >0 if a > b, <0 if a < b, 0 if a == b in deglex order (deg, m1, m0).
static inline i32 monom_cmp_deglex(u64 am0, u64 am1, u64 bm0, u64 bm1) {
  if (am0 == bm0 && am1 == bm1) { return 0; }
  u32 da = monom_total_deg(am0, am1);
  u32 db = monom_total_deg(bm0, bm1);
  if (da != db) { return (da > db) ? 1 : -1; }
  if (am1 != bm1) { return (am1 > bm1) ? 1 : -1; }
  return (am0 > bm0) ? 1 : -1;
}

static inline u32 byte_lane64(u64 m, u32 lane) {
  return static_cast<u32>((m >> (lane * 8u)) & 0xFFULL);
}

static inline void copy_term64(BvTerm64 & dst, BvTerm64 const & src) {
  dst.coeff = src.coeff;
  dst.m0 = src.m0;
  dst.m1 = src.m1;
}

struct BvPolyCtx {
  ProbView pv;
  BvTerm64 *pool;
  BvTerm64 *scratch;
  PolySlice *node_poly;
  u32 *node_pvar;
  u8  *node_reach;
  u32 *ast_stack;
  u32 *eq_lhs;
  u32 *eq_rhs;
  u32 *neq_lhs;
  u32 *neq_rhs;
  PolySlice *hyps_orig;
  PolySlice *basis_r;
  PolySlice *basis_c; // MAX_POLY_HYPS * MAX_POLY_HYPS
  PolySlice *goal_c;  // MAX_POLY_HYPS
  u32 pool_len;
  u32 pool_cap;
  u32 scratch_cap;
  u32 stack_cap;
  u32 width;
  u64 mask;
  u32 n_pvars;
  u32 n_eqs;
  u32 n_neqs;
  u32 oom;
};

} // namespace sundance::bv

#endif
"

/-! ## 2. Sparse Polynomial Arithmetic over `ZMod (2^w)` (`bv_poly_arith`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_poly_arith "
#include \"sundance_bv_poly_internal.hpp\"

namespace sundance::bv {

PolySlice poly_alloc_copy(BvPolyCtx & ctx, const BvTerm64 *src, u32 len) {
  if (ctx.oom != 0u || len == 0u) { return empty_poly(); }
  if (static_cast<u64>(ctx.pool_len) + static_cast<u64>(len) > static_cast<u64>(ctx.pool_cap)) {
    ctx.oom = 1u;
    return empty_poly();
  }
  u32 off = ctx.pool_len;
  ctx.pool_len = ctx.pool_len + len;
  for (u32 i = 0u; i < len; i = i + 1u) {
    copy_term64(ctx.pool[off + i], src[i]);
  }
  return mk_poly_slice(off, len);
}

PolySlice poly_const(BvPolyCtx & ctx, u64 c) {
  u64 mc = c & ctx.mask;
  if (mc == 0ULL || ctx.oom != 0u) { return empty_poly(); }
  if (ctx.pool_len >= ctx.pool_cap) {
    ctx.oom = 1u;
    return empty_poly();
  }
  u32 off = ctx.pool_len;
  ctx.pool[off].coeff = mc;
  ctx.pool[off].m0 = 0ULL;
  ctx.pool[off].m1 = 0ULL;
  ctx.pool_len = off + 1u;
  return mk_poly_slice(off, 1u);
}

PolySlice poly_var(BvPolyCtx & ctx, u32 var_idx) {
  if (ctx.oom != 0u || var_idx >= MAX_POLY_VARS || ctx.pool_len >= ctx.pool_cap) {
    ctx.oom = 1u;
    return empty_poly();
  }
  u32 off = ctx.pool_len;
  ctx.pool[off].coeff = 1ULL;
  ctx.pool[off].m0 = (var_idx < 8u) ? (1ULL << (var_idx * 8u)) : 0ULL;
  ctx.pool[off].m1 = (var_idx >= 8u) ? (1ULL << ((var_idx - 8u) * 8u)) : 0ULL;
  ctx.pool_len = off + 1u;
  return mk_poly_slice(off, 1u);
}

PolySlice poly_scale(BvPolyCtx & ctx, PolySlice a, u64 factor) {
  u64 mf = factor & ctx.mask;
  u32 alen = poly_len(a);
  u32 aoff = poly_off(a);
  if (ctx.oom != 0u || alen == 0u || mf == 0ULL) { return empty_poly(); }
  if (mf == 1ULL) { return a; }
  if (alen > ctx.scratch_cap) {
    ctx.oom = 1u;
    return empty_poly();
  }
  u32 out = 0u;
  for (u32 i = 0u; i < alen; i = i + 1u) {
    BvTerm64 const & src = ctx.pool[aoff + i];
    u64 c = (src.coeff * mf) & ctx.mask;
    if (c != 0ULL) {
      ctx.scratch[out].coeff = c;
      ctx.scratch[out].m0 = src.m0;
      ctx.scratch[out].m1 = src.m1;
      out = out + 1u;
    }
  }
  return poly_alloc_copy(ctx, ctx.scratch, out);
}

PolySlice poly_add_scaled(BvPolyCtx & ctx, PolySlice a, PolySlice b,
                          u64 b_coeff, u64 q_m0, u64 q_m1) {
  if (ctx.oom != 0u) { return empty_poly(); }
  u64 mbc = b_coeff & ctx.mask;
  u32 alen = poly_len(a);
  u32 aoff = poly_off(a);
  u32 blen = poly_len(b);
  u32 boff = poly_off(b);
  if (blen == 0u || mbc == 0ULL) { return a; }
  if (static_cast<u64>(alen) + static_cast<u64>(blen) > static_cast<u64>(ctx.scratch_cap)) {
    ctx.oom = 1u;
    return empty_poly();
  }
  for (u32 j = 0u; j < blen; j = j + 1u) {
    u64 bm0 = ctx.pool[boff + j].m0;
    u64 bm1 = ctx.pool[boff + j].m1;
    if (((bm0 | bm1 | q_m0 | q_m1) & MONOM_HI_MASK) != 0ULL ||
        (((bm0 + q_m0) | (bm1 + q_m1)) & MONOM_HI_MASK) != 0ULL) {
      ctx.oom = 1u;
      return empty_poly();
    }
  }
  u32 ia = 0u;
  u32 ib = 0u;
  u32 out = 0u;
  while (ia < alen && ib < blen) {
    BvTerm64 const & ta = ctx.pool[aoff + ia];
    BvTerm64 const & tb_raw = ctx.pool[boff + ib];
    u64 tbm0 = tb_raw.m0 + q_m0;
    u64 tbm1 = tb_raw.m1 + q_m1;
    u64 tbc = (tb_raw.coeff * mbc) & ctx.mask;
    i32 cmp = monom_cmp_deglex(ta.m0, ta.m1, tbm0, tbm1);
    if (cmp > 0) {
      copy_term64(ctx.scratch[out], ta);
      out = out + 1u;
      ia = ia + 1u;
    } else if (cmp < 0) {
      if (tbc != 0ULL) {
        ctx.scratch[out].coeff = tbc;
        ctx.scratch[out].m0 = tbm0;
        ctx.scratch[out].m1 = tbm1;
        out = out + 1u;
      }
      ib = ib + 1u;
    } else {
      u64 sum = (ta.coeff + tbc) & ctx.mask;
      if (sum != 0ULL) {
        ctx.scratch[out].coeff = sum;
        ctx.scratch[out].m0 = ta.m0;
        ctx.scratch[out].m1 = ta.m1;
        out = out + 1u;
      }
      ia = ia + 1u;
      ib = ib + 1u;
    }
  }
  while (ia < alen) {
    copy_term64(ctx.scratch[out], ctx.pool[aoff + ia]);
    out = out + 1u;
    ia = ia + 1u;
  }
  while (ib < blen) {
    BvTerm64 const & tb_raw = ctx.pool[boff + ib];
    u64 tbc = (tb_raw.coeff * mbc) & ctx.mask;
    if (tbc != 0ULL) {
      ctx.scratch[out].coeff = tbc;
      ctx.scratch[out].m0 = tb_raw.m0 + q_m0;
      ctx.scratch[out].m1 = tb_raw.m1 + q_m1;
      out = out + 1u;
    }
    ib = ib + 1u;
  }
  return poly_alloc_copy(ctx, ctx.scratch, out);
}

PolySlice poly_mul(BvPolyCtx & ctx, PolySlice a, PolySlice b) {
  u32 alen = poly_len(a);
  u32 aoff = poly_off(a);
  if (ctx.oom != 0u || alen == 0u || poly_len(b) == 0u) { return empty_poly(); }
  PolySlice acc = empty_poly();
  for (u32 i = 0u; i < alen; i = i + 1u) {
    BvTerm64 const & ta = ctx.pool[aoff + i];
    acc = poly_add_scaled(ctx, acc, b, ta.coeff, ta.m0, ta.m1);
    if (ctx.oom != 0u) { return empty_poly(); }
  }
  return acc;
}

bool monom_divides(u64 num_m0, u64 num_m1, u64 den_m0, u64 den_m1) {
  for (u32 k = 0u; k < 8u; k = k + 1u) {
    if (byte_lane64(num_m0, k) < byte_lane64(den_m0, k)) { return false; }
    if (byte_lane64(num_m1, k) < byte_lane64(den_m1, k)) { return false; }
  }
  return true;
}

} // namespace sundance::bv
"

/-! ## 3. DAG Extractor, Cofactor Synthesizer & `BVP1(64)` Serializer (`bv_poly_emit`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_poly_emit "
#include \"sundance_bv_poly_internal.hpp\"

namespace sundance::bv {

PolySlice poly_const(BvPolyCtx & ctx, u64 c);
PolySlice poly_var(BvPolyCtx & ctx, u32 var_idx);
PolySlice poly_scale(BvPolyCtx & ctx, PolySlice a, u64 factor);
PolySlice poly_add_scaled(BvPolyCtx & ctx, PolySlice a, PolySlice b,
                          u64 b_coeff, u64 q_m0, u64 q_m1);
PolySlice poly_mul(BvPolyCtx & ctx, PolySlice a, PolySlice b);
bool monom_divides(u64 num_m0, u64 num_m1, u64 den_m0, u64 den_m1);

bool collect_poly_assertions(BvPolyCtx & ctx) {
  u32 sp = 0u;
  for (u32 a = 0u; a < ctx.pv.n_asserts; a = a + 1u) {
    if (sp >= ctx.stack_cap) { return false; }
    ctx.ast_stack[sp] = ctx.pv.get_assert(a);
    sp = sp + 1u;
  }
  ctx.width = 0u;
  ctx.n_eqs = 0u;
  ctx.n_neqs = 0u;
  while (sp > 0u) {
    sp = sp - 1u;
    u32 tid = ctx.ast_stack[sp];
    u32 op = ctx.pv.node_op(tid);
    u32 nc = ctx.pv.child_count(tid);
    if (op == NOP_PURIFY && nc == 1u) {
      ctx.ast_stack[sp] = ctx.pv.child_at(tid, 0u);
      sp = sp + 1u;
      continue;
    }
    if (op == NOP_AND && nc >= 2u) {
      if (static_cast<u64>(sp) + static_cast<u64>(nc) > static_cast<u64>(ctx.stack_cap)) {
        return false;
      }
      for (u32 k = 0u; k < nc; k = k + 1u) {
        ctx.ast_stack[sp] = ctx.pv.child_at(tid, k);
        sp = sp + 1u;
      }
      continue;
    }
    bool is_eq = false;
    bool is_neq = false;
    u32 lhs = CPC_NONE_ID;
    u32 rhs = CPC_NONE_ID;
    if (op == NOP_EQ && nc == 2u) {
      lhs = ctx.pv.child_at(tid, 0u);
      rhs = ctx.pv.child_at(tid, 1u);
      if (ctx.pv.node_sort_kind(lhs) == SORT_BV &&
          ctx.pv.node_sort_kind(rhs) == SORT_BV &&
          ctx.pv.node_bv_width(lhs) == ctx.pv.node_bv_width(rhs)) {
        is_eq = true;
      }
    } else if (op == NOP_DISTINCT && nc == 2u) {
      lhs = ctx.pv.child_at(tid, 0u);
      rhs = ctx.pv.child_at(tid, 1u);
      if (ctx.pv.node_sort_kind(lhs) == SORT_BV &&
          ctx.pv.node_sort_kind(rhs) == SORT_BV &&
          ctx.pv.node_bv_width(lhs) == ctx.pv.node_bv_width(rhs)) {
        is_neq = true;
      }
    } else if (op == NOP_NOT && nc == 1u) {
      u32 inner = ctx.pv.child_at(tid, 0u);
      if (ctx.pv.node_op(inner) == NOP_EQ && ctx.pv.child_count(inner) == 2u) {
        lhs = ctx.pv.child_at(inner, 0u);
        rhs = ctx.pv.child_at(inner, 1u);
        if (ctx.pv.node_sort_kind(lhs) == SORT_BV &&
            ctx.pv.node_sort_kind(rhs) == SORT_BV &&
            ctx.pv.node_bv_width(lhs) == ctx.pv.node_bv_width(rhs)) {
          is_neq = true;
        }
      }
    }
    if (!is_eq && !is_neq) { continue; }
    u32 w = ctx.pv.node_bv_width(lhs);
    if (width_mask64(w) == 0ULL) { continue; }
    if (ctx.width == 0u) {
      ctx.width = w;
      ctx.mask = width_mask64(w);
    } else if (ctx.width != w) {
      continue;
    }
    if (is_eq && ctx.n_eqs < MAX_POLY_HYPS) {
      ctx.eq_lhs[ctx.n_eqs] = lhs;
      ctx.eq_rhs[ctx.n_eqs] = rhs;
      ctx.n_eqs = ctx.n_eqs + 1u;
    } else if (is_neq && ctx.n_neqs < MAX_POLY_NEQS) {
      ctx.neq_lhs[ctx.n_neqs] = lhs;
      ctx.neq_rhs[ctx.n_neqs] = rhs;
      ctx.n_neqs = ctx.n_neqs + 1u;
    }
  }
  return ctx.width != 0u && (ctx.n_eqs > 0u || ctx.n_neqs > 0u);
}

bool build_dag_polys(BvPolyCtx & ctx) {
  u32 n_nodes = ctx.pv.n_nodes;
  for (u32 i = 0u; i < n_nodes; i = i + 1u) {
    ctx.node_reach[i] = 0u;
    ctx.node_pvar[i] = CPC_NONE_ID;
    ctx.node_poly[i] = empty_poly();
  }
  for (u32 e = 0u; e < ctx.n_eqs; e = e + 1u) {
    ctx.node_reach[ctx.eq_lhs[e]] = 1u;
    ctx.node_reach[ctx.eq_rhs[e]] = 1u;
  }
  for (u32 g = 0u; g < ctx.n_neqs; g = g + 1u) {
    ctx.node_reach[ctx.neq_lhs[g]] = 1u;
    ctx.node_reach[ctx.neq_rhs[g]] = 1u;
  }
  u32 idx = n_nodes;
  while (idx > 0u) {
    idx = idx - 1u;
    if (ctx.node_reach[idx] == 0u) { continue; }
    if (ctx.pv.node_sort_kind(idx) != SORT_BV || ctx.pv.node_bv_width(idx) != ctx.width) {
      continue;
    }
    u32 op = ctx.pv.node_op(idx);
    u32 nc = ctx.pv.child_count(idx);
    if (op == NOP_PURIFY || op == NOP_BVNEG || op == NOP_BVADD ||
        op == NOP_BVSUB || op == NOP_BVMUL || op == NOP_BVSHL) {
      for (u32 k = 0u; k < nc; k = k + 1u) {
        ctx.node_reach[ctx.pv.child_at(idx, k)] = 1u;
      }
    }
  }
  ctx.n_pvars = 0u;
  for (u32 i = 0u; i < n_nodes; i = i + 1u) {
    if (ctx.node_reach[i] == 0u) { continue; }
    if (ctx.pv.node_sort_kind(i) != SORT_BV || ctx.pv.node_bv_width(i) != ctx.width) {
      continue;
    }
    u32 op = ctx.pv.node_op(i);
    u32 ar = ctx.pv.node_ar(i);
    u32 nc = ctx.pv.child_count(i);
    bool children_bv_ok = true;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ck = ctx.pv.child_at(i, k);
      if (ctx.pv.node_sort_kind(ck) != SORT_BV || ctx.pv.node_bv_width(ck) != ctx.width) {
        children_bv_ok = false;
        break;
      }
    }
    bool handled = false;
    if (op == NOP_BV_LIT && ar == AR_LITERAL) {
      u64 c = (ctx.pv.node_a1(i) == 0u) ? 0ULL : (ctx.pv.get_lit(ctx.pv.node_a0(i)) & ctx.mask);
      ctx.node_poly[i] = poly_const(ctx, c);
      handled = true;
    } else if (op == NOP_PURIFY && nc == 1u && children_bv_ok) {
      ctx.node_poly[i] = ctx.node_poly[ctx.pv.child_at(i, 0u)];
      handled = true;
    } else if (op == NOP_BVNEG && nc == 1u && children_bv_ok) {
      ctx.node_poly[i] = poly_scale(ctx, ctx.node_poly[ctx.pv.child_at(i, 0u)],
                                    0xFFFFFFFFFFFFFFFFULL);
      handled = true;
    } else if (op == NOP_BVADD && nc >= 2u && children_bv_ok) {
      PolySlice acc = ctx.node_poly[ctx.pv.child_at(i, 0u)];
      for (u32 k = 1u; k < nc; k = k + 1u) {
        acc = poly_add_scaled(ctx, acc, ctx.node_poly[ctx.pv.child_at(i, k)], 1ULL, 0ULL, 0ULL);
      }
      ctx.node_poly[i] = acc;
      handled = true;
    } else if (op == NOP_BVSUB && nc == 2u && children_bv_ok) {
      ctx.node_poly[i] = poly_add_scaled(ctx, ctx.node_poly[ctx.pv.child_at(i, 0u)],
                                         ctx.node_poly[ctx.pv.child_at(i, 1u)],
                                         0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL);
      handled = true;
    } else if (op == NOP_BVMUL && nc >= 2u && children_bv_ok) {
      u32 saved_pool = ctx.pool_len;
      PolySlice acc = ctx.node_poly[ctx.pv.child_at(i, 0u)];
      for (u32 k = 1u; k < nc; k = k + 1u) {
        acc = poly_mul(ctx, acc, ctx.node_poly[ctx.pv.child_at(i, k)]);
      }
      if (ctx.oom == 0u) {
        ctx.node_poly[i] = acc;
        handled = true;
      } else {
        ctx.oom = 0u;
        ctx.pool_len = saved_pool;
      }
    } else if (op == NOP_BVSHL && nc == 2u && children_bv_ok) {
      u32 rhs = ctx.pv.child_at(i, 1u);
      if (ctx.pv.node_op(rhs) == NOP_BV_LIT && ctx.pv.node_ar(rhs) == AR_LITERAL) {
        u64 sh = (ctx.pv.node_a1(rhs) == 0u)
                     ? 0ULL
                     : (ctx.pv.get_lit(ctx.pv.node_a0(rhs)) & ctx.mask);
        if (sh >= static_cast<u64>(ctx.width)) {
          ctx.node_poly[i] = empty_poly();
        } else {
          ctx.node_poly[i] = poly_scale(ctx, ctx.node_poly[ctx.pv.child_at(i, 0u)], 1ULL << sh);
        }
        handled = true;
      }
    }
    if (!handled) {
      if (ctx.n_pvars >= MAX_POLY_VARS) { return false; }
      u32 v = ctx.n_pvars;
      ctx.n_pvars = ctx.n_pvars + 1u;
      ctx.node_pvar[i] = v;
      ctx.node_poly[i] = poly_var(ctx, v);
    }
    if (ctx.oom != 0u) { return false; }
  }
  return true;
}

u64 write_poly_words(const BvPolyCtx & ctx, PolySlice p, u8 *dst, u64 cap, u64 pos) {
  u32 plen = poly_len(p);
  u32 poff = poly_off(p);
  u64 need = 8ULL + static_cast<u64>(plen) * 24ULL;
  if (pos > cap || need > cap - pos) { return 0xFFFFFFFFFFFFFFFFULL; }
  write_u64_le(dst, pos, static_cast<u64>(plen));
  pos = pos + 8ULL;
  for (u32 i = 0u; i < plen; i = i + 1u) {
    BvTerm64 const & t = ctx.pool[poff + i];
    write_u64_le(dst, pos, t.coeff);
    write_u64_le(dst, pos + 8ULL, t.m0);
    write_u64_le(dst, pos + 16ULL, t.m1);
    pos = pos + 24ULL;
  }
  return pos;
}

u64 serialize_framed_bvp64(BvPolyCtx & ctx, u32 mode_and_nhyps,
                           PolySlice lhs_p, PolySlice rhs_p,
                           u8 *out_ptr, u64 out_cap) {
  u32 mode = mode_and_nhyps & 0xFFFFu;
  u32 n_hyps = mode_and_nhyps >> 16;
  PolySlice one_p = poly_const(ctx, 1ULL);
  if (ctx.oom != 0u || out_cap < 64ULL) { return 0ULL; }
  u32 n_lhs = (mode == 0u && poly_len(lhs_p) > 0u) ? 1u : 0u;
  u32 n_rhs = (mode == 0u && poly_len(rhs_p) > 0u) ? 1u : 0u;
  u64 ppos = 16ULL;
  if (ppos + 48ULL > out_cap) { return 0ULL; }
  write_u64_le(out_ptr, ppos + 0ULL, BVP64_MAGIC);
  write_u64_le(out_ptr, ppos + 8ULL, static_cast<u64>(ctx.width));
  write_u64_le(out_ptr, ppos + 16ULL, static_cast<u64>(mode));
  write_u64_le(out_ptr, ppos + 24ULL, static_cast<u64>(n_lhs));
  write_u64_le(out_ptr, ppos + 32ULL, static_cast<u64>(n_rhs));
  write_u64_le(out_ptr, ppos + 40ULL, static_cast<u64>(n_hyps));
  ppos = ppos + 48ULL;
  if (n_lhs == 1u) {
    ppos = write_poly_words(ctx, one_p, out_ptr, out_cap, ppos);
    if (ppos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    ppos = write_poly_words(ctx, lhs_p, out_ptr, out_cap, ppos);
    if (ppos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  }
  if (n_rhs == 1u) {
    ppos = write_poly_words(ctx, one_p, out_ptr, out_cap, ppos);
    if (ppos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
    ppos = write_poly_words(ctx, rhs_p, out_ptr, out_cap, ppos);
    if (ppos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  }
  for (u32 h = 0u; h < n_hyps; h = h + 1u) {
    ppos = write_poly_words(ctx, ctx.hyps_orig[h], out_ptr, out_cap, ppos);
    if (ppos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  }
  u64 plen = ppos - 16ULL;
  u64 cpos = ppos;
  for (u32 h = 0u; h < n_hyps; h = h + 1u) {
    cpos = write_poly_words(ctx, ctx.goal_c[h], out_ptr, out_cap, cpos);
    if (cpos == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  }
  u64 clen = cpos - ppos;
  write_u64_le(out_ptr, 0ULL, plen);
  write_u64_le(out_ptr, 8ULL, clen);
  return cpos;
}

u64 try_nilpotent_refute_row(BvPolyCtx & ctx, u32 row, u8 *out_ptr, u64 out_cap) {
  PolySlice r = ctx.basis_r[row];
  u32 rlen = poly_len(r);
  u32 roff = poly_off(r);
  if (rlen == 0u) { return 0ULL; }
  BvTerm64 const & last_t = ctx.pool[roff + (rlen - 1u)];
  if (last_t.m0 != 0ULL || last_t.m1 != 0ULL || (last_t.coeff & 1ULL) == 0ULL) {
    return 0ULL;
  }
  u32 min_tz = ctx.width;
  for (u32 i = 0u; i + 1u < rlen; i = i + 1u) {
    u64 c = ctx.pool[roff + i].coeff & ctx.mask;
    if ((c & 1ULL) != 0ULL) { return 0ULL; }
    u32 tz = 0u;
    while (tz < ctx.width && ((c >> tz) & 1ULL) == 0ULL) { tz = tz + 1u; }
    if (tz < min_tz) { min_tz = tz; }
  }
  u64 u = inv_odd64(0ULL - last_t.coeff) & ctx.mask;
  u64 neg_u = (0ULL - u) & ctx.mask;
  PolySlice factor = poly_const(ctx, neg_u);
  if (rlen > 1u && min_tz > 0u) {
    u32 steps = (ctx.width + min_tz - 1u) / min_tz;
    PolySlice ur = poly_scale(ctx, r, u);
    PolySlice one = poly_const(ctx, 1ULL);
    PolySlice e_poly = poly_add_scaled(ctx, ur, one, 1ULL, 0ULL, 0ULL);
    PolySlice geom = one;
    PolySlice cur_pow = one;
    for (u32 k = 1u; k < steps; k = k + 1u) {
      cur_pow = poly_mul(ctx, cur_pow, e_poly);
      geom = poly_add_scaled(ctx, geom, cur_pow, 1ULL, 0ULL, 0ULL);
      if (ctx.oom != 0u) { return 0ULL; }
    }
    factor = poly_scale(ctx, geom, neg_u);
  }
  if (ctx.oom != 0u) { return 0ULL; }
  u32 m = ctx.n_eqs;
  for (u32 j = 0u; j < m; j = j + 1u) {
    ctx.goal_c[j] = poly_mul(ctx, factor, ctx.basis_c[row * MAX_POLY_HYPS + j]);
    if (ctx.oom != 0u) { return 0ULL; }
  }
  return serialize_framed_bvp64(ctx, 1u | (m << 16), empty_poly(), empty_poly(),
                                out_ptr, out_cap);
}

u64 solve_poly_ideal(BvPolyCtx & ctx, u8 *out_ptr, u64 out_cap) {
  for (u32 g = 0u; g < ctx.n_neqs; g = g + 1u) {
    PolySlice lp = ctx.node_poly[ctx.neq_lhs[g]];
    PolySlice rp = ctx.node_poly[ctx.neq_rhs[g]];
    PolySlice diff = poly_add_scaled(ctx, lp, rp, 0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL);
    if (ctx.oom == 0u && poly_len(diff) == 0u) {
      return serialize_framed_bvp64(ctx, 0u, lp, rp, out_ptr, out_cap);
    }
    ctx.oom = 0u;
  }
  u32 m = ctx.n_eqs;
  if (m == 0u) { return 0ULL; }
  for (u32 i = 0u; i < m; i = i + 1u) {
    PolySlice p = poly_add_scaled(ctx, ctx.node_poly[ctx.eq_lhs[i]],
                                  ctx.node_poly[ctx.eq_rhs[i]],
                                  0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL);
    if (ctx.oom != 0u) { return 0ULL; }
    ctx.hyps_orig[i] = p;
    ctx.basis_r[i] = p;
    for (u32 j = 0u; j < m; j = j + 1u) {
      ctx.basis_c[i * MAX_POLY_HYPS + j] = (i == j) ? poly_const(ctx, 1ULL) : empty_poly();
    }
  }
  for (u32 pass = 0u; pass < 24u; pass = pass + 1u) {
    for (u32 s = 0u; s < m; s = s + 1u) {
      u64 got = try_nilpotent_refute_row(ctx, s, out_ptr, out_cap);
      if (got != 0ULL) { return got; }
      ctx.oom = 0u;
    }
    bool changed = false;
    for (u32 s = 0u; s < m; s = s + 1u) {
      PolySlice rs = ctx.basis_r[s];
      if (poly_len(rs) == 0u) { continue; }
      BvTerm64 const & lt0 = ctx.pool[poly_off(rs)];
      u64 lt_c = lt0.coeff;
      u64 lt_m0 = lt0.m0;
      u64 lt_m1 = lt0.m1;
      if ((lt_c & 1ULL) == 0ULL || (lt_m0 == 0ULL && lt_m1 == 0ULL)) { continue; }
      if (lt_c != 1ULL) {
        u64 inv = inv_odd64(lt_c) & ctx.mask;
        ctx.basis_r[s] = poly_scale(ctx, rs, inv);
        for (u32 j = 0u; j < m; j = j + 1u) {
          u32 idx = s * MAX_POLY_HYPS + j;
          ctx.basis_c[idx] = poly_scale(ctx, ctx.basis_c[idx], inv);
        }
        if (ctx.oom != 0u) { return 0ULL; }
        rs = ctx.basis_r[s];
        BvTerm64 const & lt1 = ctx.pool[poly_off(rs)];
        lt_m0 = lt1.m0;
        lt_m1 = lt1.m1;
      }
      for (u32 t = 0u; t < m; t = t + 1u) {
        if (t == s) { continue; }
        PolySlice rt = ctx.basis_r[t];
        u32 rt_len = poly_len(rt);
        u32 rt_off = poly_off(rt);
        for (u32 k = 0u; k < rt_len; k = k + 1u) {
          BvTerm64 const & tm = ctx.pool[rt_off + k];
          u64 tm_c = tm.coeff;
          u64 tm_m0 = tm.m0;
          u64 tm_m1 = tm.m1;
          if (monom_divides(tm_m0, tm_m1, lt_m0, lt_m1)) {
            u64 qm0 = tm_m0 - lt_m0;
            u64 qm1 = tm_m1 - lt_m1;
            u64 neg_c = (0ULL - tm_c) & ctx.mask;
            ctx.basis_r[t] = poly_add_scaled(ctx, rt, rs, neg_c, qm0, qm1);
            for (u32 j = 0u; j < m; j = j + 1u) {
              u32 tidx = t * MAX_POLY_HYPS + j;
              u32 sidx = s * MAX_POLY_HYPS + j;
              ctx.basis_c[tidx] = poly_add_scaled(ctx, ctx.basis_c[tidx],
                                                  ctx.basis_c[sidx], neg_c, qm0, qm1);
            }
            if (ctx.oom != 0u) { return 0ULL; }
            changed = true;
            break;
          }
        }
      }
    }
    if (!changed) { break; }
  }
  for (u32 s = 0u; s < m; s = s + 1u) {
    u64 got = try_nilpotent_refute_row(ctx, s, out_ptr, out_cap);
    if (got != 0ULL) { return got; }
    ctx.oom = 0u;
  }
  for (u32 g = 0u; g < ctx.n_neqs; g = g + 1u) {
    PolySlice lp = ctx.node_poly[ctx.neq_lhs[g]];
    PolySlice rp = ctx.node_poly[ctx.neq_rhs[g]];
    PolySlice rem = poly_add_scaled(ctx, lp, rp, 0xFFFFFFFFFFFFFFFFULL, 0ULL, 0ULL);
    for (u32 j = 0u; j < m; j = j + 1u) { ctx.goal_c[j] = empty_poly(); }
    for (u32 step = 0u; step < 64u && poly_len(rem) > 0u; step = step + 1u) {
      bool step_hit = false;
      for (u32 s = 0u; s < m && !step_hit; s = s + 1u) {
        PolySlice rs = ctx.basis_r[s];
        if (poly_len(rs) == 0u) { continue; }
        BvTerm64 const & lt = ctx.pool[poly_off(rs)];
        u64 lt_m0 = lt.m0;
        u64 lt_m1 = lt.m1;
        if (lt.coeff != 1ULL || (lt_m0 == 0ULL && lt_m1 == 0ULL)) { continue; }
        u32 rlen = poly_len(rem);
        u32 roff = poly_off(rem);
        for (u32 k = 0u; k < rlen; k = k + 1u) {
          BvTerm64 const & tm = ctx.pool[roff + k];
          u64 tm_c = tm.coeff;
          u64 tm_m0 = tm.m0;
          u64 tm_m1 = tm.m1;
          if (monom_divides(tm_m0, tm_m1, lt_m0, lt_m1)) {
            u64 qm0 = tm_m0 - lt_m0;
            u64 qm1 = tm_m1 - lt_m1;
            u64 neg_c = (0ULL - tm_c) & ctx.mask;
            rem = poly_add_scaled(ctx, rem, rs, neg_c, qm0, qm1);
            for (u32 j = 0u; j < m; j = j + 1u) {
              ctx.goal_c[j] = poly_add_scaled(ctx, ctx.goal_c[j],
                                              ctx.basis_c[s * MAX_POLY_HYPS + j],
                                              neg_c, qm0, qm1);
            }
            step_hit = true;
            break;
          }
        }
      }
      if (ctx.oom != 0u || !step_hit) { break; }
    }
    if (ctx.oom == 0u && poly_len(rem) == 0u) {
      for (u32 j = 0u; j < m; j = j + 1u) {
        ctx.goal_c[j] = poly_scale(ctx, ctx.goal_c[j], 0xFFFFFFFFFFFFFFFFULL);
      }
      if (ctx.oom == 0u) {
        return serialize_framed_bvp64(ctx, 0u | (m << 16), lp, rp, out_ptr, out_cap);
      }
    }
    ctx.oom = 0u;
  }
  return 0ULL;
}

extern \"C\" u64 sundance_bvpoly_try_emit(const u8 *prob_ptr, u64 prob_len,
                                          u8 *out_ptr, u64 out_cap,
                                          u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap < pad + static_cast<u64>(sizeof(BvPolyCtx)) + 4096ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  BvPolyCtx *ctx = reinterpret_cast<BvPolyCtx *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, ctx->pv)) { return 0ULL; }
  u32 n_nodes = ctx->pv.n_nodes;
  u64 off = align8_u64(static_cast<u64>(sizeof(BvPolyCtx)));
  u64 npoly_b = align8_u64(static_cast<u64>(n_nodes + 1u) * static_cast<u64>(sizeof(PolySlice)));
  u64 npvar_b = align8_u64(static_cast<u64>(n_nodes + 1u) * 4ULL);
  u64 nrch_b  = align8_u64(static_cast<u64>(n_nodes + 1u));
  u32 stk_cap = n_nodes + ctx->pv.n_asserts + 16u;
  u64 stk_b   = align8_u64(static_cast<u64>(stk_cap) * 4ULL);
  u64 eqs_b   = align8_u64(static_cast<u64>(MAX_POLY_HYPS) * 4ULL);
  u64 neqs_b  = align8_u64(static_cast<u64>(MAX_POLY_NEQS) * 4ULL);
  u64 hyps_b  = align8_u64(static_cast<u64>(MAX_POLY_HYPS) * static_cast<u64>(sizeof(PolySlice)));
  u64 mat_b   = align8_u64(static_cast<u64>(MAX_POLY_HYPS * MAX_POLY_HYPS) *
                           static_cast<u64>(sizeof(PolySlice)));
  u64 fixed = off + npoly_b + npvar_b + nrch_b + stk_b +
              2ULL * eqs_b + 2ULL * neqs_b + 3ULL * hyps_b + mat_b;
  if (avail <= fixed || avail - fixed < 2048ULL) { return 0ULL; }
  ctx->node_poly  = reinterpret_cast<PolySlice *>(wbase + off); off = off + npoly_b;
  ctx->node_pvar  = reinterpret_cast<u32 *>(wbase + off);       off = off + npvar_b;
  ctx->node_reach = wbase + off;                                off = off + nrch_b;
  ctx->ast_stack  = reinterpret_cast<u32 *>(wbase + off);       off = off + stk_b;
  ctx->eq_lhs     = reinterpret_cast<u32 *>(wbase + off);       off = off + eqs_b;
  ctx->eq_rhs     = reinterpret_cast<u32 *>(wbase + off);       off = off + eqs_b;
  ctx->neq_lhs    = reinterpret_cast<u32 *>(wbase + off);       off = off + neqs_b;
  ctx->neq_rhs    = reinterpret_cast<u32 *>(wbase + off);       off = off + neqs_b;
  ctx->hyps_orig  = reinterpret_cast<PolySlice *>(wbase + off); off = off + hyps_b;
  ctx->basis_r    = reinterpret_cast<PolySlice *>(wbase + off); off = off + hyps_b;
  ctx->goal_c     = reinterpret_cast<PolySlice *>(wbase + off); off = off + hyps_b;
  ctx->basis_c    = reinterpret_cast<PolySlice *>(wbase + off); off = off + mat_b;
  u64 rem = avail - off;
  u64 scr_bytes = align8_u64(rem >> 3);
  if (scr_bytes < 480ULL || rem <= scr_bytes + 480ULL) { return 0ULL; }
  u64 pool_bytes = rem - scr_bytes;
  ctx->scratch = reinterpret_cast<BvTerm64 *>(wbase + off);
  ctx->pool = reinterpret_cast<BvTerm64 *>(wbase + off + scr_bytes);
  ctx->pool_len = 0u;
  ctx->pool_cap = static_cast<u32>(pool_bytes / static_cast<u64>(sizeof(BvTerm64)));
  ctx->scratch_cap = static_cast<u32>(scr_bytes / static_cast<u64>(sizeof(BvTerm64)));
  ctx->stack_cap = stk_cap;
  ctx->oom = 0u;
  if (!collect_poly_assertions(*ctx)) { return 0ULL; }
  if (!build_dag_polys(*ctx)) { return 0ULL; }
  return solve_poly_ideal(*ctx, out_ptr, out_cap);
}

} // namespace sundance::bv
"

/-- Combined acyclic function list of `BvPolyEmit` (`<= 6` SysV args per fn). -/
def bvPolyEmitFns : List Fn :=
  bv_poly_arith_fns ++ bv_poly_emit_fns

/-- Standalone `LeanQbe.T.Module` for `BvPolyEmit` (`0` externs, `0` exits). -/
def bvPolyEmitModule : LeanQbe.T.Module :=
  { fns := bvPolyEmitFns, externs := [], exits := [] }

end

#guard bvPolyEmitModule.checkAcyclic == true
#guard bvPolyEmitModule.externs.isEmpty
#guard bvPolyEmitModule.exits.isEmpty
#guard bvPolyEmitModule.fns.all (fun f => f.as.length <= 6)

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function in `bvPolyEmitModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem bvPolyEmitModule_wf : ∀ f ∈ bvPolyEmitModule.fns, f.Wf :=
  append_wf bv_poly_arith_fns_wf bv_poly_emit_fns_wf

end

end LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
