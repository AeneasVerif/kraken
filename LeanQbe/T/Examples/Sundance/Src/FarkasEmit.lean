/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Examples.Sundance.Src.LiraTableau
public import LeanQbe.T.Examples.Sundance.Src.LraSimplex
public import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Std.Alloc.Src.Header
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.FarkasEmit`: `ORD1` / `LFK1` / B&B Witness Emitter & Core LIRA C API (`P1-5`)

Data-pure, acyclic `C0++` (`0` recursion, `0` stack `alloca`, `<= 6` args per function):
1. **Difference-Logic `ORD1` (`0x3144524F`) Serializer**: detects pure `x_u - x_v <= k` negative
   cycles (`cert_len = 0`), tightening integer strict `<` bounds and pre-verifying exact `n_vars`
   Bellman-Ford relaxation passes (`StepOp.subLfk = 0x0084`, `flags = 1`).
2. **General `LFK1` (`0x314B464C`) Farkas Serializer**: computes exact positive denominator `lcm`
   via `Std.BigNum` (`bi_gcd`/`bi_divmod`/`bi_mul`), reduces integer Farkas multipliers to coprime
   form, appends homogenizing `(-1)*x_0 < 0` (`x_0 = 1`) when constant sum `C > 0`, and selects
   `flags = 0` (`i64`/`i128` fast path) when `|w_h| < 2^63` or `flags = 1` (`BigNum` limbs).
3. **Pruned B&B Split-Tree & `CPCP` (`0x50435043`) Certificate Emitter**: serializes post-order
   24-byte `BbTreeNode[]` + leaf `LFK1` payloads + `vmap` tables + `StepOp.assume` (`0x0001`) /
   `StepOp.subLfk` (`0x0084`) / `StepOp.subLia` (`0x0087`, `flags = 0`).
4. **Programmatic C API (`sundanceLiraCoreMod`)**: links `Std.Alloc` (`27` fns) + `Std.BigNum`
   (`44` fns) + `LiraTableau`/`LraSimplex`/`LiraBb`/`FarkasEmit` including
   `sundance_lira_add_hyp_bignum` and `sundance_lira_get_model_bignum` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.FarkasEmit

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src.LiraTableau
open LeanQbe.T.Examples.Sundance.Src.LraSimplex
open LeanQbe.T.Examples.Sundance.Src.LiraBb

@[expose] public section

cpp0_header! "sundance_p1_5_farkas.hpp" "
#ifndef SUNDANCE_P1_5_FARKAS_HPP
#define SUNDANCE_P1_5_FARKAS_HPP

#include \"sundance_p1_5_bb.hpp\"

namespace sundance::lira {

static constexpr u64 LFK1_MAGIC64     = 0x314B464CULL;
static constexpr u64 ORD1_MAGIC64     = 0x3144524FULL;
static constexpr u32 CPCP_MAGIC32     = 0x50435043u;
static constexpr u32 CPCP_VERSION32   = 1u;

static constexpr u32 STEP_OP_ASSUME   = 0x0001u;
static constexpr u32 STEP_OP_SUB_LFK  = 0x0084u;
static constexpr u32 STEP_OP_SUB_LIA  = 0x0087u;

static constexpr u32 WIT_KIND_ORD1    = 1u;
static constexpr u32 WIT_KIND_LFK1    = 2u;
static constexpr u32 WIT_KIND_BB_LIA  = 3u;

static inline u32 rd_u32_le(const u8 *p) {
  return static_cast<u32>(p[0]) |
         (static_cast<u32>(p[1]) << 8u) |
         (static_cast<u32>(p[2]) << 16u) |
         (static_cast<u32>(p[3]) << 24u);
}

static inline void wr_u32_le(u8 *p, u32 v) {
  p[0] = static_cast<u8>(v & 0xFFu);
  p[1] = static_cast<u8>((v >> 8u) & 0xFFu);
  p[2] = static_cast<u8>((v >> 16u) & 0xFFu);
  p[3] = static_cast<u8>((v >> 24u) & 0xFFu);
}

static inline void wr_u64_le(u8 *p, u64 v) {
  wr_u32_le(p, static_cast<u32>(v & 0xFFFFFFFFULL));
  wr_u32_le(p + 4ULL, static_cast<u32>(v >> 32ULL));
}

static inline u64 align8_up(u64 x) {
  return (x + 7ULL) & (~7ULL);
}

bool bi_to_i64_word(BiPool *pool, u64 bi, u64 *scr2);
u64 farkas_try_emit_ord1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                         u32 n_entries, u8 *dst, u64 dst_cap);
u64 farkas_emit_lfk1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                     u32 n_entries, u8 *dst, u64 dst_cap, u32 *out_meta3);
u64 farkas_emit_witness_bundle(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1);
u64 farkas_emit_cpcp_cert(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1);

extern \"C\" {
u64 sundance_lira_ctx_new(u8 *pool_buf, u64 pool_cap,
                          u32 max_depth, u32 max_nodes, u32 max_pivots);
u64 sundance_lira_get_pool(u64 ctx_h);
u32 sundance_lira_ensure_pool(u64 ctx_h, u64 min_free);
u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared);
u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 kind, i64 c0,
                              const u32 *vars, const i64 *coeffs, u32 nt);
u32 sundance_lira_add_hyp_bignum(u64 ctx_h, u32 kind, u64 c0_bi,
                                 const u32 *vars, const u64 *coeffs_bi, u32 nt);
void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid);
void sundance_lira_set_hyp_assert(u64 ctx_h, u32 hyp_id, u32 assert_idx, u32 dag_tid);
void sundance_lira_set_cpcp_prob(u64 ctx_h, u32 concl_tid, const u64 *prob_lits,
                                 u32 n_prob_lits, u32 require_prob_lits);
u32 sundance_lira_get_bb_split_mags(u64 ctx_h, u64 *out_mags, u32 max_mags);
u32 sundance_lira_eq_elim(u64 ctx_h, u32 eq_hyp_id);
u32 sundance_lira_push(u64 ctx_h);
void sundance_lira_backtrack(u64 ctx_h, u32 target_lvl);
u32 sundance_lira_assert_hyp(u64 ctx_h, u32 hyp_id);
u64 sundance_lira_check_lra(u64 ctx_h);
u64 sundance_lira_check_lira(u64 ctx_h);
u32 sundance_lira_get_model_i64(u64 ctx_h, u32 var_id, i64 *out_nd2);
u32 sundance_lira_get_model_bignum(u64 ctx_h, u32 var_id, u64 *out_nd2);
u32 sundance_lira_extract_conflict_lits(u64 ctx_h, i32 *out_lits, u32 max_lits);
u32 sundance_lira_no_discover(u64 ctx_h, u32 *out_pairs_uv, u32 max_pairs);
u32 sundance_lira_no_implied_eq(u64 ctx_h, u32 u_var, u32 v_var);
u32 sundance_lira_no_trichotomy(u64 ctx_h, u32 u_var, u32 v_var, u32 *out_hyps3);
u64 sundance_lira_emit_witness(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1);
u64 sundance_lira_emit_cpcp_cert(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1);
}

} // namespace sundance::lira

#endif
"

cpp0_decl! (wf := true, prune_inline := true) farkas_emit_core "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

// Unpacks signed BigInt `bi` into two's-complement i64 word at `scr2[1]` iff |bi| <= 2^63 - 1.
bool bi_to_i64_word(BiPool *pool, u64 bi, u64 *scr2) {
  if (bi == BI_ZERO) {
    scr2[1u] = 0ULL;
    return true;
  }
  u64 nl = bi_limb_len(pool, bi);
  if (nl > 1ULL) { return false; }
  u64 hdr = bi_unpack_mag(pool, bi, scr2);
  u64 mag = scr2[0u];
  if (mag > 0x7FFFFFFFFFFFFFFFULL) { return false; }
  u64 neg = hdr & 1ULL;
  scr2[1u] = (neg != 0ULL) ? (0ULL - mag) : mag;
  return true;
}

static inline u32 intern_compact_vid(u32 *vmap, u32 *n_mapped, u32 cap_map, u32 raw_v) {
  for (u32 i = 0u; i < *n_mapped; i = i + 1u) {
    if (vmap[i] == raw_v) { return i; }
  }
  if (*n_mapped >= cap_map) { return LIRA_NONE; }
  u32 idx = *n_mapped;
  vmap[idx] = raw_v;
  *n_mapped = idx + 1u;
  return idx;
}

static inline bool ord1_sim_bellman_ford(const u64 *edges, u32 n_vars, u32 n_edges, u64 *dist) {
  if (n_vars == 0u || n_edges == 0u) { return false; }
  for (u32 i = 0u; i < n_vars; i = i + 1u) { dist[i] = 0ULL; }
  u32 total_passes = n_vars;
  for (u32 pass = 0u; pass < total_passes; pass = pass + 1u) {
    u32 changed = 0u;
    for (u32 e = 0u; e < n_edges; e = e + 1u) {
      u64 uv = edges[2u * e];
      u32 u = static_cast<u32>(uv & 0xFFFFFFFFULL);
      u32 v = static_cast<u32>(uv >> 32ULL);
      u64 k = edges[2u * e + 1u];
      u64 dv = dist[v];
      u64 du = dist[u];
      u64 s = dv + k;
      if ((((dv ^ s) & (k ^ s)) >> 63ULL) != 0ULL) { return false; }
      if (static_cast<i64>(s) < static_cast<i64>(du)) {
        dist[u] = s;
        changed = 1u;
      }
    }
    if (changed != 1u) { return false; }
  }
  return true;
}

u64 farkas_try_emit_ord1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                         u32 n_entries, u8 *dst, u64 dst_cap) {
  if (n_entries == 0u || n_entries > 128u) { return 0ULL; }
  BiPool *pool = tab->pool;
  if (!lira_tab_ensure_merge(tab, 264u)) { return 0ULL; }

  u32 *vmap = tab->merge_cols2;
  u32 *n_ord_ptr = &tab->col_snap[0u];
  *n_ord_ptr = 0u;
  u32 zero_raw = tab->n_vars + 7u;
  u64 *edge_buf = &tab->limb_scr[64u];
  u32 n_edges = 0u;

  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    LiraHyp *h = &tab->hyps[hyp_ids[i]];
    if (h->orig_n_terms == 0u || h->orig_n_terms > 2u) { return 0ULL; }
    if (!bi_to_i64_word(pool, h->orig_const_bi, tab->limb_scr)) { return 0ULL; }
    i64 c0 = static_cast<i64>(tab->limb_scr[1u]);
    if (c0 > (1LL << 46) || c0 < -(1LL << 46)) { return 0ULL; }

    u32 raw_u = LIRA_NONE;
    u32 raw_v = LIRA_NONE;
    bool both_int = false;
    u32 toff = h->orig_term_off;

    if (h->orig_n_terms == 2u) {
      u32 v0 = tab->hyp_vars[toff];
      u32 v1 = tab->hyp_vars[toff + 1u];
      u64 c_a = tab->hyp_coeffs[toff];
      u64 c_b = tab->hyp_coeffs[toff + 1u];
      if (c_a == BI_ONE && c_b == BI_NEG_ONE) {
        raw_u = v0; raw_v = v1;
      } else if (c_a == BI_NEG_ONE && c_b == BI_ONE) {
        raw_u = v1; raw_v = v0;
      } else {
        return 0ULL;
      }
      both_int = (tab->var_is_int[v0] != static_cast<u8>(0u)) &&
                 (tab->var_is_int[v1] != static_cast<u8>(0u));
    } else {
      u32 v0 = tab->hyp_vars[toff];
      u64 c_a = tab->hyp_coeffs[toff];
      if (c_a == BI_ONE) {
        raw_u = v0; raw_v = zero_raw;
      } else if (c_a == BI_NEG_ONE) {
        raw_u = zero_raw; raw_v = v0;
      } else {
        return 0ULL;
      }
      both_int = (tab->var_is_int[v0] != static_cast<u8>(0u));
    }

    i64 k_val = 0;
    if (h->kind == HYP_EQ) {
      if (br_is_neg(pool, &weights[i])) {
        u32 tmp = raw_u; raw_u = raw_v; raw_v = tmp;
        k_val = c0;
      } else {
        k_val = -c0;
      }
    } else if (h->kind == HYP_LT && both_int) {
      k_val = -c0 - 1;
    } else {
      k_val = -c0;
    }

    u32 cu = intern_compact_vid(vmap, n_ord_ptr, 256u, raw_u);
    u32 cv = intern_compact_vid(vmap, n_ord_ptr, 256u, raw_v);
    if (cu == LIRA_NONE || cv == LIRA_NONE) { return 0ULL; }
    edge_buf[2u * n_edges] = static_cast<u64>(cu) | (static_cast<u64>(cv) << 32ULL);
    edge_buf[2u * n_edges + 1u] = static_cast<u64>(k_val);
    n_edges = n_edges + 1u;
  }

  u32 n_ord_vars = *n_ord_ptr;
  if (n_edges == 0u ||
      !ord1_sim_bellman_ford(edge_buf, n_ord_vars, n_edges, &tab->limb_scr[512u])) {
    return 0ULL;
  }
  u64 need_bytes = (2ULL + 2ULL * static_cast<u64>(n_edges)) * 8ULL;
  if (need_bytes > dst_cap) { return 0ULL; }

  wr_u64_le(dst, ORD1_MAGIC64 | (static_cast<u64>(n_ord_vars) << 32ULL));
  wr_u64_le(dst + 8ULL, static_cast<u64>(n_edges));
  for (u32 e = 0u; e < n_edges; e = e + 1u) {
    wr_u64_le(dst + 16ULL + static_cast<u64>(e) * 16ULL, edge_buf[2u * e]);
    wr_u64_le(dst + 24ULL + static_cast<u64>(e) * 16ULL, edge_buf[2u * e + 1u]);
  }
  return need_bytes;
}

// Emits LFK1 prob followed immediately by LFK1 cert into `dst`.
// Writes [prob_bytes, cert_bytes, lfk_flags] into `out_meta3` and returns prob_bytes + cert_bytes.
u64 farkas_emit_lfk1(LiraTableau *tab, const u32 *hyp_ids, BigRat *weights,
                     u32 n_entries, u8 *dst, u64 dst_cap, u32 *out_meta3) {
  if (!lira_ensure_bipool(tab, 4096ULL)) { return 0ULL; }
  BiPool *pool = tab->pool;
  if (n_entries == 0u) { return 0ULL; }
  if (!lira_tab_ensure_merge(tab, tab->n_vars + n_entries + 16u)) { return 0ULL; }

  u32 *act_hyps = tab->merge_cols;
  u64 *w_bi = reinterpret_cast<u64 *>(tab->merge_rats);
  u32 m = 0u;
  u64 lcm_den = BI_ONE;
  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    act_hyps[m] = hyp_ids[i];
    u64 d = weights[i].den;
    u64 g = bi_gcd(pool, lcm_den, d);
    if (g == BI_OOM) { return 0ULL; }
    u64 dq = bi_divmod(pool, d, g, nullptr);
    if (dq == BI_OOM) { return 0ULL; }
    lcm_den = bi_mul(pool, lcm_den, dq);
    if (lcm_den == BI_OOM) { return 0ULL; }
    m = m + 1u;
  }
  if (m == 0u) { return 0ULL; }

  u64 g_all = BI_ZERO;
  u32 wi_pos = 0u;
  for (u32 i = 0u; i < n_entries; i = i + 1u) {
    if (br_is_zero(&weights[i])) { continue; }
    u64 scale = bi_divmod(pool, lcm_den, weights[i].den, nullptr);
    if (scale == BI_OOM) { return 0ULL; }
    u64 wb = bi_mul(pool, weights[i].num, scale);
    if (wb == BI_OOM) { return 0ULL; }
    w_bi[wi_pos] = wb;
    g_all = bi_gcd(pool, g_all, wb);
    if (g_all == BI_OOM) { return 0ULL; }
    wi_pos = wi_pos + 1u;
  }
  if (g_all != BI_ZERO && g_all != BI_ONE) {
    for (u32 i = 0u; i < m; i = i + 1u) {
      w_bi[i] = bi_divmod(pool, w_bi[i], g_all, nullptr);
      if (w_bi[i] == BI_OOM) { return 0ULL; }
    }
  }

  u64 c_sum = BI_ZERO;
  bool has_strict = false;
  for (u32 i = 0u; i < m; i = i + 1u) {
    LiraHyp *h = &tab->hyps[act_hyps[i]];
    if (h->kind != HYP_EQ && bi_is_neg(pool, w_bi[i]) != 0ULL) { return 0ULL; }
    if (h->kind == HYP_LT && w_bi[i] != BI_ZERO) { has_strict = true; }
    u64 pc = bi_mul(pool, w_bi[i], h->orig_const_bi);
    if (pc == BI_OOM) { return 0ULL; }
    c_sum = bi_add(pool, c_sum, pc);
    if (c_sum == BI_OOM) { return 0ULL; }
  }
  if (bi_is_neg(pool, c_sum) != 0ULL) { return 0ULL; }
  bool add_homog = (c_sum != BI_ZERO);
  if (!add_homog && !has_strict) { return 0ULL; }

  u32 n_out_hyps = add_homog ? (m + 1u) : m;
  if (add_homog) { w_bi[m] = c_sum; }

  u32 *vmap = tab->merge_cols2;
  for (u32 v = 0u; v < tab->n_vars; v = v + 1u) { vmap[v] = LIRA_NONE; }
  u32 lfk_n_vars = 1u;
  u64 tot_terms = add_homog ? 1ULL : 0ULL;

  for (u32 i = 0u; i < m; i = i + 1u) {
    LiraHyp *h = &tab->hyps[act_hyps[i]];
    if (h->orig_const_bi != BI_ZERO) { tot_terms = tot_terms + 1ULL; }
    tot_terms = tot_terms + static_cast<u64>(h->orig_n_terms);
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (vmap[rv] == LIRA_NONE) {
        vmap[rv] = lfk_n_vars;
        lfk_n_vars = lfk_n_vars + 1u;
      }
    }
  }

  u64 max_limbs = 1ULL;
  bool all_i64 = true;
  u64 bn_cert_words = 2ULL;
  for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
    u64 nl = bi_limb_len(pool, w_bi[i]);
    if (nl > max_limbs) { max_limbs = nl; }
    if (!bi_to_i64_word(pool, w_bi[i], tab->limb_scr)) { all_i64 = false; }
    bn_cert_words = bn_cert_words + 1ULL + ((w_bi[i] == BI_ZERO) ? 0ULL : nl);
  }
  if (max_limbs > 1024ULL) { return 0ULL; }

  u32 lfk_flags = all_i64 ? 0u : 1u;
  u64 prob_words = 2ULL + static_cast<u64>(n_out_hyps) + 2ULL * tot_terms;
  u64 cert_words = (lfk_flags == 0u) ? (2ULL + static_cast<u64>(n_out_hyps)) : bn_cert_words;
  u64 prob_bytes = prob_words * 8ULL;
  u64 cert_bytes = cert_words * 8ULL;
  if (prob_bytes + cert_bytes > dst_cap) { return 0ULL; }

  // Write LFK1 PROB
  wr_u64_le(dst + 0ULL, LFK1_MAGIC64 | (static_cast<u64>(lfk_n_vars) << 32ULL));
  wr_u64_le(dst + 8ULL, static_cast<u64>(n_out_hyps) | (tot_terms << 32ULL));
  u64 pos = 16ULL;
  for (u32 i = 0u; i < m; i = i + 1u) {
    LiraHyp *h = &tab->hyps[act_hyps[i]];
    u64 nt = static_cast<u64>(h->orig_n_terms) + ((h->orig_const_bi != BI_ZERO) ? 1ULL : 0ULL);
    wr_u64_le(dst + pos, static_cast<u64>(h->kind) | (nt << 8ULL));
    pos = pos + 8ULL;
    if (h->orig_const_bi != BI_ZERO) {
      if (!bi_to_i64_word(pool, h->orig_const_bi, tab->limb_scr)) { return 0ULL; }
      wr_u64_le(dst + pos, 0ULL);
      wr_u64_le(dst + pos + 8ULL, tab->limb_scr[1u]);
      pos = pos + 16ULL;
    }
    for (u32 t = 0u; t < h->orig_n_terms; t = t + 1u) {
      u32 rv = tab->hyp_vars[h->orig_term_off + t];
      if (!bi_to_i64_word(pool, tab->hyp_coeffs[h->orig_term_off + t], tab->limb_scr)) {
        return 0ULL;
      }
      wr_u64_le(dst + pos, static_cast<u64>(vmap[rv]));
      wr_u64_le(dst + pos + 8ULL, tab->limb_scr[1u]);
      pos = pos + 16ULL;
    }
  }
  if (add_homog) {
    wr_u64_le(dst + pos, static_cast<u64>(HYP_LT) | (1ULL << 8ULL));
    wr_u64_le(dst + pos + 8ULL, 0ULL);
    wr_u64_le(dst + pos + 16ULL, 0xFFFFFFFFFFFFFFFFULL);
    pos = pos + 24ULL;
  }

  // Write LFK1 CERT
  u8 *cdst = dst + prob_bytes;
  if (lfk_flags == 0u) {
    wr_u64_le(cdst + 0ULL, static_cast<u64>(n_out_hyps) | (1ULL << 32ULL));
    wr_u64_le(cdst + 8ULL, 0ULL);
    for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
      if (!bi_to_i64_word(pool, w_bi[i], tab->limb_scr)) { return 0ULL; }
      wr_u64_le(cdst + 16ULL + static_cast<u64>(i) * 8ULL, tab->limb_scr[1u]);
    }
  } else {
    wr_u64_le(cdst + 0ULL, static_cast<u64>(n_out_hyps) | (max_limbs << 32ULL));
    wr_u64_le(cdst + 8ULL, 1ULL);
    u64 cpos = 16ULL;
    for (u32 i = 0u; i < n_out_hyps; i = i + 1u) {
      if (w_bi[i] == BI_ZERO) {
        wr_u64_le(cdst + cpos, 0ULL);
        cpos = cpos + 8ULL;
      } else {
        u64 dw = bi_unpack_mag(pool, w_bi[i], &tab->limb_scr[16u]);
        u64 nlimbs = dw >> 1ULL;
        wr_u64_le(cdst + cpos, dw);
        cpos = cpos + 8ULL;
        for (u64 l = 0ULL; l < nlimbs; l = l + 1ULL) {
          wr_u64_le(cdst + cpos, tab->limb_scr[16ULL + l]);
          cpos = cpos + 8ULL;
        }
      }
    }
  }
  out_meta3[0u] = static_cast<u32>(prob_bytes);
  out_meta3[1u] = static_cast<u32>(cert_bytes);
  out_meta3[2u] = lfk_flags;
  return prob_bytes + cert_bytes;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_cpcp_emit "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

u64 farkas_emit_witness_bundle(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  if (bb == nullptr || out_buf == nullptr || out_cap < 32ULL) { return 0ULL; }
  LiraTableau *tab = bb->tab;

  // If B&B tree wasn't populated (direct LRA check), synthesize 1 leaf from tab->conf_*
  if (bb->n_final_nodes == 0u) {
    if (tab->has_conflict == 0u || tab->n_conf == 0u) { return 0ULL; }
    if (allow_ord1 != 0u) {
      u64 olen = farkas_try_emit_ord1(tab, tab->conf_hyps, tab->conf_weights, tab->n_conf,
                                      out_buf + 24ULL, out_cap - 24ULL);
      if (olen > 0ULL) {
        wr_u32_le(out_buf + 0ULL, WIT_KIND_ORD1);
        wr_u32_le(out_buf + 4ULL, 1u);
        wr_u32_le(out_buf + 8ULL, 1u);
        wr_u32_le(out_buf + 12ULL, 0u);
        wr_u32_le(out_buf + 16ULL, static_cast<u32>(olen));
        wr_u32_le(out_buf + 20ULL, 0u);
        return 24ULL + olen;
      }
    }
    u32 *meta3 = &tab->col_snap[0u];
    u64 flen = farkas_emit_lfk1(tab, tab->conf_hyps, tab->conf_weights, tab->n_conf,
                                out_buf + 24ULL, out_cap - 24ULL, meta3);
    if (flen == 0ULL) { return 0ULL; }
    wr_u32_le(out_buf + 0ULL, WIT_KIND_LFK1);
    wr_u32_le(out_buf + 4ULL, 1u);
    wr_u32_le(out_buf + 8ULL, 1u);
    wr_u32_le(out_buf + 12ULL, 1u << meta3[2u]);
    wr_u32_le(out_buf + 16ULL, meta3[0u]);
    wr_u32_le(out_buf + 20ULL, meta3[1u]);
    return 24ULL + flen;
  }

  if (bb->n_final_nodes == 1u && bb->final_nodes[0u].tag == BB_RAW_LEAF && allow_ord1 != 0u) {
    u32 loff = bb->final_nodes[0u].left_or_off;
    u32 llen = bb->final_nodes[0u].right_or_len;
    u64 olen = farkas_try_emit_ord1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                    out_buf + 24ULL, out_cap - 24ULL);
    if (olen > 0ULL) {
      wr_u32_le(out_buf + 0ULL, WIT_KIND_ORD1);
      wr_u32_le(out_buf + 4ULL, 1u);
      wr_u32_le(out_buf + 8ULL, 1u);
      wr_u32_le(out_buf + 12ULL, 0u);
      wr_u32_le(out_buf + 16ULL, static_cast<u32>(olen));
      wr_u32_le(out_buf + 20ULL, 0u);
      return 24ULL + olen;
    }
  }

  u32 n_leaves = 0u;
  u32 flags_mask = 0u;
  u64 cur = 16ULL;
  u32 *meta3 = &tab->col_snap[0u];
  for (u32 i = 0u; i < bb->n_final_nodes; i = i + 1u) {
    BbRawNode *nd = &bb->final_nodes[i];
    if (nd->tag != BB_RAW_LEAF) { continue; }
    if (cur + 8ULL > out_cap) { return 0ULL; }
    u32 loff = nd->left_or_off;
    u32 llen = nd->right_or_len;
    u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                out_buf + cur + 8ULL, out_cap - (cur + 8ULL), meta3);
    if (flen == 0ULL) { return 0ULL; }
    wr_u32_le(out_buf + cur, meta3[0u]);
    wr_u32_le(out_buf + cur + 4ULL, meta3[1u]);
    cur = cur + 8ULL + flen;
    flags_mask = flags_mask | (1u << meta3[2u]);
    n_leaves = n_leaves + 1u;
  }
  u32 wkind = (bb->n_final_nodes > 1u) ? WIT_KIND_BB_LIA : WIT_KIND_LFK1;
  wr_u32_le(out_buf + 0ULL, wkind);
  wr_u32_le(out_buf + 4ULL, n_leaves);
  wr_u32_le(out_buf + 8ULL, bb->n_final_nodes);
  wr_u32_le(out_buf + 12ULL, flags_mask);
  return cur;
}

static inline u64 farkas_write_lfk_vmap(const LiraTableau *tab, u32 lfk_n_vars,
                                        u8 *vmap_dst, u64 vmap_cap) {
  if (lfk_n_vars == 0u) { return 0ULL; }
  u64 need = static_cast<u64>(lfk_n_vars + 1u) * 4ULL;
  if (need > vmap_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < need; z = z + 1ULL) { vmap_dst[z] = static_cast<u8>(0u); }
  bool all_int = true;
  u32 mapped = 1u;
  for (u32 rv = 0u; rv < tab->n_vars; rv = rv + 1u) {
    u32 lv = tab->merge_cols2[rv];
    if (lv == LIRA_NONE) { continue; }
    if (lv == 0u || lv >= lfk_n_vars) { return 0ULL; }
    u32 tid = tab->var_dag_tid[rv];
    if (tid == LIRA_NONE) { return 0ULL; }
    if (tab->var_is_int[rv] == static_cast<u8>(0u)) { all_int = false; }
    wr_u32_le(vmap_dst + static_cast<u64>(1u + lv) * 4ULL, tid);
    mapped = mapped + 1u;
  }
  if (mapped != lfk_n_vars) { return 0ULL; }
  wr_u32_le(vmap_dst + 0ULL, all_int ? 0u : 1u);
  wr_u32_le(vmap_dst + 4ULL, 0u);
  return need;
}

static inline u64 farkas_write_ord_vmap(const LiraTableau *tab, u32 n_ord_vars,
                                        u8 *vmap_dst, u64 vmap_cap) {
  if (n_ord_vars == 0u) { return 0ULL; }
  u64 need = static_cast<u64>(n_ord_vars + 2u) * 4ULL;
  if (need > vmap_cap) { return 0ULL; }
  bool all_int = true;
  for (u32 ov = 0u; ov < n_ord_vars; ov = ov + 1u) {
    u32 rv = tab->merge_cols2[ov];
    if (rv >= tab->n_vars) { return 0ULL; }
    u32 tid = tab->var_dag_tid[rv];
    if (tid == LIRA_NONE) { return 0ULL; }
    if (tab->var_is_int[rv] == static_cast<u8>(0u)) { all_int = false; }
    wr_u32_le(vmap_dst + static_cast<u64>(2u + ov) * 4ULL, tid);
  }
  wr_u32_le(vmap_dst + 0ULL, all_int ? 0u : 1u);
  wr_u32_le(vmap_dst + 4ULL, 0u);
  return need;
}

u64 farkas_emit_cpcp_cert(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  if (bb == nullptr || out_buf == nullptr || out_cap < 128ULL) { return 0ULL; }
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;

  u32 n_fn = bb->n_final_nodes;
  if (n_fn == 0u && tab->has_conflict == 0u) { return 0ULL; }
  u32 n_splits = 0u;
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (bb->final_nodes[i].tag == BB_RAW_SPLIT) { n_splits = n_splits + 1u; }
  }

  const u32 *hids = nullptr;
  BigRat *ws = nullptr;
  u32 ne = 0u;
  if (n_splits == 0u) {
    hids = (n_fn == 1u) ? (bb->leaf_hyps + bb->final_nodes[0u].left_or_off) : tab->conf_hyps;
    ws   = (n_fn == 1u) ? (bb->leaf_weights + bb->final_nodes[0u].left_or_off) : tab->conf_weights;
    ne   = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
  } else {
    BbRawNode *root = &bb->final_nodes[n_fn - 1u];
    hids = bb->used_hyps + root->used_off;
    ne   = root->used_len;
  }

  if (!lira_tab_ensure_merge(tab, n_fn + ne + 32u)) { return 0ULL; }
  u64 *litx_tmp = reinterpret_cast<u64 *>(tab->merge_rats2);
  u32 *assume_buf = reinterpret_cast<u32 *>(litx_tmp + n_fn + 2u);

  u32 n_lit_x = 0u;
  if (n_splits > 0u) {
    if (n_fn > bb->cap_compact) { return 0ULL; }
    for (u32 i = 0u; i < n_fn; i = i + 1u) {
      BbRawNode *nd = &bb->final_nodes[i];
      if (nd->tag != BB_RAW_SPLIT) { continue; }
      if (nd->split_var >= tab->n_vars || tab->var_dag_tid[nd->split_var] == LIRA_NONE) {
        return 0ULL;
      }
      u64 mag = 0ULL;
      u32 sgn = 0u;
      if (nd->floor_bi != BI_ZERO) {
        if (bi_limb_len(pool, nd->floor_bi) > 1ULL) { return 0ULL; }
        u64 hdr = bi_unpack_mag(pool, nd->floor_bi, &tab->limb_scr[16u]);
        if ((hdr >> 1ULL) > 1ULL) { return 0ULL; }
        sgn = static_cast<u32>(hdr & 1ULL);
        mag = tab->limb_scr[16u];
        if (mag > 0x7FFFFFFFFFFFFFFEULL) { return 0ULL; }
      }
      u32 flit = LIRA_NONE;
      if (bb->cpcp_prob_lits != nullptr) {
        for (u32 j = 0u; j < bb->cpcp_n_prob_lits; j = j + 1u) {
          if (bb->cpcp_prob_lits[j] == mag) { flit = j; break; }
        }
      }
      if (flit == LIRA_NONE) {
        if (bb->cpcp_require_prob_lits != 0u) { return 0ULL; }
        for (u32 k = 0u; k < n_lit_x; k = k + 1u) {
          if (litx_tmp[k] == mag) { flit = bb->cpcp_n_prob_lits + k; break; }
        }
        if (flit == LIRA_NONE) {
          litx_tmp[n_lit_x] = mag;
          flit = bb->cpcp_n_prob_lits + n_lit_x;
          n_lit_x = n_lit_x + 1u;
        }
      }
      bb->compact_map[i] = flit;
      bb->compact_stk[i] = sgn;
    }
  }

  bool any_assert = false;
  u32 n_active = 0u;
  for (u32 k = 0u; k < ne; k = k + 1u) {
    if (n_splits == 0u && br_is_zero(&ws[k])) { continue; }
    u32 hid = hids[k];
    if (hid >= tab->n_hyps) { return 0ULL; }
    n_active = n_active + 1u;
    if (tab->hyp_assert_idx[hid] != LIRA_NONE) { any_assert = true; }
  }
  if (n_active == 0u) { return 0ULL; }

  u32 n_assume = 0u;
  if (any_assert) {
    if (bb->cpcp_concl_tid == LIRA_NONE) { return 0ULL; }
    for (u32 k = 0u; k < ne; k = k + 1u) {
      if (n_splits == 0u && br_is_zero(&ws[k])) { continue; }
      u32 hid = hids[k];
      u32 aidx = tab->hyp_assert_idx[hid];
      u32 dtid = tab->hyps[hid].dag_tid;
      if (aidx == LIRA_NONE || dtid == LIRA_NONE) { return 0ULL; }
      bool dup = false;
      for (u32 p = 0u; p < n_assume; p = p + 1u) {
        if (assume_buf[2u * p] == aidx && assume_buf[2u * p + 1u] == dtid) {
          dup = true;
          break;
        }
      }
      if (!dup) {
        assume_buf[2u * n_assume] = aidx;
        assume_buf[2u * n_assume + 1u] = dtid;
        n_assume = n_assume + 1u;
      }
    }
  }

  u32 th_n_arg = (n_splits == 0u) ? 4u : 3u;
  u32 n_steps = n_assume + 1u;
  u32 step_words = 5u * n_assume + 4u + n_assume + th_n_arg;

  u64 litx_off = 64ULL;
  u64 step_off = litx_off + static_cast<u64>(n_lit_x) * 8ULL;
  u64 aux_off  = step_off + align8_up(static_cast<u64>(step_words) * 4ULL);
  if (aux_off >= out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < aux_off; z = z + 1ULL) { out_buf[z] = static_cast<u8>(0u); }

  for (u32 k = 0u; k < n_lit_x; k = k + 1u) {
    wr_u64_le(out_buf + litx_off + static_cast<u64>(k) * 8ULL, litx_tmp[k]);
  }
  u8 *step_bytes = out_buf + step_off;
  for (u32 p = 0u; p < n_assume; p = p + 1u) {
    u64 boff = static_cast<u64>(5u * p) * 4ULL;
    wr_u32_le(step_bytes + boff + 0ULL,  STEP_OP_ASSUME);
    wr_u32_le(step_bytes + boff + 4ULL,  assume_buf[2u * p + 1u]);
    wr_u32_le(step_bytes + boff + 8ULL,  0u);
    wr_u32_le(step_bytes + boff + 12ULL, 1u);
    wr_u32_le(step_bytes + boff + 16ULL, assume_buf[2u * p]);
  }

  u64 th_boff = static_cast<u64>(5u * n_assume) * 4ULL;
  u32 concl_tid = bb->cpcp_concl_tid;
  u64 aux_len = 0ULL;
  u8 *aux_dst = out_buf + aux_off;
  u64 aux_cap = out_cap - aux_off;
  u32 *meta3  = &tab->col_snap[0u];

  if (n_splits == 0u) {
    bool used_ord = false;
    if (allow_ord1 != 0u) {
      u64 olen = farkas_try_emit_ord1(tab, hids, ws, ne, aux_dst, aux_cap);
      if (olen > 0ULL) {
        u32 n_ord_vars = rd_u32_le(aux_dst + 4ULL);
        u64 vlen = farkas_write_ord_vmap(tab, n_ord_vars, aux_dst + olen, aux_cap - olen);
        if (vlen > 0ULL) {
          wr_u32_le(step_bytes + th_boff + 0ULL,  STEP_OP_SUB_LFK | (1u << 16u));
          wr_u32_le(step_bytes + th_boff + 4ULL,  concl_tid);
          wr_u32_le(step_bytes + th_boff + 8ULL,  n_assume);
          wr_u32_le(step_bytes + th_boff + 12ULL, 4u);
          for (u32 p = 0u; p < n_assume; p = p + 1u) {
            wr_u32_le(step_bytes + th_boff + static_cast<u64>(4u + p) * 4ULL, p);
          }
          u64 ab = th_boff + static_cast<u64>(4u + n_assume) * 4ULL;
          wr_u32_le(step_bytes + ab + 0ULL,  0u);
          wr_u32_le(step_bytes + ab + 4ULL,  static_cast<u32>(olen));
          wr_u32_le(step_bytes + ab + 8ULL,  0u);
          wr_u32_le(step_bytes + ab + 12ULL, 0u);
          aux_len = olen + vlen;
          used_ord = true;
        }
      }
    }
    if (!used_ord) {
      u64 flen = farkas_emit_lfk1(tab, hids, ws, ne, aux_dst, aux_cap, meta3);
      if (flen == 0ULL) { return 0ULL; }
      u32 lfk_nv = rd_u32_le(aux_dst + 4ULL);
      u64 vlen = farkas_write_lfk_vmap(tab, lfk_nv, aux_dst + flen, aux_cap - flen);
      if (vlen == 0ULL) { return 0ULL; }
      wr_u32_le(step_bytes + th_boff + 0ULL,  STEP_OP_SUB_LFK);
      wr_u32_le(step_bytes + th_boff + 4ULL,  concl_tid);
      wr_u32_le(step_bytes + th_boff + 8ULL,  n_assume);
      wr_u32_le(step_bytes + th_boff + 12ULL, 4u);
      for (u32 p = 0u; p < n_assume; p = p + 1u) {
        wr_u32_le(step_bytes + th_boff + static_cast<u64>(4u + p) * 4ULL, p);
      }
      u64 ab = th_boff + static_cast<u64>(4u + n_assume) * 4ULL;
      wr_u32_le(step_bytes + ab + 0ULL,  0u);
      wr_u32_le(step_bytes + ab + 4ULL,  meta3[0u]);
      wr_u32_le(step_bytes + ab + 8ULL,  meta3[0u]);
      wr_u32_le(step_bytes + ab + 12ULL, meta3[1u]);
      aux_len = flen + vlen;
    }
  } else {
    u64 tree_bytes = static_cast<u64>(n_fn) * 24ULL;
    u64 cur_aux = align8_up(tree_bytes);
    if (cur_aux > aux_cap) { return 0ULL; }
    for (u64 z = 0ULL; z < cur_aux; z = z + 1ULL) { aux_dst[z] = static_cast<u8>(0u); }

    for (u32 i = 0u; i < n_fn; i = i + 1u) {
      BbRawNode *nd = &bb->final_nodes[i];
      u8 *trec = aux_dst + static_cast<u64>(i) * 24ULL;
      if (nd->tag == BB_RAW_LEAF) {
        u32 loff = nd->left_or_off;
        u32 llen = nd->right_or_len;
        if (cur_aux >= aux_cap) { return 0ULL; }
        u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                    aux_dst + cur_aux, aux_cap - cur_aux, meta3);
        if (flen == 0ULL) { return 0ULL; }
        u32 lfk_nv = rd_u32_le(aux_dst + cur_aux + 4ULL);
        u64 vlen = farkas_write_lfk_vmap(tab, lfk_nv, aux_dst + cur_aux + flen,
                                         aux_cap - (cur_aux + flen));
        if (vlen == 0ULL) { return 0ULL; }
        wr_u32_le(trec + 0ULL,  0u);
        wr_u32_le(trec + 4ULL,  static_cast<u32>(cur_aux));
        wr_u32_le(trec + 8ULL,  meta3[0u]);
        wr_u32_le(trec + 12ULL, static_cast<u32>(cur_aux) + meta3[0u]);
        wr_u32_le(trec + 16ULL, meta3[1u]);
        wr_u32_le(trec + 20ULL, meta3[2u]);
        u64 next_aux = align8_up(cur_aux + flen + vlen);
        if (next_aux > aux_cap) { return 0ULL; }
        for (u64 z = cur_aux + flen + vlen; z < next_aux; z = z + 1ULL) {
          aux_dst[z] = static_cast<u8>(0u);
        }
        cur_aux = next_aux;
      } else {
        u32 var_tid = tab->var_dag_tid[nd->split_var];
        wr_u32_le(trec + 0ULL,  1u);
        wr_u32_le(trec + 4ULL,  var_tid);
        wr_u32_le(trec + 8ULL,  bb->compact_map[i]);
        wr_u32_le(trec + 12ULL, bb->compact_stk[i]);
        wr_u32_le(trec + 16ULL, nd->left_or_off);
        wr_u32_le(trec + 20ULL, nd->right_or_len);
      }
    }
    wr_u32_le(step_bytes + th_boff + 0ULL,  STEP_OP_SUB_LIA);
    wr_u32_le(step_bytes + th_boff + 4ULL,  concl_tid);
    wr_u32_le(step_bytes + th_boff + 8ULL,  n_assume);
    wr_u32_le(step_bytes + th_boff + 12ULL, 3u);
    for (u32 p = 0u; p < n_assume; p = p + 1u) {
      wr_u32_le(step_bytes + th_boff + static_cast<u64>(4u + p) * 4ULL, p);
    }
    u64 ab = th_boff + static_cast<u64>(4u + n_assume) * 4ULL;
    wr_u32_le(step_bytes + ab + 0ULL, 0u);
    wr_u32_le(step_bytes + ab + 4ULL, n_fn);
    wr_u32_le(step_bytes + ab + 8ULL, n_fn - 1u);
    aux_len = cur_aux;
  }

  u64 aux_padded = align8_up(aux_len);
  if (aux_off + aux_padded > out_cap) { return 0ULL; }
  for (u64 p = aux_len; p < aux_padded; p = p + 1ULL) {
    aux_dst[p] = static_cast<u8>(0u);
  }

  wr_u32_le(out_buf + 0ULL,  CPCP_MAGIC32);
  wr_u32_le(out_buf + 4ULL,  CPCP_VERSION32);
  wr_u32_le(out_buf + 24ULL, n_lit_x);
  wr_u32_le(out_buf + 28ULL, n_steps);
  wr_u32_le(out_buf + 32ULL, step_words);
  wr_u32_le(out_buf + 36ULL, bb->max_bb_depth);
  wr_u32_le(out_buf + 40ULL, 8192u);
  wr_u32_le(out_buf + 44ULL, static_cast<u32>(aux_len));
  return aux_off + aux_padded;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_c_api "
#include \"sundance_p1_5_farkas.hpp\"

namespace sundance::lira {

extern \"C\" u64 sundance_lira_ctx_new(u8 *pool_buf, u64 pool_cap,
                                       u32 max_depth, u32 max_nodes, u32 max_pivots) {
  LiraTableau *tab = lira_tab_init(pool_buf, pool_cap, 32u, 32u);
  if (tab == nullptr) { return 0ULL; }
  LiraBbState *bb = lira_bb_init(tab, max_depth, max_nodes, max_pivots);
  return reinterpret_cast<u64>(bb);
}

extern \"C\" u64 sundance_lira_get_pool(u64 ctx_h) {
  if (ctx_h == 0ULL) { return 0ULL; }
  return reinterpret_cast<u64>(reinterpret_cast<LiraBbState *>(ctx_h)->tab->pool);
}

extern \"C\" u32 sundance_lira_ensure_pool(u64 ctx_h, u64 min_free) {
  if (ctx_h == 0ULL) { return 0u; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (!lira_ensure_bipool(tab, min_free)) {
    tab->oom_flag = 1u;
    return 0u;
  }
  return 1u;
}

static inline bool bi_handle_valid(BiPool *pool, u64 h) {
  if (h == BI_OOM) { return false; }
  if ((h & 1ULL) != 0ULL) { return true; }
  u64 idx = (h >> 1ULL) - 1ULL;
  if (idx >= pool->len) { return false; }
  const u64 *limbs = reinterpret_cast<const u64 *>(pool->limbs);
  u64 n = limbs[idx] >> 1ULL;
  if (n == 0ULL || n >= pool->len - idx) { return false; }
  return limbs[idx + n] != 0ULL;
}

extern \"C\" u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  return lira_tab_add_var(bb->tab, static_cast<u8>(is_int), dag_tid, static_cast<u8>(is_shared));
}

extern \"C\" u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 kind, i64 c0,
                                           const u32 *vars, const i64 *coeffs, u32 nt) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  u64 c0_bi = bi_from_i64(pool, c0);
  if (c0_bi == BI_OOM) { tab->oom_flag = 1u; return LIRA_NONE; }
  if (nt > 512u) { return LIRA_NONE; }
  u64 *cbuf = &tab->limb_scr[256u];
  for (u32 i = 0u; i < nt; i = i + 1u) {
    cbuf[i] = bi_from_i64(pool, coeffs[i]);
    if (cbuf[i] == BI_OOM) { tab->oom_flag = 1u; return LIRA_NONE; }
  }
  u32 hid = lira_register_hyp(tab, kind, c0_bi, vars, cbuf, nt, 0, LIRA_NONE, HYP_FLAG_ORIG);
  if (hid != LIRA_NONE && tab->n_elim > 0u) {
    if (!lira_apply_active_eq_elims(tab, hid)) { return LIRA_NONE; }
  }
  return hid;
}

extern \"C\" u32 sundance_lira_add_hyp_bignum(u64 ctx_h, u32 kind, u64 c0_bi,
                                              const u32 *vars, const u64 *coeffs_bi, u32 nt) {
  if (ctx_h == 0ULL || kind > HYP_EQ) { return LIRA_NONE; }
  if (nt > 0u && (vars == nullptr || coeffs_bi == nullptr)) { return LIRA_NONE; }
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab;
  if (!lira_ensure_bipool(tab, static_cast<u64>(nt) * 8ULL + 256ULL)) {
    tab->oom_flag = 1u;
    return LIRA_NONE;
  }
  BiPool *pool = tab->pool;
  if (!bi_handle_valid(pool, c0_bi)) { return LIRA_NONE; }
  for (u32 i = 0u; i < nt; i = i + 1u) {
    if (vars[i] >= tab->n_vars || !bi_handle_valid(pool, coeffs_bi[i])) {
      return LIRA_NONE;
    }
  }
  u32 hid = lira_register_hyp(tab, kind, c0_bi, vars, coeffs_bi, nt, 0, LIRA_NONE, HYP_FLAG_ORIG);
  if (hid != LIRA_NONE && tab->n_elim > 0u) {
    if (!lira_apply_active_eq_elims(tab, hid)) { return LIRA_NONE; }
  }
  return hid;
}

extern \"C\" void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (hyp_id < tab->n_hyps) {
    tab->hyps[hyp_id].lit = lit;
    tab->hyps[hyp_id].dag_tid = dag_tid;
  }
}

extern \"C\" void sundance_lira_set_hyp_assert(u64 ctx_h, u32 hyp_id, u32 assert_idx, u32 dag_tid) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (hyp_id < tab->n_hyps) {
    tab->hyp_assert_idx[hyp_id] = assert_idx;
    tab->hyps[hyp_id].dag_tid = dag_tid;
  }
}

extern \"C\" void sundance_lira_set_cpcp_prob(u64 ctx_h, u32 concl_tid, const u64 *prob_lits,
                                              u32 n_prob_lits, u32 require_prob_lits) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  bb->cpcp_concl_tid = concl_tid;
  bb->cpcp_prob_lits = prob_lits;
  bb->cpcp_n_prob_lits = n_prob_lits;
  bb->cpcp_require_prob_lits = require_prob_lits;
}

extern \"C\" u32 sundance_lira_get_bb_split_mags(u64 ctx_h, u64 *out_mags, u32 max_mags) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;
  u32 cnt = 0u;
  for (u32 i = 0u; i < bb->n_final_nodes; i = i + 1u) {
    BbRawNode *nd = &bb->final_nodes[i];
    if (nd->tag != BB_RAW_SPLIT) { continue; }
    u64 mag = 0ULL;
    if (nd->floor_bi != BI_ZERO) {
      if (bi_limb_len(pool, nd->floor_bi) > 1ULL) { return LIRA_NONE; }
      u64 hdr = bi_unpack_mag(pool, nd->floor_bi, &tab->limb_scr[16u]);
      if ((hdr >> 1ULL) > 1ULL) { return LIRA_NONE; }
      mag = tab->limb_scr[16u];
      if (mag > 0x7FFFFFFFFFFFFFFEULL) { return LIRA_NONE; }
    }
    bool dup = false;
    for (u32 j = 0u; j < cnt; j = j + 1u) {
      if (out_mags != nullptr && j < max_mags && out_mags[j] == mag) { dup = true; break; }
    }
    if (!dup) {
      if (out_mags != nullptr && cnt < max_mags) { out_mags[cnt] = mag; }
      cnt = cnt + 1u;
    }
  }
  return cnt;
}

extern \"C\" u32 sundance_lira_eq_elim(u64 ctx_h, u32 eq_hyp_id) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (!lira_eq_elim_step(tab, eq_hyp_id)) { return 0u; }
  u32 ridx = tab->n_elim - 1u;
  for (u32 h = 0u; h < tab->n_hyps; h = h + 1u) {
    if (h != eq_hyp_id) {
      if (!lira_eq_elim_subst_hyp(tab, ridx, h)) { return 0u; }
    }
  }
  return 1u;
}

extern \"C\" u32 sundance_lira_push(u64 ctx_h) {
  return lra_push_level(reinterpret_cast<LiraBbState *>(ctx_h)->tab) ? 1u : 0u;
}

extern \"C\" void sundance_lira_backtrack(u64 ctx_h, u32 target_lvl) {
  lra_backtrack(reinterpret_cast<LiraBbState *>(ctx_h)->tab, target_lvl);
}

extern \"C\" u32 sundance_lira_assert_hyp(u64 ctx_h, u32 hyp_id) {
  return lra_assert_hyp(reinterpret_cast<LiraBbState *>(ctx_h)->tab, hyp_id) ? 1u : 0u;
}

extern \"C\" u64 sundance_lira_check_lra(u64 ctx_h) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  bb->n_final_nodes = 0u;
  return lra_simplex_check(bb->tab, bb->max_pivots);
}

extern \"C\" u64 sundance_lira_check_lira(u64 ctx_h) {
  return lira_bb_solve(reinterpret_cast<LiraBbState *>(ctx_h));
}

extern \"C\" u32 sundance_lira_get_model_i64(u64 ctx_h, u32 var_id, i64 *out_nd2) {
  if (ctx_h == 0ULL || out_nd2 == nullptr) { return 0u; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (var_id >= tab->n_vars) { return 0u; }
  if (!bi_to_i64_word(tab->pool, tab->model_val[var_id].num, tab->limb_scr)) { return 0u; }
  i64 num = static_cast<i64>(tab->limb_scr[1u]);
  if (!bi_to_i64_word(tab->pool, tab->model_val[var_id].den, tab->limb_scr)) { return 0u; }
  i64 den = static_cast<i64>(tab->limb_scr[1u]);
  out_nd2[0u] = num;
  out_nd2[1u] = den;
  return 1u;
}

extern \"C\" u32 sundance_lira_get_model_bignum(u64 ctx_h, u32 var_id, u64 *out_nd2) {
  if (ctx_h == 0ULL || out_nd2 == nullptr) { return 0u; }
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (var_id >= tab->n_vars) { return 0u; }
  out_nd2[0u] = tab->model_val[var_id].num;
  out_nd2[1u] = tab->model_val[var_id].den;
  return 1u;
}

extern \"C\" u32 sundance_lira_extract_conflict_lits(u64 ctx_h, i32 *out_lits, u32 max_lits) {
  return lira_bb_extract_conflict_lits(reinterpret_cast<const LiraBbState *>(ctx_h),
                                       out_lits, max_lits);
}

extern \"C\" u32 sundance_lira_no_discover(u64 ctx_h, u32 *out_pairs_uv, u32 max_pairs) {
  LiraBbState *bb = reinterpret_cast<LiraBbState *>(ctx_h);
  u32 n = lira_no_discover_model_equalities(bb);
  u32 copy_n = (n < max_pairs) ? n : max_pairs;
  for (u32 i = 0u; i < copy_n; i = i + 1u) {
    out_pairs_uv[2u * i] = bb->model_eqs[i].u_var;
    out_pairs_uv[2u * i + 1u] = bb->model_eqs[i].v_var;
  }
  return n;
}

extern \"C\" u32 sundance_lira_no_implied_eq(u64 ctx_h, u32 u_var, u32 v_var) {
  return lira_no_is_implied_equality(reinterpret_cast<LiraBbState *>(ctx_h), u_var, v_var)
             ? 1u : 0u;
}

extern \"C\" u32 sundance_lira_no_trichotomy(u64 ctx_h, u32 u_var, u32 v_var, u32 *out_hyps3) {
  return lira_no_request_trichotomy(reinterpret_cast<LiraBbState *>(ctx_h), u_var, v_var, out_hyps3)
             ? 1u : 0u;
}

extern \"C\" u64 sundance_lira_emit_witness(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  return farkas_emit_witness_bundle(reinterpret_cast<LiraBbState *>(ctx_h),
                                    out_buf, out_cap, allow_ord1);
}

extern \"C\" u64 sundance_lira_emit_cpcp_cert(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  return farkas_emit_cpcp_cert(reinterpret_cast<LiraBbState *>(ctx_h),
                               out_buf, out_cap, allow_ord1);
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.FarkasEmit`. -/
def farkasEmitFns : List Fn :=
  farkas_emit_core_fns ++ farkas_cpcp_emit_fns ++ farkas_c_api_fns

theorem farkasEmitFns_wf : ∀ f ∈ farkasEmitFns, f.Wf := by
  intro f hf
  simp only [farkasEmitFns, List.mem_append] at hf
  rcases hf with (h | h) | h
  · exact farkas_emit_core_fns_wf f h
  · exact farkas_cpcp_emit_fns_wf f h
  · exact farkas_c_api_fns_wf f h

/-- Complete `P1-5` LIRA engine function list linking merged `Std.Alloc` (`27` fns) +
merged `Std.BigNum` (`44` fns) + `{LiraTableau, LraSimplex, LiraBb, FarkasEmit}` core. -/
def sundanceLiraCoreFns : List Fn :=
  Slab.c0AllocMod.fns ++ BigRat.bigNumMod.fns ++
  liraTableauFns ++ lraSimplexFns ++ liraBbFns ++
  farkas_emit_core_fns ++ farkas_cpcp_emit_fns ++ farkas_c_api_fns

/-- Closed acyclic `LeanQbe.T.Module` for the programmatic LIRA engine (`0` externs, `0` exits). -/
def sundanceLiraCoreMod : LeanQbe.T.Module :=
  { fns := sundanceLiraCoreFns, externs := [], exits := [] }

end

#guard sundanceLiraCoreMod.checkAcyclic == true
#guard sundanceLiraCoreMod.externs.isEmpty
#guard sundanceLiraCoreMod.exits.isEmpty
#guard (sundanceLiraCoreFns.map Fn.name).eraseDups.length == sundanceLiraCoreFns.length

public section

private theorem bigNumMod_wf_local : ∀ f ∈ BigRat.bigNumMod.fns, f.Wf := by
  intro f hf
  simp only [BigRat.bigNumMod, BigInt.biLimbPrims, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact LeanQbe.T.LeanLCNF.bn_trim_wf
    · exact LeanQbe.T.LeanLCNF.bn_copy_wf
    · exact LeanQbe.T.LeanLCNF.bn_zero_wf
    · exact LeanQbe.T.LeanLCNF.bn_cmp_fixed_wf
    · exact LeanQbe.T.LeanLCNF.bn_cmp_wf
    · exact LeanQbe.T.LeanLCNF.bn_add_wf
    · exact LeanQbe.T.LeanLCNF.bn_add_one_wf
    · exact LeanQbe.T.LeanLCNF.bn_sub_wf
  · simp only [BigInt.biLimbOps_fns, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact BigInt.bi_bn_mul_add_row_wf
    · exact BigInt.bi_bn_mul_wf
    · exact BigInt.bi_bn_shl1_add_wf
    · exact BigInt.bi_bn_sub_inplace_wf
    · exact BigInt.bi_bn_divmod_word_wf
    · exact BigInt.bi_bn_divmod_wf
  · simp only [BigInt.biCore_fns, List.mem_cons, List.not_mem_nil, or_false] at h3
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact BigInt.bi_pool_init_wf
    · exact BigInt.bi_is_neg_wf
    · exact BigInt.bi_limb_len_wf
    · exact BigInt.bi_unpack_mag_wf
    · exact BigInt.bi_from_mag1_wf
    · exact BigInt.bi_pack_limbs_wf
    · exact BigInt.bi_from_i64_wf
    · exact BigInt.bi_cmp_pool_mag_wf
    · exact BigInt.bi_cmp_wf
    · exact BigInt.bi_neg_wf
    · exact BigInt.bi_add_core_wf
    · exact BigInt.bi_add_wf
    · exact BigInt.bi_sub_wf
    · exact BigInt.bi_mul_wf
    · exact BigInt.bi_divmod_wf
    · exact BigInt.bi_gcd_wf
  · simp only [BigRat.brCore_fns, List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact BigRat.br_normalize_wf
    · exact BigRat.br_from_i64_wf
    · exact BigRat.br_from_i64_pair_wf
    · exact BigRat.br_add_wf
    · exact BigRat.br_sub_wf
    · exact BigRat.br_mul_wf
    · exact BigRat.br_div_wf
    · exact BigRat.br_cmp_wf
    · exact BigRat.br_floor_wf
    · exact BigRat.qd_add_wf
    · exact BigRat.qd_sub_wf
    · exact BigRat.qd_cmp_wf
    · exact BigRat.qd_mul_rat_wf
    · exact BigRat.qd_floor_wf

theorem sundanceLiraCoreMod_wf : ∀ f ∈ sundanceLiraCoreMod.fns, f.Wf := by
  intro f hf
  simp only [sundanceLiraCoreMod, sundanceLiraCoreFns, List.mem_append] at hf
  rcases hf with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Slab.c0AllocMod_wf f h
  · exact bigNumMod_wf_local f h
  · exact liraTableauFns_wf f h
  · exact lraSimplexFns_wf f h
  · exact liraBbFns_wf f h
  · exact farkas_emit_core_fns_wf f h
  · exact farkas_cpcp_emit_fns_wf f h
  · exact farkas_c_api_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src.FarkasEmit
