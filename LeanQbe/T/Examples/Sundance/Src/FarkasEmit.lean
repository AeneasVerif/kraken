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
public import LeanQbe.T.Examples.Sundance.Src.Header
public import LeanQbe.T.Examples.Sundance.Src.Arena
public import LeanQbe.T.Examples.Sundance.Src.Parser
public import LeanQbe.T.Examples.Sundance.Src.LiraTableau
public import LeanQbe.T.Examples.Sundance.Src.LraSimplex
public import LeanQbe.T.Examples.Sundance.Src.LiraBb
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Std.Alloc.Src.Header
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.Examples.Sundance.Src.Header
meta import LeanQbe.T.Examples.Sundance.Src.Arena
meta import LeanQbe.T.Examples.Sundance.Src.Parser
meta import LeanQbe.T.Examples.Sundance.Src.LiraTableau
meta import LeanQbe.T.Examples.Sundance.Src.LraSimplex
meta import LeanQbe.T.Examples.Sundance.Src.LiraBb
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.FarkasEmit`: `ORD1` / `LFK1` / B&B Witness Emitter & CDCL(LIRA) Driver (`P1-5`)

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
4. **End-to-End SMT-LIB2 / `CPC1` CDCL(LIRA + UF) Solver (`sundance_lira_solve_smt2`)**: links
   `Std.Alloc` (`27` fns) + `Std.BigNum` (`44` fns) + `Sundance.Src.{Header,Arena,Parser}` into
   closed, `0`-extern, `0`-exit acyclic `sundanceLiraFullMod` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.FarkasEmit

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.BigNum.Src
open LeanQbe.T.Examples.Sundance.Src.Header
open LeanQbe.T.Examples.Sundance.Src.Arena
open LeanQbe.T.Examples.Sundance.Src.Parser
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
u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared);
u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 kind, i64 c0,
                              const u32 *vars, const i64 *coeffs, u32 nt);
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

cpp0_header! "sundance_p1_5_smt_ws.hpp" "
#ifndef SUNDANCE_P1_5_SMT_WS_HPP
#define SUNDANCE_P1_5_SMT_WS_HPP

#include \"sundance_parser.hpp\"

extern \"C\" {
u64 sundance_lira_ctx_new(u8 *pool_buf, u64 pool_cap,
                          u32 max_depth, u32 max_nodes, u32 max_pivots);
u32 sundance_lira_add_var(u64 ctx_h, u32 is_int, u32 dag_tid, u32 is_shared);
u32 sundance_lira_add_hyp_i64(u64 ctx_h, u32 kind, i64 c0,
                              const u32 *vars, const i64 *coeffs, u32 nt);
void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid);
u32 sundance_lira_push(u64 ctx_h);
void sundance_lira_backtrack(u64 ctx_h, u32 target_lvl);
u32 sundance_lira_assert_hyp(u64 ctx_h, u32 hyp_id);
u64 sundance_lira_check_lira(u64 ctx_h);
u32 sundance_lira_get_model_i64(u64 ctx_h, u32 var_id, i64 *out_nd2);
u32 sundance_lira_extract_conflict_lits(u64 ctx_h, i32 *out_lits, u32 max_lits);
u64 sundance_lira_emit_witness(u64 ctx_h, u8 *out_buf, u64 out_cap, u32 allow_ord1);
}

namespace sundance::lira {

static constexpr i64 I64_MIN_VAL = static_cast<i64>(0x8000000000000000ULL);
static constexpr u64 I64_MAX_U   = 0x7FFFFFFFFFFFFFFFULL;
static constexpr u32 WS_NONE_U32 = 0xFFFFFFFFu;

struct Rat64 { i64 n; i64 d; };
struct AffForm { u32 off; u32 len; i64 cn; i64 cd; };
struct UfCall { u32 sym_id; u32 res_var; u32 arg_off; u32 arity; };
struct NlCheck { u32 op; u32 res_var; u32 a_tid; u32 b_tid; };

struct SmtLiraWs {
  u64 ctx_h;
  u32 err;
  u32 cap_nodes;     u32 cap_syms;       u32 cap_bvars;
  u32 cap_clauses;   u32 cap_cl_lits;    u32 cap_tmp;
  u32 cap_uf;        u32 cap_uf_args;    u32 cap_nls;
  AffForm *aff;
  u32 *aff_vars;     Rat64 *aff_coeffs;  u32 n_aff_terms;  u32 cap_aff_terms;
  u32 *sym_lvar;     u32 *node_bvar;
  u32 *var_pos_hyp;  u32 *var_neg_hyp;   i8 *bval;         u8 *lvar_is_int;
  i32 *cl_lits;      u32 *cl_off;        u32 *cl_len;
  u32 n_bvars;       u32 n_clauses;      u32 n_cl_lits;
  i32 *trail;        u32 *dec_flag;      u32 trail_len;
  UfCall *uf_calls;  u32 *uf_args;       u32 n_uf;         u32 n_uf_args;
  NlCheck *nls;      u32 n_nls;
  u32 *tmp_v;        i64 *tmp_c;         i32 *tmp_lits;    i64 *nd_pair;
  Rat64 *rat_tmp;
};

static inline i64 ws_neg64(SmtLiraWs *ws, i64 a) {
  if (a == I64_MIN_VAL) { ws->err = 1u; return 0; }
  return static_cast<i64>(0ULL - static_cast<u64>(a));
}

static inline i64 ws_add64(SmtLiraWs *ws, i64 a, i64 b) {
  u64 ua = static_cast<u64>(a);
  u64 ub = static_cast<u64>(b);
  u64 ur = ua + ub;
  if ((((ua ^ ur) & (ub ^ ur)) >> 63ULL) != 0ULL) { ws->err = 1u; return 0; }
  i64 r = static_cast<i64>(ur);
  if (r == I64_MIN_VAL) { ws->err = 1u; return 0; }
  return r;
}

static inline i64 ws_mul64(SmtLiraWs *ws, i64 a, i64 b) {
  if (a == I64_MIN_VAL || b == I64_MIN_VAL) { ws->err = 1u; return 0; }
  if (a == 0 || b == 0) { return 0; }
  bool neg = (a < 0) != (b < 0);
  u64 ua = (a < 0) ? (0ULL - static_cast<u64>(a)) : static_cast<u64>(a);
  u64 ub = (b < 0) ? (0ULL - static_cast<u64>(b)) : static_cast<u64>(b);
  if (ua > I64_MAX_U / ub) { ws->err = 1u; return 0; }
  u64 prod = ua * ub;
  return neg ? static_cast<i64>(0ULL - prod) : static_cast<i64>(prod);
}

static inline u32 ws_new_bvar(SmtLiraWs *ws) {
  if (ws->n_bvars + 1u >= ws->cap_bvars) { ws->err = 1u; return 0u; }
  u32 v = ws->n_bvars + 1u;
  ws->n_bvars = v;
  ws->var_pos_hyp[v] = WS_NONE_U32;
  ws->var_neg_hyp[v] = WS_NONE_U32;
  ws->bval[v] = static_cast<i8>(0);
  return v;
}

static inline bool ws_add_cl(SmtLiraWs *ws, const i32 *ls, u32 k) {
  if (ws->n_clauses >= ws->cap_clauses || k > ws->cap_cl_lits - ws->n_cl_lits) {
    ws->err = 1u;
    return false;
  }
  u32 off = ws->n_cl_lits;
  for (u32 i = 0u; i < k; i = i + 1u) { ws->cl_lits[off + i] = ls[i]; }
  ws->cl_off[ws->n_clauses] = off;
  ws->cl_len[ws->n_clauses] = k;
  ws->n_cl_lits = off + k;
  ws->n_clauses = ws->n_clauses + 1u;
  return true;
}

i64 ws_gcd64(SmtLiraWs *ws, i64 a, i64 b);
i64 ws_lcm64(SmtLiraWs *ws, i64 a, i64 b);
bool r64_set_norm(SmtLiraWs *ws, Rat64 *dst, i64 n, i64 d);
bool aff_set_norm(SmtLiraWs *ws, AffForm *dst, u32 off, u32 len, i64 n, i64 d);
bool r64_add_nd(SmtLiraWs *ws, Rat64 *dst, const Rat64 *a, i64 bn, i64 bd);
bool r64_mul_nd(SmtLiraWs *ws, Rat64 *dst, const Rat64 *a, i64 bn, i64 bd);
u32 ws_reg_diff_hyp(SmtLiraWs *ws, u32 kind, u32 a_tid, u32 b_tid, i64 scale_ab);
bool ws_eval_aff_rat(SmtLiraWs *ws, u32 tid, i64 *out_nd2);
bool ws_translate_arena(sundance::TermArena *ar, SmtLiraWs *ws);

} // namespace sundance::lira

#endif
"

cpp0_decl! (wf := true, prune_inline := true) farkas_smt2_rat "
#include \"sundance_p1_5_smt_ws.hpp\"

namespace sundance::lira {

i64 ws_gcd64(SmtLiraWs *ws, i64 a, i64 b) {
  if (a == I64_MIN_VAL || b == I64_MIN_VAL) { ws->err = 1u; return 1; }
  u64 ua = (a < 0) ? (0ULL - static_cast<u64>(a)) : static_cast<u64>(a);
  u64 ub = (b < 0) ? (0ULL - static_cast<u64>(b)) : static_cast<u64>(b);
  while (ub != 0ULL) { u64 r = ua % ub; ua = ub; ub = r; }
  if (ua > I64_MAX_U) { ws->err = 1u; return 1; }
  return (ua == 0ULL) ? 1 : static_cast<i64>(ua);
}

i64 ws_lcm64(SmtLiraWs *ws, i64 a, i64 b) {
  if (a <= 0 || b <= 0) { ws->err = 1u; return 1; }
  i64 g = ws_gcd64(ws, a, b);
  i64 r = ws_mul64(ws, a / g, b);
  if (r <= 0) { ws->err = 1u; return 1; }
  return r;
}

bool r64_set_norm(SmtLiraWs *ws, Rat64 *dst, i64 n, i64 d) {
  if (d == 0 || n == I64_MIN_VAL || d == I64_MIN_VAL) {
    ws->err = 1u;
    dst->n = 0;
    dst->d = 1;
    return false;
  }
  if (d < 0) { n = ws_neg64(ws, n); d = ws_neg64(ws, d); }
  if (n == 0) { dst->n = 0; dst->d = 1; return ws->err == 0u; }
  i64 g = ws_gcd64(ws, n, d);
  dst->n = n / g;
  dst->d = d / g;
  return ws->err == 0u;
}

bool aff_set_norm(SmtLiraWs *ws, AffForm *dst, u32 off, u32 len, i64 n, i64 d) {
  dst->off = off;
  dst->len = len;
  if (d == 0 || n == I64_MIN_VAL || d == I64_MIN_VAL) {
    ws->err = 1u;
    dst->cn = 0;
    dst->cd = 1;
    return false;
  }
  if (d < 0) { n = ws_neg64(ws, n); d = ws_neg64(ws, d); }
  if (n == 0) { dst->cn = 0; dst->cd = 1; return ws->err == 0u; }
  i64 g = ws_gcd64(ws, n, d);
  dst->cn = n / g;
  dst->cd = d / g;
  return ws->err == 0u;
}

bool r64_add_nd(SmtLiraWs *ws, Rat64 *dst, const Rat64 *a, i64 bn, i64 bd) {
  i64 an = a->n;
  i64 ad = a->d;
  if (ad == 0 || bd == 0) { ws->err = 1u; dst->n = 0; dst->d = 1; return false; }
  i64 gd = ws_gcd64(ws, ad, bd);
  i64 ad_g = ad / gd;
  i64 bd_g = bd / gd;
  i64 sn = ws_add64(ws, ws_mul64(ws, an, bd_g), ws_mul64(ws, bn, ad_g));
  i64 sd = ws_mul64(ws, ad, bd_g);
  return r64_set_norm(ws, dst, sn, sd);
}

bool r64_mul_nd(SmtLiraWs *ws, Rat64 *dst, const Rat64 *a, i64 bn, i64 bd) {
  i64 an = a->n;
  i64 ad = a->d;
  if (ad == 0 || bd == 0) { ws->err = 1u; dst->n = 0; dst->d = 1; return false; }
  i64 g1 = ws_gcd64(ws, an, bd);
  i64 g2 = ws_gcd64(ws, bn, ad);
  i64 pn = ws_mul64(ws, an / g1, bn / g2);
  i64 pd = ws_mul64(ws, ad / g2, bd / g1);
  return r64_set_norm(ws, dst, pn, pd);
}

u32 ws_reg_diff_hyp(SmtLiraWs *ws, u32 kind, u32 a_tid, u32 b_tid, i64 scale_ab) {
  if (ws->err != 0u) { return WS_NONE_U32; }
  AffForm *a = &ws->aff[a_tid];
  AffForm *b = &ws->aff[b_tid];
  if (a->len > ws->cap_tmp || b->len > ws->cap_tmp - a->len) {
    ws->err = 1u;
    return WS_NONE_U32;
  }
  i64 lcm_d = ws_lcm64(ws, a->cd, b->cd);
  for (u32 i = 0u; i < a->len; i = i + 1u) {
    lcm_d = ws_lcm64(ws, lcm_d, ws->aff_coeffs[a->off + i].d);
  }
  for (u32 j = 0u; j < b->len; j = j + 1u) {
    lcm_d = ws_lcm64(ws, lcm_d, ws->aff_coeffs[b->off + j].d);
  }
  ws->rat_tmp[0u].n = a->cn;
  ws->rat_tmp[0u].d = a->cd;
  if (!r64_add_nd(ws, &ws->rat_tmp[0u], &ws->rat_tmp[0u], ws_neg64(ws, b->cn), b->cd)) {
    return WS_NONE_U32;
  }
  i64 dcn = ws->rat_tmp[0u].n;
  i64 dcd = ws->rat_tmp[0u].d;
  i64 c0 = ws_mul64(ws, ws_mul64(ws, scale_ab, dcn), lcm_d / dcd);
  i64 neg_scale = ws_neg64(ws, scale_ab);
  u32 nt = 0u;
  for (u32 i = 0u; i < a->len; i = i + 1u) {
    Rat64 *r = &ws->aff_coeffs[a->off + i];
    ws->tmp_v[nt] = ws->aff_vars[a->off + i];
    ws->tmp_c[nt] = ws_mul64(ws, ws_mul64(ws, scale_ab, r->n), lcm_d / r->d);
    nt = nt + 1u;
  }
  for (u32 j = 0u; j < b->len; j = j + 1u) {
    Rat64 *r = &ws->aff_coeffs[b->off + j];
    ws->tmp_v[nt] = ws->aff_vars[b->off + j];
    ws->tmp_c[nt] = ws_mul64(ws, ws_mul64(ws, neg_scale, r->n), lcm_d / r->d);
    nt = nt + 1u;
  }
  if (kind == 1u) {
    bool all_int_vars = true;
    for (u32 m = 0u; m < nt; m = m + 1u) {
      u32 vid = ws->tmp_v[m];
      if (vid >= ws->cap_bvars || ws->lvar_is_int[vid] == static_cast<u8>(0u)) {
        all_int_vars = false;
        break;
      }
    }
    if (all_int_vars) {
      c0 = ws_add64(ws, c0, 1);
      kind = 0u;
    }
  }
  if (ws->err != 0u) { return WS_NONE_U32; }
  u32 hid = sundance_lira_add_hyp_i64(ws->ctx_h, kind, c0, ws->tmp_v, ws->tmp_c, nt);
  if (hid == WS_NONE_U32) { ws->err = 1u; }
  return hid;
}

bool ws_eval_aff_rat(SmtLiraWs *ws, u32 tid, i64 *out_nd2) {
  if (ws->err != 0u || tid >= ws->cap_nodes) { return false; }
  const AffForm *f = &ws->aff[tid];
  if (!r64_set_norm(ws, &ws->rat_tmp[1u], f->cn, f->cd)) { return false; }
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    if (sundance_lira_get_model_i64(ws->ctx_h, ws->aff_vars[f->off + i], ws->nd_pair) == 0u) {
      return false;
    }
    if (!r64_mul_nd(ws, &ws->rat_tmp[2u], &ws->aff_coeffs[f->off + i],
                    ws->nd_pair[0u], ws->nd_pair[1u])) {
      return false;
    }
    if (!r64_add_nd(ws, &ws->rat_tmp[1u], &ws->rat_tmp[1u],
                    ws->rat_tmp[2u].n, ws->rat_tmp[2u].d)) {
      return false;
    }
  }
  out_nd2[0u] = ws->rat_tmp[1u].n;
  out_nd2[1u] = ws->rat_tmp[1u].d;
  return ws->err == 0u;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_smt2_trans "
#include \"sundance_p1_5_smt_ws.hpp\"

namespace sundance::lira {

bool ws_emit_diseq_bvar(SmtLiraWs *ws, sundance::TermArena *ar,
                        u32 tid, u32 bv, u32 lhs, u32 rhs) {
  if (lhs >= tid || rhs >= tid) { return false; }
  u32 s0 = ar->nodes[lhs].sort_id;
  if (ar->nodes[rhs].sort_id != s0) { return false; }
  i32 g = static_cast<i32>(bv);
  if (s0 == ar->sid_bool) {
    i32 a = static_cast<i32>(ws->node_bvar[lhs]);
    i32 b = static_cast<i32>(ws->node_bvar[rhs]);
    if (a == 0 || b == 0) { return false; }
    ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = a;  ws->tmp_lits[2u] = b;
    ws_add_cl(ws, ws->tmp_lits, 3u);
    ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = -b;
    ws_add_cl(ws, ws->tmp_lits, 3u);
    ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = b;
    ws_add_cl(ws, ws->tmp_lits, 3u);
    ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = a;  ws->tmp_lits[2u] = -b;
    ws_add_cl(ws, ws->tmp_lits, 3u);
    return ws->err == 0u;
  }
  if (s0 != ar->sid_int && s0 != ar->sid_real) { return false; }
  u32 heq = ws_reg_diff_hyp(ws, 2u, lhs, rhs, 1);
  u32 v_lt = ws_new_bvar(ws);
  u32 v_gt = ws_new_bvar(ws);
  if (heq == WS_NONE_U32 || v_lt == 0u || v_gt == 0u) { return false; }
  u32 hlt = ws_reg_diff_hyp(ws, 1u, lhs, rhs, 1);
  u32 hgt = ws_reg_diff_hyp(ws, 1u, lhs, rhs, -1);
  if (hlt == WS_NONE_U32 || hgt == WS_NONE_U32) { return false; }
  sundance_lira_set_hyp_meta(ws->ctx_h, heq, -g, tid);
  ws->var_neg_hyp[bv] = heq;
  sundance_lira_set_hyp_meta(ws->ctx_h, hlt, static_cast<i32>(v_lt), tid);
  sundance_lira_set_hyp_meta(ws->ctx_h, hgt, static_cast<i32>(v_gt), tid);
  ws->var_pos_hyp[v_lt] = hlt;
  ws->var_pos_hyp[v_gt] = hgt;
  ws->tmp_lits[0u] = -g;
  ws->tmp_lits[1u] = static_cast<i32>(v_lt);
  ws->tmp_lits[2u] = static_cast<i32>(v_gt);
  ws_add_cl(ws, ws->tmp_lits, 3u);
  ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = -static_cast<i32>(v_lt);
  ws_add_cl(ws, ws->tmp_lits, 2u);
  ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = -static_cast<i32>(v_gt);
  ws_add_cl(ws, ws->tmp_lits, 2u);
  return ws->err == 0u;
}

bool ws_translate_arith_node(sundance::TermArena *ar, SmtLiraWs *ws, u32 tid) {
  u64 ctx_h = ws->ctx_h;
  sundance::NodeRec const &nd = ar->nodes[tid];
  sundance::NodeOp op = sundance::node_op(nd);
  sundance::ArityCode ac = sundance::node_arity(nd);
  u32 sid = nd.sort_id;
  if (sid != ar->sid_int && sid != ar->sid_real) { return false; }
  bool is_int_s = (sid == ar->sid_int);

  if (op == sundance::NodeOp::INT_POS || op == sundance::NodeOp::INT_NEG) {
    if (!is_int_s || ac != sundance::ArityCode::LITERAL || nd.a1 > 1u) { return false; }
    i64 val = 0;
    if (nd.a1 == 1u) {
      if (nd.a0 >= ar->n_lits) { return false; }
      u64 raw_m = ar->lits[nd.a0];
      if (raw_m > I64_MAX_U) { return false; }
      val = (op == sundance::NodeOp::INT_NEG)
                ? ws_neg64(ws, static_cast<i64>(raw_m))
                : static_cast<i64>(raw_m);
    }
    return aff_set_norm(ws, &ws->aff[tid], 0u, 0u, val, 1);
  }
  if (op == sundance::NodeOp::REAL_LIT) {
    if (is_int_s || ac != sundance::ArityCode::LITERAL) { return false; }
    if (nd.a1 == 0u) { return aff_set_norm(ws, &ws->aff[tid], 0u, 0u, 0, 1); }
    if (nd.a1 == 2u) {
      if (nd.a0 > ar->n_lits || 2u > ar->n_lits - nd.a0) { return false; }
      u64 raw_n = ar->lits[nd.a0];
      u64 raw_d = ar->lits[nd.a0 + 1u];
      if (raw_n == 0x8000000000000000ULL || raw_d == 0ULL || raw_d > I64_MAX_U) { return false; }
      return aff_set_norm(ws, &ws->aff[tid], 0u, 0u,
                          static_cast<i64>(raw_n), static_cast<i64>(raw_d));
    }
    if (nd.a1 == 3u) {
      if (nd.a0 > ar->n_lits || 3u > ar->n_lits - nd.a0) { return false; }
      u64 neg_f = ar->lits[nd.a0];
      u64 p_mag = ar->lits[nd.a0 + 1u];
      u64 q_mag = ar->lits[nd.a0 + 2u];
      if (neg_f > 1ULL || p_mag > I64_MAX_U || q_mag == 0ULL || q_mag > I64_MAX_U) {
        return false;
      }
      i64 num = (neg_f != 0ULL) ? ws_neg64(ws, static_cast<i64>(p_mag))
                                : static_cast<i64>(p_mag);
      return aff_set_norm(ws, &ws->aff[tid], 0u, 0u, num, static_cast<i64>(q_mag));
    }
    return false;
  }
  if (op == sundance::NodeOp::SYM_REF) {
    if ((ac != sundance::ArityCode::SYM_REF && ac != sundance::ArityCode::INLINE0) ||
        nd.a0 >= ar->n_syms || nd.a0 >= ws->cap_syms ||
        sundance::sym_kind(ar->syms[nd.a0]) != sundance::SymKind::FUN) {
      return false;
    }
    u32 lv = ws->sym_lvar[nd.a0];
    if (lv == WS_NONE_U32) {
      lv = sundance_lira_add_var(ctx_h, is_int_s ? 1u : 0u, tid, 1u);
      if (lv == WS_NONE_U32 || lv >= ws->cap_bvars) { return false; }
      ws->lvar_is_int[lv] = static_cast<u8>(is_int_s ? 1u : 0u);
      ws->sym_lvar[nd.a0] = lv;
    }
    u32 off = ws->n_aff_terms;
    if (1u > ws->cap_aff_terms - off) { return false; }
    ws->aff_vars[off] = lv;
    ws->aff_coeffs[off].n = 1;
    ws->aff_coeffs[off].d = 1;
    ws->n_aff_terms = off + 1u;
    return aff_set_norm(ws, &ws->aff[tid], off, 1u, 0, 1);
  }
  if (op == sundance::NodeOp::TO_REAL) {
    if (is_int_s || ac != sundance::ArityCode::INLINE1 || nd.a0 >= tid ||
        ar->nodes[nd.a0].sort_id != ar->sid_int) {
      return false;
    }
    AffForm *src = &ws->aff[nd.a0];
    return aff_set_norm(ws, &ws->aff[tid], src->off, src->len, src->cn, src->cd);
  }
  if (op == sundance::NodeOp::INT_NEG_OP || op == sundance::NodeOp::REAL_NEG_OP) {
    if (ac != sundance::ArityCode::INLINE1 || nd.a0 >= tid) { return false; }
    AffForm *c0 = &ws->aff[nd.a0];
    u32 off = ws->n_aff_terms;
    if (c0->len > ws->cap_aff_terms - off) { return false; }
    for (u32 i = 0u; i < c0->len; i = i + 1u) {
      ws->aff_vars[off + i] = ws->aff_vars[c0->off + i];
      r64_set_norm(ws, &ws->aff_coeffs[off + i],
                   ws_neg64(ws, ws->aff_coeffs[c0->off + i].n),
                   ws->aff_coeffs[c0->off + i].d);
    }
    ws->n_aff_terms = off + c0->len;
    return aff_set_norm(ws, &ws->aff[tid], off, c0->len, ws_neg64(ws, c0->cn), c0->cd);
  }
  if (op == sundance::NodeOp::INT_ADD || op == sundance::NodeOp::REAL_ADD ||
      op == sundance::NodeOp::INT_SUB || op == sundance::NodeOp::REAL_SUB) {
    if (ac != sundance::ArityCode::INLINE2 || nd.a0 >= tid || nd.a1 >= tid) { return false; }
    i64 s2 = (op == sundance::NodeOp::INT_SUB || op == sundance::NodeOp::REAL_SUB) ? -1 : 1;
    AffForm *a0 = &ws->aff[nd.a0];
    AffForm *a1 = &ws->aff[nd.a1];
    u32 off = ws->n_aff_terms;
    if (a0->len > ws->cap_aff_terms - off || a1->len > ws->cap_aff_terms - off - a0->len) {
      return false;
    }
    u32 k = 0u;
    for (u32 i = 0u; i < a0->len; i = i + 1u) {
      ws->aff_vars[off + k] = ws->aff_vars[a0->off + i];
      ws->aff_coeffs[off + k].n = ws->aff_coeffs[a0->off + i].n;
      ws->aff_coeffs[off + k].d = ws->aff_coeffs[a0->off + i].d;
      k = k + 1u;
    }
    for (u32 j = 0u; j < a1->len; j = j + 1u) {
      u32 vj = ws->aff_vars[a1->off + j];
      i64 cjn = ws_mul64(ws, s2, ws->aff_coeffs[a1->off + j].n);
      i64 cjd = ws->aff_coeffs[a1->off + j].d;
      bool hit = false;
      for (u32 i = 0u; i < k; i = i + 1u) {
        if (ws->aff_vars[off + i] == vj) {
          r64_add_nd(ws, &ws->aff_coeffs[off + i], &ws->aff_coeffs[off + i], cjn, cjd);
          hit = true;
          break;
        }
      }
      if (!hit) {
        ws->aff_vars[off + k] = vj;
        r64_set_norm(ws, &ws->aff_coeffs[off + k], cjn, cjd);
        k = k + 1u;
      }
    }
    ws->n_aff_terms = off + k;
    ws->rat_tmp[0u].n = a0->cn;
    ws->rat_tmp[0u].d = a0->cd;
    r64_add_nd(ws, &ws->rat_tmp[0u], &ws->rat_tmp[0u], ws_mul64(ws, s2, a1->cn), a1->cd);
    return aff_set_norm(ws, &ws->aff[tid], off, k, ws->rat_tmp[0u].n, ws->rat_tmp[0u].d);
  }
  if ((op == sundance::NodeOp::INT_MUL || op == sundance::NodeOp::REAL_MUL) &&
      ac == sundance::ArityCode::INLINE2 && nd.a0 < tid && nd.a1 < tid &&
      (ws->aff[nd.a0].len == 0u || ws->aff[nd.a1].len == 0u)) {
    AffForm *sc = (ws->aff[nd.a0].len == 0u) ? &ws->aff[nd.a0] : &ws->aff[nd.a1];
    AffForm *ex = (ws->aff[nd.a0].len == 0u) ? &ws->aff[nd.a1] : &ws->aff[nd.a0];
    u32 off = ws->n_aff_terms;
    u32 len = (sc->cn == 0) ? 0u : ex->len;
    if (len > ws->cap_aff_terms - off) { return false; }
    for (u32 i = 0u; i < len; i = i + 1u) {
      ws->aff_vars[off + i] = ws->aff_vars[ex->off + i];
      r64_mul_nd(ws, &ws->aff_coeffs[off + i], &ws->aff_coeffs[ex->off + i], sc->cn, sc->cd);
    }
    ws->n_aff_terms = off + len;
    ws->rat_tmp[0u].n = ex->cn;
    ws->rat_tmp[0u].d = ex->cd;
    r64_mul_nd(ws, &ws->rat_tmp[0u], &ws->rat_tmp[0u], sc->cn, sc->cd);
    return aff_set_norm(ws, &ws->aff[tid], off, len, ws->rat_tmp[0u].n, ws->rat_tmp[0u].d);
  }
  if (op == sundance::NodeOp::REAL_DIV && ac == sundance::ArityCode::INLINE2 &&
      nd.a0 < tid && nd.a1 < tid &&
      ws->aff[nd.a1].len == 0u && ws->aff[nd.a1].cn != 0) {
    i64 inv_n = ws->aff[nd.a1].cd;
    i64 inv_d = ws->aff[nd.a1].cn;
    AffForm *ex = &ws->aff[nd.a0];
    u32 off = ws->n_aff_terms;
    if (ex->len > ws->cap_aff_terms - off) { return false; }
    for (u32 i = 0u; i < ex->len; i = i + 1u) {
      ws->aff_vars[off + i] = ws->aff_vars[ex->off + i];
      r64_mul_nd(ws, &ws->aff_coeffs[off + i], &ws->aff_coeffs[ex->off + i], inv_n, inv_d);
    }
    ws->n_aff_terms = off + ex->len;
    ws->rat_tmp[0u].n = ex->cn;
    ws->rat_tmp[0u].d = ex->cd;
    r64_mul_nd(ws, &ws->rat_tmp[0u], &ws->rat_tmp[0u], inv_n, inv_d);
    return aff_set_norm(ws, &ws->aff[tid], off, ex->len, ws->rat_tmp[0u].n, ws->rat_tmp[0u].d);
  }
  if (op == sundance::NodeOp::SYM_APP && ac == sundance::ArityCode::SYM_APP && nd.a1 >= 2u) {
    u32 arity = nd.a1 - 1u;
    if (nd.a0 > ar->n_pool || nd.a1 > ar->n_pool - nd.a0) { return false; }
    if (ws->n_uf >= ws->cap_uf || arity > ws->cap_uf_args - ws->n_uf_args) { return false; }
    if (1u > ws->cap_aff_terms - ws->n_aff_terms) { return false; }
    for (u32 j = 0u; j < arity; j = j + 1u) {
      u32 atid = ar->pool[nd.a0 + 1u + j];
      if (atid >= tid) { return false; }
      u32 asid = ar->nodes[atid].sort_id;
      if (asid != ar->sid_int && asid != ar->sid_real) { return false; }
    }
    u32 pv = sundance_lira_add_var(ctx_h, is_int_s ? 1u : 0u, tid, 1u);
    if (pv == WS_NONE_U32 || pv >= ws->cap_bvars) { return false; }
    ws->lvar_is_int[pv] = static_cast<u8>(is_int_s ? 1u : 0u);
    u32 off = ws->n_aff_terms;
    ws->aff_vars[off] = pv;
    ws->aff_coeffs[off].n = 1;
    ws->aff_coeffs[off].d = 1;
    ws->n_aff_terms = off + 1u;
    aff_set_norm(ws, &ws->aff[tid], off, 1u, 0, 1);
    u32 aoff = ws->n_uf_args;
    for (u32 j = 0u; j < arity; j = j + 1u) { ws->uf_args[aoff + j] = ar->pool[nd.a0 + 1u + j]; }
    ws->n_uf_args = aoff + arity;
    UfCall *uc = &ws->uf_calls[ws->n_uf];
    uc->sym_id = ar->pool[nd.a0]; uc->res_var = pv; uc->arg_off = aoff; uc->arity = arity;
    ws->n_uf = ws->n_uf + 1u;
    return ws->err == 0u;
  }
  if ((op == sundance::NodeOp::INT_DIV || op == sundance::NodeOp::INT_MOD ||
       op == sundance::NodeOp::INT_MUL || op == sundance::NodeOp::REAL_MUL ||
       op == sundance::NodeOp::REAL_DIV) &&
      ac == sundance::ArityCode::INLINE2 && nd.a0 < tid && nd.a1 < tid) {
    if (ws->n_nls >= ws->cap_nls || 1u > ws->cap_aff_terms - ws->n_aff_terms) { return false; }
    u32 pv = sundance_lira_add_var(ctx_h, is_int_s ? 1u : 0u, tid, 1u);
    if (pv == WS_NONE_U32 || pv >= ws->cap_bvars) { return false; }
    ws->lvar_is_int[pv] = static_cast<u8>(is_int_s ? 1u : 0u);
    u32 off = ws->n_aff_terms;
    ws->aff_vars[off] = pv;
    ws->aff_coeffs[off].n = 1;
    ws->aff_coeffs[off].d = 1;
    ws->n_aff_terms = off + 1u;
    aff_set_norm(ws, &ws->aff[tid], off, 1u, 0, 1);
    NlCheck *nl = &ws->nls[ws->n_nls];
    nl->op = static_cast<u32>(op); nl->res_var = pv; nl->a_tid = nd.a0; nl->b_tid = nd.a1;
    ws->n_nls = ws->n_nls + 1u;
    return ws->err == 0u;
  }
  return false;
}

bool ws_translate_bool_node(sundance::TermArena *ar, SmtLiraWs *ws, u32 tid) {
  u64 ctx_h = ws->ctx_h;
  sundance::NodeRec const &nd = ar->nodes[tid];
  sundance::NodeOp op = sundance::node_op(nd);
  sundance::ArityCode ac = sundance::node_arity(nd);

  u32 bv = ws_new_bvar(ws);
  if (bv == 0u) { return false; }
  ws->node_bvar[tid] = bv;
  i32 g = static_cast<i32>(bv);

  if (op == sundance::NodeOp::BOOL_TRUE && ac == sundance::ArityCode::INLINE0) {
    ws->tmp_lits[0u] = g;
    return ws_add_cl(ws, ws->tmp_lits, 1u);
  }
  if (op == sundance::NodeOp::BOOL_FALSE && ac == sundance::ArityCode::INLINE0) {
    ws->tmp_lits[0u] = -g;
    return ws_add_cl(ws, ws->tmp_lits, 1u);
  }
  if (op == sundance::NodeOp::SYM_REF) {
    if ((ac != sundance::ArityCode::SYM_REF && ac != sundance::ArityCode::INLINE0) ||
        nd.a0 >= ar->n_syms || nd.a0 >= ws->cap_syms ||
        sundance::sym_kind(ar->syms[nd.a0]) != sundance::SymKind::FUN) {
      return false;
    }
    if (ws->sym_lvar[nd.a0] != WS_NONE_U32) {
      i32 prev = static_cast<i32>(ws->sym_lvar[nd.a0]);
      ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = prev; ws_add_cl(ws, ws->tmp_lits, 2u);
      ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = -prev; ws_add_cl(ws, ws->tmp_lits, 2u);
    } else {
      ws->sym_lvar[nd.a0] = bv;
    }
    return ws->err == 0u;
  }
  if (op == sundance::NodeOp::NOT && ac == sundance::ArityCode::INLINE1 && nd.a0 < tid) {
    i32 c = static_cast<i32>(ws->node_bvar[nd.a0]);
    ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -c; ws_add_cl(ws, ws->tmp_lits, 2u);
    ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = c;  ws_add_cl(ws, ws->tmp_lits, 2u);
    return ws->err == 0u;
  }
  if ((op == sundance::NodeOp::AND || op == sundance::NodeOp::OR) &&
      (ac == sundance::ArityCode::INLINE2 || ac == sundance::ArityCode::POOLED)) {
    bool is_and = (op == sundance::NodeOp::AND);
    u32 nc = (ac == sundance::ArityCode::POOLED) ? nd.a1 : 2u;
    if (ac == sundance::ArityCode::POOLED && (nd.a0 > ar->n_pool || nc > ar->n_pool - nd.a0)) {
      return false;
    }
    if (nc >= ws->cap_tmp) { return false; }
    for (u32 i = 0u; i < nc; i = i + 1u) {
      u32 cid = (ac == sundance::ArityCode::POOLED) ? ar->pool[nd.a0 + i]
                                                    : ((i == 0u) ? nd.a0 : nd.a1);
      if (cid >= tid) { return false; }
      i32 cl = static_cast<i32>(ws->node_bvar[cid]);
      ws->tmp_lits[0u] = is_and ? -g : g;
      ws->tmp_lits[1u] = is_and ? cl : -cl;
      ws_add_cl(ws, ws->tmp_lits, 2u);
    }
    ws->tmp_lits[0u] = is_and ? g : -g;
    for (u32 i = 0u; i < nc; i = i + 1u) {
      u32 cid = (ac == sundance::ArityCode::POOLED) ? ar->pool[nd.a0 + i]
                                                    : ((i == 0u) ? nd.a0 : nd.a1);
      i32 cl = static_cast<i32>(ws->node_bvar[cid]);
      ws->tmp_lits[1u + i] = is_and ? -cl : cl;
    }
    return ws_add_cl(ws, ws->tmp_lits, 1u + nc) && ws->err == 0u;
  }
  if (op == sundance::NodeOp::IMPLIES && ac == sundance::ArityCode::INLINE2 &&
      nd.a0 < tid && nd.a1 < tid) {
    i32 a = static_cast<i32>(ws->node_bvar[nd.a0]);
    i32 b = static_cast<i32>(ws->node_bvar[nd.a1]);
    ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = b;
    ws_add_cl(ws, ws->tmp_lits, 3u);
    ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = a; ws_add_cl(ws, ws->tmp_lits, 2u);
    ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = -b; ws_add_cl(ws, ws->tmp_lits, 2u);
    return ws->err == 0u;
  }
  if (op == sundance::NodeOp::XOR && ac == sundance::ArityCode::INLINE2 &&
      nd.a0 < tid && nd.a1 < tid) {
    return ws_emit_diseq_bvar(ws, ar, tid, bv, nd.a0, nd.a1);
  }
  if ((op == sundance::NodeOp::INT_LE || op == sundance::NodeOp::REAL_LE ||
       op == sundance::NodeOp::INT_GE || op == sundance::NodeOp::REAL_GE) &&
      ac == sundance::ArityCode::INLINE2 && nd.a0 < tid && nd.a1 < tid) {
    u32 lhs = (op == sundance::NodeOp::INT_GE || op == sundance::NodeOp::REAL_GE) ? nd.a1 : nd.a0;
    u32 rhs = (op == sundance::NodeOp::INT_GE || op == sundance::NodeOp::REAL_GE) ? nd.a0 : nd.a1;
    u32 hp = ws_reg_diff_hyp(ws, 0u, lhs, rhs, 1);
    u32 hn = ws_reg_diff_hyp(ws, 1u, lhs, rhs, -1);
    if (hp == WS_NONE_U32 || hn == WS_NONE_U32) { return false; }
    sundance_lira_set_hyp_meta(ctx_h, hp, g, tid);
    sundance_lira_set_hyp_meta(ctx_h, hn, -g, tid);
    ws->var_pos_hyp[bv] = hp;
    ws->var_neg_hyp[bv] = hn;
    return ws->err == 0u;
  }
  if ((op == sundance::NodeOp::INT_LT || op == sundance::NodeOp::REAL_LT ||
       op == sundance::NodeOp::INT_GT || op == sundance::NodeOp::REAL_GT) &&
      ac == sundance::ArityCode::INLINE2 && nd.a0 < tid && nd.a1 < tid) {
    u32 lhs = (op == sundance::NodeOp::INT_GT || op == sundance::NodeOp::REAL_GT) ? nd.a1 : nd.a0;
    u32 rhs = (op == sundance::NodeOp::INT_GT || op == sundance::NodeOp::REAL_GT) ? nd.a0 : nd.a1;
    u32 hp = ws_reg_diff_hyp(ws, 1u, lhs, rhs, 1);
    u32 hn = ws_reg_diff_hyp(ws, 0u, lhs, rhs, -1);
    if (hp == WS_NONE_U32 || hn == WS_NONE_U32) { return false; }
    sundance_lira_set_hyp_meta(ctx_h, hp, g, tid);
    sundance_lira_set_hyp_meta(ctx_h, hn, -g, tid);
    ws->var_pos_hyp[bv] = hp;
    ws->var_neg_hyp[bv] = hn;
    return ws->err == 0u;
  }
  if (op == sundance::NodeOp::EQ && ac == sundance::ArityCode::INLINE2 &&
      nd.a0 < tid && nd.a1 < tid) {
    u32 neg_bv = ws_new_bvar(ws);
    if (neg_bv == 0u) { return false; }
    if (!ws_emit_diseq_bvar(ws, ar, tid, neg_bv, nd.a0, nd.a1)) { return false; }
    i32 ng = static_cast<i32>(neg_bv);
    ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -ng; ws_add_cl(ws, ws->tmp_lits, 2u);
    ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = ng;  ws_add_cl(ws, ws->tmp_lits, 2u);
    return ws->err == 0u;
  }
  if (op == sundance::NodeOp::DISTINCT) {
    if (ac == sundance::ArityCode::INLINE2) {
      return ws_emit_diseq_bvar(ws, ar, tid, bv, nd.a0, nd.a1);
    }
    if (ac == sundance::ArityCode::POOLED) {
      u32 nc = nd.a1;
      if (nc < 2u || nc > 16u || nd.a0 > ar->n_pool || nc > ar->n_pool - nd.a0) { return false; }
      if (nc == 2u) {
        return ws_emit_diseq_bvar(ws, ar, tid, bv, ar->pool[nd.a0], ar->pool[nd.a0 + 1u]);
      }
      u32 n_pairs = (nc * (nc - 1u)) >> 1u;
      if (9u + n_pairs > ws->cap_tmp) { return false; }
      i32 *big_cl = ws->tmp_lits + 8u;
      big_cl[0u] = g;
      u32 p_idx = 0u;
      for (u32 i = 0u; i < nc; i = i + 1u) {
        for (u32 j = i + 1u; j < nc; j = j + 1u) {
          u32 dv = ws_new_bvar(ws);
          if (dv == 0u) { return false; }
          if (!ws_emit_diseq_bvar(ws, ar, tid, dv, ar->pool[nd.a0 + i], ar->pool[nd.a0 + j])) {
            return false;
          }
          ws->tmp_lits[0u] = -g;
          ws->tmp_lits[1u] = static_cast<i32>(dv);
          if (!ws_add_cl(ws, ws->tmp_lits, 2u)) { return false; }
          big_cl[1u + p_idx] = -static_cast<i32>(dv);
          p_idx = p_idx + 1u;
        }
      }
      return ws_add_cl(ws, big_cl, 1u + p_idx) && ws->err == 0u;
    }
  }
  return false;
}

bool ws_translate_arena(sundance::TermArena *ar, SmtLiraWs *ws) {
  if (ar->n_nodes > ws->cap_nodes) { return false; }
  for (u32 tid = 0u; tid < ar->n_nodes; tid = tid + 1u) {
    bool ok = (ar->nodes[tid].sort_id == ar->sid_bool)
                  ? ws_translate_bool_node(ar, ws, tid)
                  : ws_translate_arith_node(ar, ws, tid);
    if (!ok || ws->err != 0u) { return false; }
  }
  for (u32 i = 0u; i < ar->n_asserts; i = i + 1u) {
    u32 atid = ar->asserts[i];
    if (atid >= ar->n_nodes || ws->node_bvar[atid] == 0u) { return false; }
    ws->tmp_lits[0u] = static_cast<i32>(ws->node_bvar[atid]);
    if (!ws_add_cl(ws, ws->tmp_lits, 1u)) { return false; }
  }
  return ws->err == 0u;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_smt2_driver "
#include \"sundance_p1_5_smt_ws.hpp\"

namespace sundance::lira {

bool ws_init_smt2_ws(sundance::PageBump *bump, sundance::TermArena *ar,
                     u64 ctx_h, SmtLiraWs *ws) {
  u32 nn = ar->n_nodes + 16u;
  u32 vb_cap = nn * 8u + 128u;
  u32 cl_cap = vb_cap * 2u;
  u32 cl_lit_cap = vb_cap * 16u;
  u32 sym_cap = ar->n_syms + 8u;
  u32 uf_arg_cap = nn * 4u;
  ws->ctx_h = ctx_h;
  ws->err = 0u;
  ws->cap_nodes = nn;
  ws->cap_syms = sym_cap;
  ws->cap_bvars = vb_cap;
  ws->cap_clauses = cl_cap;
  ws->cap_cl_lits = cl_lit_cap;
  ws->cap_tmp = vb_cap;
  ws->cap_uf = nn;
  ws->cap_uf_args = uf_arg_cap;
  ws->cap_nls = nn;
  ws->cap_aff_terms = nn * 8u + 64u;
  ws->aff = reinterpret_cast<AffForm *>(sd_bump_zalloc(bump, nn * sizeof(AffForm), 8ULL));
  ws->aff_vars = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(ws->cap_aff_terms) * 4ULL, 4ULL));
  ws->aff_coeffs = reinterpret_cast<Rat64 *>(
      sd_bump_zalloc(bump, static_cast<u64>(ws->cap_aff_terms) * sizeof(Rat64), 8ULL));
  ws->sym_lvar = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(sym_cap) * 4ULL, 4ULL));
  ws->node_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, static_cast<u64>(nn) * 4ULL, 4ULL));
  ws->var_pos_hyp = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 4ULL, 4ULL));
  ws->var_neg_hyp = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 4ULL, 4ULL));
  ws->bval = reinterpret_cast<i8 *>(sd_bump_zalloc(bump, vb_cap, 1ULL));
  ws->lvar_is_int = reinterpret_cast<u8 *>(sd_bump_zalloc(bump, vb_cap, 1ULL));
  ws->cl_lits = reinterpret_cast<i32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(cl_lit_cap) * 4ULL, 4ULL));
  ws->cl_off = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(cl_cap) * 4ULL, 4ULL));
  ws->cl_len = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(cl_cap) * 4ULL, 4ULL));
  ws->trail = reinterpret_cast<i32 *>(sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 4ULL, 4ULL));
  ws->dec_flag = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 4ULL, 4ULL));
  ws->uf_calls = reinterpret_cast<UfCall *>(
      sd_bump_zalloc(bump, static_cast<u64>(nn) * sizeof(UfCall), 8ULL));
  ws->uf_args = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(uf_arg_cap) * 4ULL, 4ULL));
  ws->nls = reinterpret_cast<NlCheck *>(
      sd_bump_zalloc(bump, static_cast<u64>(nn) * sizeof(NlCheck), 8ULL));
  ws->tmp_v = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 4ULL, 4ULL));
  ws->tmp_c = reinterpret_cast<i64 *>(sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 8ULL, 8ULL));
  ws->tmp_lits = reinterpret_cast<i32 *>(
      sd_bump_zalloc(bump, static_cast<u64>(vb_cap) * 4ULL, 4ULL));
  ws->nd_pair = reinterpret_cast<i64 *>(sd_bump_zalloc(bump, 128ULL, 8ULL));
  ws->rat_tmp = reinterpret_cast<Rat64 *>(sd_bump_zalloc(bump, 8ULL * sizeof(Rat64), 8ULL));
  if (ws->aff == nullptr || ws->aff_vars == nullptr || ws->aff_coeffs == nullptr ||
      ws->sym_lvar == nullptr || ws->node_bvar == nullptr || ws->var_pos_hyp == nullptr ||
      ws->var_neg_hyp == nullptr || ws->bval == nullptr || ws->lvar_is_int == nullptr ||
      ws->cl_lits == nullptr ||
      ws->cl_off == nullptr || ws->cl_len == nullptr || ws->trail == nullptr ||
      ws->dec_flag == nullptr || ws->uf_calls == nullptr || ws->uf_args == nullptr ||
      ws->nls == nullptr || ws->tmp_v == nullptr || ws->tmp_c == nullptr ||
      ws->tmp_lits == nullptr || ws->nd_pair == nullptr || ws->rat_tmp == nullptr) {
    return false;
  }
  for (u32 s = 0u; s < sym_cap; s = s + 1u) { ws->sym_lvar[s] = WS_NONE_U32; }
  return true;
}

// Returns 0 = UF consistent, 1 = conflict clause added, 2 = error/overflow.
u32 ws_refine_uf_model(SmtLiraWs *ws) {
  u64 ctx_h = ws->ctx_h;
  for (u32 i = 0u; i < ws->n_uf; i = i + 1u) {
    for (u32 j = i + 1u; j < ws->n_uf; j = j + 1u) {
      if (ws->uf_calls[i].sym_id != ws->uf_calls[j].sym_id ||
          ws->uf_calls[i].arity != ws->uf_calls[j].arity) {
        continue;
      }
      bool args_eq = true;
      for (u32 a = 0u; a < ws->uf_calls[i].arity; a = a + 1u) {
        if (!ws_eval_aff_rat(ws, ws->uf_args[ws->uf_calls[i].arg_off + a], &ws->nd_pair[2u])) {
          return 2u;
        }
        i64 r1n = ws->nd_pair[2u]; i64 r1d = ws->nd_pair[3u];
        if (!ws_eval_aff_rat(ws, ws->uf_args[ws->uf_calls[j].arg_off + a], &ws->nd_pair[2u])) {
          return 2u;
        }
        if (r1n != ws->nd_pair[2u] || r1d != ws->nd_pair[3u]) { args_eq = false; break; }
      }
      if (!args_eq) { continue; }
      if (sundance_lira_get_model_i64(ctx_h, ws->uf_calls[i].res_var, ws->nd_pair) == 0u) {
        return 2u;
      }
      i64 n1 = ws->nd_pair[0u]; i64 d1 = ws->nd_pair[1u];
      if (sundance_lira_get_model_i64(ctx_h, ws->uf_calls[j].res_var, ws->nd_pair) == 0u) {
        return 2u;
      }
      if (n1 != ws->nd_pair[0u] || d1 != ws->nd_pair[1u]) {
        if (9u + ws->uf_calls[i].arity > ws->cap_tmp) { return 2u; }
        u32 cv_eq = ws_new_bvar(ws);
        if (cv_eq == 0u) { return 2u; }
        ws->tmp_v[0u] = ws->uf_calls[i].res_var;
        ws->tmp_v[1u] = ws->uf_calls[j].res_var;
        ws->tmp_c[0u] = 1; ws->tmp_c[1u] = -1;
        u32 h_res = sundance_lira_add_hyp_i64(ctx_h, 2u, 0, ws->tmp_v, ws->tmp_c, 2u);
        if (h_res == WS_NONE_U32) { return 2u; }
        sundance_lira_set_hyp_meta(ctx_h, h_res, static_cast<i32>(cv_eq), WS_NONE_U32);
        ws->var_pos_hyp[cv_eq] = h_res;

        i32 *cong_cl = ws->tmp_lits + 8u;
        u32 cl_k = 0u;
        for (u32 a = 0u; a < ws->uf_calls[i].arity; a = a + 1u) {
          u32 t1 = ws->uf_args[ws->uf_calls[i].arg_off + a];
          u32 t2 = ws->uf_args[ws->uf_calls[j].arg_off + a];
          u32 av_eq = ws_new_bvar(ws);
          u32 av_lt = ws_new_bvar(ws);
          u32 av_gt = ws_new_bvar(ws);
          if (av_eq == 0u || av_lt == 0u || av_gt == 0u) { return 2u; }
          u32 ha = ws_reg_diff_hyp(ws, 2u, t1, t2, 1);
          u32 hlt = ws_reg_diff_hyp(ws, 1u, t1, t2, 1);
          u32 hgt = ws_reg_diff_hyp(ws, 1u, t1, t2, -1);
          if (ha == WS_NONE_U32 || hlt == WS_NONE_U32 || hgt == WS_NONE_U32) { return 2u; }
          sundance_lira_set_hyp_meta(ctx_h, ha, static_cast<i32>(av_eq), WS_NONE_U32);
          ws->var_pos_hyp[av_eq] = ha;
          ws->var_pos_hyp[av_lt] = hlt;
          ws->var_pos_hyp[av_gt] = hgt;
          sundance_lira_set_hyp_meta(ctx_h, hlt, static_cast<i32>(av_lt), WS_NONE_U32);
          sundance_lira_set_hyp_meta(ctx_h, hgt, static_cast<i32>(av_gt), WS_NONE_U32);
          ws->tmp_lits[0u] = static_cast<i32>(av_eq);
          ws->tmp_lits[1u] = static_cast<i32>(av_lt);
          ws->tmp_lits[2u] = static_cast<i32>(av_gt);
          if (!ws_add_cl(ws, ws->tmp_lits, 3u)) { return 2u; }
          cong_cl[cl_k] = -static_cast<i32>(av_eq);
          cl_k = cl_k + 1u;
        }
        cong_cl[cl_k] = static_cast<i32>(cv_eq);
        if (!ws_add_cl(ws, cong_cl, cl_k + 1u) || ws->err != 0u) { return 2u; }
        return 1u;
      }
    }
  }
  return 0u;
}

bool ws_verify_nl_model(SmtLiraWs *ws) {
  u64 ctx_h = ws->ctx_h;
  for (u32 k = 0u; k < ws->n_nls; k = k + 1u) {
    if (!ws_eval_aff_rat(ws, ws->nls[k].a_tid, &ws->nd_pair[2u]) ||
        !ws_eval_aff_rat(ws, ws->nls[k].b_tid, &ws->nd_pair[4u])) {
      return false;
    }
    i64 ran = ws->nd_pair[2u]; i64 rad = ws->nd_pair[3u];
    i64 rbn = ws->nd_pair[4u]; i64 rbd = ws->nd_pair[5u];
    if (sundance_lira_get_model_i64(ctx_h, ws->nls[k].res_var, ws->nd_pair) == 0u) {
      return false;
    }
    i64 rrn = ws->nd_pair[0u]; i64 rrd = ws->nd_pair[1u];
    u32 nop = ws->nls[k].op;
    if (nop == static_cast<u32>(sundance::NodeOp::INT_DIV) ||
        nop == static_cast<u32>(sundance::NodeOp::INT_MOD)) {
      if (rbn == 0 || rad != 1 || rbd != 1 || ran == I64_MIN_VAL || rbn == I64_MIN_VAL) {
        return false;
      }
      u64 ua = (ran < 0) ? (0ULL - static_cast<u64>(ran)) : static_cast<u64>(ran);
      u64 ub = (rbn < 0) ? (0ULL - static_cast<u64>(rbn)) : static_cast<u64>(rbn);
      u64 uq = ua / ub;
      u64 ur = ua % ub;
      u64 rem_u = ur;
      bool q_neg = false;
      if (ran >= 0) {
        q_neg = (rbn < 0) && (uq != 0ULL);
      } else if (ur == 0ULL) {
        q_neg = (rbn > 0) && (uq != 0ULL);
      } else {
        rem_u = ub - ur;
        uq = uq + 1ULL;
        if (uq > I64_MAX_U) { return false; }
        q_neg = (rbn > 0);
      }
      i64 rem = static_cast<i64>(rem_u);
      i64 q = q_neg ? static_cast<i64>(0ULL - uq) : static_cast<i64>(uq);
      if (nop == static_cast<u32>(sundance::NodeOp::INT_DIV)) {
        if (rrn != q || rrd != 1) { return false; }
      } else {
        if (rrn != rem || rrd != 1) { return false; }
      }
    } else if (nop == static_cast<u32>(sundance::NodeOp::INT_MUL) ||
               nop == static_cast<u32>(sundance::NodeOp::REAL_MUL)) {
      ws->rat_tmp[3u].n = ran;
      ws->rat_tmp[3u].d = rad;
      if (!r64_mul_nd(ws, &ws->rat_tmp[3u], &ws->rat_tmp[3u], rbn, rbd)) { return false; }
      if (rrn != ws->rat_tmp[3u].n || rrd != ws->rat_tmp[3u].d) { return false; }
    } else if (nop == static_cast<u32>(sundance::NodeOp::REAL_DIV)) {
      if (rbn == 0) { return false; }
      ws->rat_tmp[3u].n = ran;
      ws->rat_tmp[3u].d = rad;
      if (!r64_mul_nd(ws, &ws->rat_tmp[3u], &ws->rat_tmp[3u], rbd, rbn)) { return false; }
      if (rrn != ws->rat_tmp[3u].n || rrd != ws->rat_tmp[3u].d) { return false; }
    } else {
      return false;
    }
    if (ws->err != 0u) { return false; }
  }
  return true;
}

extern \"C\" u64 sundance_lira_solve_smt2(
    const u8 *in_ptr, u64 in_len,
    u8 *out_ptr, u64 out_cap,
    u8 *heap_ptr, u64 heap_cap) {
  if (in_ptr == nullptr || heap_ptr == nullptr || heap_cap < 262144ULL) { return 0ULL; }
  u64 fe_cap = heap_cap / 3ULL;
  u64 lr_cap = heap_cap - fe_cap;

  sundance::PageBump *bump = reinterpret_cast<sundance::PageBump *>(heap_ptr);
  if (sd_bump_init(bump, reinterpret_cast<u64>(heap_ptr + 64ULL), fe_cap - 64ULL) == 0u) {
    return 0ULL;
  }
  sundance::StrPool *sp = reinterpret_cast<sundance::StrPool *>(
      sd_bump_zalloc(bump, sizeof(sundance::StrPool), 8ULL));
  sundance::TermArena *ar = reinterpret_cast<sundance::TermArena *>(
      sd_bump_zalloc(bump, sizeof(sundance::TermArena), 8ULL));
  if (sp == nullptr || ar == nullptr) { return 0ULL; }
  if (!sundance::str_pool_init(*sp, bump).is_ok() ||
      !sundance::arena_init(*ar, bump, sp).is_ok() ||
      !sundance::load_input_bytes(*ar, in_ptr, in_len).is_ok()) {
    return 0ULL;
  }

  if (ar->n_nodes > 0x01000000u || ar->n_syms > 0x01000000u) { return 0ULL; }
  u64 ctx_h = sundance_lira_ctx_new(heap_ptr + fe_cap, lr_cap, 32u, 256u, 8192u);
  if (ctx_h == 0ULL) { return 0ULL; }

  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (ws == nullptr || !ws_init_smt2_ws(bump, ar, ctx_h, ws)) { return 0ULL; }
  if (!ws_translate_arena(ar, ws)) { return 0ULL; }

  u32 saw_unknown = 0u;
  u32 max_loops = 4096u;
  for (u32 iter = 0u; iter < max_loops; iter = iter + 1u) {
    bool prop_conflict = false;
    bool changed = true;
    while (changed && !prop_conflict) {
      changed = false;
      for (u32 c = 0u; c < ws->n_clauses; c = c + 1u) {
        u32 coff = ws->cl_off[c];
        u32 clen = ws->cl_len[c];
        bool sat = false;
        u32 n_unass = 0u;
        i32 last_unass = 0;
        for (u32 j = 0u; j < clen; j = j + 1u) {
          i32 l = ws->cl_lits[coff + j];
          u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
          i8 av = ws->bval[v];
          if ((l > 0 && av > 0) || (l < 0 && av < 0)) { sat = true; break; }
          if (av == 0) { n_unass = n_unass + 1u; last_unass = l; }
        }
        if (sat) { continue; }
        if (n_unass == 0u) { prop_conflict = true; break; }
        if (n_unass == 1u) {
          if (ws->trail_len >= ws->cap_bvars) { return 0ULL; }
          u32 uv = (last_unass > 0) ? static_cast<u32>(last_unass) : static_cast<u32>(-last_unass);
          ws->bval[uv] = (last_unass > 0) ? static_cast<i8>(1) : static_cast<i8>(-1);
          ws->dec_flag[ws->trail_len] = 0u;
          ws->trail[ws->trail_len] = last_unass;
          ws->trail_len = ws->trail_len + 1u;
          changed = true;
        }
      }
    }

    bool need_bt = prop_conflict;
    if (!need_bt) {
      u32 next_v = 0u;
      for (u32 v = 1u; v <= ws->n_bvars; v = v + 1u) {
        if (ws->bval[v] == 0) { next_v = v; break; }
      }
      if (next_v != 0u) {
        if (ws->trail_len >= ws->cap_bvars) { return 0ULL; }
        ws->bval[next_v] = static_cast<i8>(1);
        ws->dec_flag[ws->trail_len] = 1u;
        ws->trail[ws->trail_len] = static_cast<i32>(next_v);
        ws->trail_len = ws->trail_len + 1u;
        continue;
      }

      sundance_lira_backtrack(ctx_h, 0u);
      if (sundance_lira_push(ctx_h) == 0u) { return 0ULL; }
      for (u32 t = 0u; t < ws->trail_len; t = t + 1u) {
        i32 l = ws->trail[t];
        u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
        u32 hid = (l > 0) ? ws->var_pos_hyp[v] : ws->var_neg_hyp[v];
        if (hid != WS_NONE_U32) {
          if (sundance_lira_assert_hyp(ctx_h, hid) == 0u) { return 0ULL; }
        }
      }
      u64 lrc = sundance_lira_check_lira(ctx_h);
      if (lrc == 20ULL) {
        if (out_ptr != nullptr && out_cap >= 64ULL) {
          sundance_lira_emit_witness(ctx_h, out_ptr, out_cap, 1u);
        }
        u32 ncl = sundance_lira_extract_conflict_lits(ctx_h, ws->tmp_lits, ws->cap_tmp);
        if (ncl > 0u) {
          if (!ws_add_cl(ws, ws->tmp_lits, ncl)) { return 0ULL; }
        }
        need_bt = true;
      } else if (lrc == 0ULL) {
        saw_unknown = 1u;
        need_bt = true;
      } else {
        u32 ufrc = ws_refine_uf_model(ws);
        if (ufrc == 2u) { return 0ULL; }
        if (ufrc == 1u) {
          continue;
        }
        if (!ws_verify_nl_model(ws)) { return 0ULL; }
        return 10ULL;
      }
    }

    bool flipped = false;
    while (ws->trail_len > 0u) {
      ws->trail_len = ws->trail_len - 1u;
      i32 l = ws->trail[ws->trail_len];
      u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
      u32 df = ws->dec_flag[ws->trail_len];
      ws->bval[v] = static_cast<i8>(0);
      if (df == 1u) {
        ws->bval[v] = (l > 0) ? static_cast<i8>(-1) : static_cast<i8>(1);
        ws->dec_flag[ws->trail_len] = 2u;
        ws->trail[ws->trail_len] = -l;
        ws->trail_len = ws->trail_len + 1u;
        flipped = true;
        break;
      }
    }
    if (!flipped) {
      return (saw_unknown != 0u) ? 0ULL : 20ULL;
    }
  }
  return 0ULL;
}

} // namespace sundance::lira
"

/-- Functions elaborated in `Sundance.Src.FarkasEmit`. -/
def farkasEmitFns : List Fn :=
  farkas_emit_core_fns ++ farkas_cpcp_emit_fns ++ farkas_c_api_fns ++
  farkas_smt2_rat_fns ++ farkas_smt2_trans_fns ++ farkas_smt2_driver_fns

theorem farkasEmitFns_wf : ∀ f ∈ farkasEmitFns, f.Wf := by
  intro f hf
  simp only [farkasEmitFns, List.mem_append] at hf
  rcases hf with ((((h | h) | h) | h) | h) | h
  · exact farkas_emit_core_fns_wf f h
  · exact farkas_cpcp_emit_fns_wf f h
  · exact farkas_c_api_fns_wf f h
  · exact farkas_smt2_rat_fns_wf f h
  · exact farkas_smt2_trans_fns_wf f h
  · exact farkas_smt2_driver_fns_wf f h

/-- Complete `P1-5` LIRA engine function list linking merged `Std.Alloc` (`27` fns) +
merged `Std.BigNum` (`44` fns) + `{LiraTableau, LraSimplex, LiraBb, FarkasEmit}` core. -/
def sundanceLiraCoreFns : List Fn :=
  Slab.c0AllocMod.fns ++ BigRat.bigNumMod.fns ++
  liraTableauFns ++ lraSimplexFns ++ liraBbFns ++
  farkas_emit_core_fns ++ farkas_cpcp_emit_fns ++ farkas_c_api_fns

/-- Closed acyclic `LeanQbe.T.Module` for the programmatic LIRA engine (`0` externs, `0` exits). -/
def sundanceLiraCoreMod : LeanQbe.T.Module :=
  { fns := sundanceLiraCoreFns, externs := [], exits := [] }

/-- Complete end-to-end SMT-LIB2 / `CPC1` LIRA solver function list linking `Std.Alloc` (`27`) +
`Std.BigNum` (`44`) + `Sundance.Src.{Header, Arena, Parser}` + `P1-5` LIRA + SMT-LIB2 driver. -/
def sundanceLiraFullFns : List Fn :=
  sundanceLiraCoreFns ++ Header.sd_header_fns ++ Arena.sd_arena_fns ++
  Parser.sd_parser_fns ++ farkas_smt2_rat_fns ++ farkas_smt2_trans_fns ++ farkas_smt2_driver_fns

/-- Closed acyclic `LeanQbe.T.Module` for `sundance_lira_solve_smt2` (`0` externs, `0` exits). -/
def sundanceLiraFullMod : LeanQbe.T.Module :=
  { fns := sundanceLiraFullFns, externs := [], exits := [] }

end

#guard sundanceLiraCoreMod.checkAcyclic == true
#guard sundanceLiraCoreMod.externs.isEmpty
#guard sundanceLiraCoreMod.exits.isEmpty
#guard (sundanceLiraCoreFns.map Fn.name).eraseDups.length == sundanceLiraCoreFns.length

#guard sundanceLiraFullMod.checkAcyclic == true
#guard sundanceLiraFullMod.externs.isEmpty
#guard sundanceLiraFullMod.exits.isEmpty
#guard (sundanceLiraFullFns.map Fn.name).eraseDups.length == sundanceLiraFullFns.length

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

theorem sundanceLiraFullMod_wf : ∀ f ∈ sundanceLiraFullMod.fns, f.Wf := by
  intro f hf
  simp only [sundanceLiraFullMod, sundanceLiraFullFns, List.mem_append] at hf
  rcases hf with (((((h | h) | h) | h) | h) | h) | h
  · exact sundanceLiraCoreMod_wf f h
  · exact Header.sd_header_fns_wf f h
  · exact Arena.sd_arena_fns_wf f h
  · exact Parser.sd_parser_fns_wf f h
  · exact farkas_smt2_rat_fns_wf f h
  · exact farkas_smt2_trans_fns_wf f h
  · exact farkas_smt2_driver_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src.FarkasEmit
