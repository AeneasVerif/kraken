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
   24-byte `BbTreeNode[]` + leaf `LFK1` payloads + `StepOp.intTightUb`/`intTightLb` (`0x0093`/
   `0x0094`) + `StepOp.subLia` (`0x0087`, `flags = 0`).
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

static constexpr u32 STEP_OP_SUB_LFK  = 0x0084u;
static constexpr u32 STEP_OP_SUB_LIA  = 0x0087u;
static constexpr u32 STEP_OP_TIGHT_UB = 0x0093u;
static constexpr u32 STEP_OP_TIGHT_LB = 0x0094u;
static constexpr u32 STEP_OP_TRICH    = 0x0095u;

static constexpr u32 WIT_KIND_ORD1    = 1u;
static constexpr u32 WIT_KIND_LFK1    = 2u;
static constexpr u32 WIT_KIND_BB_LIA  = 3u;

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

cpp0_decl! (wf := true, prune_inline := true) farkas_cpcp_and_api "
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

u64 farkas_emit_cpcp_cert(LiraBbState *bb, u8 *out_buf, u64 out_cap, u32 allow_ord1) {
  if (bb == nullptr || out_buf == nullptr || out_cap < 128ULL) { return 0ULL; }
  LiraTableau *tab = bb->tab;
  BiPool *pool = tab->pool;

  // Count splitInt nodes to size LITX and STEP sections ahead of AUX!
  u32 n_fn = bb->n_final_nodes;
  if (n_fn == 0u && tab->has_conflict == 0u) { return 0ULL; }
  u32 n_splits = 0u;
  for (u32 i = 0u; i < n_fn; i = i + 1u) {
    if (bb->final_nodes[i].tag == BB_RAW_SPLIT) { n_splits = n_splits + 1u; }
  }

  // LITX: 1 u64 magnitude limb per splitInt node (or multi-limb; 1 limb covers 64-bit split bounds)
  u32 n_lit_x = n_splits;
  // STEP: for single leaf -> 1 step (8 words); for B&B -> 2 * n_splits tight steps (5 words each)
  //       + 1 subLia step (7 words)
  u32 n_steps = (n_splits == 0u) ? 1u : (2u * n_splits + 1u);
  u32 step_words = (n_splits == 0u) ? 8u : (10u * n_splits + 7u);

  u64 litx_off = 64ULL;
  u64 step_off = litx_off + static_cast<u64>(n_lit_x) * 8ULL;
  u64 aux_off  = step_off + align8_up(static_cast<u64>(step_words) * 4ULL);
  if (aux_off >= out_cap) { return 0ULL; }
  c0_zero_words(reinterpret_cast<u64>(out_buf), aux_off);

  u64 aux_len = 0ULL;
  u32 *step_dst = reinterpret_cast<u32 *>(out_buf + step_off);
  u64 *litx_dst = reinterpret_cast<u64 *>(out_buf + litx_off);
  u8 *aux_dst   = out_buf + aux_off;
  u64 aux_cap   = out_cap - aux_off;
  u32 *meta3    = &tab->col_snap[0u];

  if (n_splits == 0u) {
    const u32 *hids = (n_fn == 1u) ? (bb->leaf_hyps + bb->final_nodes[0u].left_or_off)
                                   : tab->conf_hyps;
    BigRat *ws = (n_fn == 1u) ? (bb->leaf_weights + bb->final_nodes[0u].left_or_off)
                              : tab->conf_weights;
    u32 ne = (n_fn == 1u) ? bb->final_nodes[0u].right_or_len : tab->n_conf;
    bool used_ord = false;
    if (allow_ord1 != 0u) {
      u64 olen = farkas_try_emit_ord1(tab, hids, ws, ne, aux_dst, aux_cap);
      if (olen > 0ULL) {
        step_dst[0u] = STEP_OP_SUB_LFK | (1u << 16u);
        step_dst[1u] = 0u;
        step_dst[2u] = 0u;
        step_dst[3u] = 4u;
        step_dst[4u] = 0u;
        step_dst[5u] = static_cast<u32>(olen);
        step_dst[6u] = 0u;
        step_dst[7u] = 0u;
        aux_len = olen;
        used_ord = true;
      }
    }
    if (!used_ord) {
      u64 flen = farkas_emit_lfk1(tab, hids, ws, ne, aux_dst, aux_cap, meta3);
      if (flen == 0ULL) { return 0ULL; }
      step_dst[0u] = STEP_OP_SUB_LFK;
      step_dst[1u] = 0u;
      step_dst[2u] = 0u;
      step_dst[3u] = 4u;
      step_dst[4u] = 0u;
      step_dst[5u] = meta3[0u];
      step_dst[6u] = meta3[0u];
      step_dst[7u] = meta3[1u];
      aux_len = flen;
    }
  } else {
    u64 tree_bytes = static_cast<u64>(n_fn) * 24ULL;
    u64 cur_aux = align8_up(tree_bytes);
    if (cur_aux > aux_cap) { return 0ULL; }
    c0_zero_words(reinterpret_cast<u64>(aux_dst), cur_aux);

    u32 split_ord = 0u;
    u32 sw_pos = 0u;
    for (u32 i = 0u; i < n_fn; i = i + 1u) {
      BbRawNode *nd = &bb->final_nodes[i];
      u8 *trec = aux_dst + static_cast<u64>(i) * 24ULL;
      if (nd->tag == BB_RAW_LEAF) {
        u32 loff = nd->left_or_off;
        u32 llen = nd->right_or_len;
        u64 flen = farkas_emit_lfk1(tab, bb->leaf_hyps + loff, bb->leaf_weights + loff, llen,
                                    aux_dst + cur_aux, aux_cap - cur_aux, meta3);
        if (flen == 0ULL) { return 0ULL; }
        wr_u32_le(trec + 0ULL, 0u);
        wr_u32_le(trec + 4ULL, static_cast<u32>(cur_aux));
        wr_u32_le(trec + 8ULL, meta3[0u]);
        wr_u32_le(trec + 12ULL, static_cast<u32>(cur_aux) + meta3[0u]);
        wr_u32_le(trec + 16ULL, meta3[1u]);
        wr_u32_le(trec + 20ULL, meta3[2u]);
        cur_aux = align8_up(cur_aux + flen);
      } else {
        u64 mag = 0ULL;
        u32 sgn = 0u;
        if (nd->floor_bi != BI_ZERO) {
          u64 hdr = bi_unpack_mag(pool, nd->floor_bi, &tab->limb_scr[16u]);
          sgn = static_cast<u32>(hdr & 1ULL);
          mag = tab->limb_scr[16u];
        }
        litx_dst[split_ord] = mag;
        u32 var_tid = tab->var_dag_tid[nd->split_var];
        if (var_tid == LIRA_NONE) { var_tid = nd->split_var; }

        wr_u32_le(trec + 0ULL, 1u);
        wr_u32_le(trec + 4ULL, var_tid);
        wr_u32_le(trec + 8ULL, split_ord);
        wr_u32_le(trec + 12ULL, sgn);
        wr_u32_le(trec + 16ULL, nd->left_or_off);
        wr_u32_le(trec + 20ULL, nd->right_or_len);

        // Emit explicit intTightUb (0x0093) and intTightLb (0x0094) steps!
        step_dst[sw_pos + 0u] = STEP_OP_TIGHT_UB;
        step_dst[sw_pos + 1u] = var_tid;
        step_dst[sw_pos + 2u] = 0u;
        step_dst[sw_pos + 3u] = 1u;
        step_dst[sw_pos + 4u] = split_ord;
        sw_pos = sw_pos + 5u;

        step_dst[sw_pos + 0u] = STEP_OP_TIGHT_LB;
        step_dst[sw_pos + 1u] = var_tid;
        step_dst[sw_pos + 2u] = 0u;
        step_dst[sw_pos + 3u] = 1u;
        step_dst[sw_pos + 4u] = split_ord;
        sw_pos = sw_pos + 5u;

        split_ord = split_ord + 1u;
      }
    }
    step_dst[sw_pos + 0u] = STEP_OP_SUB_LIA;
    step_dst[sw_pos + 1u] = 0u;
    step_dst[sw_pos + 2u] = 0u;
    step_dst[sw_pos + 3u] = 3u;
    step_dst[sw_pos + 4u] = 0u;
    step_dst[sw_pos + 5u] = n_fn;
    step_dst[sw_pos + 6u] = n_fn - 1u;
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
  return lira_register_hyp(tab, kind, c0_bi, vars, cbuf, nt, 0, LIRA_NONE, HYP_FLAG_ORIG);
}

extern \"C\" void sundance_lira_set_hyp_meta(u64 ctx_h, u32 hyp_id, i32 lit, u32 dag_tid) {
  LiraTableau *tab = reinterpret_cast<LiraBbState *>(ctx_h)->tab;
  if (hyp_id < tab->n_hyps) {
    tab->hyps[hyp_id].lit = lit;
    tab->hyps[hyp_id].dag_tid = dag_tid;
  }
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

struct Rat64 { i64 n; i64 d; };
struct AffForm { u32 off; u32 len; i64 cn; i64 cd; };
struct UfCall { u32 sym_id; u32 res_var; u32 arg_off; u32 arity; };
struct NlCheck { u32 op; u32 res_var; u32 a_tid; u32 b_tid; };

static inline i64 igcd64(i64 a, i64 b) {
  u64 ua = (a < 0) ? (0ULL - static_cast<u64>(a)) : static_cast<u64>(a);
  u64 ub = (b < 0) ? (0ULL - static_cast<u64>(b)) : static_cast<u64>(b);
  while (ub != 0ULL) { u64 r = ua % ub; ua = ub; ub = r; }
  return (ua == 0ULL) ? 1 : static_cast<i64>(ua);
}

static inline void r64_set_norm(Rat64 *dst, i64 n, i64 d) {
  if (d < 0) { n = -n; d = -d; }
  if (n == 0) { dst->n = 0; dst->d = 1; return; }
  i64 g = igcd64(n, d);
  dst->n = n / g;
  dst->d = d / g;
}

static inline void aff_set_norm(AffForm *dst, u32 off, u32 len, i64 n, i64 d) {
  dst->off = off;
  dst->len = len;
  if (d < 0) { n = -n; d = -d; }
  if (n == 0) { dst->cn = 0; dst->cd = 1; return; }
  i64 g = igcd64(n, d);
  dst->cn = n / g;
  dst->cd = d / g;
}

struct SmtLiraWs {
  u64 ctx_h;
  AffForm *aff;
  u32 *aff_vars;     Rat64 *aff_coeffs;  u32 n_aff_terms;  u32 cap_aff_terms;
  u32 *sym_lvar;     u32 *node_bvar;
  u32 *var_pos_hyp;  u32 *var_neg_hyp;   i8 *bval;
  i32 *cl_lits;      u32 *cl_off;        u32 *cl_len;
  u32 n_bvars;       u32 n_clauses;      u32 n_cl_lits;
  i32 *trail;        u32 *dec_flag;      u32 trail_len;
  UfCall *uf_calls;  u32 *uf_args;       u32 n_uf;         u32 n_uf_args;
  NlCheck *nls;      u32 n_nls;
  u32 *tmp_v;        i64 *tmp_c;         i32 *tmp_lits;    i64 *nd_pair;
};

static inline u32 ws_new_bvar(SmtLiraWs *ws) {
  u32 v = ws->n_bvars + 1u;
  ws->n_bvars = v;
  ws->var_pos_hyp[v] = 0xFFFFFFFFu;
  ws->var_neg_hyp[v] = 0xFFFFFFFFu;
  ws->bval[v] = static_cast<i8>(0);
  return v;
}

static inline void ws_add_cl(SmtLiraWs *ws, const i32 *ls, u32 k) {
  u32 off = ws->n_cl_lits;
  for (u32 i = 0u; i < k; i = i + 1u) { ws->cl_lits[off + i] = ls[i]; }
  ws->cl_off[ws->n_clauses] = off;
  ws->cl_len[ws->n_clauses] = k;
  ws->n_cl_lits = off + k;
  ws->n_clauses = ws->n_clauses + 1u;
}

static inline u32 ws_reg_diff_hyp(SmtLiraWs *ws, u32 kind, u32 a_tid, u32 b_tid, i64 scale_ab) {
  AffForm *a = &ws->aff[a_tid];
  AffForm *b = &ws->aff[b_tid];
  i64 lcm_d = a->cd;
  lcm_d = (lcm_d / igcd64(lcm_d, b->cd)) * b->cd;
  for (u32 i = 0u; i < a->len; i = i + 1u) {
    i64 d = ws->aff_coeffs[a->off + i].d;
    lcm_d = (lcm_d / igcd64(lcm_d, d)) * d;
  }
  for (u32 j = 0u; j < b->len; j = j + 1u) {
    i64 d = ws->aff_coeffs[b->off + j].d;
    lcm_d = (lcm_d / igcd64(lcm_d, d)) * d;
  }
  i64 dcn = a->cn * b->cd - b->cn * a->cd;
  i64 dcd = a->cd * b->cd;
  i64 g = igcd64(dcn, dcd);
  dcn = dcn / g;
  dcd = dcd / g;
  i64 c0 = scale_ab * dcn * (lcm_d / dcd);
  u32 nt = 0u;
  for (u32 i = 0u; i < a->len; i = i + 1u) {
    Rat64 *r = &ws->aff_coeffs[a->off + i];
    ws->tmp_v[nt] = ws->aff_vars[a->off + i];
    ws->tmp_c[nt] = scale_ab * r->n * (lcm_d / r->d);
    nt = nt + 1u;
  }
  for (u32 j = 0u; j < b->len; j = j + 1u) {
    Rat64 *r = &ws->aff_coeffs[b->off + j];
    ws->tmp_v[nt] = ws->aff_vars[b->off + j];
    ws->tmp_c[nt] = -scale_ab * r->n * (lcm_d / r->d);
    nt = nt + 1u;
  }
  return sundance_lira_add_hyp_i64(ws->ctx_h, kind, c0, ws->tmp_v, ws->tmp_c, nt);
}

static inline void ws_eval_aff_rat(const SmtLiraWs *ws, u32 tid, i64 *out_nd2) {
  const AffForm *f = &ws->aff[tid];
  i64 an = f->cn;
  i64 ad = f->cd;
  for (u32 i = 0u; i < f->len; i = i + 1u) {
    sundance_lira_get_model_i64(ws->ctx_h, ws->aff_vars[f->off + i], ws->nd_pair);
    i64 pn = ws->aff_coeffs[f->off + i].n * ws->nd_pair[0u];
    i64 pd = ws->aff_coeffs[f->off + i].d * ws->nd_pair[1u];
    i64 gp = igcd64(pn, pd);
    pn = pn / gp; pd = pd / gp;
    i64 sn = an * pd + pn * ad;
    i64 sd = ad * pd;
    i64 gs = igcd64(sn, sd);
    an = sn / gs; ad = sd / gs;
  }
  if (ad < 0) { an = -an; ad = -ad; }
  if (an == 0) { ad = 1; }
  out_nd2[0u] = an;
  out_nd2[1u] = ad;
}

bool ws_translate_arena(sundance::TermArena *ar, SmtLiraWs *ws);

} // namespace sundance::lira

#endif
"

cpp0_decl! (wf := true, prune_inline := true) farkas_smt2_trans "
#include \"sundance_p1_5_smt_ws.hpp\"

namespace sundance::lira {

bool ws_translate_arena(sundance::TermArena *ar, SmtLiraWs *ws) {
  u64 ctx_h = ws->ctx_h;
  for (u32 tid = 0u; tid < ar->n_nodes; tid = tid + 1u) {
    sundance::NodeRec const &nd = ar->nodes[tid];
    sundance::NodeOp op = sundance::node_op(nd);
    sundance::ArityCode ac = sundance::node_arity(nd);
    u32 sid = nd.sort_id;

    if (sid != ar->sid_bool) {
      bool is_int_s = (sid == ar->sid_int);
      if (op == sundance::NodeOp::INT_POS || op == sundance::NodeOp::INT_NEG) {
        i64 mag = (nd.a1 == 0u) ? 0 : static_cast<i64>(ar->lits[nd.a0]);
        aff_set_norm(&ws->aff[tid], 0u, 0u, (op == sundance::NodeOp::INT_NEG) ? -mag : mag, 1);
      } else if (op == sundance::NodeOp::REAL_LIT) {
        if (nd.a1 == 0u) {
          aff_set_norm(&ws->aff[tid], 0u, 0u, 0, 1);
        } else if (nd.a1 == 2u) {
          aff_set_norm(&ws->aff[tid], 0u, 0u, static_cast<i64>(ar->lits[nd.a0]),
                       static_cast<i64>(ar->lits[nd.a0 + 1u]));
        } else {
          i64 sg = (ar->lits[nd.a0] != 0ULL) ? -1 : 1;
          aff_set_norm(&ws->aff[tid], 0u, 0u, sg * static_cast<i64>(ar->lits[nd.a0 + 1u]),
                       static_cast<i64>(ar->lits[nd.a0 + 2u]));
        }
      } else if (op == sundance::NodeOp::SYM_REF) {
        u32 lv = ws->sym_lvar[nd.a0];
        if (lv == 0xFFFFFFFFu) {
          lv = sundance_lira_add_var(ctx_h, is_int_s ? 1u : 0u, tid, 1u);
          ws->sym_lvar[nd.a0] = lv;
        }
        u32 off = ws->n_aff_terms;
        ws->aff_vars[off] = lv;
        r64_set_norm(&ws->aff_coeffs[off], 1, 1);
        ws->n_aff_terms = off + 1u;
        aff_set_norm(&ws->aff[tid], off, 1u, 0, 1);
      } else if (op == sundance::NodeOp::TO_REAL) {
        AffForm *src = &ws->aff[nd.a0];
        aff_set_norm(&ws->aff[tid], src->off, src->len, src->cn, src->cd);
      } else if (op == sundance::NodeOp::INT_NEG_OP || op == sundance::NodeOp::REAL_NEG_OP) {
        AffForm *c0 = &ws->aff[nd.a0];
        u32 off = ws->n_aff_terms;
        for (u32 i = 0u; i < c0->len; i = i + 1u) {
          ws->aff_vars[off + i] = ws->aff_vars[c0->off + i];
          r64_set_norm(&ws->aff_coeffs[off + i], -ws->aff_coeffs[c0->off + i].n,
                       ws->aff_coeffs[c0->off + i].d);
        }
        ws->n_aff_terms = off + c0->len;
        aff_set_norm(&ws->aff[tid], off, c0->len, -c0->cn, c0->cd);
      } else if (op == sundance::NodeOp::INT_ADD || op == sundance::NodeOp::REAL_ADD ||
                 op == sundance::NodeOp::INT_SUB || op == sundance::NodeOp::REAL_SUB) {
        i64 s2 = (op == sundance::NodeOp::INT_SUB || op == sundance::NodeOp::REAL_SUB) ? -1 : 1;
        AffForm *a0 = &ws->aff[nd.a0];
        AffForm *a1 = &ws->aff[nd.a1];
        u32 off = ws->n_aff_terms;
        u32 k = 0u;
        for (u32 i = 0u; i < a0->len; i = i + 1u) {
          ws->aff_vars[off + k] = ws->aff_vars[a0->off + i];
          r64_set_norm(&ws->aff_coeffs[off + k], ws->aff_coeffs[a0->off + i].n,
                       ws->aff_coeffs[a0->off + i].d);
          k = k + 1u;
        }
        for (u32 j = 0u; j < a1->len; j = j + 1u) {
          u32 vj = ws->aff_vars[a1->off + j];
          i64 cjn = s2 * ws->aff_coeffs[a1->off + j].n;
          i64 cjd = ws->aff_coeffs[a1->off + j].d;
          bool hit = false;
          for (u32 i = 0u; i < k; i = i + 1u) {
            if (ws->aff_vars[off + i] == vj) {
              i64 en = ws->aff_coeffs[off + i].n;
              i64 ed = ws->aff_coeffs[off + i].d;
              r64_set_norm(&ws->aff_coeffs[off + i], en * cjd + cjn * ed, ed * cjd);
              hit = true;
              break;
            }
          }
          if (!hit) {
            ws->aff_vars[off + k] = vj;
            r64_set_norm(&ws->aff_coeffs[off + k], cjn, cjd);
            k = k + 1u;
          }
        }
        ws->n_aff_terms = off + k;
        aff_set_norm(&ws->aff[tid], off, k, a0->cn * a1->cd + (s2 * a1->cn) * a0->cd,
                     a0->cd * a1->cd);
      } else if ((op == sundance::NodeOp::INT_MUL || op == sundance::NodeOp::REAL_MUL) &&
                 (ws->aff[nd.a0].len == 0u || ws->aff[nd.a1].len == 0u)) {
        AffForm *sc = (ws->aff[nd.a0].len == 0u) ? &ws->aff[nd.a0] : &ws->aff[nd.a1];
        AffForm *ex = (ws->aff[nd.a0].len == 0u) ? &ws->aff[nd.a1] : &ws->aff[nd.a0];
        u32 off = ws->n_aff_terms;
        u32 len = (sc->cn == 0) ? 0u : ex->len;
        for (u32 i = 0u; i < len; i = i + 1u) {
          ws->aff_vars[off + i] = ws->aff_vars[ex->off + i];
          r64_set_norm(&ws->aff_coeffs[off + i], ws->aff_coeffs[ex->off + i].n * sc->cn,
                       ws->aff_coeffs[ex->off + i].d * sc->cd);
        }
        ws->n_aff_terms = off + len;
        aff_set_norm(&ws->aff[tid], off, len, ex->cn * sc->cn, ex->cd * sc->cd);
      } else if (op == sundance::NodeOp::REAL_DIV &&
                 ws->aff[nd.a1].len == 0u && ws->aff[nd.a1].cn != 0) {
        i64 inv_n = ws->aff[nd.a1].cd;
        i64 inv_d = ws->aff[nd.a1].cn;
        AffForm *ex = &ws->aff[nd.a0];
        u32 off = ws->n_aff_terms;
        for (u32 i = 0u; i < ex->len; i = i + 1u) {
          ws->aff_vars[off + i] = ws->aff_vars[ex->off + i];
          r64_set_norm(&ws->aff_coeffs[off + i], ws->aff_coeffs[ex->off + i].n * inv_n,
                       ws->aff_coeffs[ex->off + i].d * inv_d);
        }
        ws->n_aff_terms = off + ex->len;
        aff_set_norm(&ws->aff[tid], off, ex->len, ex->cn * inv_n, ex->cd * inv_d);
      } else {
        u32 pv = sundance_lira_add_var(ctx_h, is_int_s ? 1u : 0u, tid, 1u);
        u32 off = ws->n_aff_terms;
        ws->aff_vars[off] = pv;
        r64_set_norm(&ws->aff_coeffs[off], 1, 1);
        ws->n_aff_terms = off + 1u;
        aff_set_norm(&ws->aff[tid], off, 1u, 0, 1);
        if (op == sundance::NodeOp::SYM_APP && ac == sundance::ArityCode::SYM_APP && nd.a1 >= 2u) {
          u32 arity = nd.a1 - 1u;
          u32 aoff = ws->n_uf_args;
          for (u32 j = 0u; j < arity; j = j + 1u) {
            ws->uf_args[aoff + j] = ar->pool[nd.a0 + 1u + j];
          }
          ws->n_uf_args = aoff + arity;
          UfCall *uc = &ws->uf_calls[ws->n_uf];
          uc->sym_id = ar->pool[nd.a0]; uc->res_var = pv; uc->arg_off = aoff; uc->arity = arity;
          ws->n_uf = ws->n_uf + 1u;
        } else if (op == sundance::NodeOp::INT_DIV || op == sundance::NodeOp::INT_MOD ||
                   op == sundance::NodeOp::INT_MUL || op == sundance::NodeOp::REAL_MUL ||
                   op == sundance::NodeOp::REAL_DIV) {
          NlCheck *nl = &ws->nls[ws->n_nls];
          nl->op = static_cast<u32>(op); nl->res_var = pv; nl->a_tid = nd.a0; nl->b_tid = nd.a1;
          ws->n_nls = ws->n_nls + 1u;
        }
      }
      continue;
    }

    u32 bv = ws_new_bvar(ws);
    ws->node_bvar[tid] = bv;
    i32 g = static_cast<i32>(bv);
    if (op == sundance::NodeOp::BOOL_TRUE) {
      ws->tmp_lits[0u] = g; ws_add_cl(ws, ws->tmp_lits, 1u);
    } else if (op == sundance::NodeOp::BOOL_FALSE) {
      ws->tmp_lits[0u] = -g; ws_add_cl(ws, ws->tmp_lits, 1u);
    } else if (op == sundance::NodeOp::SYM_REF) {
      if (ws->sym_lvar[nd.a0] != 0xFFFFFFFFu) {
        i32 prev = static_cast<i32>(ws->sym_lvar[nd.a0]);
        ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = prev; ws_add_cl(ws, ws->tmp_lits, 2u);
        ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = -prev; ws_add_cl(ws, ws->tmp_lits, 2u);
      } else {
        ws->sym_lvar[nd.a0] = bv;
      }
    } else if (op == sundance::NodeOp::NOT) {
      i32 c = static_cast<i32>(ws->node_bvar[nd.a0]);
      ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -c; ws_add_cl(ws, ws->tmp_lits, 2u);
      ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = c;  ws_add_cl(ws, ws->tmp_lits, 2u);
    } else if (op == sundance::NodeOp::AND || op == sundance::NodeOp::OR) {
      bool is_and = (op == sundance::NodeOp::AND);
      u32 nc = (ac == sundance::ArityCode::POOLED) ? nd.a1 : 2u;
      for (u32 i = 0u; i < nc; i = i + 1u) {
        u32 cid = (ac == sundance::ArityCode::POOLED) ? ar->pool[nd.a0 + i]
                                                      : ((i == 0u) ? nd.a0 : nd.a1);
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
      ws_add_cl(ws, ws->tmp_lits, 1u + nc);
    } else if (op == sundance::NodeOp::IMPLIES) {
      i32 a = static_cast<i32>(ws->node_bvar[nd.a0]);
      i32 b = static_cast<i32>(ws->node_bvar[nd.a1]);
      ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = b;
      ws_add_cl(ws, ws->tmp_lits, 3u);
      ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = a; ws_add_cl(ws, ws->tmp_lits, 2u);
      ws->tmp_lits[0u] = g; ws->tmp_lits[1u] = -b; ws_add_cl(ws, ws->tmp_lits, 2u);
    } else if (op == sundance::NodeOp::XOR) {
      i32 a = static_cast<i32>(ws->node_bvar[nd.a0]);
      i32 b = static_cast<i32>(ws->node_bvar[nd.a1]);
      ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = a;  ws->tmp_lits[2u] = b;
      ws_add_cl(ws, ws->tmp_lits, 3u);
      ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = -b;
      ws_add_cl(ws, ws->tmp_lits, 3u);
      ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = b;
      ws_add_cl(ws, ws->tmp_lits, 3u);
      ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = a;  ws->tmp_lits[2u] = -b;
      ws_add_cl(ws, ws->tmp_lits, 3u);
    } else if (op == sundance::NodeOp::INT_LE || op == sundance::NodeOp::REAL_LE ||
               op == sundance::NodeOp::INT_GE || op == sundance::NodeOp::REAL_GE) {
      u32 lhs = (op == sundance::NodeOp::INT_GE || op == sundance::NodeOp::REAL_GE) ? nd.a1 : nd.a0;
      u32 rhs = (op == sundance::NodeOp::INT_GE || op == sundance::NodeOp::REAL_GE) ? nd.a0 : nd.a1;
      u32 hp = ws_reg_diff_hyp(ws, 0u, lhs, rhs, 1);
      u32 hn = ws_reg_diff_hyp(ws, 1u, lhs, rhs, -1);
      sundance_lira_set_hyp_meta(ctx_h, hp, g, tid);
      sundance_lira_set_hyp_meta(ctx_h, hn, -g, tid);
      ws->var_pos_hyp[bv] = hp;
      ws->var_neg_hyp[bv] = hn;
    } else if (op == sundance::NodeOp::INT_LT || op == sundance::NodeOp::REAL_LT ||
               op == sundance::NodeOp::INT_GT || op == sundance::NodeOp::REAL_GT) {
      u32 lhs = (op == sundance::NodeOp::INT_GT || op == sundance::NodeOp::REAL_GT) ? nd.a1 : nd.a0;
      u32 rhs = (op == sundance::NodeOp::INT_GT || op == sundance::NodeOp::REAL_GT) ? nd.a0 : nd.a1;
      u32 hp = ws_reg_diff_hyp(ws, 1u, lhs, rhs, 1);
      u32 hn = ws_reg_diff_hyp(ws, 0u, lhs, rhs, -1);
      sundance_lira_set_hyp_meta(ctx_h, hp, g, tid);
      sundance_lira_set_hyp_meta(ctx_h, hn, -g, tid);
      ws->var_pos_hyp[bv] = hp;
      ws->var_neg_hyp[bv] = hn;
    } else if (op == sundance::NodeOp::EQ) {
      if (ar->nodes[nd.a0].sort_id == ar->sid_bool) {
        i32 a = static_cast<i32>(ws->node_bvar[nd.a0]);
        i32 b = static_cast<i32>(ws->node_bvar[nd.a1]);
        ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = b;
        ws_add_cl(ws, ws->tmp_lits, 3u);
        ws->tmp_lits[0u] = -g; ws->tmp_lits[1u] = a;  ws->tmp_lits[2u] = -b;
        ws_add_cl(ws, ws->tmp_lits, 3u);
        ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = a;  ws->tmp_lits[2u] = b;
        ws_add_cl(ws, ws->tmp_lits, 3u);
        ws->tmp_lits[0u] = g;  ws->tmp_lits[1u] = -a; ws->tmp_lits[2u] = -b;
        ws_add_cl(ws, ws->tmp_lits, 3u);
      } else {
        u32 heq = ws_reg_diff_hyp(ws, 2u, nd.a0, nd.a1, 1);
        sundance_lira_set_hyp_meta(ctx_h, heq, g, tid);
        ws->var_pos_hyp[bv] = heq;
        u32 v_lt = ws_new_bvar(ws);
        u32 v_gt = ws_new_bvar(ws);
        u32 hlt = ws_reg_diff_hyp(ws, 1u, nd.a0, nd.a1, 1);
        u32 hgt = ws_reg_diff_hyp(ws, 1u, nd.a0, nd.a1, -1);
        sundance_lira_set_hyp_meta(ctx_h, hlt, static_cast<i32>(v_lt), tid);
        sundance_lira_set_hyp_meta(ctx_h, hgt, static_cast<i32>(v_gt), tid);
        ws->var_pos_hyp[v_lt] = hlt;
        ws->var_pos_hyp[v_gt] = hgt;
        ws->tmp_lits[0u] = g;
        ws->tmp_lits[1u] = static_cast<i32>(v_lt);
        ws->tmp_lits[2u] = static_cast<i32>(v_gt);
        ws_add_cl(ws, ws->tmp_lits, 3u);
      }
    }
  }
  for (u32 i = 0u; i < ar->n_asserts; i = i + 1u) {
    ws->tmp_lits[0u] = static_cast<i32>(ws->node_bvar[ar->asserts[i]]);
    ws_add_cl(ws, ws->tmp_lits, 1u);
  }
  return true;
}

} // namespace sundance::lira
"

cpp0_decl! (wf := true, prune_inline := true) farkas_smt2_driver "
#include \"sundance_p1_5_smt_ws.hpp\"

namespace sundance::lira {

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

  u64 ctx_h = sundance_lira_ctx_new(heap_ptr + fe_cap, lr_cap, 32u, 256u, 8192u);
  if (ctx_h == 0ULL) { return 0ULL; }

  u32 nn = ar->n_nodes + 16u;
  u32 vb_cap = nn * 4u + 64u;
  SmtLiraWs *ws = reinterpret_cast<SmtLiraWs *>(sd_bump_zalloc(bump, sizeof(SmtLiraWs), 8ULL));
  if (ws == nullptr) { return 0ULL; }
  ws->ctx_h = ctx_h;
  ws->cap_aff_terms = nn * 8u + 64u;
  ws->aff = reinterpret_cast<AffForm *>(sd_bump_zalloc(bump, nn * sizeof(AffForm), 8ULL));
  ws->aff_vars = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, ws->cap_aff_terms * 4ULL, 4ULL));
  ws->aff_coeffs = reinterpret_cast<Rat64 *>(
      sd_bump_zalloc(bump, ws->cap_aff_terms * sizeof(Rat64), 8ULL));
  ws->sym_lvar = reinterpret_cast<u32 *>(
      sd_bump_zalloc(bump, (ar->n_syms + 8u) * 4ULL, 4ULL));
  ws->node_bvar = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nn * 4ULL, 4ULL));
  ws->var_pos_hyp = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->var_neg_hyp = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->bval = reinterpret_cast<i8 *>(sd_bump_zalloc(bump, vb_cap, 1ULL));
  ws->cl_lits = reinterpret_cast<i32 *>(sd_bump_zalloc(bump, vb_cap * 16ULL, 4ULL));
  ws->cl_off = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->cl_len = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->trail = reinterpret_cast<i32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->dec_flag = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->uf_calls = reinterpret_cast<UfCall *>(sd_bump_zalloc(bump, nn * sizeof(UfCall), 8ULL));
  ws->uf_args = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, nn * 16ULL, 4ULL));
  ws->nls = reinterpret_cast<NlCheck *>(sd_bump_zalloc(bump, nn * sizeof(NlCheck), 8ULL));
  ws->tmp_v = reinterpret_cast<u32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->tmp_c = reinterpret_cast<i64 *>(sd_bump_zalloc(bump, vb_cap * 8ULL, 8ULL));
  ws->tmp_lits = reinterpret_cast<i32 *>(sd_bump_zalloc(bump, vb_cap * 4ULL, 4ULL));
  ws->nd_pair = reinterpret_cast<i64 *>(sd_bump_zalloc(bump, 32ULL, 8ULL));
  if (ws->aff == nullptr || ws->aff_vars == nullptr || ws->aff_coeffs == nullptr ||
      ws->cl_lits == nullptr || ws->tmp_c == nullptr || ws->nd_pair == nullptr) {
    return 0ULL;
  }
  for (u32 s = 0u; s < ar->n_syms + 8u; s = s + 1u) { ws->sym_lvar[s] = 0xFFFFFFFFu; }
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
        ws->bval[next_v] = static_cast<i8>(1);
        ws->dec_flag[ws->trail_len] = 1u;
        ws->trail[ws->trail_len] = static_cast<i32>(next_v);
        ws->trail_len = ws->trail_len + 1u;
        continue;
      }

      sundance_lira_backtrack(ctx_h, 0u);
      sundance_lira_push(ctx_h);
      for (u32 t = 0u; t < ws->trail_len; t = t + 1u) {
        i32 l = ws->trail[t];
        u32 v = (l > 0) ? static_cast<u32>(l) : static_cast<u32>(-l);
        u32 hid = (l > 0) ? ws->var_pos_hyp[v] : ws->var_neg_hyp[v];
        if (hid != 0xFFFFFFFFu) { sundance_lira_assert_hyp(ctx_h, hid); }
      }
      u64 lrc = sundance_lira_check_lira(ctx_h);
      if (lrc == 20ULL) {
        if (out_ptr != nullptr && out_cap >= 64ULL) {
          sundance_lira_emit_witness(ctx_h, out_ptr, out_cap, 1u);
        }
        u32 ncl = sundance_lira_extract_conflict_lits(ctx_h, ws->tmp_lits, vb_cap);
        if (ncl > 0u) { ws_add_cl(ws, ws->tmp_lits, ncl); }
        need_bt = true;
      } else if (lrc == 0ULL) {
        saw_unknown = 1u;
        need_bt = true;
      } else {
        bool uf_conflict = false;
        for (u32 i = 0u; i < ws->n_uf && !uf_conflict; i = i + 1u) {
          for (u32 j = i + 1u; j < ws->n_uf && !uf_conflict; j = j + 1u) {
            if (ws->uf_calls[i].sym_id != ws->uf_calls[j].sym_id ||
                ws->uf_calls[i].arity != ws->uf_calls[j].arity) {
              continue;
            }
            bool args_eq = true;
            for (u32 a = 0u; a < ws->uf_calls[i].arity; a = a + 1u) {
              ws_eval_aff_rat(ws, ws->uf_args[ws->uf_calls[i].arg_off + a], &ws->nd_pair[2u]);
              i64 r1n = ws->nd_pair[2u]; i64 r1d = ws->nd_pair[3u];
              ws_eval_aff_rat(ws, ws->uf_args[ws->uf_calls[j].arg_off + a], &ws->nd_pair[2u]);
              i64 r2n = ws->nd_pair[2u]; i64 r2d = ws->nd_pair[3u];
              if (r1n != r2n || r1d != r2d) { args_eq = false; break; }
            }
            if (!args_eq) { continue; }
            sundance_lira_get_model_i64(ctx_h, ws->uf_calls[i].res_var, ws->nd_pair);
            i64 n1 = ws->nd_pair[0u]; i64 d1 = ws->nd_pair[1u];
            sundance_lira_get_model_i64(ctx_h, ws->uf_calls[j].res_var, ws->nd_pair);
            if (n1 != ws->nd_pair[0u] || d1 != ws->nd_pair[1u]) {
              u32 cv_eq = ws_new_bvar(ws);
              ws->tmp_v[0u] = ws->uf_calls[i].res_var;
              ws->tmp_v[1u] = ws->uf_calls[j].res_var;
              ws->tmp_c[0u] = 1; ws->tmp_c[1u] = -1;
              u32 h_res = sundance_lira_add_hyp_i64(ctx_h, 2u, 0, ws->tmp_v, ws->tmp_c, 2u);
              sundance_lira_set_hyp_meta(ctx_h, h_res, static_cast<i32>(cv_eq), 0xFFFFFFFFu);
              ws->var_pos_hyp[cv_eq] = h_res;

              u32 cl_k = 0u;
              for (u32 a = 0u; a < ws->uf_calls[i].arity; a = a + 1u) {
                u32 t1 = ws->uf_args[ws->uf_calls[i].arg_off + a];
                u32 t2 = ws->uf_args[ws->uf_calls[j].arg_off + a];
                u32 av_eq = ws_new_bvar(ws);
                u32 ha = ws_reg_diff_hyp(ws, 2u, t1, t2, 1);
                sundance_lira_set_hyp_meta(ctx_h, ha, static_cast<i32>(av_eq), 0xFFFFFFFFu);
                ws->var_pos_hyp[av_eq] = ha;
                u32 av_lt = ws_new_bvar(ws);
                u32 av_gt = ws_new_bvar(ws);
                ws->var_pos_hyp[av_lt] = ws_reg_diff_hyp(ws, 1u, t1, t2, 1);
                ws->var_pos_hyp[av_gt] = ws_reg_diff_hyp(ws, 1u, t1, t2, -1);
                sundance_lira_set_hyp_meta(ctx_h, ws->var_pos_hyp[av_lt],
                                           static_cast<i32>(av_lt), 0xFFFFFFFFu);
                sundance_lira_set_hyp_meta(ctx_h, ws->var_pos_hyp[av_gt],
                                           static_cast<i32>(av_gt), 0xFFFFFFFFu);
                ws->tmp_lits[0u] = static_cast<i32>(av_eq);
                ws->tmp_lits[1u] = static_cast<i32>(av_lt);
                ws->tmp_lits[2u] = static_cast<i32>(av_gt);
                ws_add_cl(ws, ws->tmp_lits, 3u);
                ws->tmp_c[cl_k] = -static_cast<i64>(av_eq);
                cl_k = cl_k + 1u;
              }
              for (u32 a = 0u; a < cl_k; a = a + 1u) {
                ws->tmp_lits[a] = static_cast<i32>(ws->tmp_c[a]);
              }
              ws->tmp_lits[cl_k] = static_cast<i32>(cv_eq);
              ws_add_cl(ws, ws->tmp_lits, cl_k + 1u);
              uf_conflict = true;
              need_bt = true;
            }
          }
        }
        if (!uf_conflict) {
          for (u32 k = 0u; k < ws->n_nls; k = k + 1u) {
            ws_eval_aff_rat(ws, ws->nls[k].a_tid, &ws->nd_pair[2u]);
            i64 ran = ws->nd_pair[2u]; i64 rad = ws->nd_pair[3u];
            ws_eval_aff_rat(ws, ws->nls[k].b_tid, &ws->nd_pair[4u]);
            i64 rbn = ws->nd_pair[4u]; i64 rbd = ws->nd_pair[5u];
            sundance_lira_get_model_i64(ctx_h, ws->nls[k].res_var, ws->nd_pair);
            i64 rrn = ws->nd_pair[0u]; i64 rrd = ws->nd_pair[1u];
            u32 nop = ws->nls[k].op;
            if (nop == static_cast<u32>(sundance::NodeOp::INT_DIV) && rbn != 0) {
              i64 bmag = (rbn < 0) ? -rbn : rbn;
              i64 rem = ran % bmag;
              if (rem < 0) { rem = rem + bmag; }
              i64 q = (ran - rem) / rbn;
              if (rrn != q || rrd != 1) { return 0ULL; }
            } else if (nop == static_cast<u32>(sundance::NodeOp::INT_MOD) && rbn != 0) {
              i64 bmag = (rbn < 0) ? -rbn : rbn;
              i64 rem = ran % bmag;
              if (rem < 0) { rem = rem + bmag; }
              if (rrn != rem || rrd != 1) { return 0ULL; }
            } else if (nop == static_cast<u32>(sundance::NodeOp::INT_MUL) ||
                       nop == static_cast<u32>(sundance::NodeOp::REAL_MUL)) {
              i64 pn = ran * rbn;
              i64 pd = rad * rbd;
              i64 gp = igcd64(pn, pd);
              if (rrn != (pn / gp) || rrd != (pd / gp)) { return 0ULL; }
            } else if (nop == static_cast<u32>(sundance::NodeOp::REAL_DIV) && rbn != 0) {
              i64 qn = ran * rbd;
              i64 qd = rad * rbn;
              if (qd < 0) { qn = -qn; qd = -qd; }
              i64 gq = igcd64(qn, qd);
              if (rrn != (qn / gq) || rrd != (qd / gq)) { return 0ULL; }
            }
          }
          return 10ULL;
        }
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
  farkas_emit_core_fns ++ farkas_cpcp_and_api_fns ++
  farkas_smt2_trans_fns ++ farkas_smt2_driver_fns

theorem farkasEmitFns_wf : ∀ f ∈ farkasEmitFns, f.Wf := by
  intro f hf
  simp only [farkasEmitFns, List.mem_append] at hf
  rcases hf with ((h | h) | h) | h
  · exact farkas_emit_core_fns_wf f h
  · exact farkas_cpcp_and_api_fns_wf f h
  · exact farkas_smt2_trans_fns_wf f h
  · exact farkas_smt2_driver_fns_wf f h

/-- Complete `P1-5` LIRA engine function list linking merged `Std.Alloc` (`27` fns) +
merged `Std.BigNum` (`44` fns) + `{LiraTableau, LraSimplex, LiraBb, FarkasEmit}` core. -/
def sundanceLiraCoreFns : List Fn :=
  Slab.c0AllocMod.fns ++ BigRat.bigNumMod.fns ++
  liraTableauFns ++ lraSimplexFns ++ liraBbFns ++
  farkas_emit_core_fns ++ farkas_cpcp_and_api_fns

/-- Closed acyclic `LeanQbe.T.Module` for the programmatic LIRA engine (`0` externs, `0` exits). -/
def sundanceLiraCoreMod : LeanQbe.T.Module :=
  { fns := sundanceLiraCoreFns, externs := [], exits := [] }

/-- Complete end-to-end SMT-LIB2 / `CPC1` LIRA solver function list linking `Std.Alloc` (`27`) +
`Std.BigNum` (`44`) + `Sundance.Src.{Header, Arena, Parser}` + `P1-5` LIRA + SMT-LIB2 driver. -/
def sundanceLiraFullFns : List Fn :=
  sundanceLiraCoreFns ++ Header.sd_header_fns ++ Arena.sd_arena_fns ++
  Parser.sd_parser_fns ++ farkas_smt2_trans_fns ++ farkas_smt2_driver_fns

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
  rcases hf with (((((h | h) | h) | h) | h) | h) | h
  · exact Slab.c0AllocMod_wf f h
  · exact bigNumMod_wf_local f h
  · exact liraTableauFns_wf f h
  · exact lraSimplexFns_wf f h
  · exact liraBbFns_wf f h
  · exact farkas_emit_core_fns_wf f h
  · exact farkas_cpcp_and_api_fns_wf f h

theorem sundanceLiraFullMod_wf : ∀ f ∈ sundanceLiraFullMod.fns, f.Wf := by
  intro f hf
  simp only [sundanceLiraFullMod, sundanceLiraFullFns, List.mem_append] at hf
  rcases hf with ((((h | h) | h) | h) | h) | h
  · exact sundanceLiraCoreMod_wf f h
  · exact Header.sd_header_fns_wf f h
  · exact Arena.sd_arena_fns_wf f h
  · exact Parser.sd_parser_fns_wf f h
  · exact farkas_smt2_trans_fns_wf f h
  · exact farkas_smt2_driver_fns_wf f h

end

end LeanQbe.T.Examples.Sundance.Src.FarkasEmit
