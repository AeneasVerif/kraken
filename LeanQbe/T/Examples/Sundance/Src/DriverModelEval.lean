/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.Src.BigRat
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.DriverModelEval`: Workspace Header, Loaders & SAT Model Validator

Part 1 of `Sundance.Src.Driver`: defines the `"SUND"` / `DrvEvalWs` ABI header
(`sundance_driver.hpp`), `CPC1` `PROB` & `SATM`/`BVMD`/`LRMD`/`UFMD`/`DTMD` loaders,
arbitrary-width `BitVec` / `BigRat` / Array evaluators, and `sundance_validate_model_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Driver

open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 1. `"SUND"` Output ABI & Model-Evaluator Workspace Header (`sundance_driver.hpp`) -/

cpp0_header! "sundance_model_eval.hpp" "
#ifndef SUNDANCE_MODEL_EVAL_HPP
#define SUNDANCE_MODEL_EVAL_HPP

#include \"c0_std_bignum.h\"

extern \"C\" {
u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
u64 bi_is_neg(BiPool *pool, u64 a);
u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
u64 bi_from_i64(BiPool *pool, i64 x);
i64 bi_cmp(BiPool *pool, u64 a, u64 b);
u64 bi_neg(BiPool *pool, u64 a);
u64 bi_add(BiPool *pool, u64 a, u64 b);
u64 bi_sub(BiPool *pool, u64 a, u64 b);
u64 bi_mul(BiPool *pool, u64 a, u64 b);
u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
u64 bi_gcd(BiPool *pool, u64 a, u64 b);
u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den);
u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b);
i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b);
u64 br_floor(BiPool *pool, BigRat *a);
}

namespace sundance::drv {

static constexpr u32 DRV_PROB_MAGIC   = 0x31435043u;
static constexpr u32 DRV_CERT_MAGIC   = 0x50435043u;
static constexpr u32 DRV_WIRE_VERSION = 1u;
static constexpr u32 DRV_NONE_ID      = 0xFFFFFFFFu;
static constexpr u32 DRV_MAX_BV_WIDTH = 0x10000000u;

static inline u64 drv_align8(u64 x) {
  return (x + 7ULL) & ~7ULL;
}

static constexpr u32 SUND_MAGIC_U32 = 0x444E5553u; // \"SUND\"
static constexpr u32 SUND_VERSION   = 1u;
static constexpr u32 SCPR_MAGIC_U32 = 0x52504353u; // \"SCPR\"
static constexpr u32 SATM_MAGIC_U32 = 0x4D544153u; // \"SATM\"
static constexpr u32 BVMD_MAGIC_U32 = 0x444D5642u; // \"BVMD\"
static constexpr u32 LRMD_MAGIC_U32 = 0x444D524Cu; // \"LRMD\"
static constexpr u32 UFMD_MAGIC_U32 = 0x444D4655u; // \"UFMD\"
static constexpr u32 DTMD_MAGIC_U32 = 0x444D5444u; // \"DTMD\"
static constexpr u32 ABVM_MAGIC_U32 = 0x4D564241u; // \"ABVM\"
static constexpr u64 DRV_WS_ABVM_BIT = 1ULL << 62;

static constexpr u32 SUND_UNKNOWN = 0u;
static constexpr u32 SUND_SAT     = 10u;
static constexpr u32 SUND_UNSAT   = 20u;

static constexpr u32 ENG_NONE  = 0u;
static constexpr u32 ENG_PROP  = 1u;
static constexpr u32 ENG_BV    = 2u;
static constexpr u32 ENG_CDCLT = 3u;
static constexpr u32 ENG_LIRA  = 4u;
static constexpr u32 ENG_NOP   = 5u;

static constexpr u32 SUND_FLAG_CERT_CHECKED    = 1u << 0;
static constexpr u32 SUND_FLAG_MODEL_CHECKED   = 1u << 1;
static constexpr u32 SUND_FLAG_CERT_FAILCLOSE  = 1u << 2;
static constexpr u32 SUND_FLAG_MODEL_FAILCLOSE = 1u << 3;
static constexpr u32 SUND_FLAG_UNSUP_FAILCLOSE = 1u << 4;

static constexpr u32 DVAL_UNKNOWN = 0u;
static constexpr u32 DVAL_BOOL    = 1u;
static constexpr u32 DVAL_BV      = 2u;
static constexpr u32 DVAL_RAT     = 3u;
static constexpr u32 DVAL_DOM     = 4u;
static constexpr u32 DVAL_ARR     = 5u;

struct SundHdr {
  u32 magic;
  u32 version;
  u32 verdict;
  u32 engine_id;
  u32 flags;
  u32 theory_mask;
  u32 logic_id;
  u32 check_rc;
  u32 model_ok;
  u32 prob_off;
  u32 prob_len;
  u32 cert_off;
  u32 cert_len;
  u32 model_off;
  u32 model_len;
  u32 n_cert_steps;
};
static_assert(sizeof(SundHdr) == 64, \"SundHdr must be 64 bytes\");

struct DrvVal {
  u32 kind;
  u32 aux;
  u64 w0;
  u64 w1;
};
static_assert(sizeof(DrvVal) == 24, \"DrvVal must be 24 bytes\");

struct DrvProbView {
  const u8 *base;
  u64 len;
  u32 n_sorts, n_syms, n_nodes, n_pool, n_lit, n_asserts, n_lemmas, n_dt;
  u64 sort_off, sym_off, node_off, pool_off, lit_off, assert_off, dt_off, total_bytes;
};

struct DrvAbvArrMap {
  u32 arr_sid;
  u32 idx_limbs;
  u32 elem_limbs;
  u32 def_off;
  u32 pairs_off;
  u32 n_pairs;
};

struct DrvAbvUfTab {
  u32 arity;
  u32 nrows;
  u32 row_limbs;
  u32 arg_limbs;
  u32 data_off;
};

struct DrvEvalWs {
  DrvProbView pv;
  BiPool bi_pool;
  BigRat br0, br1, br2;
  DrvVal *vals;
  DrvVal *sym_vals;
  u32 *fun_arity, *fun_nrows, *fun_off, *fun_words;
  u32 *dt_eid, *dt_sid, *dt_csym, *dt_ar, *dt_aoff, *dt_args;
  u32 *sel_csym, *sel_fidx, *dfs_col, *dfs_stk, *ctor_scr;
  u32 *arr_base, *arr_def, *arr_poff, *arr_plen, *arr_sid, *arr_pairs;
  u32 *node_dom_eid, *dom_rat_eid, *q_dom_buf;
  u64 *dom_rat_num, *dom_rat_den;
  u64 *bv_pool, *limb_scr;
  DrvAbvArrMap *abv_maps;
  DrvAbvUfTab  *abv_uf;
  u8  *reach;
  u32 n_fun_words, cap_fun_words;
  u32 n_dt_cls, cap_dt_cls, n_dt_args, cap_dt_args, next_fresh_eid;
  u32 n_arrs, cap_arrs, n_arr_pairs, cap_arr_pairs;
  u32 n_abv_maps, cap_abv_maps;
  u32 n_dom_rats, cap_dom_rats, cap_q_dom, quant_closed_usort;
  u32 n_bv_words, cap_bv_words, cap_limb_scr, mdl_magic, oom;
};

static inline void drv_copy_val(DrvVal *dst, const DrvVal *src) {
  dst->kind = src->kind; dst->aux = src->aux; dst->w0 = src->w0; dst->w1 = src->w1;
}
static inline u32 drv_rd32(const u8 *p, u64 off) {
  return static_cast<u32>(p[off]) | (static_cast<u32>(p[off + 1ULL]) << 8) |
         (static_cast<u32>(p[off + 2ULL]) << 16) | (static_cast<u32>(p[off + 3ULL]) << 24);
}
static inline u64 drv_rd64(const u8 *p, u64 off) {
  return static_cast<u64>(drv_rd32(p, off)) | (static_cast<u64>(drv_rd32(p, off + 4ULL)) << 32);
}
static inline void drv_wr32(u8 *p, u64 off, u32 v) {
  p[off] = static_cast<u8>(v & 0xFFu);         p[off + 1ULL] = static_cast<u8>((v >> 8) & 0xFFu);
  p[off + 2ULL] = static_cast<u8>((v >> 16) & 0xFFu); p[off + 3ULL] = static_cast<u8>(v >> 24);
}
static inline u32 pv_sort_kind(DrvProbView const &pv, u32 s) {
  return drv_rd32(pv.base, pv.sort_off + static_cast<u64>(s) * 16ULL + 4ULL);
}
static inline u32 pv_sort_a(DrvProbView const &pv, u32 s) {
  return drv_rd32(pv.base, pv.sort_off + static_cast<u64>(s) * 16ULL + 8ULL);
}
static inline u32 pv_sort_b(DrvProbView const &pv, u32 s) {
  return drv_rd32(pv.base, pv.sort_off + static_cast<u64>(s) * 16ULL + 12ULL);
}
static inline u32 pv_sym_poff(DrvProbView const &pv, u32 y) {
  return drv_rd32(pv.base, pv.sym_off + static_cast<u64>(y) * 16ULL + 12ULL);
}
static inline u32 pv_sym_ka(DrvProbView const &pv, u32 y) {
  return drv_rd32(pv.base, pv.sym_off + static_cast<u64>(y) * 16ULL + 4ULL);
}
static inline u32 pv_sym_rsid(DrvProbView const &pv, u32 y) {
  return drv_rd32(pv.base, pv.sym_off + static_cast<u64>(y) * 16ULL + 8ULL);
}
static inline u32 pv_node_a0(DrvProbView const &pv, u32 i) {
  return drv_rd32(pv.base, pv.node_off + static_cast<u64>(i) * 16ULL);
}
static inline u32 pv_node_a1(DrvProbView const &pv, u32 i) {
  return drv_rd32(pv.base, pv.node_off + static_cast<u64>(i) * 16ULL + 4ULL);
}
static inline u32 pv_node_oa(DrvProbView const &pv, u32 i) {
  return drv_rd32(pv.base, pv.node_off + static_cast<u64>(i) * 16ULL + 8ULL);
}
static inline u32 pv_node_sid(DrvProbView const &pv, u32 i) {
  return drv_rd32(pv.base, pv.node_off + static_cast<u64>(i) * 16ULL + 12ULL);
}
static inline u32 pv_pool(DrvProbView const &pv, u32 i) {
  return drv_rd32(pv.base, pv.pool_off + static_cast<u64>(i) * 4ULL);
}
static inline u64 pv_lit(DrvProbView const &pv, u32 i) {
  return drv_rd64(pv.base, pv.lit_off + static_cast<u64>(i) * 8ULL);
}
static inline u32 pv_nch(DrvProbView const &pv, u32 i) {
  u32 oa = pv_node_oa(pv, i); u32 ar = oa >> 16;
  if (ar == 1u) { return 1u; }
  if (ar == 2u) { return ((oa & 0xFFFFu) == 0x00A3u) ? 1u : 2u; }
  if (ar == 3u) { return pv_node_a1(pv, i); }
  if (ar == 6u) { u32 a1 = pv_node_a1(pv, i); return (a1 >= 1u) ? (a1 - 1u) : 0u; }
  return 0u;
}
static inline u32 pv_ch(DrvProbView const &pv, u32 i, u32 k) {
  u32 oa = pv_node_oa(pv, i); u32 ar = oa >> 16;
  if (ar == 1u) { return pv_node_a0(pv, i); }
  if (ar == 2u) {
    return (k == 0u && (oa & 0xFFFFu) != 0x00A3u) ? pv_node_a0(pv, i) : pv_node_a1(pv, i);
  }
  if (ar == 3u) { return pv_pool(pv, pv_node_a0(pv, i) + k); }
  if (ar == 6u) { return pv_pool(pv, pv_node_a0(pv, i) + 1u + k); }
  return DRV_NONE_ID;
}
static inline u32 drv_limbs_for_sort(DrvProbView const &pv, u32 sid) {
  u32 sk = pv_sort_kind(pv, sid);
  if (sk == 0u) { return 1u; }
  if (sk == 3u) { return (pv_sort_a(pv, sid) + 63u) >> 6; }
  return 0u;
}
static inline bool drv_limbs_eq(const u64 *a, const u64 *b, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { if (a[i] != b[i]) { return false; } }
  return true;
}

bool drv_parse_prob(const u8 *p, u64 plen, DrvProbView &pv);
bool drv_init_eval_ws(DrvEvalWs &ws, const u8 *prob_ptr, u64 prob_len, u64 mdl_len_and_flags,
                      u8 *wbase, u64 wcap);
u32  drv_bv_alloc(DrvEvalWs &ws, u32 n_limbs);
u32  drv_val_to_limb_off(DrvEvalWs &ws, DrvVal const &v);
u32  drv_abvm_mk_arr(DrvEvalWs &ws, u32 asid, u32 def_off, u32 base_mid,
                     u32 set_ioff, u32 set_voff);
u32  drv_abvm_arr_lookup(DrvEvalWs const &ws, u32 mid, u32 ioff);
bool drv_abvm_arr_eq(DrvEvalWs const &ws, u32 m1, u32 m2);
void drv_eval_ground_node(DrvEvalWs &ws, u32 tid);

} // namespace sundance::drv

#endif
"

/-! ## 2. `CPC1` `PROB` Validator, Workspace Partitioner & `SATM`/`BVMD`/`LRMD` Loaders -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_prob_loader "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

bool drv_parse_prob(const u8 *p, u64 plen, DrvProbView &pv) {
  if (p == nullptr || plen < 64ULL) { return false; }
  if (drv_rd32(p, 0ULL) != DRV_PROB_MAGIC || drv_rd32(p, 4ULL) != DRV_WIRE_VERSION) {
    return false;
  }
  if (drv_rd32(p, 48ULL) != 0u || drv_rd32(p, 52ULL) != 0u ||
      drv_rd32(p, 56ULL) != 0u || drv_rd32(p, 60ULL) != 0u) { return false; }
  u32 ns = drv_rd32(p, 8ULL);  u32 nsy = drv_rd32(p, 12ULL);
  u32 nn = drv_rd32(p, 16ULL); u32 np  = drv_rd32(p, 20ULL);
  u32 nl = drv_rd32(p, 24ULL); u32 na  = drv_rd32(p, 28ULL);
  u32 nlm = drv_rd32(p, 32ULL); u32 ndt = drv_rd32(p, 36ULL);
  if (ns > 0x100000u || nsy > 0x100000u || nn > 0x100000u || np > 0x400000u ||
      nl > 0x400000u || na > 0x100000u || nlm > 0x100000u || ndt > 0x100000u) { return false; }
  u64 sort_off = 64ULL;
  u64 sym_off  = drv_align8(sort_off + static_cast<u64>(ns) * 16ULL);
  u64 node_off = drv_align8(sym_off + static_cast<u64>(nsy) * 16ULL);
  u64 pool_off = drv_align8(node_off + static_cast<u64>(nn) * 16ULL);
  u64 lit_off  = drv_align8(pool_off + static_cast<u64>(np) * 4ULL);
  u64 asrt_off = drv_align8(lit_off + static_cast<u64>(nl) * 8ULL);
  u64 lem_off  = drv_align8(asrt_off + static_cast<u64>(na) * 4ULL);
  u64 dt_off   = drv_align8(lem_off + static_cast<u64>(nlm) * 4ULL);
  u64 total    = drv_align8(dt_off + static_cast<u64>(ndt) * 4ULL);
  if (total > plen || static_cast<u64>(drv_rd32(p, 40ULL)) != total) { return false; }
  pv.base = p; pv.len = plen; pv.n_sorts = ns; pv.n_syms = nsy; pv.n_nodes = nn;
  pv.n_pool = np; pv.n_lit = nl; pv.n_asserts = na; pv.n_lemmas = nlm; pv.n_dt = ndt;
  pv.sort_off = sort_off; pv.sym_off = sym_off; pv.node_off = node_off; pv.pool_off = pool_off;
  pv.lit_off = lit_off; pv.assert_off = asrt_off; pv.dt_off = dt_off; pv.total_bytes = total;
  for (u32 s = 0u; s < ns; s = s + 1u) {
    u32 sk = pv_sort_kind(pv, s); u32 sa = pv_sort_a(pv, s);
    if (drv_rd32(p, sort_off + static_cast<u64>(s) * 16ULL) != s || sk > 9u) { return false; }
    if (sk == 3u && (sa == 0u || sa > DRV_MAX_BV_WIDTH)) { return false; }
  }
  for (u32 y = 0u; y < nsy; y = y + 1u) {
    if (drv_rd32(p, sym_off + static_cast<u64>(y) * 16ULL) != y || pv_sym_rsid(pv, y) >= ns) {
      return false;
    }
  }
  for (u32 i = 0u; i < nn; i = i + 1u) {
    u32 oa = pv_node_oa(pv, i); u32 op = oa & 0xFFFFu; u32 ar = oa >> 16;
    u32 a0 = pv_node_a0(pv, i); u32 a1 = pv_node_a1(pv, i);
    if (pv_node_sid(pv, i) >= ns || ar > 6u) { return false; }
    if (ar == 1u && a0 >= i) { return false; }
    if (ar == 2u) {
      if (op == 0x00A3u) { if (a0 >= nsy || a1 >= i) { return false; } }
      else if (a0 >= i || a1 >= i) { return false; }
    }
    if (ar == 3u) {
      if (static_cast<u64>(a0) + static_cast<u64>(a1) > np) { return false; }
      if (op != 0x00A0u && op != 0x00A1u) {
        for (u32 k = 0u; k < a1; k = k + 1u) { if (pv_pool(pv, a0 + k) >= i) { return false; } }
      }
    }
    if (ar == 4u && static_cast<u64>(a0) + static_cast<u64>(a1) > nl) { return false; }
    if (ar == 5u && a0 >= nsy) { return false; }
    if (ar == 6u) {
      if (a1 < 1u || static_cast<u64>(a0) + static_cast<u64>(a1) > np || pv_pool(pv, a0) >= nsy) {
        return false;
      }
      for (u32 k = 1u; k < a1; k = k + 1u) { if (pv_pool(pv, a0 + k) >= i) { return false; } }
    }
  }
  for (u32 a = 0u; a < na; a = a + 1u) {
    if (drv_rd32(p, asrt_off + static_cast<u64>(a) * 4ULL) >= nn) { return false; }
  }
  return true;
}

bool drv_init_eval_ws(DrvEvalWs &ws, const u8 *prob_ptr, u64 prob_len, u64 mdl_len_and_flags,
                      u8 *wbase, u64 wcap) {
  if (!drv_parse_prob(prob_ptr, prob_len, ws.pv)) { return false; }
  bool is_abvm = ((mdl_len_and_flags & DRV_WS_ABVM_BIT) != 0ULL);
  u64 mdl_len = mdl_len_and_flags & ~DRV_WS_ABVM_BIT;
  u32 nn = ws.pv.n_nodes + 1u; u32 nsy = ws.pv.n_syms + 1u;
  u32 c_cls = is_abvm ? 4u : (nn + nsy + 64u);
  u32 c_dargs = is_abvm ? 4u : (c_cls * 4u + 64u);
  u32 c_fwords = is_abvm ? 4u : static_cast<u32>((mdl_len >> 2) + 64ULL);
  u32 c_arrs = is_abvm ? 4u : (nn + nsy + 32u);
  u32 c_amaps = is_abvm ? 0u : 4u;
  u32 c_apairs = is_abvm ? 0u : (c_fwords + nn * 2u + 32u);
  u32 c_drats = is_abvm ? 4u : (nn + nsy + 64u);
  u32 c_qdom = is_abvm ? 4u : 256u;
  u32 c_lscr = is_abvm ? 64u : 256u;
  u64 cur = 0ULL;
  u64 b_vals = drv_align8(static_cast<u64>(nn) * sizeof(DrvVal));
  u64 b_sval = drv_align8(static_cast<u64>(nsy) * sizeof(DrvVal));
  u64 b_sy4  = drv_align8(static_cast<u64>(nsy) * 4ULL);
  u64 b_nn4  = drv_align8(static_cast<u64>(nn) * 4ULL);
  u64 b_nn1  = drv_align8(static_cast<u64>(nn));
  u64 b_fw   = drv_align8(static_cast<u64>(c_fwords) * 4ULL);
  u64 b_cls4 = drv_align8(static_cast<u64>(c_cls) * 4ULL);
  u64 b_da4  = drv_align8(static_cast<u64>(c_dargs) * 4ULL);
  u64 b_ar4  = drv_align8(static_cast<u64>(c_arrs) * 4ULL);
  u64 b_ap4  = is_abvm ? 0ULL : drv_align8(static_cast<u64>(c_apairs) * 8ULL);
  u64 b_am   = is_abvm ? 0ULL : drv_align8(static_cast<u64>(c_amaps) * sizeof(DrvAbvArrMap));
  u64 b_auf  = drv_align8(static_cast<u64>(is_abvm ? nsy : 2u) * sizeof(DrvAbvUfTab));
  u64 b_dr4  = drv_align8(static_cast<u64>(c_drats) * 4ULL);
  u64 b_dr8  = drv_align8(static_cast<u64>(c_drats) * 8ULL);
  u64 b_qd4  = drv_align8(static_cast<u64>(c_qdom) * 4ULL);
  u64 b_cscr = 256ULL;
  u64 b_lscr = drv_align8(static_cast<u64>(c_lscr) * 8ULL);
  u64 fixed  = b_vals + b_sval + 5ULL * b_sy4 + b_nn4 + b_nn1 + b_fw + 7ULL * b_cls4 + b_da4 +
               5ULL * b_ar4 + b_ap4 + b_am + b_auf + b_dr4 + 2ULL * b_dr8 + b_qd4 + b_cscr +
               b_lscr;
  u64 min_rem = is_abvm ? 2048ULL : 8192ULL;
  if (wcap <= fixed + min_rem) { return false; }
  ws.vals      = reinterpret_cast<DrvVal *>(wbase + cur); cur = cur + b_vals;
  ws.sym_vals  = reinterpret_cast<DrvVal *>(wbase + cur); cur = cur + b_sval;
  ws.fun_arity = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_sy4;
  ws.fun_nrows = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_sy4;
  ws.fun_off   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_sy4;
  ws.sel_csym  = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_sy4;
  ws.sel_fidx  = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_sy4;
  ws.node_dom_eid = reinterpret_cast<u32 *>(wbase + cur); cur = cur + b_nn4;
  ws.reach     = wbase + cur;                             cur = cur + b_nn1;
  ws.fun_words = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_fw;
  ws.dt_eid    = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dt_sid    = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dt_csym   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dt_ar     = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dt_aoff   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dfs_col   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dfs_stk   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cls4;
  ws.dt_args   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_da4;
  ws.arr_base  = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_ar4;
  ws.arr_def   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_ar4;
  ws.arr_poff  = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_ar4;
  ws.arr_plen  = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_ar4;
  ws.arr_sid   = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_ar4;
  if (!is_abvm) {
    ws.arr_pairs = reinterpret_cast<u32 *>(wbase + cur);          cur = cur + b_ap4;
    ws.abv_maps  = reinterpret_cast<DrvAbvArrMap *>(wbase + cur); cur = cur + b_am;
  }
  ws.abv_uf    = reinterpret_cast<DrvAbvUfTab *>(wbase + cur);  cur = cur + b_auf;
  ws.dom_rat_eid = reinterpret_cast<u32 *>(wbase + cur);  cur = cur + b_dr4;
  ws.dom_rat_num = reinterpret_cast<u64 *>(wbase + cur);  cur = cur + b_dr8;
  ws.dom_rat_den = reinterpret_cast<u64 *>(wbase + cur);  cur = cur + b_dr8;
  ws.q_dom_buf = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_qd4;
  ws.ctor_scr  = reinterpret_cast<u32 *>(wbase + cur);    cur = cur + b_cscr;
  ws.limb_scr  = reinterpret_cast<u64 *>(wbase + cur);    cur = cur + b_lscr;
  u64 rem = wcap - cur;
  u64 bi_bytes = 0ULL;
  u64 bv_bytes = 0ULL;
  if (is_abvm) {
    bi_bytes = (rem >> 4) & ~7ULL;
    if (bi_bytes < 512ULL) { bi_bytes = 512ULL; }
    if (bi_bytes > 65536ULL) { bi_bytes = 65536ULL; }
    if (rem <= bi_bytes + 1536ULL) { return false; }
    u64 pool_rem = rem - bi_bytes;
    u64 am_bytes = (pool_rem >> 3) & ~7ULL;
    u64 ap_bytes = (pool_rem >> 2) & ~7ULL;
    c_amaps = static_cast<u32>(am_bytes / sizeof(DrvAbvArrMap));
    c_apairs = static_cast<u32>(ap_bytes >> 3);
    if (c_amaps < 4u || c_apairs < 8u || am_bytes + ap_bytes + 512ULL > pool_rem) {
      return false;
    }
    ws.abv_maps  = reinterpret_cast<DrvAbvArrMap *>(wbase + cur); cur = cur + am_bytes;
    ws.arr_pairs = reinterpret_cast<u32 *>(wbase + cur);          cur = cur + ap_bytes;
    bv_bytes = (pool_rem - am_bytes - ap_bytes) & ~7ULL;
    if (bv_bytes < 512ULL) { return false; }
  } else {
    bi_bytes = (rem >> 1) & ~7ULL;
    if (rem <= bi_bytes + 512ULL) { return false; }
    bv_bytes = (rem - bi_bytes) & ~7ULL;
    if (bv_bytes < 2048ULL || bi_bytes < 2048ULL) { return false; }
  }
  ws.bv_pool = reinterpret_cast<u64 *>(wbase + cur);
  ws.cap_bv_words = static_cast<u32>(bv_bytes >> 3); ws.n_bv_words = 0u;
  u64 *bi_buf = reinterpret_cast<u64 *>(wbase + cur + bv_bytes);
  u64 bi_words = bi_bytes >> 3;
  if (bi_pool_init(&ws.bi_pool, bi_buf, bi_words, bi_words >> 2) == 0ULL) { return false; }
  ws.n_fun_words = 0u; ws.cap_fun_words = c_fwords;
  ws.n_dt_cls = 0u; ws.cap_dt_cls = c_cls; ws.n_dt_args = 0u; ws.cap_dt_args = c_dargs;
  ws.n_arrs = 0u; ws.cap_arrs = c_arrs; ws.n_arr_pairs = 0u; ws.cap_arr_pairs = c_apairs;
  ws.n_abv_maps = 0u; ws.cap_abv_maps = c_amaps;
  ws.n_dom_rats = 0u; ws.cap_dom_rats = c_drats; ws.cap_q_dom = c_qdom;
  ws.quant_closed_usort = 0u; ws.mdl_magic = is_abvm ? ABVM_MAGIC_U32 : 0u;
  ws.next_fresh_eid = 0x40000000u; ws.cap_limb_scr = c_lscr; ws.oom = 0u;
  for (u32 i = 0u; i < nn; i = i + 1u) {
    ws.vals[i].kind = DVAL_UNKNOWN; ws.vals[i].aux = 0u; ws.vals[i].w0 = 0ULL; ws.vals[i].w1 = 0ULL;
    ws.node_dom_eid[i] = DRV_NONE_ID; ws.reach[i] = 0u;
  }
  for (u32 a = 0u; a < ws.pv.n_asserts; a = a + 1u) {
    ws.reach[drv_rd32(ws.pv.base, ws.pv.assert_off + static_cast<u64>(a) * 4ULL)] = 1u;
  }
  u32 r_i = ws.pv.n_nodes;
  while (r_i > 0u) {
    r_i = r_i - 1u;
    if (ws.reach[r_i] == 0u) { continue; }
    u32 nc = pv_nch(ws.pv, r_i);
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ch = pv_ch(ws.pv, r_i, k);
      if (ch < r_i) { ws.reach[ch] = 1u; }
    }
  }
  for (u32 y = 0u; y < nsy; y = y + 1u) {
    ws.sym_vals[y].kind = DVAL_UNKNOWN; ws.sym_vals[y].aux = 0u;
    ws.sym_vals[y].w0 = 0ULL; ws.sym_vals[y].w1 = 0ULL;
    ws.fun_arity[y] = 0u; ws.fun_nrows[y] = 0u; ws.fun_off[y] = 0u;
    ws.sel_csym[y] = DRV_NONE_ID; ws.sel_fidx[y] = 0u;
    if (is_abvm) {
      ws.abv_uf[y].arity = 0u; ws.abv_uf[y].nrows = 0u;
      ws.abv_uf[y].row_limbs = 0u; ws.abv_uf[y].arg_limbs = 0u; ws.abv_uf[y].data_off = 0u;
    }
  }
  u32 dpos = 0u;
  while (dpos < ws.pv.n_dt) {
    if (dpos + 2u > ws.pv.n_dt) { return false; }
    u32 n_ct = drv_rd32(ws.pv.base, ws.pv.dt_off + static_cast<u64>(dpos + 1u) * 4ULL);
    dpos = dpos + 2u;
    for (u32 c = 0u; c < n_ct; c = c + 1u) {
      if (dpos + 2u > ws.pv.n_dt) { return false; }
      u32 csym = drv_rd32(ws.pv.base, ws.pv.dt_off + static_cast<u64>(dpos) * 4ULL);
      u32 n_sl = drv_rd32(ws.pv.base, ws.pv.dt_off + static_cast<u64>(dpos + 1u) * 4ULL);
      dpos = dpos + 2u;
      if (dpos + n_sl > ws.pv.n_dt) { return false; }
      for (u32 f = 0u; f < n_sl; f = f + 1u) {
        u32 ssym = drv_rd32(ws.pv.base, ws.pv.dt_off + static_cast<u64>(dpos + f) * 4ULL);
        if (ssym < ws.pv.n_syms) { ws.sel_csym[ssym] = csym; ws.sel_fidx[ssym] = f; }
      }
      dpos = dpos + n_sl;
    }
  }
  return true;
}

u32 drv_bv_alloc(DrvEvalWs &ws, u32 n_limbs) {
  u32 need = (n_limbs == 0u) ? 1u : n_limbs;
  if (ws.oom != 0u || ws.n_bv_words + need > ws.cap_bv_words) { ws.oom = 1u; return 0u; }
  u32 off = ws.n_bv_words; ws.n_bv_words = off + need;
  for (u32 i = 0u; i < need; i = i + 1u) { ws.bv_pool[off + i] = 0ULL; }
  return off;
}

bool drv_load_satm(DrvEvalWs &ws, const u8 *mdl, u64 mlen) {
  if (mlen < 8ULL || drv_rd32(mdl, 0ULL) != SATM_MAGIC_U32) { return false; }
  u32 mv = drv_rd32(mdl, 4ULL);
  if (mv == 0u || 8ULL + static_cast<u64>(mv) > mlen) { return false; }
  for (u32 s = 0u; s < ws.pv.n_syms; s = s + 1u) {
    u32 ka = pv_sym_ka(ws.pv, s);
    if ((ka & 0xFFu) == 0u && (ka >> 8) == 0u && pv_sort_kind(ws.pv, pv_sym_rsid(ws.pv, s)) == 0u) {
      ws.sym_vals[s].kind = DVAL_BOOL;
      ws.sym_vals[s].aux = (s + 1u < mv && mdl[8ULL + static_cast<u64>(s + 1u)] != 0u) ? 1u : 0u;
    }
  }
  return true;
}

bool drv_load_bvmd(DrvEvalWs &ws, const u8 *mdl, u64 mlen) {
  if (mlen < 16ULL || drv_rd32(mdl, 0ULL) != BVMD_MAGIC_U32 || drv_rd32(mdl, 4ULL) != 1u) {
    return false;
  }
  u32 nv = drv_rd32(mdl, 8ULL); u32 tot = drv_rd32(mdl, 12ULL);
  if (tot > mlen || tot < 16u) { return false; }
  for (u32 s = 0u; s < ws.pv.n_syms; s = s + 1u) {
    u32 ka = pv_sym_ka(ws.pv, s); u32 rsid = pv_sym_rsid(ws.pv, s);
    if ((ka & 0xFFu) != 0u || (ka >> 8) != 0u) { continue; }
    u32 sk = pv_sort_kind(ws.pv, rsid);
    if (sk == 0u) { ws.sym_vals[s].kind = DVAL_BOOL; ws.sym_vals[s].aux = 0u; }
    else if (sk == 3u) {
      u32 vw = pv_sort_a(ws.pv, rsid); u32 nl = (vw + 63u) >> 6;
      u32 off = drv_bv_alloc(ws, nl);
      if (ws.oom != 0u) { return false; }
      ws.sym_vals[s].kind = DVAL_BV; ws.sym_vals[s].aux = vw;
      ws.sym_vals[s].w0 = off; ws.sym_vals[s].w1 = nl;
    }
  }
  u64 pos = 16ULL;
  for (u32 i = 0u; i < nv; i = i + 1u) {
    if (pos + 16ULL > tot) { return false; }
    u32 sid = drv_rd32(mdl, pos); u32 vw = drv_rd32(mdl, pos + 4ULL);
    u32 nl = drv_rd32(mdl, pos + 8ULL); pos = pos + 16ULL;
    if (vw == 0u || nl != ((vw + 63u) >> 6) || pos + static_cast<u64>(nl) * 8ULL > tot) {
      return false;
    }
    if (sid < ws.pv.n_syms) {
      u32 rsid = pv_sym_rsid(ws.pv, sid); u32 sk = pv_sort_kind(ws.pv, rsid);
      if (sk == 0u && vw == 1u) {
        ws.sym_vals[sid].kind = DVAL_BOOL;
        ws.sym_vals[sid].aux = static_cast<u32>(drv_rd64(mdl, pos) & 1ULL);
      } else if (sk == 3u && pv_sort_a(ws.pv, rsid) == vw) {
        u32 off = drv_bv_alloc(ws, nl);
        if (ws.oom != 0u) { return false; }
        for (u32 l = 0u; l < nl; l = l + 1u) {
          ws.bv_pool[off + l] = drv_rd64(mdl, pos + static_cast<u64>(l) * 8ULL);
        }
        u32 rem = vw & 63u;
        if (rem != 0u) { ws.bv_pool[off + nl - 1u] &= (1ULL << rem) - 1ULL; }
        ws.sym_vals[sid].kind = DVAL_BV; ws.sym_vals[sid].aux = vw;
        ws.sym_vals[sid].w0 = off; ws.sym_vals[sid].w1 = nl;
      } else { return false; }
    }
    pos = pos + static_cast<u64>(nl) * 8ULL;
  }
  return pos == static_cast<u64>(tot);
}

bool drv_load_lrmd(DrvEvalWs &ws, const u8 *mdl, u64 mlen) {
  if (mlen < 16ULL || drv_rd32(mdl, 0ULL) != LRMD_MAGIC_U32 || drv_rd32(mdl, 4ULL) != 1u) {
    return false;
  }
  u32 n_ent = drv_rd32(mdl, 8ULL); u32 tot = drv_rd32(mdl, 12ULL);
  if (tot > mlen || tot < 16u) { return false; }
  u64 pos = 16ULL;
  for (u32 i = 0u; i < n_ent; i = i + 1u) {
    if (pos + 16ULL > tot) { return false; }
    u32 sid = drv_rd32(mdl, pos); u32 sk = drv_rd32(mdl, pos + 4ULL);
    u32 w2 = drv_rd32(mdl, pos + 8ULL); u32 w3 = drv_rd32(mdl, pos + 12ULL);
    pos = pos + 16ULL;
    if (sid >= ws.pv.n_syms) { return false; }
    u32 rsk = pv_sort_kind(ws.pv, pv_sym_rsid(ws.pv, sid));
    if (sk == 0u) {
      if (rsk != 0u) { return false; }
      ws.sym_vals[sid].kind = DVAL_BOOL; ws.sym_vals[sid].aux = (w2 != 0u) ? 1u : 0u;
    } else if (sk == 1u || sk == 2u) {
      if ((sk == 1u && rsk != 1u) || (sk == 2u && rsk != 2u)) { return false; }
      u64 neg = ((w2 & 0x80000000u) != 0u) ? 1ULL : 0ULL;
      u32 n_num = w2 & 0x7FFFFFFFu; u32 n_den = w3;
      if (n_den == 0u || n_num > ws.cap_limb_scr || n_den > ws.cap_limb_scr ||
          pos + static_cast<u64>(n_num + n_den) * 8ULL > tot) { return false; }
      for (u32 k = 0u; k < n_num; k = k + 1u) {
        ws.limb_scr[k] = drv_rd64(mdl, pos + static_cast<u64>(k) * 8ULL);
      }
      pos = pos + static_cast<u64>(n_num) * 8ULL;
      u64 h_num = (n_num == 0u) ? BI_ZERO : bi_pack_limbs(&ws.bi_pool, neg, ws.limb_scr, n_num);
      for (u32 k = 0u; k < n_den; k = k + 1u) {
        ws.limb_scr[k] = drv_rd64(mdl, pos + static_cast<u64>(k) * 8ULL);
      }
      pos = pos + static_cast<u64>(n_den) * 8ULL;
      u64 h_den = bi_pack_limbs(&ws.bi_pool, 0ULL, ws.limb_scr, n_den);
      if (h_num == BI_OOM || h_den == BI_OOM || h_den == BI_ZERO) { return false; }
      if (br_normalize(&ws.bi_pool, &ws.br0, h_num, h_den) == 0ULL) { return false; }
      if (sk == 1u && ws.br0.den != BI_ONE) { return false; }
      ws.sym_vals[sid].kind = DVAL_RAT;
      ws.sym_vals[sid].w0 = ws.br0.num; ws.sym_vals[sid].w1 = ws.br0.den;
    } else { return false; }
  }
  return pos <= static_cast<u64>(tot);
}

} // namespace sundance::drv
"

/-! ## 3. `"UFMD"` / `"DTMD"` Loader, Congruence Consistency & Occurs-Check Validator -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_ufdt_loader "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

u32 drv_find_dt_cls(DrvEvalWs const &ws, u32 eid) {
  for (u32 i = 0u; i < ws.n_dt_cls; i = i + 1u) {
    if (ws.dt_eid[i] == eid) { return i; }
  }
  return DRV_NONE_ID;
}

u32 drv_alloc_arr(DrvEvalWs &ws, u32 base_arr, u32 def_val, u32 arr_sid, u32 np) {
  if (ws.oom != 0u || ws.n_arrs >= ws.cap_arrs || np > ws.cap_arr_pairs - ws.n_arr_pairs) {
    ws.oom = 1u; return 0u;
  }
  u32 ai = ws.n_arrs; u32 po = ws.n_arr_pairs;
  ws.arr_base[ai] = base_arr; ws.arr_def[ai] = def_val;
  ws.arr_poff[ai] = po; ws.arr_plen[ai] = np; ws.arr_sid[ai] = arr_sid;
  ws.n_arrs = ai + 1u; ws.n_arr_pairs = po + np;
  return ai;
}

u32 drv_intern_ctor_val(DrvEvalWs &ws, u32 csym, const u32 *args, u32 ar) {
  for (u32 i = 0u; i < ws.n_dt_cls; i = i + 1u) {
    if (ws.dt_csym[i] != csym || ws.dt_ar[i] != ar) { continue; }
    bool eq = true; u32 ao = ws.dt_aoff[i];
    for (u32 j = 0u; j < ar; j = j + 1u) {
      if (ws.dt_args[ao + j] != args[j]) { eq = false; break; }
    }
    if (eq) { return ws.dt_eid[i]; }
  }
  if (ws.n_dt_cls >= ws.cap_dt_cls || ws.n_dt_args + ar > ws.cap_dt_args) {
    ws.oom = 1u; return DRV_NONE_ID;
  }
  u32 eid = ws.next_fresh_eid; ws.next_fresh_eid = eid + 1u;
  u32 ci = ws.n_dt_cls; u32 ao = ws.n_dt_args;
  ws.dt_eid[ci] = eid; ws.dt_sid[ci] = pv_sym_rsid(ws.pv, csym);
  ws.dt_csym[ci] = csym; ws.dt_ar[ci] = ar; ws.dt_aoff[ci] = ao;
  for (u32 j = 0u; j < ar; j = j + 1u) { ws.dt_args[ao + j] = args[j]; }
  ws.n_dt_cls = ci + 1u; ws.n_dt_args = ao + ar;
  return eid;
}

static bool drv_check_dt_wf(DrvEvalWs &ws) {
  for (u32 i = 0u; i < ws.n_dt_cls; i = i + 1u) {
    for (u32 j = i + 1u; j < ws.n_dt_cls; j = j + 1u) {
      if (ws.dt_eid[i] == ws.dt_eid[j]) { return false; }
      if (ws.dt_csym[i] != DRV_NONE_ID && ws.dt_csym[i] == ws.dt_csym[j] &&
          ws.dt_ar[i] == ws.dt_ar[j]) {
        bool same_args = true;
        for (u32 k = 0u; k < ws.dt_ar[i]; k = k + 1u) {
          if (ws.dt_args[ws.dt_aoff[i] + k] != ws.dt_args[ws.dt_aoff[j] + k]) {
            same_args = false; break;
          }
        }
        if (same_args) { return false; }
      }
    }
  }
  for (u32 i = 0u; i < ws.n_dt_cls; i = i + 1u) { ws.dfs_col[i] = 0u; }
  for (u32 root = 0u; root < ws.n_dt_cls; root = root + 1u) {
    if (ws.dfs_col[root] != 0u || ws.dt_csym[root] == DRV_NONE_ID) { continue; }
    u32 sp = 1u; ws.dfs_stk[0] = root << 1;
    while (sp > 0u) {
      u32 top = ws.dfs_stk[sp - 1u]; u32 u = top >> 1;
      if ((top & 1u) != 0u) { ws.dfs_col[u] = 2u; sp = sp - 1u; continue; }
      if (ws.dfs_col[u] == 2u) { sp = sp - 1u; continue; }
      ws.dfs_col[u] = 1u; ws.dfs_stk[sp - 1u] = (u << 1) | 1u;
      if (ws.dt_csym[u] == DRV_NONE_ID) { continue; }
      for (u32 k = 0u; k < ws.dt_ar[u]; k = k + 1u) {
        u32 ceid = ws.dt_args[ws.dt_aoff[u] + k];
        u32 ci = drv_find_dt_cls(ws, ceid);
        if (ci == DRV_NONE_ID) { continue; }
        if (ws.dfs_col[ci] == 1u) { return false; }
        if (ws.dfs_col[ci] == 0u) {
          if (sp >= ws.cap_dt_cls) { return false; }
          ws.dfs_stk[sp] = ci << 1; sp = sp + 1u;
        }
      }
    }
  }
  return true;
}

static bool drv_load_uf_sym_entries(DrvEvalWs &ws, const u8 *mdl, u64 tot, u64 pos, u32 n_ent) {
  for (u32 i = 0u; i < n_ent; i = i + 1u) {
    if (pos + 16ULL > tot) { return false; }
    u32 sid = drv_rd32(mdl, pos); u32 kind = drv_rd32(mdl, pos + 4ULL);
    u32 w2 = drv_rd32(mdl, pos + 8ULL); u32 w3 = drv_rd32(mdl, pos + 12ULL);
    pos = pos + 16ULL;
    if (kind == 4u) {
      if (sid >= ws.pv.n_nodes) { return false; }
      ws.node_dom_eid[sid] = w2; continue;
    }
    if (kind == 5u) {
      u64 neg = ((w2 & 0x80000000u) != 0u) ? 1ULL : 0ULL;
      u32 nnm = w2 & 0x7FFFFFFFu; u32 ndn = w3;
      if (ndn == 0u || nnm > ws.cap_limb_scr || ndn > ws.cap_limb_scr ||
          ws.n_dom_rats >= ws.cap_dom_rats ||
          pos + static_cast<u64>(nnm + ndn) * 8ULL > tot) { return false; }
      for (u32 k = 0u; k < nnm; k = k + 1u) {
        ws.limb_scr[k] = drv_rd64(mdl, pos + static_cast<u64>(k) * 8ULL);
      }
      pos = pos + static_cast<u64>(nnm) * 8ULL;
      u64 hn = (nnm == 0u) ? BI_ZERO : bi_pack_limbs(&ws.bi_pool, neg, ws.limb_scr, nnm);
      for (u32 k = 0u; k < ndn; k = k + 1u) {
        ws.limb_scr[k] = drv_rd64(mdl, pos + static_cast<u64>(k) * 8ULL);
      }
      pos = pos + static_cast<u64>(ndn) * 8ULL;
      u64 hd = bi_pack_limbs(&ws.bi_pool, 0ULL, ws.limb_scr, ndn);
      if (hn == BI_OOM || hd == BI_OOM || hd == BI_ZERO ||
          br_normalize(&ws.bi_pool, &ws.br0, hn, hd) == 0ULL) { return false; }
      for (u32 k = 0u; k < ws.n_dom_rats; k = k + 1u) {
        ws.br1.num = ws.dom_rat_num[k]; ws.br1.den = ws.dom_rat_den[k];
        if (ws.dom_rat_eid[k] == sid || br_cmp(&ws.bi_pool, &ws.br0, &ws.br1) == 0) {
          return false;
        }
      }
      u32 idx = ws.n_dom_rats; ws.n_dom_rats = idx + 1u; ws.dom_rat_eid[idx] = sid;
      ws.dom_rat_num[idx] = ws.br0.num; ws.dom_rat_den[idx] = ws.br0.den;
      if (sid >= ws.next_fresh_eid && sid < 0x60000000u) { ws.next_fresh_eid = sid + 1u; }
      continue;
    }
    if (sid >= ws.pv.n_syms) { return false; }
    u32 rsk = pv_sort_kind(ws.pv, pv_sym_rsid(ws.pv, sid));
    if (kind == 0u) {
      if (rsk != 0u) { return false; }
      ws.sym_vals[sid].kind = DVAL_BOOL; ws.sym_vals[sid].aux = (w2 != 0u) ? 1u : 0u;
    } else if (kind == 1u) {
      ws.sym_vals[sid].kind = DVAL_DOM; ws.sym_vals[sid].aux = w2;
    } else if (kind == 2u) {
      u32 ar = w2 & 0xFFFFu; u32 nrows = w2 >> 16;
      u64 rwords = static_cast<u64>(nrows) * static_cast<u64>(ar + 1u);
      u64 abytes = drv_align8(rwords * 4ULL);
      if (ar == 0u || pos + abytes > tot || ws.n_fun_words + rwords > ws.cap_fun_words) {
        return false;
      }
      u32 foff = ws.n_fun_words;
      for (u64 w = 0ULL; w < rwords; w = w + 1ULL) {
        ws.fun_words[foff + static_cast<u32>(w)] = drv_rd32(mdl, pos + w * 4ULL);
      }
      for (u32 r1 = 0u; r1 < nrows; r1 = r1 + 1u) {
        const u32 *row1 = ws.fun_words + foff + r1 * (ar + 1u);
        if (rsk == 0u && row1[ar] > 1u) { return false; }
        for (u32 r2 = r1 + 1u; r2 < nrows; r2 = r2 + 1u) {
          const u32 *row2 = ws.fun_words + foff + r2 * (ar + 1u);
          bool same = true;
          for (u32 c = 0u; c < ar; c = c + 1u) {
            if (row1[c] != row2[c]) { same = false; break; }
          }
          if (same && row1[ar] != row2[ar]) { return false; }
        }
      }
      ws.fun_arity[sid] = ar; ws.fun_nrows[sid] = nrows; ws.fun_off[sid] = foff;
      ws.n_fun_words = foff + static_cast<u32>(rwords);
      pos = pos + abytes;
    } else if (kind == 3u) {
      if (rsk != 4u || pos + static_cast<u64>(w2) * 8ULL > tot) { return false; }
      u32 ai = drv_alloc_arr(ws, DRV_NONE_ID, w3, pv_sym_rsid(ws.pv, sid), w2);
      if (ws.oom != 0u) { return false; }
      u32 po = ws.arr_poff[ai];
      for (u32 k = 0u; k < w2; k = k + 1u) {
        u32 iv = drv_rd32(mdl, pos + static_cast<u64>(k) * 8ULL);
        u32 ev = drv_rd32(mdl, pos + static_cast<u64>(k) * 8ULL + 4ULL);
        for (u32 p2 = 0u; p2 < k; p2 = p2 + 1u) {
          if (ws.arr_pairs[(po + p2) * 2u] == iv &&
              ws.arr_pairs[(po + p2) * 2u + 1u] != ev) { return false; }
        }
        ws.arr_pairs[(po + k) * 2u] = iv;
        ws.arr_pairs[(po + k) * 2u + 1u] = ev;
      }
      pos = pos + static_cast<u64>(w2) * 8ULL;
      ws.sym_vals[sid].kind = DVAL_ARR; ws.sym_vals[sid].aux = ai;
    } else { return false; }
  }
  return pos <= tot;
}

bool drv_load_ufmd_or_dtmd(DrvEvalWs &ws, const u8 *mdl, u64 mlen) {
  if (mlen < 16ULL || drv_rd32(mdl, 4ULL) != 1u) { return false; }
  u32 magic = drv_rd32(mdl, 0ULL);
  u32 n_ent = drv_rd32(mdl, 8ULL); u32 tot = drv_rd32(mdl, 12ULL);
  if (tot > mlen || (magic != UFMD_MAGIC_U32 && magic != DTMD_MAGIC_U32)) { return false; }
  ws.mdl_magic = magic;
  u64 pos = 16ULL;
  if (magic == DTMD_MAGIC_U32) {
    if (tot < 24u) { return false; }
    u32 n_cls = drv_rd32(mdl, 16ULL); pos = 24ULL;
    if (n_cls > ws.cap_dt_cls) { return false; }
    for (u32 i = 0u; i < n_cls; i = i + 1u) {
      if (pos + 16ULL > tot) { return false; }
      u32 eid = drv_rd32(mdl, pos); u32 dsid = drv_rd32(mdl, pos + 4ULL);
      u32 csym = drv_rd32(mdl, pos + 8ULL);
      u32 car = drv_rd32(mdl, pos + 12ULL); pos = pos + 16ULL;
      if (pos + static_cast<u64>(car) * 4ULL > tot || ws.n_dt_args + car > ws.cap_dt_args) {
        return false;
      }
      u32 ao = ws.n_dt_args;
      for (u32 j = 0u; j < car; j = j + 1u) {
        ws.dt_args[ao + j] = drv_rd32(mdl, pos + static_cast<u64>(j) * 4ULL);
      }
      pos = pos + static_cast<u64>(car) * 4ULL;
      ws.dt_eid[i] = eid; ws.dt_sid[i] = dsid;
      ws.dt_csym[i] = csym; ws.dt_ar[i] = car; ws.dt_aoff[i] = ao;
      ws.n_dt_args = ao + car;
      if (eid >= ws.next_fresh_eid) { ws.next_fresh_eid = eid + 1u; }
    }
    ws.n_dt_cls = n_cls;
    if (!drv_check_dt_wf(ws)) { return false; }
    pos = drv_align8(pos);
  }
  if (!drv_load_uf_sym_entries(ws, mdl, static_cast<u64>(tot), pos, n_ent)) { return false; }
  for (u32 s = 0u; s < ws.pv.n_syms; s = s + 1u) {
    u32 ka = pv_sym_ka(ws.pv, s);
    if ((ka & 0xFFu) == 2u && (ka >> 8) == 0u) {
      u32 eid = drv_intern_ctor_val(ws, s, nullptr, 0u);
      if (ws.oom != 0u) { return false; }
      ws.sym_vals[s].kind = DVAL_DOM; ws.sym_vals[s].aux = eid;
    }
  }
  return true;
}

} // namespace sundance::drv
"

/-! ## 4. Independent 47-Op Arbitrary-Width `BitVec` Evaluator (`drv_bv_ops`, `drv_bv_preds`) -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_bv_ops "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

u32 drv_bv_alloc(DrvEvalWs &ws, u32 n_limbs);

static inline u32 bv_get_bit(const u64 *p, u32 w, u32 b) {
  return (b < w) ? static_cast<u32>((p[b >> 6] >> (b & 63u)) & 1ULL) : 0u;
}
static inline void bv_set_bit(u64 *p, u32 b, u32 v) {
  u64 m = 1ULL << (b & 63u);
  if (v != 0u) { p[b >> 6] |= m; } else { p[b >> 6] &= ~m; }
}
static inline void bv_mask_top(u64 *p, u32 w, u32 nl) {
  u32 r = w & 63u;
  if (nl > 0u && r != 0u) { p[nl - 1u] &= (1ULL << r) - 1ULL; }
}
static inline bool bv_is_zero(const u64 *p, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { if (p[i] != 0ULL) { return false; } }
  return true;
}
i32 bv_ucmp_words(const u64 *a, const u64 *b, u32 nl) {
  u32 i = nl;
  while (i > 0u) {
    i = i - 1u;
    if (a[i] < b[i]) { return -1; }
    if (a[i] > b[i]) { return 1; }
  }
  return 0;
}
u32 bv_add_words(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl) {
  u64 c = 0ULL;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    u64 s1 = a[i] + b[i]; u64 c1 = (s1 < a[i]) ? 1ULL : 0ULL;
    u64 s2 = s1 + c;      u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
    dst[i] = s2; c = c1 | c2;
  }
  u32 r = w & 63u;
  u32 cout = (r == 0u) ? static_cast<u32>(c) : static_cast<u32>((dst[nl - 1u] >> r) & 1ULL);
  bv_mask_top(dst, w, nl);
  return cout;
}
static inline void bv_neg_into(u64 *dst, const u64 *a, u32 w, u32 nl) {
  u64 c = 1ULL;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    u64 inv = ~a[i]; u64 s = inv + c; c = (s < inv) ? 1ULL : 0ULL; dst[i] = s;
  }
  bv_mask_top(dst, w, nl);
}
void bv_sub_words(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl) {
  u64 c = 1ULL;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    u64 inv = ~b[i];
    u64 s1 = a[i] + inv; u64 c1 = (s1 < a[i]) ? 1ULL : 0ULL;
    u64 s2 = s1 + c;     u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
    dst[i] = s2; c = c1 | c2;
  }
  bv_mask_top(dst, w, nl);
}
void bv_mul_words(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { dst[i] = 0ULL; }
  for (u32 bit = 0u; bit < w; bit = bit + 1u) {
    if (bv_get_bit(b, w, bit) == 0u) { continue; }
    u64 c = 0ULL; u32 ws = bit >> 6; u32 bs = bit & 63u;
    for (u32 i = 0u; i + ws < nl; i = i + 1u) {
      u64 sh = (bs == 0u) ? a[i] : ((a[i] << bs) | ((i > 0u) ? (a[i - 1u] >> (64u - bs)) : 0ULL));
      u64 cur = dst[i + ws];
      u64 s1 = cur + sh; u64 c1 = (s1 < cur) ? 1ULL : 0ULL;
      u64 s2 = s1 + c;   u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
      dst[i + ws] = s2; c = c1 | c2;
    }
  }
  bv_mask_top(dst, w, nl);
}
static void bv_udivrem_into(u64 *q, u64 *r, const u64 *a, const u64 *b, u32 w, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { q[i] = 0ULL; r[i] = 0ULL; }
  if (bv_is_zero(b, nl)) {
    for (u32 i = 0u; i < nl; i = i + 1u) { q[i] = ~0ULL; r[i] = a[i]; }
    bv_mask_top(q, w, nl); return;
  }
  u32 bit = w;
  while (bit > 0u) {
    bit = bit - 1u;
    for (u32 i = nl; i > 0u; i = i - 1u) {
      u32 idx = i - 1u;
      r[idx] = (r[idx] << 1) | ((idx > 0u) ? (r[idx - 1u] >> 63) : 0ULL);
    }
    r[0] |= static_cast<u64>(bv_get_bit(a, w, bit));
    bv_mask_top(r, w, nl);
    if (bv_ucmp_words(r, b, nl) >= 0) {
      bv_sub_words(r, r, b, w, nl);
      bv_set_bit(q, bit, 1u);
    }
  }
}

static u64 read_int_u64_node(DrvProbView const &pv, u32 tid) {
  u32 oa = pv_node_oa(pv, tid);
  if ((oa & 0xFFFFu) == 0x0004u && (oa >> 16) == 4u) {
    u32 nl = pv_node_a1(pv, tid);
    if (nl == 0u) { return 0ULL; }
    if (nl == 1u) { return pv_lit(pv, pv_node_a0(pv, tid)); }
  }
  if ((oa & 0xFFFFu) == 0x006Eu && (oa >> 16) == 1u) {
    u32 ch = pv_node_a0(pv, tid);
    if (pv_sort_kind(pv, pv_node_sid(pv, ch)) == 3u) {
      return static_cast<u64>(pv_sort_a(pv, pv_node_sid(pv, ch)));
    }
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

static u32 mod_int_lit_w(DrvProbView const &pv, u32 tid, u32 mod_w) {
  u64 rem = 0ULL; u64 mw = static_cast<u64>(mod_w); u64 two32 = 0x100000000ULL % mw;
  u32 a0 = pv_node_a0(pv, tid); u32 k = pv_node_a1(pv, tid);
  while (k > 0u) {
    k = k - 1u; u64 limb = pv_lit(pv, a0 + k);
    rem = ((rem * two32) + ((limb >> 32) % mw)) % mw;
    rem = ((rem * two32) + ((limb & 0xFFFFFFFFULL) % mw)) % mw;
  }
  return static_cast<u32>(rem);
}

void drv_eval_bv_node(DrvEvalWs &ws, u32 tid, u32 op, u32 w) {
  u32 nl = (w + 63u) >> 6; u32 nc = pv_nch(ws.pv, tid);
  if (op == 0x0006u && (pv_node_oa(ws.pv, tid) >> 16) == 4u) {
    u32 off = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    u32 a0 = pv_node_a0(ws.pv, tid); u32 kl = pv_node_a1(ws.pv, tid);
    for (u32 i = 0u; i < nl && i < kl; i = i + 1u) { ws.bv_pool[off + i] = pv_lit(ws.pv, a0 + i); }
    bv_mask_top(ws.bv_pool + off, w, nl);
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = off; ws.vals[tid].w1 = nl; return;
  }
  if ((op == 0x0040u || op == 0x0041u) && nc == 1u) {
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (v0.kind != DVAL_BV || v0.aux != w) { return; }
    u32 off = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    if (op == 0x0040u) {
      for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[off + i] = ~ws.bv_pool[v0.w0 + i]; }
      bv_mask_top(ws.bv_pool + off, w, nl);
    } else { bv_neg_into(ws.bv_pool + off, ws.bv_pool + v0.w0, w, nl); }
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = off; ws.vals[tid].w1 = nl; return;
  }
  if ((op == 0x0043u || op == 0x0044u || op == 0x0045u || op == 0x0049u || op == 0x004Bu) &&
      nc >= 1u) {
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (v0.kind != DVAL_BV || v0.aux != w) { return; }
    u32 acc = drv_bv_alloc(ws, nl); u32 tmp = drv_bv_alloc(ws, nl);
    if (ws.oom != 0u) { return; }
    for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[acc + i] = ws.bv_pool[v0.w0 + i]; }
    for (u32 k = 1u; k < nc; k = k + 1u) {
      DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
      if (vk.kind != DVAL_BV || vk.aux != w) { return; }
      if (op == 0x0043u) {
        for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[acc + i] &= ws.bv_pool[vk.w0 + i]; }
      } else if (op == 0x0044u) {
        for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[acc + i] |= ws.bv_pool[vk.w0 + i]; }
      } else if (op == 0x0045u) {
        for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[acc + i] ^= ws.bv_pool[vk.w0 + i]; }
      } else if (op == 0x0049u) {
        bv_add_words(ws.bv_pool + tmp, ws.bv_pool + acc, ws.bv_pool + vk.w0, w, nl);
        for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[acc + i] = ws.bv_pool[tmp + i]; }
      } else {
        bv_mul_words(ws.bv_pool + tmp, ws.bv_pool + acc, ws.bv_pool + vk.w0, w, nl);
        for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[acc + i] = ws.bv_pool[tmp + i]; }
      }
    }
    bv_mask_top(ws.bv_pool + acc, w, nl);
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = acc; ws.vals[tid].w1 = nl; return;
  }
  if (op >= 0x0046u && op <= 0x0054u && nc == 2u) {
    DrvVal const &a = ws.vals[pv_ch(ws.pv, tid, 0u)];
    DrvVal const &b = ws.vals[pv_ch(ws.pv, tid, 1u)];
    if (a.kind != DVAL_BV || b.kind != DVAL_BV || a.aux != b.aux) { return; }
    if (op == 0x0054u && w == 1u) {
      u32 off = drv_bv_alloc(ws, 1u); if (ws.oom != 0u) { return; }
      ws.bv_pool[off] = (bv_ucmp_words(ws.bv_pool + a.w0, ws.bv_pool + b.w0,
                                       static_cast<u32>(a.w1)) == 0) ? 1ULL : 0ULL;
      ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = 1u;
      ws.vals[tid].w0 = off; ws.vals[tid].w1 = 1u; return;
    }
    if (a.aux != w) { return; }
    u32 out = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    const u64 *pa = ws.bv_pool + a.w0; const u64 *pb = ws.bv_pool + b.w0;
    if (op == 0x0046u || op == 0x0047u || op == 0x0048u) {
      for (u32 i = 0u; i < nl; i = i + 1u) {
        u64 g = (op == 0x0046u) ? (pa[i] & pb[i])
                                : ((op == 0x0047u) ? (pa[i] | pb[i]) : (pa[i] ^ pb[i]));
        ws.bv_pool[out + i] = ~g;
      }
      bv_mask_top(ws.bv_pool + out, w, nl);
    } else if (op == 0x004Au) {
      bv_sub_words(ws.bv_pool + out, pa, pb, w, nl);
    } else if (op >= 0x004Cu && op <= 0x0050u) {
      u32 qo = drv_bv_alloc(ws, nl); u32 ro = drv_bv_alloc(ws, nl);
      u32 ax = drv_bv_alloc(ws, nl); u32 bx = drv_bv_alloc(ws, nl);
      if (ws.oom != 0u) { return; }
      if (op == 0x004Cu || op == 0x004Du) {
        bv_udivrem_into(ws.bv_pool + qo, ws.bv_pool + ro, pa, pb, w, nl);
        out = (op == 0x004Cu) ? qo : ro;
      } else {
        u32 sa = bv_get_bit(pa, w, w - 1u); u32 sb = bv_get_bit(pb, w, w - 1u);
        for (u32 i = 0u; i < nl; i = i + 1u) {
          ws.bv_pool[ax + i] = pa[i]; ws.bv_pool[bx + i] = pb[i];
        }
        if (sa != 0u) { bv_neg_into(ws.bv_pool + ax, pa, w, nl); }
        if (sb != 0u) { bv_neg_into(ws.bv_pool + bx, pb, w, nl); }
        bv_udivrem_into(ws.bv_pool + qo, ws.bv_pool + ro, ws.bv_pool + ax, ws.bv_pool + bx, w, nl);
        if (op == 0x004Eu) {
          if (bv_is_zero(pb, nl)) {
            if (sa != 0u) {
              for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = 0ULL; }
              ws.bv_pool[out] = 1ULL;
            } else {
              for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = ws.bv_pool[qo + i]; }
            }
          } else if (sa != sb) {
            bv_neg_into(ws.bv_pool + out, ws.bv_pool + qo, w, nl);
          } else {
            for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = ws.bv_pool[qo + i]; }
          }
        } else if (op == 0x004Fu) {
          if (sa != 0u) {
            bv_neg_into(ws.bv_pool + out, ws.bv_pool + ro, w, nl);
          } else {
            for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = ws.bv_pool[ro + i]; }
          }
        } else {
          if (bv_is_zero(pb, nl)) {
            for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = pa[i]; }
          } else if (bv_is_zero(ws.bv_pool + ro, nl)) {
            for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = 0ULL; }
          } else if (sa == 0u && sb == 0u) {
            for (u32 i = 0u; i < nl; i = i + 1u) { ws.bv_pool[out + i] = ws.bv_pool[ro + i]; }
          } else if (sa != 0u && sb == 0u) {
            bv_sub_words(ws.bv_pool + out, pb, ws.bv_pool + ro, w, nl);
          } else if (sa == 0u && sb != 0u) {
            bv_add_words(ws.bv_pool + out, ws.bv_pool + ro, pb, w, nl);
          } else { bv_neg_into(ws.bv_pool + out, ws.bv_pool + ro, w, nl); }
        }
      }
    } else {
      bool big_sh = (pb[0] >= static_cast<u64>(w));
      for (u32 i = 1u; i < nl; i = i + 1u) { if (pb[i] != 0ULL) { big_sh = true; } }
      u32 sh = big_sh ? w : static_cast<u32>(pb[0]);
      u32 sbit = bv_get_bit(pa, w, w - 1u);
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        u32 bitv = 0u;
        if (op == 0x0051u) { bitv = (b2 >= sh) ? bv_get_bit(pa, w, b2 - sh) : 0u; }
        else if (op == 0x0052u) { bitv = (b2 + sh < w) ? bv_get_bit(pa, w, b2 + sh) : 0u; }
        else { bitv = (b2 + sh < w) ? bv_get_bit(pa, w, b2 + sh) : sbit; }
        bv_set_bit(ws.bv_pool + out, b2, bitv);
      }
    }
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = out; ws.vals[tid].w1 = nl; return;
  }
  if (op == 0x0055u && nc >= 2u) {
    u32 out = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    u32 cur_hi = w;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
      if (vk.kind != DVAL_BV || vk.aux > cur_hi) { return; }
      cur_hi = cur_hi - vk.aux;
      for (u32 b2 = 0u; b2 < vk.aux; b2 = b2 + 1u) {
        bv_set_bit(ws.bv_pool + out, cur_hi + b2, bv_get_bit(ws.bv_pool + vk.w0, vk.aux, b2));
      }
    }
    if (cur_hi != 0u) { return; }
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = out; ws.vals[tid].w1 = nl; return;
  }
  if (op == 0x0056u && nc == 3u) {
    u64 hi = read_int_u64_node(ws.pv, pv_ch(ws.pv, tid, 0u));
    u64 lo = read_int_u64_node(ws.pv, pv_ch(ws.pv, tid, 1u));
    DrvVal const &vx = ws.vals[pv_ch(ws.pv, tid, 2u)];
    if (hi == 0xFFFFFFFFFFFFFFFFULL || lo == 0xFFFFFFFFFFFFFFFFULL ||
        vx.kind != DVAL_BV || lo > hi || hi >= vx.aux || (hi - lo + 1ULL) != w) { return; }
    u32 out = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
      bv_set_bit(ws.bv_pool + out, b2, bv_get_bit(ws.bv_pool + vx.w0, vx.aux,
                                                  static_cast<u32>(lo) + b2));
    }
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = out; ws.vals[tid].w1 = nl; return;
  }
  if ((op >= 0x0057u && op <= 0x005Bu) && nc == 2u) {
    u32 k_tid = pv_ch(ws.pv, tid, 0u); DrvVal const &vx = ws.vals[pv_ch(ws.pv, tid, 1u)];
    if (vx.kind != DVAL_BV) { return; }
    u32 out = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    if (op == 0x0057u || op == 0x0058u) {
      u64 k64 = read_int_u64_node(ws.pv, k_tid);
      if (k64 == 0xFFFFFFFFFFFFFFFFULL || vx.aux + k64 != w) { return; }
      u32 sbit = (op == 0x0058u) ? bv_get_bit(ws.bv_pool + vx.w0, vx.aux, vx.aux - 1u) : 0u;
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        bv_set_bit(ws.bv_pool + out, b2,
                   (b2 < vx.aux) ? bv_get_bit(ws.bv_pool + vx.w0, vx.aux, b2) : sbit);
      }
    } else if (op == 0x0059u) {
      u64 k64 = read_int_u64_node(ws.pv, k_tid);
      if (k64 == 0xFFFFFFFFFFFFFFFFULL || vx.aux * k64 != w) { return; }
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        bv_set_bit(ws.bv_pool + out, b2, bv_get_bit(ws.bv_pool + vx.w0, vx.aux, b2 % vx.aux));
      }
    } else {
      if (vx.aux != w || (pv_node_oa(ws.pv, k_tid) & 0xFFFFu) != 0x0004u) { return; }
      u32 rem = mod_int_lit_w(ws.pv, k_tid, w);
      u32 lrot = (op == 0x005Au) ? rem : ((w - rem) % w);
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        bv_set_bit(ws.bv_pool + out, (b2 + lrot) % w, bv_get_bit(ws.bv_pool + vx.w0, w, b2));
      }
    }
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w;
    ws.vals[tid].w0 = out; ws.vals[tid].w1 = nl; return;
  }
}

} // namespace sundance::drv
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_bv_preds "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

u32 drv_bv_alloc(DrvEvalWs &ws, u32 n_limbs);
i32 bv_ucmp_words(const u64 *a, const u64 *b, u32 nl);
u32 bv_add_words(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl);
void bv_sub_words(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl);
void bv_mul_words(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl);

static inline u32 pred_get_bit(const u64 *p, u32 w, u32 b) {
  return (b < w) ? static_cast<u32>((p[b >> 6] >> (b & 63u)) & 1ULL) : 0u;
}
static inline void pred_set_bit(u64 *p, u32 b, u32 v) {
  u64 m = 1ULL << (b & 63u);
  if (v != 0u) { p[b >> 6] |= m; } else { p[b >> 6] &= ~m; }
}

void drv_eval_bv_pred(DrvEvalWs &ws, u32 tid, u32 op) {
  u32 nc = pv_nch(ws.pv, tid);
  if (op == 0x0042u && nc == 1u) {
    DrvVal const &a = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (a.kind != DVAL_BV) { return; }
    u32 w = a.aux; const u64 *pa = ws.bv_pool + a.w0;
    bool is_min = (pred_get_bit(pa, w, w - 1u) != 0u);
    for (u32 b2 = 0u; b2 + 1u < w && is_min; b2 = b2 + 1u) {
      if (pred_get_bit(pa, w, b2) != 0u) { is_min = false; }
    }
    ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = is_min ? 1u : 0u; return;
  }
  if (nc != 2u) { return; }
  DrvVal const &a = ws.vals[pv_ch(ws.pv, tid, 0u)];
  DrvVal const &b = ws.vals[pv_ch(ws.pv, tid, 1u)];
  if (a.kind != DVAL_BV || b.kind != DVAL_BV || a.aux != b.aux) { return; }
  u32 w = a.aux; u32 nl = static_cast<u32>(a.w1);
  const u64 *pa = ws.bv_pool + a.w0; const u64 *pb = ws.bv_pool + b.w0;
  if (op >= 0x005Cu && op <= 0x0063u) {
    u32 sa = pred_get_bit(pa, w, w - 1u); u32 sb = pred_get_bit(pb, w, w - 1u);
    i32 uc = bv_ucmp_words(pa, pb, nl);
    i32 sc = (sa != sb) ? ((sa != 0u) ? -1 : 1) : uc;
    i32 c = (op <= 0x005Fu) ? uc : sc;
    bool res = false;
    if (op == 0x005Cu || op == 0x0060u) { res = (c < 0); }
    else if (op == 0x005Du || op == 0x0061u) { res = (c <= 0); }
    else if (op == 0x005Eu || op == 0x0062u) { res = (c > 0); }
    else { res = (c >= 0); }
    ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = res ? 1u : 0u; return;
  }
  u32 t = drv_bv_alloc(ws, nl * 2u + 1u); if (ws.oom != 0u) { return; }
  bool ov = false;
  if (op == 0x0064u) { ov = (bv_add_words(ws.bv_pool + t, pa, pb, w, nl) != 0u); }
  else if (op == 0x0065u) {
    bv_add_words(ws.bv_pool + t, pa, pb, w, nl);
    u32 sa = pred_get_bit(pa, w, w - 1u); u32 sb = pred_get_bit(pb, w, w - 1u);
    ov = (sa == sb) && (pred_get_bit(ws.bv_pool + t, w, w - 1u) != sa);
  } else if (op == 0x0068u) { ov = (bv_ucmp_words(pa, pb, nl) < 0); }
  else if (op == 0x0069u) {
    bv_sub_words(ws.bv_pool + t, pa, pb, w, nl);
    u32 sa = pred_get_bit(pa, w, w - 1u); u32 sb = pred_get_bit(pb, w, w - 1u);
    ov = (sa != sb) && (pred_get_bit(ws.bv_pool + t, w, w - 1u) != sa);
  } else if (op == 0x0066u || op == 0x0067u) {
    u32 w2 = w * 2u; u32 nl2 = (w2 + 63u) >> 6;
    u32 xa = drv_bv_alloc(ws, nl2); u32 xb = drv_bv_alloc(ws, nl2); u32 pr = drv_bv_alloc(ws, nl2);
    if (ws.oom != 0u) { return; }
    u32 sa = (op == 0x0067u) ? pred_get_bit(pa, w, w - 1u) : 0u;
    u32 sb = (op == 0x0067u) ? pred_get_bit(pb, w, w - 1u) : 0u;
    for (u32 b2 = 0u; b2 < w2; b2 = b2 + 1u) {
      pred_set_bit(ws.bv_pool + xa, b2, (b2 < w) ? pred_get_bit(pa, w, b2) : sa);
      pred_set_bit(ws.bv_pool + xb, b2, (b2 < w) ? pred_get_bit(pb, w, b2) : sb);
    }
    bv_mul_words(ws.bv_pool + pr, ws.bv_pool + xa, ws.bv_pool + xb, w2, nl2);
    u32 fill = (op == 0x0067u) ? pred_get_bit(ws.bv_pool + pr, w2, w - 1u) : 0u;
    for (u32 b2 = w; b2 < w2; b2 = b2 + 1u) {
      if (pred_get_bit(ws.bv_pool + pr, w2, b2) != fill) { ov = true; break; }
    }
  } else if (op == 0x006Au) {
    bool a_min = (pred_get_bit(pa, w, w - 1u) != 0u);
    for (u32 b2 = 0u; b2 + 1u < w && a_min; b2 = b2 + 1u) {
      if (pred_get_bit(pa, w, b2) != 0u) { a_min = false; }
    }
    bool b_m1 = true;
    for (u32 b2 = 0u; b2 < w && b_m1; b2 = b2 + 1u) {
      if (pred_get_bit(pb, w, b2) == 0u) { b_m1 = false; }
    }
    ov = a_min && b_m1;
  } else { return; }
  ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = ov ? 1u : 0u;
}

} // namespace sundance::drv
"

/-! ## 5. Arithmetic (`BigRat`), Core Bool, UF/DT & Full `PROB` DAG Model Validator -/

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_arith_eval "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

u32 drv_bv_alloc(DrvEvalWs &ws, u32 n_limbs);

static inline bool drv_val_as_rat(DrvEvalWs &ws, DrvVal const &v, BigRat *out) {
  if (v.kind == DVAL_RAT) { out->num = v.w0; out->den = v.w1; return true; }
  if (v.kind == DVAL_DOM && (ws.mdl_magic == UFMD_MAGIC_U32 || ws.mdl_magic == DTMD_MAGIC_U32)) {
    for (u32 k = 0u; k < ws.n_dom_rats; k = k + 1u) {
      if (ws.dom_rat_eid[k] == v.aux) {
        out->num = ws.dom_rat_num[k]; out->den = ws.dom_rat_den[k]; return true;
      }
    }
  }
  return false;
}

static inline void set_rat_val(DrvEvalWs &ws, u32 tid, u64 num, u64 den) {
  if (num == BI_OOM || den == BI_OOM) { return; }
  if (ws.mdl_magic == UFMD_MAGIC_U32 || ws.mdl_magic == DTMD_MAGIC_U32) {
    ws.br0.num = num; ws.br0.den = den;
    u32 matched_eid = DRV_NONE_ID;
    for (u32 k = 0u; k < ws.n_dom_rats; k = k + 1u) {
      ws.br1.num = ws.dom_rat_num[k]; ws.br1.den = ws.dom_rat_den[k];
      i64 c = br_cmp(&ws.bi_pool, &ws.br0, &ws.br1);
      if (c == -2) { ws.oom = 1u; return; }
      if (c == 0) { matched_eid = ws.dom_rat_eid[k]; break; }
    }
    u32 want_eid = ws.node_dom_eid[tid];
    if (want_eid != DRV_NONE_ID) {
      if (matched_eid != DRV_NONE_ID && matched_eid != want_eid) { ws.oom = 1u; return; }
      for (u32 k = 0u; k < ws.n_dom_rats; k = k + 1u) {
        if (ws.dom_rat_eid[k] == want_eid && matched_eid != want_eid) { ws.oom = 1u; return; }
      }
      if (matched_eid == DRV_NONE_ID) {
        if (ws.n_dom_rats >= ws.cap_dom_rats) { ws.oom = 1u; return; }
        u32 idx = ws.n_dom_rats; ws.n_dom_rats = idx + 1u;
        ws.dom_rat_eid[idx] = want_eid; ws.dom_rat_num[idx] = num; ws.dom_rat_den[idx] = den;
      }
      ws.vals[tid].kind = DVAL_DOM; ws.vals[tid].aux = want_eid;
      ws.vals[tid].w0 = num; ws.vals[tid].w1 = den;
      return;
    }
    u32 use_eid = matched_eid;
    if (use_eid == DRV_NONE_ID) {
      if (ws.n_dom_rats >= ws.cap_dom_rats) { ws.oom = 1u; return; }
      use_eid = ws.next_fresh_eid; ws.next_fresh_eid = use_eid + 1u;
      u32 idx = ws.n_dom_rats; ws.n_dom_rats = idx + 1u;
      ws.dom_rat_eid[idx] = use_eid; ws.dom_rat_num[idx] = num; ws.dom_rat_den[idx] = den;
    }
    ws.vals[tid].kind = DVAL_DOM; ws.vals[tid].aux = use_eid;
    ws.vals[tid].w0 = num; ws.vals[tid].w1 = den;
    return;
  }
  ws.vals[tid].kind = DVAL_RAT; ws.vals[tid].w0 = num; ws.vals[tid].w1 = den;
}

void drv_eval_arith_node(DrvEvalWs &ws, u32 tid, u32 op, u32 ar) {
  u32 nc = pv_nch(ws.pv, tid);
  if ((op == 0x0004u || op == 0x0005u) && ar == 4u) {
    u32 a0 = pv_node_a0(ws.pv, tid); u32 kl = pv_node_a1(ws.pv, tid);
    if (kl > ws.cap_limb_scr || (op == 0x0005u && kl == 0u)) { return; }
    for (u32 i = 0u; i < kl; i = i + 1u) { ws.limb_scr[i] = pv_lit(ws.pv, a0 + i); }
    u64 h = (kl == 0u) ? BI_ZERO
                       : bi_pack_limbs(&ws.bi_pool, (op == 0x0005u) ? 1ULL : 0ULL, ws.limb_scr, kl);
    if (h == BI_OOM || (op == 0x0005u && h == BI_ZERO)) { return; }
    set_rat_val(ws, tid, h, BI_ONE); return;
  }
  if (op == 0x003Eu && ar == 4u) {
    u32 a0 = pv_node_a0(ws.pv, tid); u32 kl = pv_node_a1(ws.pv, tid);
    if (kl == 0u) { set_rat_val(ws, tid, BI_ZERO, BI_ONE); return; }
    if (kl < 3u || kl > ws.cap_limb_scr) { return; }
    u64 s0 = pv_lit(ws.pv, a0); u64 neg = s0 & 1ULL; u64 plen = s0 >> 1;
    if (plen == 0ULL || plen >= static_cast<u64>(kl) - 1ULL) { return; }
    u32 pn = static_cast<u32>(plen); u32 qn = kl - 1u - pn;
    for (u32 i = 0u; i < pn; i = i + 1u) { ws.limb_scr[i] = pv_lit(ws.pv, a0 + 1u + i); }
    u64 hp = bi_pack_limbs(&ws.bi_pool, neg, ws.limb_scr, pn);
    for (u32 i = 0u; i < qn; i = i + 1u) { ws.limb_scr[i] = pv_lit(ws.pv, a0 + 1u + pn + i); }
    u64 hq = bi_pack_limbs(&ws.bi_pool, 0ULL, ws.limb_scr, qn);
    if (hp == BI_OOM || hq == BI_OOM || hq == BI_ZERO ||
        br_normalize(&ws.bi_pool, &ws.br0, hp, hq) == 0ULL) { return; }
    set_rat_val(ws, tid, ws.br0.num, ws.br0.den); return;
  }
  if ((op == 0x006Cu || op == 0x006Du || op == 0x006Eu) && nc == 1u) {
    u32 c0 = pv_ch(ws.pv, tid, 0u);
    if (op == 0x006Eu) {
      if (pv_sort_kind(ws.pv, pv_node_sid(ws.pv, c0)) != 3u) { return; }
      u64 h = bi_from_i64(&ws.bi_pool, static_cast<i64>(pv_sort_a(ws.pv, pv_node_sid(ws.pv, c0))));
      set_rat_val(ws, tid, h, BI_ONE); return;
    }
    DrvVal const &bv = ws.vals[c0];
    if (bv.kind != DVAL_BV || bv.w1 > ws.cap_limb_scr) { return; }
    u32 w = bv.aux; u32 nl = static_cast<u32>(bv.w1);
    u32 sgn = (op == 0x006Du) ? static_cast<u32>((ws.bv_pool[bv.w0 + (w - 1u) / 64u] >>
                                                 ((w - 1u) & 63u)) & 1ULL) : 0u;
    if (sgn == 0u) {
      for (u32 i = 0u; i < nl; i = i + 1u) { ws.limb_scr[i] = ws.bv_pool[bv.w0 + i]; }
      set_rat_val(ws, tid, bi_pack_limbs(&ws.bi_pool, 0ULL, ws.limb_scr, nl), BI_ONE);
    } else {
      u64 c = 1ULL;
      for (u32 i = 0u; i < nl; i = i + 1u) {
        u64 inv = ~ws.bv_pool[bv.w0 + i]; u64 s = inv + c; c = (s < inv) ? 1ULL : 0ULL;
        ws.limb_scr[i] = s;
      }
      u32 r = w & 63u; if (r != 0u) { ws.limb_scr[nl - 1u] &= (1ULL << r) - 1ULL; }
      set_rat_val(ws, tid, bi_pack_limbs(&ws.bi_pool, 1ULL, ws.limb_scr, nl), BI_ONE);
    }
    return;
  }
  if (op == 0x006Bu && nc == 2u) {
    DrvVal const &iv = ws.vals[pv_ch(ws.pv, tid, 1u)];
    u32 w = pv_sort_a(ws.pv, pv_node_sid(ws.pv, tid)); u32 nl = (w + 63u) >> 6;
    if (iv.kind != DVAL_RAT || iv.w1 != BI_ONE || w == 0u) { return; }
    u32 out = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return; }
    u64 h = iv.w0; u64 neg = bi_is_neg(&ws.bi_pool, h);
    u64 mag = (neg != 0ULL) ? bi_neg(&ws.bi_pool, h) : h;
    if (mag == BI_OOM) { return; }
    if ((mag & 1ULL) != 0ULL) { ws.bv_pool[out] = mag >> 1; }
    else {
      u64 idx = (mag >> 1) - 1ULL;
      u64 *pl = reinterpret_cast<u64 *>(ws.bi_pool.limbs);
      u64 kl = pl[idx] >> 1;
      for (u32 i = 0u; i < nl && i < kl; i = i + 1u) { ws.bv_pool[out + i] = pl[idx + 1ULL + i]; }
    }
    if (neg != 0ULL) {
      u64 c = 1ULL;
      for (u32 i = 0u; i < nl; i = i + 1u) {
        u64 inv = ~ws.bv_pool[out + i]; u64 s = inv + c; c = (s < inv) ? 1ULL : 0ULL;
        ws.bv_pool[out + i] = s;
      }
    }
    u32 r = w & 63u; if (r != 0u) { ws.bv_pool[out + nl - 1u] &= (1ULL << r) - 1ULL; }
    ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w; ws.vals[tid].w0 = out; ws.vals[tid].w1 = nl;
    return;
  }
  if (nc == 1u) {
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (!drv_val_as_rat(ws, v0, &ws.br0)) { return; }
    u64 n0 = ws.br0.num; u64 d0 = ws.br0.den;
    if (op == 0x0030u) { set_rat_val(ws, tid, n0, d0); return; }
    if (op == 0x0020u || op == 0x0033u) {
      set_rat_val(ws, tid, bi_neg(&ws.bi_pool, n0), d0); return;
    }
    if (op == 0x0021u || op == 0x0034u) {
      u64 nn = (bi_is_neg(&ws.bi_pool, n0) != 0ULL) ? bi_neg(&ws.bi_pool, n0) : n0;
      set_rat_val(ws, tid, nn, d0); return;
    }
    if (op == 0x0031u) {
      ws.br0.num = n0; ws.br0.den = d0;
      set_rat_val(ws, tid, br_floor(&ws.bi_pool, &ws.br0), BI_ONE); return;
    }
    if (op == 0x0032u) {
      ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = (d0 == BI_ONE) ? 1u : 0u; return;
    }
    return;
  }
  if ((op == 0x0022u || op == 0x0035u || op == 0x0024u || op == 0x0037u) && nc >= 2u) {
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (!drv_val_as_rat(ws, v0, &ws.br0)) { return; }
    for (u32 k = 1u; k < nc; k = k + 1u) {
      DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
      if (!drv_val_as_rat(ws, vk, &ws.br1)) { return; }
      u64 rc = (op == 0x0022u || op == 0x0035u) ? br_add(&ws.bi_pool, &ws.br2, &ws.br0, &ws.br1)
                                                : br_mul(&ws.bi_pool, &ws.br2, &ws.br0, &ws.br1);
      if (rc == 0ULL) { return; }
      ws.br0.num = ws.br2.num; ws.br0.den = ws.br2.den;
    }
    set_rat_val(ws, tid, ws.br0.num, ws.br0.den); return;
  }
  if (nc != 2u) { return; }
  DrvVal const &a = ws.vals[pv_ch(ws.pv, tid, 0u)];
  DrvVal const &b = ws.vals[pv_ch(ws.pv, tid, 1u)];
  if (!drv_val_as_rat(ws, a, &ws.br0) || !drv_val_as_rat(ws, b, &ws.br1)) { return; }
  u64 an = ws.br0.num; u64 ad = ws.br0.den; u64 bn = ws.br1.num; u64 bd = ws.br1.den;
  if (op == 0x0023u || op == 0x0036u) {
    if (br_sub(&ws.bi_pool, &ws.br2, &ws.br0, &ws.br1) != 0ULL) {
      set_rat_val(ws, tid, ws.br2.num, ws.br2.den);
    }
  } else if (op == 0x0038u) {
    if (bn != BI_ZERO && br_div(&ws.bi_pool, &ws.br2, &ws.br0, &ws.br1) != 0ULL) {
      set_rat_val(ws, tid, ws.br2.num, ws.br2.den);
    }
  } else if (op == 0x0025u || op == 0x0026u) {
    if (ad != BI_ONE || bd != BI_ONE || bn == BI_ZERO) { return; }
    u64 b_neg = bi_is_neg(&ws.bi_pool, bn);
    u64 b_abs = (b_neg != 0ULL) ? bi_neg(&ws.bi_pool, bn) : bn;
    if (b_abs == BI_OOM || br_normalize(&ws.bi_pool, &ws.br2, an, b_abs) == 0ULL) { return; }
    u64 q_abs = br_floor(&ws.bi_pool, &ws.br2);
    u64 q = (b_neg != 0ULL && q_abs != BI_OOM) ? bi_neg(&ws.bi_pool, q_abs) : q_abs;
    if (q == BI_OOM) { return; }
    if (op == 0x0025u) {
      set_rat_val(ws, tid, q, BI_ONE);
    } else {
      u64 bq = bi_mul(&ws.bi_pool, bn, q);
      u64 r  = (bq != BI_OOM) ? bi_sub(&ws.bi_pool, an, bq) : BI_OOM;
      set_rat_val(ws, tid, r, BI_ONE);
    }
  } else if ((op >= 0x0029u && op <= 0x002Cu) || (op >= 0x003Au && op <= 0x003Du)) {
    i64 c = br_cmp(&ws.bi_pool, &ws.br0, &ws.br1);
    if (c == -2) { return; }
    bool res = false;
    if (op == 0x0029u || op == 0x003Au) { res = (c <= 0); }
    else if (op == 0x002Au || op == 0x003Bu) { res = (c < 0); }
    else if (op == 0x002Bu || op == 0x003Cu) { res = (c >= 0); }
    else { res = (c > 0); }
    ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = res ? 1u : 0u;
  }
}

} // namespace sundance::drv
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_arr_eval "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

u32 drv_alloc_arr(DrvEvalWs &ws, u32 base_arr, u32 def_val, u32 arr_sid, u32 np);

u32 drv_arr_eval_at(DrvEvalWs const &ws, u32 ai, u32 idx_raw) {
  u32 cur = ai; u32 guard = 0u;
  while (cur < ws.n_arrs && guard <= ws.n_arrs) {
    guard = guard + 1u;
    u32 po = ws.arr_poff[cur]; u32 pl = ws.arr_plen[cur];
    u32 k = pl;
    while (k > 0u) {
      k = k - 1u;
      if (ws.arr_pairs[(po + k) * 2u] == idx_raw) { return ws.arr_pairs[(po + k) * 2u + 1u]; }
    }
    if (ws.arr_base[cur] == DRV_NONE_ID) { return ws.arr_def[cur]; }
    cur = ws.arr_base[cur];
  }
  return 0u;
}

static u32 drv_arr_root_def(DrvEvalWs const &ws, u32 ai) {
  u32 cur = ai; u32 guard = 0u;
  while (cur < ws.n_arrs && guard <= ws.n_arrs) {
    guard = guard + 1u;
    if (ws.arr_base[cur] == DRV_NONE_ID) { return ws.arr_def[cur]; }
    cur = ws.arr_base[cur];
  }
  return 0u;
}

i32 drv_arr_equal(DrvEvalWs const &ws, u32 a_ai, u32 b_ai) {
  if (a_ai >= ws.n_arrs || b_ai >= ws.n_arrs || ws.arr_sid[a_ai] != ws.arr_sid[b_ai]) { return -1; }
  if (a_ai == b_ai) { return 1; }
  if (drv_arr_root_def(ws, a_ai) != drv_arr_root_def(ws, b_ai)) { return 0; }
  for (u32 side = 0u; side < 2u; side = side + 1u) {
    u32 cur = (side == 0u) ? a_ai : b_ai;
    u32 guard = 0u;
    while (cur < ws.n_arrs && guard <= ws.n_arrs) {
      guard = guard + 1u;
      u32 po = ws.arr_poff[cur]; u32 pl = ws.arr_plen[cur];
      for (u32 k = 0u; k < pl; k = k + 1u) {
        u32 idx = ws.arr_pairs[(po + k) * 2u];
        if (drv_arr_eval_at(ws, a_ai, idx) != drv_arr_eval_at(ws, b_ai, idx)) { return 0; }
      }
      if (ws.arr_base[cur] == DRV_NONE_ID) { break; }
      cur = ws.arr_base[cur];
    }
  }
  return 1;
}

void drv_eval_array_node(DrvEvalWs &ws, u32 tid, u32 op) {
  u32 sid = pv_node_sid(ws.pv, tid); u32 nc = pv_nch(ws.pv, tid);
  if (op == 0x0082u && nc == 1u) {
    if (pv_sort_kind(ws.pv, sid) != 4u) { return; }
    u32 esk = pv_sort_kind(ws.pv, pv_sort_b(ws.pv, sid));
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if ((esk == 0u) ? (v0.kind != DVAL_BOOL) : (v0.kind != DVAL_DOM)) { return; }
    u32 ai = drv_alloc_arr(ws, DRV_NONE_ID, v0.aux, sid, 0u);
    if (ws.oom == 0u) { ws.vals[tid].kind = DVAL_ARR; ws.vals[tid].aux = ai; }
    return;
  }
  if (op == 0x0081u && nc == 3u) {
    if (pv_sort_kind(ws.pv, sid) != 4u) { return; }
    u32 isk = pv_sort_kind(ws.pv, pv_sort_a(ws.pv, sid));
    u32 esk = pv_sort_kind(ws.pv, pv_sort_b(ws.pv, sid));
    DrvVal const &va = ws.vals[pv_ch(ws.pv, tid, 0u)];
    DrvVal const &vi = ws.vals[pv_ch(ws.pv, tid, 1u)];
    DrvVal const &vv = ws.vals[pv_ch(ws.pv, tid, 2u)];
    if (va.kind != DVAL_ARR || ws.arr_sid[va.aux] != sid) { return; }
    if ((isk == 0u) ? (vi.kind != DVAL_BOOL) : (vi.kind != DVAL_DOM)) { return; }
    if ((esk == 0u) ? (vv.kind != DVAL_BOOL) : (vv.kind != DVAL_DOM)) { return; }
    u32 ai = drv_alloc_arr(ws, va.aux, 0u, sid, 1u);
    if (ws.oom != 0u) { return; }
    u32 po = ws.arr_poff[ai];
    ws.arr_pairs[po * 2u] = vi.aux; ws.arr_pairs[po * 2u + 1u] = vv.aux;
    ws.vals[tid].kind = DVAL_ARR; ws.vals[tid].aux = ai;
    return;
  }
  if (op == 0x0080u && nc == 2u) {
    u32 c_arr = pv_ch(ws.pv, tid, 0u); u32 asid = pv_node_sid(ws.pv, c_arr);
    if (pv_sort_kind(ws.pv, asid) != 4u) { return; }
    u32 isk = pv_sort_kind(ws.pv, pv_sort_a(ws.pv, asid));
    u32 esk = pv_sort_kind(ws.pv, sid);
    DrvVal const &va = ws.vals[c_arr];
    DrvVal const &vi = ws.vals[pv_ch(ws.pv, tid, 1u)];
    if (va.kind != DVAL_ARR || ((isk == 0u) ? (vi.kind != DVAL_BOOL) : (vi.kind != DVAL_DOM))) {
      return;
    }
    u32 res = drv_arr_eval_at(ws, va.aux, vi.aux);
    ws.vals[tid].kind = (esk == 0u) ? DVAL_BOOL : DVAL_DOM;
    ws.vals[tid].aux = res;
  }
}

} // namespace sundance::drv
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_abvm_eval "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

u32 drv_val_to_limb_off(DrvEvalWs &ws, DrvVal const &v) {
  if (v.kind == DVAL_BV) { return static_cast<u32>(v.w0); }
  u32 o = drv_bv_alloc(ws, 1u);
  if (ws.oom == 0u) { ws.bv_pool[o] = (v.aux != 0u) ? 1ULL : 0ULL; }
  return o;
}

static void drv_copy_limbs_val(DrvEvalWs &ws, u32 tid, u32 sid, u32 src_off) {
  if (pv_sort_kind(ws.pv, sid) == 0u) {
    ws.vals[tid].kind = DVAL_BOOL;
    ws.vals[tid].aux = static_cast<u32>(ws.bv_pool[src_off] & 1ULL);
    return;
  }
  u32 w = pv_sort_a(ws.pv, sid); u32 rl = (w + 63u) >> 6;
  u32 o = drv_bv_alloc(ws, rl);
  if (ws.oom != 0u) { return; }
  for (u32 l = 0u; l < rl; l = l + 1u) { ws.bv_pool[o + l] = ws.bv_pool[src_off + l]; }
  ws.vals[tid].kind = DVAL_BV; ws.vals[tid].aux = w; ws.vals[tid].w0 = o; ws.vals[tid].w1 = rl;
}

static bool drv_abvm_check_limbs(DrvProbView const &pv, u32 sid, const u64 *p) {
  u32 sk = pv_sort_kind(pv, sid);
  if (sk == 0u) { return p[0] <= 1ULL; }
  if (sk != 3u) { return false; }
  u32 w = pv_sort_a(pv, sid); u32 nl = (w + 63u) >> 6; u32 r = w & 63u;
  return (r == 0u) || ((p[nl - 1u] >> r) == 0ULL);
}

u32 drv_abvm_mk_arr(DrvEvalWs &ws, u32 asid, u32 def_off, u32 base_mid,
                    u32 set_ioff, u32 set_voff) {
  u32 il = drv_limbs_for_sort(ws.pv, pv_sort_a(ws.pv, asid));
  u32 el = drv_limbs_for_sort(ws.pv, pv_sort_b(ws.pv, asid));
  if (ws.oom != 0u || il == 0u || el == 0u || ws.n_abv_maps >= ws.cap_abv_maps) {
    ws.oom = 1u; return DRV_NONE_ID;
  }
  u32 mid = ws.n_abv_maps; ws.n_abv_maps = mid + 1u;
  u32 use_def = (base_mid != DRV_NONE_ID) ? ws.abv_maps[base_mid].def_off : def_off;
  u32 poff = ws.n_arr_pairs; u32 np = 0u;
  if (base_mid != DRV_NONE_ID) {
    DrvAbvArrMap const &bm = ws.abv_maps[base_mid];
    for (u32 p = 0u; p < bm.n_pairs; p = p + 1u) {
      u32 bi = ws.arr_pairs[(bm.pairs_off + p) * 2u];
      u32 bv = ws.arr_pairs[(bm.pairs_off + p) * 2u + 1u];
      if (set_ioff != DRV_NONE_ID && drv_limbs_eq(ws.bv_pool + bi, ws.bv_pool + set_ioff, il)) {
        continue;
      }
      if (ws.n_arr_pairs >= ws.cap_arr_pairs) { ws.oom = 1u; return DRV_NONE_ID; }
      ws.arr_pairs[ws.n_arr_pairs * 2u] = bi;
      ws.arr_pairs[ws.n_arr_pairs * 2u + 1u] = bv;
      ws.n_arr_pairs = ws.n_arr_pairs + 1u; np = np + 1u;
    }
  }
  if (set_ioff != DRV_NONE_ID && !drv_limbs_eq(ws.bv_pool + set_voff, ws.bv_pool + use_def, el)) {
    if (ws.n_arr_pairs >= ws.cap_arr_pairs) { ws.oom = 1u; return DRV_NONE_ID; }
    ws.arr_pairs[ws.n_arr_pairs * 2u] = set_ioff;
    ws.arr_pairs[ws.n_arr_pairs * 2u + 1u] = set_voff;
    ws.n_arr_pairs = ws.n_arr_pairs + 1u; np = np + 1u;
  }
  DrvAbvArrMap &m = ws.abv_maps[mid];
  m.arr_sid = asid; m.idx_limbs = il; m.elem_limbs = el;
  m.def_off = use_def; m.pairs_off = poff; m.n_pairs = np;
  return mid;
}

u32 drv_abvm_arr_lookup(DrvEvalWs const &ws, u32 mid, u32 ioff) {
  DrvAbvArrMap const &m = ws.abv_maps[mid];
  for (u32 p = 0u; p < m.n_pairs; p = p + 1u) {
    u32 pi = ws.arr_pairs[(m.pairs_off + p) * 2u];
    if (drv_limbs_eq(ws.bv_pool + pi, ws.bv_pool + ioff, m.idx_limbs)) {
      return ws.arr_pairs[(m.pairs_off + p) * 2u + 1u];
    }
  }
  return m.def_off;
}

bool drv_abvm_arr_eq(DrvEvalWs const &ws, u32 m1, u32 m2) {
  if (m1 >= ws.n_abv_maps || m2 >= ws.n_abv_maps) { return false; }
  if (m1 == m2) { return true; }
  DrvAbvArrMap const &a = ws.abv_maps[m1]; DrvAbvArrMap const &b = ws.abv_maps[m2];
  if (a.arr_sid != b.arr_sid) { return false; }
  u32 el = a.elem_limbs; u32 il = a.idx_limbs;
  if (drv_limbs_eq(ws.bv_pool + a.def_off, ws.bv_pool + b.def_off, el)) {
    if (a.n_pairs != b.n_pairs) { return false; }
    for (u32 p = 0u; p < a.n_pairs; p = p + 1u) {
      u32 ai = ws.arr_pairs[(a.pairs_off + p) * 2u];
      u32 av = ws.arr_pairs[(a.pairs_off + p) * 2u + 1u];
      if (!drv_limbs_eq(ws.bv_pool + av, ws.bv_pool + drv_abvm_arr_lookup(ws, m2, ai), el)) {
        return false;
      }
    }
    return true;
  }
  u32 isid = pv_sort_a(ws.pv, a.arr_sid);
  u64 dom = (pv_sort_kind(ws.pv, isid) == 0u) ? 2ULL
          : ((pv_sort_a(ws.pv, isid) < 62u) ? (1ULL << pv_sort_a(ws.pv, isid))
                                            : 0xFFFFFFFFFFFFFFFFULL);
  if (static_cast<u64>(a.n_pairs) + static_cast<u64>(b.n_pairs) < dom) { return false; }
  for (u32 p = 0u; p < a.n_pairs; p = p + 1u) {
    u32 ai = ws.arr_pairs[(a.pairs_off + p) * 2u];
    u32 av = ws.arr_pairs[(a.pairs_off + p) * 2u + 1u];
    if (!drv_limbs_eq(ws.bv_pool + av, ws.bv_pool + drv_abvm_arr_lookup(ws, m2, ai), el)) {
      return false;
    }
  }
  u64 uniq = static_cast<u64>(a.n_pairs);
  for (u32 q = 0u; q < b.n_pairs; q = q + 1u) {
    u32 bi = ws.arr_pairs[(b.pairs_off + q) * 2u];
    u32 bv = ws.arr_pairs[(b.pairs_off + q) * 2u + 1u];
    if (!drv_limbs_eq(ws.bv_pool + bv, ws.bv_pool + drv_abvm_arr_lookup(ws, m1, bi), el)) {
      return false;
    }
    bool in_a = false;
    for (u32 p = 0u; p < a.n_pairs; p = p + 1u) {
      if (drv_limbs_eq(ws.bv_pool + ws.arr_pairs[(a.pairs_off + p) * 2u], ws.bv_pool + bi, il)) {
        in_a = true; break;
      }
    }
    if (!in_a) { uniq = uniq + 1ULL; }
  }
  return uniq == dom;
}

void drv_eval_abvm_uf_or_arr(DrvEvalWs &ws, u32 tid, u32 op, u32 ar) {
  u32 sid = pv_node_sid(ws.pv, tid); u32 nc = pv_nch(ws.pv, tid);
  if (op == 0x0001u && ar == 6u) {
    u32 sy = pv_pool(ws.pv, pv_node_a0(ws.pv, tid));
    if ((pv_sym_ka(ws.pv, sy) & 0xFFu) != 0u) { return; }
    for (u32 k = 0u; k < nc; k = k + 1u) {
      u32 ck = ws.vals[pv_ch(ws.pv, tid, k)].kind;
      if (ck != DVAL_BOOL && ck != DVAL_BV) { return; }
    }
    DrvAbvUfTab const &ut = ws.abv_uf[sy];
    u32 rl = drv_limbs_for_sort(ws.pv, sid);
    if (rl == 0u) { return; }
    u32 roff = (ut.nrows > 0u) ? (ut.data_off + ut.arg_limbs) : drv_bv_alloc(ws, rl);
    for (u32 r = 0u; r < ut.nrows; r = r + 1u) {
      u32 base = ut.data_off + r * ut.row_limbs; u32 ao = base; bool m = true;
      for (u32 k = 0u; k < nc && m; k = k + 1u) {
        DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
        u32 kl = (vk.kind == DVAL_BV) ? static_cast<u32>(vk.w1) : 1u;
        u32 ko = drv_val_to_limb_off(ws, vk);
        if (!drv_limbs_eq(ws.bv_pool + ao, ws.bv_pool + ko, kl)) { m = false; }
        ao = ao + kl;
      }
      if (m) { roff = base + ut.arg_limbs; break; }
    }
    drv_copy_limbs_val(ws, tid, sid, roff);
    return;
  }
  if (op == 0x0082u && nc == 1u) {
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (v0.kind != DVAL_BOOL && v0.kind != DVAL_BV) { return; }
    u32 mid = drv_abvm_mk_arr(ws, sid, drv_val_to_limb_off(ws, v0), DRV_NONE_ID,
                              DRV_NONE_ID, DRV_NONE_ID);
    if (ws.oom == 0u && mid != DRV_NONE_ID) {
      ws.vals[tid].kind = DVAL_ARR; ws.vals[tid].aux = mid;
    }
  } else if (op == 0x0081u && nc == 3u) {
    DrvVal const &va = ws.vals[pv_ch(ws.pv, tid, 0u)];
    DrvVal const &vi = ws.vals[pv_ch(ws.pv, tid, 1u)];
    DrvVal const &vv = ws.vals[pv_ch(ws.pv, tid, 2u)];
    if (va.kind != DVAL_ARR || (vi.kind != DVAL_BOOL && vi.kind != DVAL_BV) ||
        (vv.kind != DVAL_BOOL && vv.kind != DVAL_BV)) { return; }
    u32 mid = drv_abvm_mk_arr(ws, sid, 0u, va.aux, drv_val_to_limb_off(ws, vi),
                              drv_val_to_limb_off(ws, vv));
    if (ws.oom == 0u && mid != DRV_NONE_ID) {
      ws.vals[tid].kind = DVAL_ARR; ws.vals[tid].aux = mid;
    }
  } else if (op == 0x0080u && nc == 2u) {
    DrvVal const &va = ws.vals[pv_ch(ws.pv, tid, 0u)];
    DrvVal const &vi = ws.vals[pv_ch(ws.pv, tid, 1u)];
    if (va.kind != DVAL_ARR || (vi.kind != DVAL_BOOL && vi.kind != DVAL_BV)) { return; }
    u32 vo = drv_abvm_arr_lookup(ws, va.aux, drv_val_to_limb_off(ws, vi));
    drv_copy_limbs_val(ws, tid, sid, vo);
  } else if (op == 0x0095u && nc == 2u) {
    DrvVal const &va = ws.vals[pv_ch(ws.pv, tid, 0u)];
    DrvVal const &vb = ws.vals[pv_ch(ws.pv, tid, 1u)];
    if (va.kind != DVAL_ARR || vb.kind != DVAL_ARR) { return; }
    DrvAbvArrMap const &ma = ws.abv_maps[va.aux]; DrvAbvArrMap const &mb = ws.abv_maps[vb.aux];
    u32 rl = ma.idx_limbs; u32 el = ma.elem_limbs; u32 wo = drv_bv_alloc(ws, rl);
    if (ws.oom != 0u) { return; }
    for (u32 p = 0u; p < ma.n_pairs; p = p + 1u) {
      u32 io = ws.arr_pairs[(ma.pairs_off + p) * 2u];
      u32 vo = ws.arr_pairs[(ma.pairs_off + p) * 2u + 1u];
      if (!drv_limbs_eq(ws.bv_pool + vo, ws.bv_pool + drv_abvm_arr_lookup(ws, vb.aux, io), el)) {
        wo = io; break;
      }
    }
    for (u32 p = 0u; p < mb.n_pairs; p = p + 1u) {
      u32 io = ws.arr_pairs[(mb.pairs_off + p) * 2u];
      u32 vo = ws.arr_pairs[(mb.pairs_off + p) * 2u + 1u];
      if (!drv_limbs_eq(ws.bv_pool + vo, ws.bv_pool + drv_abvm_arr_lookup(ws, va.aux, io), el)) {
        wo = io; break;
      }
    }
    drv_copy_limbs_val(ws, tid, sid, wo);
  }
}

bool drv_load_abvm(DrvEvalWs &ws, const u8 *mdl, u64 mlen) {
  if (mlen < 16ULL || drv_rd32(mdl, 0ULL) != ABVM_MAGIC_U32 || drv_rd32(mdl, 4ULL) != 1u) {
    return false;
  }
  u32 n_ent = drv_rd32(mdl, 8ULL);
  u64 tot   = static_cast<u64>(drv_rd32(mdl, 12ULL));
  if (tot < 16ULL || tot > mlen || (tot & 7ULL) != 0ULL) { return false; }
  ws.mdl_magic = ABVM_MAGIC_U32;
  u64 pos = 16ULL;
  for (u32 e = 0u; e < n_ent; e = e + 1u) {
    if (pos + 16ULL > tot) { return false; }
    u32 sy = drv_rd32(mdl, pos); u32 kind = drv_rd32(mdl, pos + 4ULL);
    u32 w2 = drv_rd32(mdl, pos + 8ULL); u32 w3 = drv_rd32(mdl, pos + 12ULL);
    pos = pos + 16ULL;
    if (sy >= ws.pv.n_syms) { return false; }
    u32 ka = pv_sym_ka(ws.pv, sy); u32 rsid = pv_sym_rsid(ws.pv, sy);
    u32 poff = pv_sym_poff(ws.pv, sy); u32 rsk = pv_sort_kind(ws.pv, rsid);
    if (kind == 0u) {
      if ((ka >> 8) != 0u || rsk != 0u || w2 > 1u || w3 != 0u) { return false; }
      ws.sym_vals[sy].kind = DVAL_BOOL; ws.sym_vals[sy].aux = w2;
    } else if (kind == 1u) {
      u32 nl = (w2 + 63u) >> 6;
      if ((ka >> 8) != 0u || rsk != 3u || pv_sort_a(ws.pv, rsid) != w2 ||
          w3 != nl || pos + static_cast<u64>(nl) * 8ULL > tot) { return false; }
      u32 off = drv_bv_alloc(ws, nl); if (ws.oom != 0u) { return false; }
      for (u32 l = 0u; l < nl; l = l + 1u) {
        ws.bv_pool[off + l] = drv_rd64(mdl, pos); pos = pos + 8ULL;
      }
      if (!drv_abvm_check_limbs(ws.pv, rsid, ws.bv_pool + off)) { return false; }
      ws.sym_vals[sy].kind = DVAL_BV; ws.sym_vals[sy].aux = w2;
      ws.sym_vals[sy].w0 = off; ws.sym_vals[sy].w1 = nl;
    } else if (kind == 2u) {
      u32 ar = w2 & 0xFFFFu; u32 nr = w2 >> 16;
      if (ar == 0u || ar > 8u || (ka >> 8) != ar) { return false; }
      u32 arg_l = 0u;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 al = drv_limbs_for_sort(ws.pv, pv_pool(ws.pv, poff + k));
        if (al == 0u) { return false; }
        arg_l = arg_l + al;
      }
      u32 ret_l = drv_limbs_for_sort(ws.pv, rsid);
      if (ret_l == 0u || w3 != arg_l + ret_l || pos + static_cast<u64>(nr) * w3 * 8ULL > tot) {
        return false;
      }
      u32 doff = drv_bv_alloc(ws, nr * w3 + 1u); if (ws.oom != 0u) { return false; }
      for (u32 r = 0u; r < nr; r = r + 1u) {
        u32 ro = doff + r * w3;
        for (u32 l = 0u; l < w3; l = l + 1u) {
          ws.bv_pool[ro + l] = drv_rd64(mdl, pos); pos = pos + 8ULL;
        }
        u32 ao = ro;
        for (u32 k = 0u; k < ar; k = k + 1u) {
          u32 asid = pv_pool(ws.pv, poff + k);
          if (!drv_abvm_check_limbs(ws.pv, asid, ws.bv_pool + ao)) { return false; }
          ao = ao + drv_limbs_for_sort(ws.pv, asid);
        }
        if (!drv_abvm_check_limbs(ws.pv, rsid, ws.bv_pool + ro + arg_l)) { return false; }
        for (u32 pr = 0u; pr < r; pr = pr + 1u) {
          u32 po = doff + pr * w3;
          if (drv_limbs_eq(ws.bv_pool + po, ws.bv_pool + ro, arg_l) &&
              !drv_limbs_eq(ws.bv_pool + po + arg_l, ws.bv_pool + ro + arg_l, ret_l)) {
            return false;
          }
        }
      }
      DrvAbvUfTab &ut = ws.abv_uf[sy];
      ut.arity = ar; ut.nrows = nr; ut.row_limbs = w3; ut.arg_limbs = arg_l; ut.data_off = doff;
    } else if (kind == 3u) {
      if ((ka >> 8) != 0u || rsk != 4u) { return false; }
      u32 isid = pv_sort_a(ws.pv, rsid); u32 esid = pv_sort_b(ws.pv, rsid);
      u32 il = drv_limbs_for_sort(ws.pv, isid); u32 el = drv_limbs_for_sort(ws.pv, esid);
      if (il == 0u || el == 0u || w3 != el + w2 * (il + el) ||
          pos + static_cast<u64>(w3) * 8ULL > tot) { return false; }
      u32 doff = drv_bv_alloc(ws, el); if (ws.oom != 0u) { return false; }
      for (u32 l = 0u; l < el; l = l + 1u) {
        ws.bv_pool[doff + l] = drv_rd64(mdl, pos); pos = pos + 8ULL;
      }
      if (!drv_abvm_check_limbs(ws.pv, esid, ws.bv_pool + doff)) { return false; }
      u32 mid = drv_abvm_mk_arr(ws, rsid, doff, DRV_NONE_ID, DRV_NONE_ID, DRV_NONE_ID);
      if (ws.oom != 0u) { return false; }
      u32 seen_p = ws.n_arr_pairs;
      for (u32 p = 0u; p < w2; p = p + 1u) {
        u32 io = drv_bv_alloc(ws, il); u32 vo = drv_bv_alloc(ws, el);
        if (ws.oom != 0u) { return false; }
        for (u32 l = 0u; l < il; l = l + 1u) {
          ws.bv_pool[io + l] = drv_rd64(mdl, pos); pos = pos + 8ULL;
        }
        for (u32 l = 0u; l < el; l = l + 1u) {
          ws.bv_pool[vo + l] = drv_rd64(mdl, pos); pos = pos + 8ULL;
        }
        if (!drv_abvm_check_limbs(ws.pv, isid, ws.bv_pool + io) ||
            !drv_abvm_check_limbs(ws.pv, esid, ws.bv_pool + vo)) { return false; }
        for (u32 q = seen_p; q < ws.n_arr_pairs; q = q + 1u) {
          if (drv_limbs_eq(ws.bv_pool + ws.arr_pairs[q * 2u], ws.bv_pool + io, il) &&
              !drv_limbs_eq(ws.bv_pool + ws.arr_pairs[q * 2u + 1u], ws.bv_pool + vo, el)) {
            return false;
          }
        }
        mid = drv_abvm_mk_arr(ws, rsid, 0u, mid, io, vo);
        if (ws.oom != 0u) { return false; }
      }
      ws.sym_vals[sy].kind = DVAL_ARR; ws.sym_vals[sy].aux = mid;
    } else { return false; }
  }
  if (pos != tot) { return false; }
  for (u32 y = 0u; y < ws.pv.n_syms && ws.oom == 0u; y = y + 1u) {
    u32 ka = pv_sym_ka(ws.pv, y); u32 rsid = pv_sym_rsid(ws.pv, y);
    if ((ka & 0xFFu) != 0u || (ka >> 8) != 0u || ws.sym_vals[y].kind != DVAL_UNKNOWN) { continue; }
    u32 rsk = pv_sort_kind(ws.pv, rsid);
    if (rsk == 0u) { ws.sym_vals[y].kind = DVAL_BOOL; ws.sym_vals[y].aux = 0u; }
    else if (rsk == 3u) {
      u32 w = pv_sort_a(ws.pv, rsid); u32 nl = (w + 63u) >> 6;
      u32 off = drv_bv_alloc(ws, nl);
      ws.sym_vals[y].kind = DVAL_BV; ws.sym_vals[y].aux = w;
      ws.sym_vals[y].w0 = off; ws.sym_vals[y].w1 = nl;
    } else if (rsk == 4u) {
      u32 el = drv_limbs_for_sort(ws.pv, pv_sort_b(ws.pv, rsid));
      if (el > 0u) {
        u32 mid = drv_abvm_mk_arr(ws, rsid, drv_bv_alloc(ws, el), DRV_NONE_ID,
                                  DRV_NONE_ID, DRV_NONE_ID);
        ws.sym_vals[y].kind = DVAL_ARR; ws.sym_vals[y].aux = mid;
      }
    }
  }
  return ws.oom == 0u;
}

} // namespace sundance::drv
"

cpp0_decl! (wf := true, prune_inline := true, compact := true) drv_dag_eval "
#include \"sundance_model_eval.hpp\"

namespace sundance::drv {

bool drv_init_eval_ws(DrvEvalWs &ws, const u8 *prob_ptr, u64 prob_len, u64 mdl_len,
                      u8 *wbase, u64 wcap);
bool drv_load_satm(DrvEvalWs &ws, const u8 *mdl, u64 mlen);
bool drv_load_bvmd(DrvEvalWs &ws, const u8 *mdl, u64 mlen);
bool drv_load_lrmd(DrvEvalWs &ws, const u8 *mdl, u64 mlen);
bool drv_load_ufmd_or_dtmd(DrvEvalWs &ws, const u8 *mdl, u64 mlen);
bool drv_load_abvm(DrvEvalWs &ws, const u8 *mdl, u64 mlen);
u32  drv_find_dt_cls(DrvEvalWs const &ws, u32 eid);
u32  drv_intern_ctor_val(DrvEvalWs &ws, u32 csym, const u32 *args, u32 ar);
void drv_eval_bv_node(DrvEvalWs &ws, u32 tid, u32 op, u32 w);
void drv_eval_bv_pred(DrvEvalWs &ws, u32 tid, u32 op);
void drv_eval_arith_node(DrvEvalWs &ws, u32 tid, u32 op, u32 ar);
i32  drv_arr_equal(DrvEvalWs const &ws, u32 a_ai, u32 b_ai);
void drv_eval_array_node(DrvEvalWs &ws, u32 tid, u32 op);
void drv_eval_abvm_uf_or_arr(DrvEvalWs &ws, u32 tid, u32 op, u32 ar);

static i32 drv_vals_equal(DrvEvalWs &ws, DrvVal const &a, DrvVal const &b) {
  if (a.kind == DVAL_UNKNOWN || a.kind != b.kind) { return -1; }
  if (a.kind == DVAL_BOOL || a.kind == DVAL_DOM) { return (a.aux == b.aux) ? 1 : 0; }
  if (a.kind == DVAL_ARR) {
    if (ws.mdl_magic == ABVM_MAGIC_U32) { return drv_abvm_arr_eq(ws, a.aux, b.aux) ? 1 : 0; }
    return drv_arr_equal(ws, a.aux, b.aux);
  }
  if (a.kind == DVAL_BV) {
    if (a.aux != b.aux || a.w1 != b.w1) { return -1; }
    for (u32 i = 0u; i < static_cast<u32>(a.w1); i = i + 1u) {
      if (ws.bv_pool[a.w0 + i] != ws.bv_pool[b.w0 + i]) { return 0; }
    }
    return 1;
  }
  if (a.kind == DVAL_RAT) {
    ws.br0.num = a.w0; ws.br0.den = a.w1; ws.br1.num = b.w0; ws.br1.den = b.w1;
    i64 c = br_cmp(&ws.bi_pool, &ws.br0, &ws.br1);
    if (c == -2) { return -1; }
    return (c == 0) ? 1 : 0;
  }
  return -1;
}

static bool drv_arg_matches(DrvEvalWs const &ws, u32 ch_tid, u32 want) {
  DrvVal const &v = ws.vals[ch_tid];
  if (v.kind != DVAL_ARR) { return v.aux == want; }
  for (u32 t = 0u; t < ws.pv.n_nodes; t = t + 1u) {
    if (ws.node_dom_eid[t] == want && ws.vals[t].kind == DVAL_ARR &&
        drv_arr_equal(ws, v.aux, ws.vals[t].aux) == 1) { return true; }
  }
  return false;
}

static bool drv_lookup_fun_table(DrvEvalWs &ws, u32 sy, u32 tid, u32 nc, u32 sk) {
  if (ws.fun_arity[sy] != nc || ws.fun_nrows[sy] == 0u) { return false; }
  u32 foff = ws.fun_off[sy];
  for (u32 r = 0u; r < ws.fun_nrows[sy]; r = r + 1u) {
    const u32 *row = ws.fun_words + foff + r * (nc + 1u);
    bool m = true;
    for (u32 c = 0u; c < nc; c = c + 1u) {
      if (!drv_arg_matches(ws, pv_ch(ws.pv, tid, c), row[c])) { m = false; break; }
    }
    if (m) {
      ws.vals[tid].kind = (sk == 0u) ? DVAL_BOOL : DVAL_DOM;
      ws.vals[tid].aux = row[nc]; return true;
    }
  }
  ws.vals[tid].kind = (sk == 0u) ? DVAL_BOOL : DVAL_DOM;
  ws.vals[tid].aux = ws.fun_words[foff + nc];
  return true;
}

void drv_eval_ground_node(DrvEvalWs &ws, u32 tid) {
  ws.vals[tid].kind = DVAL_UNKNOWN;
  u32 oa = pv_node_oa(ws.pv, tid); u32 op = oa & 0xFFFFu; u32 ar = oa >> 16;
  u32 sid = pv_node_sid(ws.pv, tid); u32 sk = pv_sort_kind(ws.pv, sid);
  u32 nc = pv_nch(ws.pv, tid);
  if (op == 0x0002u && ar == 0u) { ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 1u; return; }
  if (op == 0x0003u && ar == 0u) { ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 0u; return; }
  if (op == 0x0090u && nc == 1u) {
    drv_copy_val(&ws.vals[tid], &ws.vals[pv_ch(ws.pv, tid, 0u)]); return;
  }
  if (op == 0x0000u && ar == 5u) {
    u32 sy = pv_node_a0(ws.pv, tid);
    if ((pv_sym_ka(ws.pv, sy) & 0xFFu) != 1u || ws.sym_vals[sy].kind != DVAL_UNKNOWN) {
      drv_copy_val(&ws.vals[tid], &ws.sym_vals[sy]);
    }
    return;
  }
  if (ws.mdl_magic == ABVM_MAGIC_U32 &&
      ((op == 0x0001u && ar == 6u) || (op >= 0x0080u && op <= 0x0082u) || op == 0x0095u)) {
    drv_eval_abvm_uf_or_arr(ws, tid, op, ar);
    return;
  }
  if (op == 0x0001u && ar == 6u) {
    u32 sy = pv_pool(ws.pv, pv_node_a0(ws.pv, tid));
    u32 syk = pv_sym_ka(ws.pv, sy) & 0xFFu;
    if (syk == 0u) {
      for (u32 k = 0u; k < nc; k = k + 1u) {
        u32 ck = ws.vals[pv_ch(ws.pv, tid, k)].kind;
        if (ck != DVAL_DOM && ck != DVAL_BOOL && ck != DVAL_ARR) { return; }
      }
      if (!drv_lookup_fun_table(ws, sy, tid, nc, sk)) {
        ws.vals[tid].kind = (sk == 0u) ? DVAL_BOOL : DVAL_DOM;
        ws.vals[tid].aux = 0u;
      }
    } else if (syk == 2u && nc <= 64u) {
      for (u32 k = 0u; k < nc; k = k + 1u) {
        DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
        if (vk.kind != DVAL_DOM && vk.kind != DVAL_BOOL) { return; }
        ws.ctor_scr[k] = vk.aux;
      }
      u32 eid = drv_intern_ctor_val(ws, sy, ws.ctor_scr, nc);
      if (ws.oom == 0u && eid != DRV_NONE_ID) {
        ws.vals[tid].kind = DVAL_DOM; ws.vals[tid].aux = eid;
      }
    } else if (syk == 3u && nc == 1u) {
      DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
      if (v0.kind != DVAL_DOM || ws.sel_csym[sy] == DRV_NONE_ID) { return; }
      u32 ci = drv_find_dt_cls(ws, v0.aux);
      if (ci != DRV_NONE_ID && ws.dt_csym[ci] == ws.sel_csym[sy] &&
          ws.sel_fidx[sy] < ws.dt_ar[ci]) {
        u32 fv = ws.dt_args[ws.dt_aoff[ci] + ws.sel_fidx[sy]];
        ws.vals[tid].kind = (sk == 0u) ? DVAL_BOOL : DVAL_DOM;
        ws.vals[tid].aux = fv;
      } else if (!drv_lookup_fun_table(ws, sy, tid, 1u, sk)) {
        ws.vals[tid].kind = (sk == 0u) ? DVAL_BOOL : DVAL_DOM;
        ws.vals[tid].aux = 0u;
      }
    }
    return;
  }
  if (op == 0x00A3u && ar == 2u) {
    DrvVal const &v0 = ws.vals[pv_node_a1(ws.pv, tid)];
    if (v0.kind != DVAL_DOM) { return; }
    u32 ci = drv_find_dt_cls(ws, v0.aux);
    if (ci != DRV_NONE_ID && ws.dt_csym[ci] != DRV_NONE_ID) {
      ws.vals[tid].kind = DVAL_BOOL;
      ws.vals[tid].aux = (ws.dt_csym[ci] == pv_node_a0(ws.pv, tid)) ? 1u : 0u;
    }
    return;
  }
  if (op >= 0x0080u && op <= 0x0082u) { drv_eval_array_node(ws, tid, op); return; }
  if (op == 0x0008u && nc == 1u) {
    DrvVal const &v0 = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (v0.kind == DVAL_BOOL) { ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 1u - v0.aux; }
    return;
  }
  if ((op == 0x0009u || op == 0x000Au) && nc >= 1u) {
    u32 absorb = (op == 0x0009u) ? 0u : 1u; bool any_unk = false; bool saw_abs = false;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
      if (vk.kind != DVAL_BOOL) { any_unk = true; }
      else if (vk.aux == absorb) { saw_abs = true; }
    }
    if (ws.mdl_magic == ABVM_MAGIC_U32 && any_unk) { return; }
    if (saw_abs) { ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = absorb; return; }
    if (!any_unk) { ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 1u - absorb; }
    return;
  }
  if (op == 0x000Bu && nc >= 2u) {
    u32 acc = 0u;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      DrvVal const &vk = ws.vals[pv_ch(ws.pv, tid, k)];
      if (vk.kind != DVAL_BOOL) { return; }
      acc = acc ^ vk.aux;
    }
    ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = acc; return;
  }
  if (op == 0x000Cu && nc == 2u) {
    DrvVal const &a = ws.vals[pv_ch(ws.pv, tid, 0u)];
    DrvVal const &b = ws.vals[pv_ch(ws.pv, tid, 1u)];
    if (ws.mdl_magic == ABVM_MAGIC_U32 && (a.kind != DVAL_BOOL || b.kind != DVAL_BOOL)) { return; }
    if ((a.kind == DVAL_BOOL && a.aux == 0u) || (b.kind == DVAL_BOOL && b.aux == 1u)) {
      ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 1u; return;
    }
    if (a.kind == DVAL_BOOL && b.kind == DVAL_BOOL) {
      ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 0u;
    }
    return;
  }
  if (op == 0x000Fu && nc == 3u) {
    DrvVal const &c = ws.vals[pv_ch(ws.pv, tid, 0u)];
    if (c.kind == DVAL_BOOL) {
      drv_copy_val(&ws.vals[tid], &ws.vals[pv_ch(ws.pv, tid, (c.aux != 0u) ? 1u : 2u)]);
    }
    return;
  }
  if ((op == 0x000Du || op == 0x000Eu) && nc >= 2u) {
    bool is_dist = (op == 0x000Eu);
    u32 i_end = is_dist ? nc : (nc - 1u);
    for (u32 i = 0u; i < i_end; i = i + 1u) {
      u32 j_end = is_dist ? nc : (i + 2u);
      for (u32 j = i + 1u; j < j_end; j = j + 1u) {
        i32 eq = drv_vals_equal(ws, ws.vals[pv_ch(ws.pv, tid, i)],
                                ws.vals[pv_ch(ws.pv, tid, j)]);
        if (eq < 0) { return; }
        if (is_dist ? (eq != 0) : (eq == 0)) {
          ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 0u; return;
        }
      }
    }
    ws.vals[tid].kind = DVAL_BOOL; ws.vals[tid].aux = 1u; return;
  }
  if (op == 0x0006u || (op >= 0x0040u && op <= 0x006Au)) {
    if (sk == 3u) { drv_eval_bv_node(ws, tid, op, pv_sort_a(ws.pv, sid)); }
    else if (sk == 0u) { drv_eval_bv_pred(ws, tid, op); }
    return;
  }
  if (op == 0x0004u || op == 0x0005u || (op >= 0x0020u && op <= 0x003Eu) ||
      (op >= 0x006Bu && op <= 0x006Eu)) {
    drv_eval_arith_node(ws, tid, op, ar);
  }
}

static u32 drv_push_uniq_dom(u32 *dst, u32 cnt, u32 max_c, u32 val) {
  for (u32 i = 0u; i < cnt; i = i + 1u) { if (dst[i] == val) { return cnt; } }
  if (cnt < max_c) { dst[cnt] = val; return cnt + 1u; }
  return cnt;
}

static bool drv_is_enum_dt(DrvProbView const &pv, u32 sid) {
  if (pv_sort_kind(pv, sid) != 9u) { return false; }
  u32 dpos = 0u;
  while (dpos + 2u <= pv.n_dt) {
    u32 dsid = drv_rd32(pv.base, pv.dt_off + static_cast<u64>(dpos) * 4ULL);
    u32 n_ct = drv_rd32(pv.base, pv.dt_off + static_cast<u64>(dpos + 1u) * 4ULL);
    dpos = dpos + 2u;
    bool all_zero = (n_ct > 0u);
    for (u32 c = 0u; c < n_ct && dpos + 2u <= pv.n_dt; c = c + 1u) {
      u32 n_sl = drv_rd32(pv.base, pv.dt_off + static_cast<u64>(dpos + 1u) * 4ULL);
      if (n_sl != 0u) { all_zero = false; }
      dpos = dpos + 2u + n_sl;
    }
    if (dsid == sid) { return all_zero; }
  }
  return false;
}

static u32 drv_collect_quant_dom(DrvEvalWs const &ws, u32 q_tid, u32 vsort, u32 v_idx, u32 *dst) {
  u32 vsk = pv_sort_kind(ws.pv, vsort);
  if (vsk == 0u) { dst[0] = 0u; dst[1] = 1u; return 2u; }
  if (vsk != 1u && vsk != 2u && vsk != 5u && vsk != 9u) { return 0u; }
  if (ws.mdl_magic != UFMD_MAGIC_U32 && ws.mdl_magic != DTMD_MAGIC_U32) { return 0u; }
  u32 cnt = 0u;
  for (u32 s = 0u; s < ws.pv.n_syms; s = s + 1u) {
    if ((pv_sym_ka(ws.pv, s) & 0xFFu) != 1u && pv_sym_rsid(ws.pv, s) == vsort &&
        ws.sym_vals[s].kind == DVAL_DOM) {
      cnt = drv_push_uniq_dom(dst, cnt, 32u, ws.sym_vals[s].aux);
    }
    u32 nr = ws.fun_nrows[s]; u32 ar = ws.fun_arity[s];
    if (nr > 0u && ar > 0u) {
      u32 foff = ws.fun_off[s]; u32 spoff = pv_sym_poff(ws.pv, s);
      for (u32 r = 0u; r < nr; r = r + 1u) {
        const u32 *row = ws.fun_words + foff + r * (ar + 1u);
        if (pv_sym_rsid(ws.pv, s) == vsort) { cnt = drv_push_uniq_dom(dst, cnt, 32u, row[ar]); }
        for (u32 c = 0u; c < ar; c = c + 1u) {
          if (spoff + c < ws.pv.n_pool && pv_pool(ws.pv, spoff + c) == vsort) {
            cnt = drv_push_uniq_dom(dst, cnt, 32u, row[c]);
          }
        }
      }
    }
  }
  for (u32 i = 0u; i < ws.n_dt_cls; i = i + 1u) {
    if (ws.dt_sid[i] == vsort) { cnt = drv_push_uniq_dom(dst, cnt, 32u, ws.dt_eid[i]); }
  }
  for (u32 i = 0u; i < q_tid; i = i + 1u) {
    if (pv_node_sid(ws.pv, i) == vsort && ws.vals[i].kind == DVAL_DOM) {
      cnt = drv_push_uniq_dom(dst, cnt, 32u, ws.vals[i].aux);
    }
  }
  if (drv_is_enum_dt(ws.pv, vsort) || (vsk == 5u && ws.quant_closed_usort != 0u)) { return cnt; }
  for (u32 f = 0u; f <= v_idx && cnt < 32u; f = f + 1u) {
    cnt = drv_push_uniq_dom(dst, cnt, 32u, 0x70000000u + f);
  }
  return cnt;
}

static void drv_eval_quant_node(DrvEvalWs &ws, u32 q_tid) {
  ws.vals[q_tid].kind = DVAL_UNKNOWN;
  u32 oa = pv_node_oa(ws.pv, q_tid); u32 op = oa & 0xFFFFu; u32 ar = oa >> 16;
  u32 a0 = pv_node_a0(ws.pv, q_tid); u32 a1 = pv_node_a1(ws.pv, q_tid);
  if (ar != 3u || a1 < 2u || a1 > 5u) { return; }
  u32 nv = a1 - 1u; u32 body_tid = pv_pool(ws.pv, a0 + nv);
  if (body_tid >= q_tid) { return; }
  u32 *bsyms = ws.q_dom_buf; u32 *bsks = ws.q_dom_buf + 4u;
  u32 *cnts = ws.q_dom_buf + 8u; u32 *ivec = ws.q_dom_buf + 12u;
  u32 *saved_k = ws.q_dom_buf + 16u; u32 *saved_a = ws.q_dom_buf + 20u;
  u32 *doms = ws.q_dom_buf + 32u;
  u64 tot_comb = 1ULL;
  for (u32 v = 0u; v < nv; v = v + 1u) {
    u32 btid = pv_pool(ws.pv, a0 + v);
    if (btid >= q_tid || (pv_node_oa(ws.pv, btid) & 0xFFFFu) != 0x0000u) { return; }
    u32 vsym = pv_node_a0(ws.pv, btid);
    if (vsym >= ws.pv.n_syms || (pv_sym_ka(ws.pv, vsym) & 0xFFu) != 1u) { return; }
    u32 vsort = pv_sym_rsid(ws.pv, vsym);
    bsyms[v] = vsym; bsks[v] = pv_sort_kind(ws.pv, vsort);
    saved_k[v] = ws.sym_vals[vsym].kind; saved_a[v] = ws.sym_vals[vsym].aux;
    u32 dc = drv_collect_quant_dom(ws, q_tid, vsort, v, doms + v * 32u);
    if (dc == 0u) { return; }
    cnts[v] = dc; ivec[v] = 0u; tot_comb = tot_comb * static_cast<u64>(dc);
    if (tot_comb > 64ULL) { return; }
  }
  for (u32 u = 0u; u <= body_tid; u = u + 1u) {
    u32 uoa = pv_node_oa(ws.pv, u); u32 uop = uoa & 0xFFFFu; u32 uar = uoa >> 16;
    u32 dep = 0u;
    if (uop == 0x0000u && uar == 5u) {
      u32 usy = pv_node_a0(ws.pv, u);
      for (u32 v = 0u; v < nv; v = v + 1u) { if (bsyms[v] == usy) { dep = 1u; } }
    } else if (uop == 0x00A0u || uop == 0x00A1u) {
      u32 ua0 = pv_node_a0(ws.pv, u); u32 ua1 = pv_node_a1(ws.pv, u);
      if (uar != 3u || ua1 < 2u || pv_pool(ws.pv, ua0 + ua1 - 1u) >= u) { return; }
      u32 ub = pv_pool(ws.pv, ua0 + ua1 - 1u);
      if (ws.dfs_col[ub] != 0u) {
        for (u32 v = 0u; v < nv; v = v + 1u) {
          bool sh = false;
          for (u32 k = 0u; k + 1u < ua1; k = k + 1u) {
            if (pv_node_a0(ws.pv, pv_pool(ws.pv, ua0 + k)) == bsyms[v]) { sh = true; }
          }
          if (!sh) { return; }
        }
      }
    } else {
      u32 unc = pv_nch(ws.pv, u);
      for (u32 k = 0u; k < unc; k = k + 1u) {
        u32 ch = pv_ch(ws.pv, u, k);
        if (ch < u && ws.dfs_col[ch] != 0u) { dep = 1u; }
      }
    }
    ws.dfs_col[u] = dep;
  }
  bool is_forall = (op == 0x00A0u);
  bool decided = false; u32 res_b = is_forall ? 1u : 0u; bool unk = false;
  for (u32 step = 0u; step < static_cast<u32>(tot_comb); step = step + 1u) {
    for (u32 v = 0u; v < nv; v = v + 1u) {
      ws.sym_vals[bsyms[v]].kind = (bsks[v] == 0u) ? DVAL_BOOL : DVAL_DOM;
      ws.sym_vals[bsyms[v]].aux = doms[v * 32u + ivec[v]];
    }
    for (u32 u = 0u; u <= body_tid; u = u + 1u) {
      if (ws.dfs_col[u] != 0u) { drv_eval_ground_node(ws, u); }
    }
    if (ws.oom != 0u || ws.vals[body_tid].kind != DVAL_BOOL) { unk = true; break; }
    if (is_forall && ws.vals[body_tid].aux == 0u) { res_b = 0u; decided = true; break; }
    if (!is_forall && ws.vals[body_tid].aux == 1u) { res_b = 1u; decided = true; break; }
    u32 carry = 1u;
    for (u32 v = 0u; v < nv && carry != 0u; v = v + 1u) {
      ivec[v] = ivec[v] + 1u;
      if (ivec[v] < cnts[v]) { carry = 0u; } else { ivec[v] = 0u; }
    }
    if (carry != 0u) { break; }
  }
  for (u32 v = 0u; v < nv; v = v + 1u) {
    ws.sym_vals[bsyms[v]].kind = saved_k[v]; ws.sym_vals[bsyms[v]].aux = saved_a[v];
  }
  if (!unk || decided) { ws.vals[q_tid].kind = DVAL_BOOL; ws.vals[q_tid].aux = res_b; }
}

static void drv_eval_one_node(DrvEvalWs &ws, u32 tid) {
  u32 op = pv_node_oa(ws.pv, tid) & 0xFFFFu;
  if (op == 0x00A0u || op == 0x00A1u) { drv_eval_quant_node(ws, tid); }
  else { drv_eval_ground_node(ws, tid); }
}

static bool drv_eval_all_asserts(DrvEvalWs &ws) {
  for (u32 i = 0u; i < ws.pv.n_nodes; i = i + 1u) {
    if (ws.mdl_magic == ABVM_MAGIC_U32 && ws.reach[i] == 0u) { continue; }
    drv_eval_one_node(ws, i);
    if (ws.oom != 0u) { return false; }
  }
  for (u32 a = 0u; a < ws.pv.n_asserts; a = a + 1u) {
    u32 atid = drv_rd32(ws.pv.base, ws.pv.assert_off + static_cast<u64>(a) * 4ULL);
    if (ws.vals[atid].kind != DVAL_BOOL || ws.vals[atid].aux != 1u) { return false; }
  }
  return true;
}

extern \"C\" u64 sundance_validate_model_bytes(const u8 *prob_ptr, u64 prob_len,
                                               const u8 *mdl_ptr, u64 mdl_len,
                                               u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || mdl_ptr == nullptr || work_ptr == nullptr || mdl_len < 8ULL) {
    return 0ULL;
  }
  u32 magic = drv_rd32(mdl_ptr, 0ULL);
  bool is_abvm = (magic == ABVM_MAGIC_U32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 ws_sz = drv_align8(static_cast<u64>(sizeof(DrvEvalWs)));
  u64 min_pad = is_abvm ? 8192ULL : 16384ULL;
  if (work_cap <= pad + ws_sz + min_pad) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  DrvEvalWs *ws = reinterpret_cast<DrvEvalWs *>(wbase);
  u64 mflags = mdl_len | (is_abvm ? DRV_WS_ABVM_BIT : 0ULL);
  if (!drv_init_eval_ws(*ws, prob_ptr, prob_len, mflags, wbase + ws_sz,
                        work_cap - pad - ws_sz)) {
    return 0ULL;
  }
  bool loaded = false;
  if (magic == SATM_MAGIC_U32) { loaded = drv_load_satm(*ws, mdl_ptr, mdl_len); }
  else if (magic == BVMD_MAGIC_U32) { loaded = drv_load_bvmd(*ws, mdl_ptr, mdl_len); }
  else if (magic == LRMD_MAGIC_U32) { loaded = drv_load_lrmd(*ws, mdl_ptr, mdl_len); }
  else if (magic == UFMD_MAGIC_U32 || magic == DTMD_MAGIC_U32) {
    loaded = drv_load_ufmd_or_dtmd(*ws, mdl_ptr, mdl_len);
  } else if (is_abvm) {
    loaded = drv_load_abvm(*ws, mdl_ptr, mdl_len);
  }
  if (!loaded || ws->oom != 0u) { return 0ULL; }
  if (drv_eval_all_asserts(*ws)) { return 1ULL; }
  if (ws->oom == 0u && (magic == UFMD_MAGIC_U32 || magic == DTMD_MAGIC_U32)) {
    ws->quant_closed_usort = 1u;
    if (drv_eval_all_asserts(*ws)) { return 1ULL; }
  }
  return 0ULL;
}

extern \"C\" u64 sundance_validate_abv_model(const u8 *prob_ptr, u64 prob_len,
                                             const u8 *mdl_ptr, u64 mdl_len,
                                             u8 *work_ptr, u64 work_cap) {
  if (mdl_ptr == nullptr || mdl_len < 16ULL || drv_rd32(mdl_ptr, 0ULL) != ABVM_MAGIC_U32) {
    return 0ULL;
  }
  return sundance_validate_model_bytes(prob_ptr, prob_len, mdl_ptr, mdl_len, work_ptr, work_cap);
}

} // namespace sundance::drv
"

/-- Callee-first topological function list of `Sundance.Src.DriverModelEval`. -/
def sundanceModelEvalFns : List Fn :=
  drv_prob_loader_fns ++ drv_ufdt_loader_fns ++ drv_bv_ops_fns ++ drv_bv_preds_fns ++
  drv_arith_eval_fns ++ drv_arr_eval_fns ++ drv_abvm_eval_fns ++ drv_dag_eval_fns

end -- @[expose] public section

public section

private theorem append_wf_eval {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function elaborated in `Sundance.Src.DriverModelEval` is PHOAS well-formed (`<= std3`).
-/
theorem sundanceModelEvalFns_wf : ∀ f ∈ sundanceModelEvalFns, f.Wf :=
  let h := append_wf_eval drv_prob_loader_fns_wf drv_ufdt_loader_fns_wf
  let h := append_wf_eval h drv_bv_ops_fns_wf
  let h := append_wf_eval h drv_bv_preds_fns_wf
  let h := append_wf_eval h drv_arith_eval_fns_wf
  let h := append_wf_eval h drv_arr_eval_fns_wf
  let h := append_wf_eval h drv_abvm_eval_fns_wf
  append_wf_eval h drv_dag_eval_fns_wf

end -- public section

end LeanQbe.T.Examples.Sundance.Src.Driver
