/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Egraph
public import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
public import LeanQbe.T.Examples.Sundance.Src.BvLower
public import LeanQbe.T.Examples.Sundance.Src.KissatBridge
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.BvTheoryElim`: Certified `QF_ABV` / `QF_UFBV` / `QF_AUFBV` Reduction (`SUN-W2-3`)

Iterative, zero-recursion (`checkAcyclic == true`), `<= 6`-argument `C0++` theory reducer and
independent `"ABVM"` SAT model validator for `QF_ABV`, `QF_UFBV`, and `QF_AUFBV`:
- `sundance_bv_elim_can_route`: fail-closed fragment classifier (`Bool`, `BitVec`, closed `QF_BV`
  `Int` projections, non-nested `Array` over `Bool`/`BitVec`, and `Bool`/`BitVec` UFs).
- `bv_elim_saturate_arrays` & `bv_elim_saturate_uf`: bounded fixed-point saturation emitting
  16-byte `RulesArray` (`0x00B0..0x00B3`) and `CC01` `SUB_CC` (`0x0082`) axioms into `PROB'` +
  `CPCP`, closed by `SC_STEP_SUB_ART` (`0x0088`) on `UNSAT (20)`.
- `"ABVM"` (`0x4D564241`) model extractor and independent fail-closed validator
  `sundance_validate_abv_model` verifying functional consistency of all UF tables & array maps and
  evaluating all 47 `BitVec` operators + `Array` + `UF` assertions bottom-up on `SAT (10)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp

@[expose] public section

/-! ## 1. Shared `"ABVM"` Wire ABI, Evaluator & Reduction Context Header (`sundance_bv_elim.hpp`) -/

cpp0_header! "sundance_bv_elim.hpp" "
#ifndef SUNDANCE_BV_ELIM_HPP
#define SUNDANCE_BV_ELIM_HPP

#include \"sundance_p1_3_array.hpp\"
#include \"sundance_kissat_bridge.hpp\"

namespace sundance::bvelim {

static constexpr u32 ABVM_MAGIC_U32   = 0x4D564241u; // \"ABVM\" LE
static constexpr u32 ABVM_VERSION_U32 = 1u;
static constexpr u32 STEP_SUB_ART_U32 = 0x0088u;
static constexpr u64 BVELIM_DEF_FUEL  = 64000000ULL;

static constexpr u32 AVAL_UNK  = 0u;
static constexpr u32 AVAL_BOOL = 1u;
static constexpr u32 AVAL_BV   = 2u;
static constexpr u32 AVAL_ARR  = 3u;

static constexpr u32 DEDUP_ROW1   = 1u;
static constexpr u32 DEDUP_ROW2   = 2u;
static constexpr u32 DEDUP_CONST  = 3u;
static constexpr u32 DEDUP_EXT_EQ = 4u;
static constexpr u32 DEDUP_EXT_DQ = 5u;
static constexpr u32 DEDUP_CONG   = 6u;
static constexpr u32 DEDUP_ARREQ    = 7u;
static constexpr u32 DEDUP_UF_ACK   = 8u;
static constexpr u32 DEDUP_ARRITE   = 9u;
static constexpr u32 DEDUP_ARR_CONG = 10u;

struct BvElimStep {
  u32 opc;
  u32 concl_tid;
  u32 cc_off;
  u32 cc_len;
  u32 map_off;
  u32 n_cc;
};

struct BvElimDedup {
  u32 a;
  u32 b;
  u32 kind;
  u32 used;
};

_Static_assert(sizeof(BvElimStep) == 24, \"BvElimStep must be 24B\");
_Static_assert(sizeof(BvElimDedup) == 16, \"BvElimDedup must be 16B\");

struct BvElimCtx {
  ArenaBump arena;
  bv::ProbView pv;
  DagView dag;
  const u8 *orig_prob;
  u64 orig_plen;
  u32 orig_ns;
  u32 orig_nsy;
  u32 orig_nn;
  u32 orig_np;
  u32 orig_nlit;
  u32 orig_na;
  u32 orig_nlem;
  u32 orig_ndt;
  u32 *extra_conjs;
  u32 *cert_conjs;
  BvElimStep *steps;
  BvElimDedup *dedup;
  u8  *cc_aux;
  u32 n_extra;
  u32 cap_extra;
  u32 n_steps;
  u32 cap_steps;
  u32 dedup_cap;
  u32 dedup_mask;
  u32 n_cc_aux;
  u32 cap_cc_aux;
  u32 has_unprov;
  u32 approx_sat;
  u32 oom;
  u32 last_root_lit;
  u32 last_dlen;
  u64 last_dstart;
  u64 last_kcap;
  u32 scr_lits[12];
  u32 scr_map[18];
  u32 scr_eqs[16];
  u32 scr_cc[96];
  u64 wp2[2];
};

struct AbvVal {
  u32 kind;
  u32 width;
  u32 off;
  u32 n_limbs;
};

struct AbvArrPair {
  u32 idx_off;
  u32 val_off;
};

struct AbvArrMap {
  u32 arr_sid;
  u32 idx_limbs;
  u32 elem_limbs;
  u32 def_off;
  u32 pairs_off;
  u32 n_pairs;
};

struct AbvUfTab {
  u32 arity;
  u32 nrows;
  u32 row_limbs;
  u32 arg_limbs;
  u32 data_off;
};

struct AbvEvalSt {
  ArenaBump arena;
  bv::ProbView pv;
  AbvVal *vals;
  AbvVal *sym_vals;
  AbvUfTab *uf_tabs;
  u64 *limbs;
  AbvArrMap *arr_maps;
  AbvArrPair *arr_pairs;
  u32 *tid_vslot;
  u32 *arr_uf;
  u32 *cls_const;
  u32 *cls_store;
  u32 *cls_map;
  u8  *cls_done;
  u8  *reach;
  u32 n_limbs;
  u32 cap_limbs;
  u32 n_arr_maps;
  u32 cap_arr_maps;
  u32 n_arr_pairs;
  u32 cap_arr_pairs;
  u32 oom;
};

static inline void abv_set_bool(AbvVal &v, u32 b) {
  v.kind = AVAL_BOOL; v.width = b; v.off = 0u; v.n_limbs = 0u;
}

static inline void abv_set_bv(AbvVal &v, u32 w, u32 off, u32 nl) {
  v.kind = AVAL_BV; v.width = w; v.off = off; v.n_limbs = nl;
}

static inline void abv_set_arr(AbvVal &v, u32 mid) {
  v.kind = AVAL_ARR; v.width = 0u; v.off = mid; v.n_limbs = 0u;
}

static inline void abv_copy_val(AbvVal &dst, AbvVal const &src) {
  dst.kind = src.kind; dst.width = src.width; dst.off = src.off; dst.n_limbs = src.n_limbs;
}

static inline u32 abv_limbs_for_sort(bv::ProbView const &pv, u32 sid) {
  u32 sk = pv.sort_kind(sid);
  if (sk == SORT_BOOL) { return 1u; }
  if (sk == SORT_BV) { return (pv.sort_a(sid) + 63u) >> 6; }
  return 0u;
}

static inline bool abv_limbs_eq(const u64 *a, const u64 *b, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) {
    if (a[i] != b[i]) { return false; }
  }
  return true;
}

static inline u32 abv_get_bit(const u64 *p, u32 w, u32 b) {
  return (b < w) ? static_cast<u32>((p[b >> 6] >> (b & 63u)) & 1ULL) : 0u;
}

static inline void abv_set_bit(u64 *p, u32 b, u32 v) {
  u64 m = 1ULL << (b & 63u);
  if (v != 0u) { p[b >> 6] = p[b >> 6] | m; }
  else { p[b >> 6] = p[b >> 6] & (~m); }
}

static inline void abv_mask_top(u64 *p, u32 w, u32 nl) {
  u32 r = w & 63u;
  if (nl > 0u && r != 0u) { p[nl - 1u] = p[nl - 1u] & ((1ULL << r) - 1ULL); }
}

bool abv_init_eval_st(AbvEvalSt &st, const u8 *prob_ptr, u64 prob_len,
                      u8 *work_ptr, u64 work_cap);
u32  abv_alloc_limbs(AbvEvalSt &st, u32 nl);
i32  abv_ucmp(const u64 *a, const u64 *b, u32 nl);
u32  abv_add(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl);
void abv_sub(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl);
void abv_mul(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl);
bool abv_proj_int_to_limbs(AbvEvalSt &st, u32 int_tid, u32 tw, bool want_sgn, u32 out);
void abv_eval_bv_op(AbvEvalSt &st, u32 tid, u32 op, u32 w);
void abv_eval_bv_or_bool_core(AbvEvalSt &st, u32 tid);
u32  abv_val_to_limb_off(AbvEvalSt &st, AbvVal const &v);
u32  abv_mk_arr_map(AbvEvalSt &st, u32 asid, u32 def_off, u32 base_mid,
                    u32 set_ioff, u32 set_voff);
u32  abv_arr_lookup(AbvEvalSt const &st, u32 mid, u32 ioff);
bool abv_arr_maps_eq(AbvEvalSt const &st, u32 m1, u32 m2);
u64  abv_emit_model_from_kissat(const u8 *ext_prob, u64 ext_plen, u32 orig_nsy,
                                const u8 *bvp32_ptr, const u8 *ks_work,
                                const u64 *out_and_scratch_pair);

} // namespace sundance::bvelim

#endif
"

/-! ## 2a. Arbitrary-Width `BitVec` Term Evaluator (`bv_elim_bv_ops`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_elim_bv_ops "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

u32 abv_alloc_limbs(AbvEvalSt &st, u32 nl) {
  if (nl == 0u) { nl = 1u; }
  if (st.oom != 0u || nl > st.cap_limbs - st.n_limbs) { st.oom = 1u; return 0u; }
  u32 off = st.n_limbs;
  st.n_limbs = off + nl;
  for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[off + i] = 0ULL; }
  return off;
}

static inline bool abv_is_zero(const u64 *p, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { if (p[i] != 0ULL) { return false; } }
  return true;
}

i32 abv_ucmp(const u64 *a, const u64 *b, u32 nl) {
  u32 i = nl;
  while (i > 0u) {
    i = i - 1u;
    if (a[i] < b[i]) { return -1; }
    if (a[i] > b[i]) { return 1; }
  }
  return 0;
}

u32 abv_add(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl) {
  u64 c = 0ULL;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    u64 s1 = a[i] + b[i]; u64 c1 = (s1 < a[i]) ? 1ULL : 0ULL;
    u64 s2 = s1 + c;      u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
    dst[i] = s2; c = c1 | c2;
  }
  u32 r = w & 63u;
  u32 cout = (r == 0u) ? static_cast<u32>(c) : static_cast<u32>((dst[nl - 1u] >> r) & 1ULL);
  abv_mask_top(dst, w, nl);
  return cout;
}

static void abv_neg(u64 *dst, const u64 *a, u32 w, u32 nl) {
  u64 c = 1ULL;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    u64 inv = ~a[i]; u64 s = inv + c; c = (s < inv) ? 1ULL : 0ULL; dst[i] = s;
  }
  abv_mask_top(dst, w, nl);
}

void abv_sub(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl) {
  u64 c = 1ULL;
  for (u32 i = 0u; i < nl; i = i + 1u) {
    u64 inv = ~b[i];
    u64 s1 = a[i] + inv; u64 c1 = (s1 < a[i]) ? 1ULL : 0ULL;
    u64 s2 = s1 + c;     u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
    dst[i] = s2; c = c1 | c2;
  }
  abv_mask_top(dst, w, nl);
}

void abv_mul(u64 *dst, const u64 *a, const u64 *b, u32 w, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { dst[i] = 0ULL; }
  for (u32 bit = 0u; bit < w; bit = bit + 1u) {
    if (abv_get_bit(b, w, bit) == 0u) { continue; }
    u64 c = 0ULL; u32 ws = bit >> 6; u32 bs = bit & 63u;
    for (u32 i = 0u; i + ws < nl; i = i + 1u) {
      u64 sh = (bs == 0u) ? a[i] : ((a[i] << bs) | ((i > 0u) ? (a[i - 1u] >> (64u - bs)) : 0ULL));
      u64 cur = dst[i + ws];
      u64 s1 = cur + sh; u64 c1 = (s1 < cur) ? 1ULL : 0ULL;
      u64 s2 = s1 + c;   u64 c2 = (s2 < s1) ? 1ULL : 0ULL;
      dst[i + ws] = s2; c = c1 | c2;
    }
  }
  abv_mask_top(dst, w, nl);
}

static void abv_udivrem(u64 *q, u64 *r, const u64 *a, const u64 *b, u32 w, u32 nl) {
  for (u32 i = 0u; i < nl; i = i + 1u) { q[i] = 0ULL; r[i] = 0ULL; }
  if (abv_is_zero(b, nl)) {
    for (u32 i = 0u; i < nl; i = i + 1u) { q[i] = ~0ULL; r[i] = a[i]; }
    abv_mask_top(q, w, nl);
    return;
  }
  u32 bit = w;
  while (bit > 0u) {
    bit = bit - 1u;
    for (u32 i = nl; i > 0u; i = i - 1u) {
      u32 idx = i - 1u;
      r[idx] = (r[idx] << 1) | ((idx > 0u) ? (r[idx - 1u] >> 63) : 0ULL);
    }
    r[0] = r[0] | static_cast<u64>(abv_get_bit(a, w, bit));
    abv_mask_top(r, w, nl);
    if (abv_ucmp(r, b, nl) >= 0) {
      abv_sub(r, r, b, w, nl);
      abv_set_bit(q, bit, 1u);
    }
  }
}

static u64 abv_read_int_u64(bv::ProbView const &pv, u32 tid) {
  u32 op = pv.node_op(tid); u32 ar = pv.node_ar(tid);
  if (op == bv::NOP_INT_POS && ar == bv::AR_LITERAL) {
    u32 nl = pv.node_a1(tid);
    if (nl == 0u) { return 0ULL; }
    if (nl == 1u) { return pv.get_lit(pv.node_a0(tid)); }
  }
  if (op == bv::NOP_BVSIZE && ar == bv::AR_INLINE1) {
    u32 ch = pv.node_a0(tid);
    if (pv.node_sort_kind(ch) == SORT_BV) { return static_cast<u64>(pv.node_bv_width(ch)); }
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

static u32 abv_mod_int_w(bv::ProbView const &pv, u32 tid, u32 mod_w) {
  u64 rem = 0ULL; u64 mw = static_cast<u64>(mod_w); u64 two32 = 0x100000000ULL % mw;
  u32 a0 = pv.node_a0(tid); u32 k = pv.node_a1(tid);
  while (k > 0u) {
    k = k - 1u; u64 limb = pv.get_lit(a0 + k);
    rem = ((rem * two32) + ((limb >> 32) % mw)) % mw;
    rem = ((rem * two32) + ((limb & 0xFFFFFFFFULL) % mw)) % mw;
  }
  return static_cast<u32>(rem);
}

bool abv_proj_int_to_limbs(AbvEvalSt &st, u32 int_tid, u32 tw, bool want_sgn, u32 out) {
  u32 op = st.pv.node_op(int_tid); u32 ar = st.pv.node_ar(int_tid);
  u32 a0 = st.pv.node_a0(int_tid); u32 a1 = st.pv.node_a1(int_tid);
  u32 nl = (tw + 63u) >> 6;
  if ((op == bv::NOP_INT_POS || op == bv::NOP_INT_NEG) && ar == bv::AR_LITERAL) {
    for (u32 i = 0u; i < nl && i < a1; i = i + 1u) { st.limbs[out + i] = st.pv.get_lit(a0 + i); }
    abv_mask_top(st.limbs + out, tw, nl);
    if (op == bv::NOP_INT_NEG) { abv_neg(st.limbs + out, st.limbs + out, tw, nl); }
    return true;
  }
  if (op == bv::NOP_BVSIZE && ar == bv::AR_INLINE1) {
    if (st.pv.node_sort_kind(a0) != SORT_BV) { return false; }
    st.limbs[out] = static_cast<u64>(st.pv.node_bv_width(a0));
    abv_mask_top(st.limbs + out, tw, nl);
    return true;
  }
  if ((op == bv::NOP_UBV_TO_INT || op == bv::NOP_SBV_TO_INT) && ar == bv::AR_INLINE1) {
    AbvVal const &sv = st.vals[a0];
    if (sv.kind != AVAL_BV) { return false; }
    bool is_sgn = (op == bv::NOP_SBV_TO_INT) || (want_sgn && op != bv::NOP_UBV_TO_INT);
    u32 sbit = is_sgn ? abv_get_bit(st.limbs + sv.off, sv.width, sv.width - 1u) : 0u;
    for (u32 b = 0u; b < tw; b = b + 1u) {
      u32 bv = (b < sv.width) ? abv_get_bit(st.limbs + sv.off, sv.width, b) : sbit;
      abv_set_bit(st.limbs + out, b, bv);
    }
    abv_mask_top(st.limbs + out, tw, nl);
    return true;
  }
  return false;
}

void abv_eval_bv_op(AbvEvalSt &st, u32 tid, u32 op, u32 w) {
  u32 nl = (w + 63u) >> 6; u32 nc = st.pv.child_count(tid);
  if (op == bv::NOP_BV_LIT && st.pv.node_ar(tid) == bv::AR_LITERAL) {
    u32 off = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    u32 a0 = st.pv.node_a0(tid); u32 kl = st.pv.node_a1(tid);
    for (u32 i = 0u; i < nl && i < kl; i = i + 1u) { st.limbs[off + i] = st.pv.get_lit(a0 + i); }
    abv_mask_top(st.limbs + off, w, nl);
    abv_set_bv(st.vals[tid], w, off, nl); return;
  }
  if (op == bv::NOP_INT_TO_BV && nc == 2u) {
    u32 off = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    if (abv_proj_int_to_limbs(st, st.pv.child_at(tid, 1u), w, true, off)) {
      abv_set_bv(st.vals[tid], w, off, nl);
    }
    return;
  }
  if ((op == 0x0040u || op == 0x0041u) && nc == 1u) {
    AbvVal const &v0 = st.vals[st.pv.child_at(tid, 0u)];
    if (v0.kind != AVAL_BV || v0.width != w) { return; }
    u32 off = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    if (op == 0x0040u) {
      for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[off + i] = ~st.limbs[v0.off + i]; }
      abv_mask_top(st.limbs + off, w, nl);
    } else { abv_neg(st.limbs + off, st.limbs + v0.off, w, nl); }
    abv_set_bv(st.vals[tid], w, off, nl); return;
  }
  if ((op == 0x0043u || op == 0x0044u || op == 0x0045u || op == 0x0049u || op == 0x004Bu) &&
      nc >= 1u) {
    AbvVal const &v0 = st.vals[st.pv.child_at(tid, 0u)];
    if (v0.kind != AVAL_BV || v0.width != w) { return; }
    u32 acc = abv_alloc_limbs(st, nl); u32 tmp = abv_alloc_limbs(st, nl);
    if (st.oom != 0u) { return; }
    for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[acc + i] = st.limbs[v0.off + i]; }
    for (u32 k = 1u; k < nc; k = k + 1u) {
      AbvVal const &vk = st.vals[st.pv.child_at(tid, k)];
      if (vk.kind != AVAL_BV || vk.width != w) { return; }
      if (op == 0x0043u) {
        for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[acc + i] &= st.limbs[vk.off + i]; }
      } else if (op == 0x0044u) {
        for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[acc + i] |= st.limbs[vk.off + i]; }
      } else if (op == 0x0045u) {
        for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[acc + i] ^= st.limbs[vk.off + i]; }
      } else if (op == 0x0049u) {
        abv_add(st.limbs + tmp, st.limbs + acc, st.limbs + vk.off, w, nl);
        for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[acc + i] = st.limbs[tmp + i]; }
      } else {
        abv_mul(st.limbs + tmp, st.limbs + acc, st.limbs + vk.off, w, nl);
        for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[acc + i] = st.limbs[tmp + i]; }
      }
    }
    abv_mask_top(st.limbs + acc, w, nl);
    abv_set_bv(st.vals[tid], w, acc, nl); return;
  }
  if (op >= 0x0046u && op <= 0x0054u && nc == 2u) {
    AbvVal const &a = st.vals[st.pv.child_at(tid, 0u)];
    AbvVal const &b = st.vals[st.pv.child_at(tid, 1u)];
    if (a.kind != AVAL_BV || b.kind != AVAL_BV || a.width != b.width) { return; }
    if (op == 0x0054u && w == 1u) {
      u32 off = abv_alloc_limbs(st, 1u); if (st.oom != 0u) { return; }
      st.limbs[off] = abv_limbs_eq(st.limbs + a.off, st.limbs + b.off, a.n_limbs) ? 1ULL : 0ULL;
      abv_set_bv(st.vals[tid], 1u, off, 1u); return;
    }
    if (a.width != w) { return; }
    u32 out = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    const u64 *pa = st.limbs + a.off; const u64 *pb = st.limbs + b.off;
    if (op >= 0x0046u && op <= 0x0048u) {
      for (u32 i = 0u; i < nl; i = i + 1u) {
        u64 g = (op == 0x0046u) ? (pa[i] & pb[i])
                                : ((op == 0x0047u) ? (pa[i] | pb[i]) : (pa[i] ^ pb[i]));
        st.limbs[out + i] = ~g;
      }
      abv_mask_top(st.limbs + out, w, nl);
    } else if (op == 0x004Au) {
      abv_sub(st.limbs + out, pa, pb, w, nl);
    } else if (op >= 0x004Cu && op <= 0x0050u) {
      u32 qo = abv_alloc_limbs(st, nl); u32 ro = abv_alloc_limbs(st, nl);
      u32 ax = abv_alloc_limbs(st, nl); u32 bx = abv_alloc_limbs(st, nl);
      if (st.oom != 0u) { return; }
      pa = st.limbs + a.off; pb = st.limbs + b.off;
      if (op == 0x004Cu || op == 0x004Du) {
        abv_udivrem(st.limbs + qo, st.limbs + ro, pa, pb, w, nl);
        out = (op == 0x004Cu) ? qo : ro;
      } else {
        u32 sa = abv_get_bit(pa, w, w - 1u); u32 sb = abv_get_bit(pb, w, w - 1u);
        for (u32 i = 0u; i < nl; i = i + 1u) {
          st.limbs[ax + i] = pa[i]; st.limbs[bx + i] = pb[i];
        }
        if (sa != 0u) { abv_neg(st.limbs + ax, pa, w, nl); }
        if (sb != 0u) { abv_neg(st.limbs + bx, pb, w, nl); }
        abv_udivrem(st.limbs + qo, st.limbs + ro, st.limbs + ax, st.limbs + bx, w, nl);
        if (op == 0x004Eu) {
          if (abv_is_zero(pb, nl)) {
            if (sa != 0u) { st.limbs[out] = 1ULL; }
            else { for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[out + i] = st.limbs[qo + i]; } }
          } else if (sa != sb) { abv_neg(st.limbs + out, st.limbs + qo, w, nl); }
          else { for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[out + i] = st.limbs[qo + i]; } }
        } else if (op == 0x004Fu) {
          if (sa != 0u) { abv_neg(st.limbs + out, st.limbs + ro, w, nl); }
          else { for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[out + i] = st.limbs[ro + i]; } }
        } else {
          if (abv_is_zero(pb, nl)) {
            for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[out + i] = pa[i]; }
          } else if (abv_is_zero(st.limbs + ro, nl)) {
            for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[out + i] = 0ULL; }
          } else if (sa == 0u && sb == 0u) {
            for (u32 i = 0u; i < nl; i = i + 1u) { st.limbs[out + i] = st.limbs[ro + i]; }
          } else if (sa != 0u && sb == 0u) {
            abv_sub(st.limbs + out, pb, st.limbs + ro, w, nl);
          } else if (sa == 0u && sb != 0u) {
            abv_add(st.limbs + out, st.limbs + ro, pb, w, nl);
          } else { abv_neg(st.limbs + out, st.limbs + ro, w, nl); }
        }
      }
    } else {
      bool big = (pb[0] >= static_cast<u64>(w));
      for (u32 i = 1u; i < nl; i = i + 1u) { if (pb[i] != 0ULL) { big = true; } }
      u32 sh = big ? w : static_cast<u32>(pb[0]);
      u32 sbit = abv_get_bit(pa, w, w - 1u);
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        u32 bv = (op == 0x0051u) ? ((b2 >= sh) ? abv_get_bit(pa, w, b2 - sh) : 0u)
               : ((b2 + sh < w) ? abv_get_bit(pa, w, b2 + sh) : ((op == 0x0052u) ? 0u : sbit));
        abv_set_bit(st.limbs + out, b2, bv);
      }
    }
    abv_set_bv(st.vals[tid], w, out, nl); return;
  }
  if (op == 0x0055u && nc >= 2u) {
    u32 out = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    u32 cur_hi = w;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      AbvVal const &vk = st.vals[st.pv.child_at(tid, k)];
      if (vk.kind != AVAL_BV || vk.width > cur_hi) { return; }
      cur_hi = cur_hi - vk.width;
      for (u32 b2 = 0u; b2 < vk.width; b2 = b2 + 1u) {
        abv_set_bit(st.limbs + out, cur_hi + b2, abv_get_bit(st.limbs + vk.off, vk.width, b2));
      }
    }
    if (cur_hi == 0u) { abv_set_bv(st.vals[tid], w, out, nl); }
    return;
  }
  if (op == 0x0056u && nc == 3u) {
    u64 hi = abv_read_int_u64(st.pv, st.pv.child_at(tid, 0u));
    u64 lo = abv_read_int_u64(st.pv, st.pv.child_at(tid, 1u));
    AbvVal const &vx = st.vals[st.pv.child_at(tid, 2u)];
    if (hi == 0xFFFFFFFFFFFFFFFFULL || lo == 0xFFFFFFFFFFFFFFFFULL || vx.kind != AVAL_BV) {
      return;
    }
    if (lo > hi || hi >= vx.width || (hi - lo + 1ULL) != w) { return; }
    u32 out = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
      abv_set_bit(st.limbs + out, b2,
                  abv_get_bit(st.limbs + vx.off, vx.width, static_cast<u32>(lo) + b2));
    }
    abv_set_bv(st.vals[tid], w, out, nl); return;
  }
  if (op >= 0x0057u && op <= 0x005Bu && nc == 2u) {
    u32 kt = st.pv.child_at(tid, 0u); AbvVal const &vx = st.vals[st.pv.child_at(tid, 1u)];
    if (vx.kind != AVAL_BV) { return; }
    u32 out = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
    if (op == 0x0057u || op == 0x0058u) {
      u64 k64 = abv_read_int_u64(st.pv, kt);
      if (k64 == 0xFFFFFFFFFFFFFFFFULL || vx.width + k64 != w) { return; }
      u32 sbit = (op == 0x0058u) ? abv_get_bit(st.limbs + vx.off, vx.width, vx.width - 1u) : 0u;
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        abv_set_bit(st.limbs + out, b2,
                    (b2 < vx.width) ? abv_get_bit(st.limbs + vx.off, vx.width, b2) : sbit);
      }
    } else if (op == 0x0059u) {
      u64 k64 = abv_read_int_u64(st.pv, kt);
      if (k64 == 0xFFFFFFFFFFFFFFFFULL || vx.width * k64 != w) { return; }
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        abv_set_bit(st.limbs + out, b2, abv_get_bit(st.limbs + vx.off, vx.width, b2 % vx.width));
      }
    } else {
      if (vx.width != w || st.pv.node_op(kt) != bv::NOP_INT_POS) { return; }
      u32 rem = abv_mod_int_w(st.pv, kt, w);
      u32 lrot = (op == 0x005Au) ? rem : ((w - rem) % w);
      for (u32 b2 = 0u; b2 < w; b2 = b2 + 1u) {
        abv_set_bit(st.limbs + out, (b2 + lrot) % w, abv_get_bit(st.limbs + vx.off, w, b2));
      }
    }
    abv_set_bv(st.vals[tid], w, out, nl);
  }
}

} // namespace sundance::bvelim
"

/-! ## 2b. `BitVec` Predicates, `Bool` Connectives & Workspace Init (`bv_elim_bv_preds`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_elim_bv_preds "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

static u64 abv_int_safe_w(bv::ProbView const &pv, u32 tid) {
  u32 op = pv.node_op(tid); u32 ar = pv.node_ar(tid);
  if (op == bv::NOP_UBV_TO_INT && ar == bv::AR_INLINE1) {
    return static_cast<u64>(pv.node_bv_width(pv.node_a0(tid)) + 1u);
  }
  if (op == bv::NOP_SBV_TO_INT && ar == bv::AR_INLINE1) {
    return static_cast<u64>(pv.node_bv_width(pv.node_a0(tid)) + 1u) | (1ULL << 32);
  }
  if (op == bv::NOP_BVSIZE && ar == bv::AR_INLINE1) { return 33ULL; }
  if ((op == bv::NOP_INT_POS || op == bv::NOP_INT_NEG) && ar == bv::AR_LITERAL) {
    u64 sgn = (op == bv::NOP_INT_NEG) ? (1ULL << 32) : 0ULL;
    u32 a1 = pv.node_a1(tid);
    return ((a1 == 0u) ? 2ULL : (static_cast<u64>(a1) * 64ULL + 2ULL)) | sgn;
  }
  return 0ULL;
}

static void abv_eval_bv_pred(AbvEvalSt &st, u32 tid, u32 op) {
  u32 nc = st.pv.child_count(tid);
  if (op == 0x0042u && nc == 1u) {
    AbvVal const &a = st.vals[st.pv.child_at(tid, 0u)];
    if (a.kind != AVAL_BV) { return; }
    bool is_min = (abv_get_bit(st.limbs + a.off, a.width, a.width - 1u) != 0u);
    for (u32 b2 = 0u; b2 + 1u < a.width && is_min; b2 = b2 + 1u) {
      if (abv_get_bit(st.limbs + a.off, a.width, b2) != 0u) { is_min = false; }
    }
    abv_set_bool(st.vals[tid], is_min ? 1u : 0u); return;
  }
  if (nc != 2u) { return; }
  AbvVal const &a = st.vals[st.pv.child_at(tid, 0u)];
  AbvVal const &b = st.vals[st.pv.child_at(tid, 1u)];
  if (a.kind != AVAL_BV || b.kind != AVAL_BV || a.width != b.width) { return; }
  u32 w = a.width; u32 nl = a.n_limbs;
  if (op >= 0x005Cu && op <= 0x0063u) {
    u32 sa = abv_get_bit(st.limbs + a.off, w, w - 1u);
    u32 sb = abv_get_bit(st.limbs + b.off, w, w - 1u);
    i32 uc = abv_ucmp(st.limbs + a.off, st.limbs + b.off, nl);
    i32 sc = (sa != sb) ? ((sa != 0u) ? -1 : 1) : uc;
    i32 c = (op <= 0x005Fu) ? uc : sc;
    bool r = (op == 0x005Cu || op == 0x0060u) ? (c < 0)
           : ((op == 0x005Du || op == 0x0061u) ? (c <= 0)
           : ((op == 0x005Eu || op == 0x0062u) ? (c > 0) : (c >= 0)));
    abv_set_bool(st.vals[tid], r ? 1u : 0u); return;
  }
  u32 t = abv_alloc_limbs(st, nl * 2u + 1u); if (st.oom != 0u) { return; }
  const u64 *pa = st.limbs + a.off; const u64 *pb = st.limbs + b.off;
  bool ov = false;
  if (op == 0x0064u) { ov = (abv_add(st.limbs + t, pa, pb, w, nl) != 0u); }
  else if (op == 0x0065u) {
    abv_add(st.limbs + t, pa, pb, w, nl);
    u32 sa = abv_get_bit(pa, w, w - 1u); u32 sb = abv_get_bit(pb, w, w - 1u);
    ov = (sa == sb) && (abv_get_bit(st.limbs + t, w, w - 1u) != sa);
  } else if (op == 0x0068u) { ov = (abv_ucmp(pa, pb, nl) < 0); }
  else if (op == 0x0069u) {
    abv_sub(st.limbs + t, pa, pb, w, nl);
    u32 sa = abv_get_bit(pa, w, w - 1u); u32 sb = abv_get_bit(pb, w, w - 1u);
    ov = (sa != sb) && (abv_get_bit(st.limbs + t, w, w - 1u) != sa);
  } else if (op == 0x0066u || op == 0x0067u) {
    u32 w2 = w * 2u; u32 nl2 = (w2 + 63u) >> 6;
    u32 xa = abv_alloc_limbs(st, nl2); u32 xb = abv_alloc_limbs(st, nl2);
    u32 pr = abv_alloc_limbs(st, nl2); if (st.oom != 0u) { return; }
    pa = st.limbs + a.off; pb = st.limbs + b.off;
    u32 sa = (op == 0x0067u) ? abv_get_bit(pa, w, w - 1u) : 0u;
    u32 sb = (op == 0x0067u) ? abv_get_bit(pb, w, w - 1u) : 0u;
    for (u32 b2 = 0u; b2 < w2; b2 = b2 + 1u) {
      abv_set_bit(st.limbs + xa, b2, (b2 < w) ? abv_get_bit(pa, w, b2) : sa);
      abv_set_bit(st.limbs + xb, b2, (b2 < w) ? abv_get_bit(pb, w, b2) : sb);
    }
    abv_mul(st.limbs + pr, st.limbs + xa, st.limbs + xb, w2, nl2);
    u32 fill = (op == 0x0067u) ? abv_get_bit(st.limbs + pr, w2, w - 1u) : 0u;
    for (u32 b2 = w; b2 < w2; b2 = b2 + 1u) {
      if (abv_get_bit(st.limbs + pr, w2, b2) != fill) { ov = true; break; }
    }
  } else if (op == 0x006Au) {
    bool a_min = (abv_get_bit(pa, w, w - 1u) != 0u);
    for (u32 b2 = 0u; b2 + 1u < w && a_min; b2 = b2 + 1u) {
      if (abv_get_bit(pa, w, b2) != 0u) { a_min = false; }
    }
    bool b_m1 = true;
    for (u32 b2 = 0u; b2 < w && b_m1; b2 = b2 + 1u) {
      if (abv_get_bit(pb, w, b2) == 0u) { b_m1 = false; }
    }
    ov = a_min && b_m1;
  } else { return; }
  abv_set_bool(st.vals[tid], ov ? 1u : 0u);
}

void abv_eval_bv_or_bool_core(AbvEvalSt &st, u32 tid) {
  u32 op = st.pv.node_op(tid); u32 ar = st.pv.node_ar(tid);
  u32 sk = st.pv.node_sort_kind(tid); u32 nc = st.pv.child_count(tid);
  if (op == bv::NOP_BOOL_TRUE && ar == 0u) { abv_set_bool(st.vals[tid], 1u); return; }
  if (op == bv::NOP_BOOL_FALSE && ar == 0u) { abv_set_bool(st.vals[tid], 0u); return; }
  if (op == bv::NOP_PURIFY && nc == 1u) {
    abv_copy_val(st.vals[tid], st.vals[st.pv.child_at(tid, 0u)]); return;
  }
  if (op == bv::NOP_NOT && nc == 1u) {
    AbvVal const &v0 = st.vals[st.pv.child_at(tid, 0u)];
    if (v0.kind == AVAL_BOOL) { abv_set_bool(st.vals[tid], 1u - v0.width); }
    return;
  }
  if ((op == bv::NOP_AND || op == bv::NOP_OR || op == bv::NOP_XOR) && nc >= 1u) {
    u32 acc = (op == bv::NOP_AND) ? 1u : 0u;
    for (u32 k = 0u; k < nc; k = k + 1u) {
      AbvVal const &vk = st.vals[st.pv.child_at(tid, k)];
      if (vk.kind != AVAL_BOOL) { return; }
      if (op == bv::NOP_AND) { acc = acc & vk.width; }
      else if (op == bv::NOP_OR) { acc = acc | vk.width; }
      else { acc = acc ^ vk.width; }
    }
    abv_set_bool(st.vals[tid], acc); return;
  }
  if (op == bv::NOP_IMPLIES && nc == 2u) {
    AbvVal const &a = st.vals[st.pv.child_at(tid, 0u)];
    AbvVal const &b = st.vals[st.pv.child_at(tid, 1u)];
    if (a.kind == AVAL_BOOL && b.kind == AVAL_BOOL) {
      abv_set_bool(st.vals[tid], ((a.width == 0u) || (b.width != 0u)) ? 1u : 0u);
    }
    return;
  }
  if (op == bv::NOP_ITE && nc == 3u) {
    AbvVal const &c = st.vals[st.pv.child_at(tid, 0u)];
    if (c.kind == AVAL_BOOL) {
      abv_copy_val(st.vals[tid], st.vals[st.pv.child_at(tid, (c.width != 0u) ? 1u : 2u)]);
    }
    return;
  }
  if ((op >= bv::NOP_INT_LE && op <= bv::NOP_INT_GT) ||
      (op == bv::NOP_EQ && nc == 2u && st.pv.node_sort_kind(st.pv.child_at(tid, 0u)) == SORT_INT)) {
    if (nc != 2u) { return; }
    u32 c0 = st.pv.child_at(tid, 0u); u32 c1 = st.pv.child_at(tid, 1u);
    u64 pk0 = abv_int_safe_w(st.pv, c0); u64 pk1 = abv_int_safe_w(st.pv, c1);
    u32 w0 = static_cast<u32>(pk0 & 0xFFFFFFFFULL); u32 w1 = static_cast<u32>(pk1 & 0xFFFFFFFFULL);
    u32 w = (w0 > w1) ? w0 : w1; bool sgn = ((pk0 | pk1) >> 32) != 0ULL;
    if (w == 0u || w > bv::MAX_BV_WIDTH) { return; }
    u32 nl = (w + 63u) >> 6;
    u32 o0 = abv_alloc_limbs(st, nl); u32 o1 = abv_alloc_limbs(st, nl);
    if (st.oom != 0u || !abv_proj_int_to_limbs(st, c0, w, sgn, o0) ||
        !abv_proj_int_to_limbs(st, c1, w, sgn, o1)) { return; }
    i32 uc = abv_ucmp(st.limbs + o0, st.limbs + o1, nl);
    u32 s0 = abv_get_bit(st.limbs + o0, w, w - 1u); u32 s1 = abv_get_bit(st.limbs + o1, w, w - 1u);
    i32 cmp = (!sgn || s0 == s1) ? uc : ((s0 != 0u) ? -1 : 1);
    bool r = (op == bv::NOP_EQ) ? (cmp == 0)
           : ((op == bv::NOP_INT_LT) ? (cmp < 0)
           : ((op == bv::NOP_INT_LE) ? (cmp <= 0)
           : ((op == bv::NOP_INT_GT) ? (cmp > 0) : (cmp >= 0))));
    abv_set_bool(st.vals[tid], r ? 1u : 0u); return;
  }
  if (sk == SORT_BV && (op == bv::NOP_BV_LIT || (op >= 0x0040u && op <= 0x006Bu))) {
    abv_eval_bv_op(st, tid, op, st.pv.node_bv_width(tid)); return;
  }
  if (sk == SORT_BOOL && (op == 0x0042u || (op >= 0x005Cu && op <= 0x006Au))) {
    abv_eval_bv_pred(st, tid, op);
  }
}

bool abv_init_eval_st(AbvEvalSt &st, const u8 *prob_ptr, u64 prob_len,
                      u8 *work_ptr, u64 work_cap) {
  if (!bv::parse_and_validate_prob(prob_ptr, prob_len, st.pv)) { return false; }
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + 4096ULL) { return false; }
  st.arena.init(reinterpret_cast<u8 *>(waddr), work_cap - pad);
  u32 nn = st.pv.n_nodes + 1u; u32 nsy = st.pv.n_syms + 1u;
  st.vals      = reinterpret_cast<AbvVal *>(st.arena.alloc_bytes(nn * 16ULL, 8ULL));
  st.sym_vals  = reinterpret_cast<AbvVal *>(st.arena.alloc_bytes(nsy * 16ULL, 8ULL));
  st.uf_tabs   = reinterpret_cast<AbvUfTab *>(st.arena.alloc_bytes(nsy * 20ULL, 8ULL));
  st.tid_vslot = reinterpret_cast<u32 *>(st.arena.alloc_bytes(nn * 4ULL, 4ULL));
  st.arr_uf    = reinterpret_cast<u32 *>(st.arena.alloc_bytes(nn * 4ULL, 4ULL));
  st.cls_const = reinterpret_cast<u32 *>(st.arena.alloc_bytes(nn * 4ULL, 4ULL));
  st.cls_store = reinterpret_cast<u32 *>(st.arena.alloc_bytes(nn * 4ULL, 4ULL));
  st.cls_map   = reinterpret_cast<u32 *>(st.arena.alloc_bytes(nn * 4ULL, 4ULL));
  st.cls_done  = st.arena.alloc_bytes(static_cast<u64>(nn), 4ULL);
  st.reach     = st.arena.alloc_bytes(static_cast<u64>(nn), 4ULL);
  if (st.vals == nullptr || st.sym_vals == nullptr || st.uf_tabs == nullptr ||
      st.tid_vslot == nullptr || st.arr_uf == nullptr || st.cls_const == nullptr ||
      st.cls_store == nullptr || st.cls_map == nullptr || st.cls_done == nullptr ||
      st.reach == nullptr) {
    return false;
  }
  for (u32 i = 0u; i < st.pv.n_nodes; i = i + 1u) { st.reach[i] = 0u; }
  for (u32 a = 0u; a < st.pv.n_asserts; a = a + 1u) { st.reach[st.pv.get_assert(a)] = 1u; }
  u32 r_i = st.pv.n_nodes;
  while (r_i > 0u) {
    r_i = r_i - 1u;
    if (st.reach[r_i] == 0u) { continue; }
    u32 nc = st.pv.child_count(r_i);
    for (u32 k = 0u; k < nc; k = k + 1u) { st.reach[st.pv.child_at(r_i, k)] = 1u; }
  }
  u64 rem = st.arena.cap - st.arena.used;
  if (rem < 2048ULL) { return false; }
  u32 cap_m = static_cast<u32>(bv::align8_u64(rem >> 3) / sizeof(AbvArrMap));
  u32 cap_p = static_cast<u32>(bv::align8_u64(rem >> 2) / sizeof(AbvArrPair));
  if (cap_m < 8u || cap_p < 16u) { return false; }
  st.arr_maps  = reinterpret_cast<AbvArrMap *>(st.arena.alloc_bytes(cap_m * 24ULL, 8ULL));
  st.arr_pairs = reinterpret_cast<AbvArrPair *>(st.arena.alloc_bytes(cap_p * 8ULL, 8ULL));
  u64 limb_b = (st.arena.cap > st.arena.used + 64ULL)
                 ? ((st.arena.cap - st.arena.used - 16ULL) & ~7ULL) : 0ULL;
  u32 cap_l = static_cast<u32>(limb_b >> 3);
  if (cap_l < 64u || st.arr_maps == nullptr || st.arr_pairs == nullptr) { return false; }
  st.limbs = reinterpret_cast<u64 *>(st.arena.alloc_bytes(static_cast<u64>(cap_l) * 8ULL, 8ULL));
  if (st.limbs == nullptr) { return false; }
  st.n_limbs = 0u; st.cap_limbs = cap_l;
  st.n_arr_maps = 0u; st.cap_arr_maps = cap_m;
  st.n_arr_pairs = 0u; st.cap_arr_pairs = cap_p;
  st.oom = 0u;
  return true;
}

extern \"C\" u64 sundance_bv_elim_can_route(const u8 *prob_ptr, u64 prob_len,
                                            u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  u64 pv_sz = bv::align8_u64(static_cast<u64>(sizeof(bv::ProbView)));
  if (work_cap <= pad + pv_sz + 16ULL) { return 0ULL; }
  bv::ProbView *pv = reinterpret_cast<bv::ProbView *>(waddr);
  if (!bv::parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  if (work_cap - pad - pv_sz < static_cast<u64>(pv->n_nodes) + 1ULL) { return 0ULL; }
  u8 *reach = reinterpret_cast<u8 *>(waddr + pv_sz);
  for (u32 i = 0u; i < pv->n_nodes; i = i + 1u) { reach[i] = 0u; }
  for (u32 a = 0u; a < pv->n_asserts; a = a + 1u) { reach[pv->get_assert(a)] = 1u; }
  u32 idx = pv->n_nodes;
  while (idx > 0u) {
    idx = idx - 1u;
    if (reach[idx] == 0u) { continue; }
    u32 nc = pv->child_count(idx);
    for (u32 k = 0u; k < nc; k = k + 1u) { reach[pv->child_at(idx, k)] = 1u; }
  }
  bool has_th = false;
  for (u32 i = 0u; i < pv->n_nodes; i = i + 1u) {
    if (reach[i] == 0u) { continue; }
    u32 sid = pv->node_sort(i); u32 sk = pv->sort_kind(sid);
    u32 op = pv->node_op(i); u32 ar = pv->node_ar(i); u32 nc = pv->child_count(i);
    if (sk != SORT_BOOL && sk != SORT_BV && sk != SORT_INT && sk != SORT_ARRAY) { return 0ULL; }
    if (op == 0x0007u || op >= 0x00A0u ||
        (op >= 0x0091u && op <= 0x0095u && op != OP_ARRAY_DEQ_DIFF)) { return 0ULL; }
    if (op >= 0x0020u && op <= 0x003Eu && !(op >= bv::NOP_INT_LE && op <= bv::NOP_INT_GT)) {
      return 0ULL;
    }
    if (sk == SORT_ARRAY) {
      u32 isk = pv->sort_kind(pv->sort_a(sid)); u32 esk = pv->sort_kind(pv->sort_b(sid));
      if ((isk != SORT_BOOL && isk != SORT_BV) || (esk != SORT_BOOL && esk != SORT_BV)) {
        return 0ULL;
      }
      if (!((op == OP_SYM_REF && ar == AR_SYM_REF) ||
            (op == OP_ARRAY_STORE && ar == AR_POOLED && nc == 3u) ||
            (op == OP_ARRAY_CONST && ar == AR_INLINE1 && nc == 1u) ||
            (op == OP_ITE && ar == AR_POOLED && nc == 3u))) { return 0ULL; }
      has_th = true;
    }
    if (sk == SORT_INT) {
      bool ok_lit = (op == bv::NOP_INT_POS || op == bv::NOP_INT_NEG) && ar == AR_LITERAL;
      bool ok_prj = (op == bv::NOP_BVSIZE || op == bv::NOP_UBV_TO_INT ||
                     op == bv::NOP_SBV_TO_INT) &&
                    ar == AR_INLINE1 && pv->node_sort_kind(pv->node_a0(i)) == SORT_BV;
      if (!ok_lit && !ok_prj) { return 0ULL; }
    }
    if (ar == AR_SYM_REF) {
      u32 sy = pv->node_a0(i);
      if (sy >= pv->n_syms || sk == SORT_INT) { return 0ULL; }
      u32 ka = bv::read_u32_le(pv->base, pv->sym_off + static_cast<u64>(sy) * 16ULL + 4ULL);
      if ((ka & 0xFFu) != 0u || (ka >> 8) != 0u) { return 0ULL; }
    } else if (ar == AR_SYM_APP) {
      u32 sy = pv->get_pool(pv->node_a0(i));
      if (sy >= pv->n_syms || (sk != SORT_BOOL && sk != SORT_BV)) { return 0ULL; }
      u32 ka = bv::read_u32_le(pv->base, pv->sym_off + static_cast<u64>(sy) * 16ULL + 4ULL);
      u32 sy_ar = ka >> 8;
      if ((ka & 0xFFu) != 0u || sy_ar == 0u || sy_ar > 8u || sy_ar != nc) { return 0ULL; }
      for (u32 k = 0u; k < nc; k = k + 1u) {
        u32 ask = pv->node_sort_kind(pv->child_at(i, k));
        if (ask != SORT_BOOL && ask != SORT_BV) { return 0ULL; }
      }
      has_th = true;
    }
    if ((op >= OP_ARRAY_SELECT && op <= OP_ARRAY_CONST) || op == OP_ARRAY_DEQ_DIFF) {
      has_th = true;
    }
    if (op == OP_EQ || op == OP_DISTINCT) {
      if (nc < 2u) { return 0ULL; }
      u32 csk = pv->node_sort_kind(pv->child_at(i, 0u));
      if (csk == SORT_INT && (op == OP_DISTINCT || nc != 2u)) { return 0ULL; }
      if (csk == SORT_ARRAY) {
        if (nc != 2u || ar != AR_INLINE2) { return 0ULL; }
        has_th = true;
      }
    }
  }
  return has_th ? 1ULL : 0ULL;
}

} // namespace sundance::bvelim
"

/-! ## 3. Array & UF Axiom Saturation (`bv_elim_axioms`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_elim_axioms "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

static bool bve_dedup_ins(BvElimCtx *ctx, u32 a, u32 b, u32 kind) {
  u64 h = fx_mix64((static_cast<u64>(a) << 32ULL) | static_cast<u64>(b));
  h = fx_mix64(h ^ static_cast<u64>(kind));
  u32 slot = static_cast<u32>(h) & ctx->dedup_mask;
  for (u32 s = 0u; s < ctx->dedup_cap; s = s + 1u) {
    BvElimDedup &cur = ctx->dedup[slot];
    if (cur.used == 0u) {
      cur.a = a; cur.b = b; cur.kind = kind; cur.used = 1u;
      return true;
    }
    if (cur.a == a && cur.b == b && cur.kind == kind) { return false; }
    slot = (slot + 1u) & ctx->dedup_mask;
  }
  ctx->oom = 1u;
  return false;
}

static void bve_push_extra_only(BvElimCtx *ctx, u32 concl) {
  if (concl == CPC_NONE_ID || ctx->n_extra >= ctx->cap_extra) { ctx->oom = 1u; return; }
  ctx->extra_conjs[ctx->n_extra] = concl;
  ctx->n_extra = ctx->n_extra + 1u;
  ctx->has_unprov = 1u;
}

static void bve_push_arr_step(BvElimCtx *ctx, u32 opc, u32 concl) {
  if (concl == CPC_NONE_ID || ctx->n_steps >= ctx->cap_steps ||
      ctx->n_extra >= ctx->cap_extra) { ctx->oom = 1u; return; }
  u32 idx = ctx->n_steps;
  BvElimStep &st = ctx->steps[idx];
  st.opc = opc; st.concl_tid = concl;
  st.cc_off = 0u; st.cc_len = 0u; st.map_off = 0u; st.n_cc = 0u;
  ctx->cert_conjs[idx] = concl;
  ctx->n_steps = idx + 1u;
  ctx->extra_conjs[ctx->n_extra] = concl;
  ctx->n_extra = ctx->n_extra + 1u;
}

static void bve_push_cc_step(BvElimCtx *ctx, u32 concl, u32 n_cc, u32 n_eqs, u32 gl, u32 gr) {
  if (concl == CPC_NONE_ID || ctx->n_steps >= ctx->cap_steps ||
      ctx->n_extra >= ctx->cap_extra) { ctx->oom = 1u; return; }
  u32 cc_len = (6u + 4u * n_cc + 2u * n_eqs) * 4u;
  u32 cc_off = (ctx->n_cc_aux + 7u) & (~7u);
  u32 map_off = (cc_off + cc_len + 7u) & (~7u);
  u32 end_off = (map_off + n_cc * 4u + 7u) & (~7u);
  if (end_off > ctx->cap_cc_aux) { ctx->oom = 1u; return; }
  for (u32 z = ctx->n_cc_aux; z < end_off; z = z + 1u) { ctx->cc_aux[z] = 0u; }
  bv::write_u32_le(ctx->cc_aux, cc_off + 0ULL,  CC01_MAGIC);
  bv::write_u32_le(ctx->cc_aux, cc_off + 4ULL,  n_cc);
  bv::write_u32_le(ctx->cc_aux, cc_off + 8ULL,  n_eqs);
  bv::write_u32_le(ctx->cc_aux, cc_off + 12ULL, 0u);
  bv::write_u32_le(ctx->cc_aux, cc_off + 16ULL, gl);
  bv::write_u32_le(ctx->cc_aux, cc_off + 20ULL, gr);
  for (u32 u = 0u; u < 4u * n_cc; u = u + 1u) {
    bv::write_u32_le(ctx->cc_aux, cc_off + static_cast<u64>(6u + u) * 4ULL, ctx->scr_cc[u]);
  }
  for (u32 k = 0u; k < 2u * n_eqs; k = k + 1u) {
    bv::write_u32_le(ctx->cc_aux, cc_off + static_cast<u64>(6u + 4u * n_cc + k) * 4ULL,
                     ctx->scr_eqs[k]);
  }
  for (u32 u = 0u; u < n_cc; u = u + 1u) {
    bv::write_u32_le(ctx->cc_aux, map_off + static_cast<u64>(u) * 4ULL, ctx->scr_map[u]);
  }
  ctx->n_cc_aux = end_off;
  u32 idx = ctx->n_steps;
  BvElimStep &st = ctx->steps[idx];
  st.opc = STEP_SUB_CC; st.concl_tid = concl;
  st.cc_off = cc_off; st.cc_len = cc_len; st.map_off = map_off; st.n_cc = n_cc;
  ctx->cert_conjs[idx] = concl;
  ctx->n_steps = idx + 1u;
  ctx->extra_conjs[ctx->n_extra] = concl;
  ctx->n_extra = ctx->n_extra + 1u;
}

static bool bve_bv_lits_distinct(BvElimCtx const *ctx, u32 t1, u32 t2) {
  DagView const *d = &ctx->dag;
  if (t1 >= ctx->orig_nn || t2 >= ctx->orig_nn) { return false; }
  NodeRec const &n1 = d->nodes[t1]; NodeRec const &n2 = d->nodes[t2];
  if (node_op(n1) != bv::NOP_BV_LIT || node_ar(n1) != AR_LITERAL ||
      node_op(n2) != bv::NOP_BV_LIT || node_ar(n2) != AR_LITERAL ||
      n1.sort_id != n2.sort_id || n1.a1 != n2.a1) { return false; }
  for (u32 k = 0u; k < n1.a1; k = k + 1u) {
    if (ctx->pv.get_lit(n1.a0 + k) != ctx->pv.get_lit(n2.a0 + k)) { return true; }
  }
  return false;
}

static bool bve_indices_provably_neq(BvElimCtx const *ctx, u32 i, u32 j) {
  if (i == j) { return false; }
  DagView const *d = &ctx->dag;
  if (bve_bv_lits_distinct(ctx, i, j)) { return true; }
  NodeRec const &ni = d->nodes[i]; NodeRec const &nj = d->nodes[j];
  if (node_op(ni) == bv::NOP_BVADD && node_ar(ni) == AR_INLINE2 &&
      node_op(nj) == bv::NOP_BVADD && node_ar(nj) == AR_INLINE2 && ni.a0 == nj.a0) {
    if (bve_bv_lits_distinct(ctx, ni.a1, nj.a1)) { return true; }
  }
  if (node_op(ni) == bv::NOP_BVADD && node_ar(ni) == AR_INLINE2 && ni.a0 == j &&
      ni.a1 < ctx->orig_nn && node_op(d->nodes[ni.a1]) == bv::NOP_BV_LIT) {
    for (u32 k = 0u; k < d->nodes[ni.a1].a1; k = k + 1u) {
      if (ctx->pv.get_lit(d->nodes[ni.a1].a0 + k) != 0ULL) { return true; }
    }
  }
  if (node_op(nj) == bv::NOP_BVADD && node_ar(nj) == AR_INLINE2 && nj.a0 == i &&
      nj.a1 < ctx->orig_nn && node_op(d->nodes[nj.a1]) == bv::NOP_BV_LIT) {
    for (u32 k = 0u; k < d->nodes[nj.a1].a1; k = k + 1u) {
      if (ctx->pv.get_lit(d->nodes[nj.a1].a0 + k) != 0ULL) { return true; }
    }
  }
  return false;
}

static void bve_emit_arr_pair_cc(BvElimCtx *ctx, u32 a, u32 b, u32 l0, u32 l1) {
  if (l0 == CPC_NONE_ID || l1 == CPC_NONE_ID) { ctx->oom = 1u; return; }
  if (!bve_dedup_ins(ctx, l0, l1, DEDUP_ARREQ)) { return; }
  ctx->scr_map[0] = a; ctx->scr_map[1] = b;
  ctx->scr_cc[0] = 0u; ctx->scr_cc[1] = a; ctx->scr_cc[2] = 0u; ctx->scr_cc[3] = 0u;
  ctx->scr_cc[4] = 0u; ctx->scr_cc[5] = b; ctx->scr_cc[6] = 0u; ctx->scr_cc[7] = 0u;
  ctx->scr_eqs[0] = 0u; ctx->scr_eqs[1] = 1u;
  ctx->scr_lits[0] = l0; ctx->scr_lits[1] = l1;
  bve_push_cc_step(ctx, dag_mk_or(&ctx->dag, ctx->scr_lits, 2u), 2u, 1u, 0u, 1u);
}

static void bve_emit_arr_trans_cc(BvElimCtx *ctx, u32 eq_i, u32 eq_j, u32 x, u32 mid, u32 z) {
  if (x == z || !bve_dedup_ins(ctx, eq_i, eq_j, DEDUP_ARREQ)) { return; }
  DagView *d = &ctx->dag;
  u32 u = (x < z) ? x : z; u32 v = (x < z) ? z : x;
  u32 l0 = dag_mk_node(d, OP_NOT, AR_INLINE1, eq_i, 0u, d->bool_sort);
  u32 l1 = dag_mk_node(d, OP_NOT, AR_INLINE1, eq_j, 0u, d->bool_sort);
  u32 l2 = dag_mk_eq_node(d, u, v);
  if (l0 == CPC_NONE_ID || l1 == CPC_NONE_ID || l2 == CPC_NONE_ID) { ctx->oom = 1u; return; }
  ctx->scr_map[0] = x; ctx->scr_map[1] = mid; ctx->scr_map[2] = z;
  ctx->scr_cc[0] = 0u; ctx->scr_cc[1] = x;   ctx->scr_cc[2] = 0u;  ctx->scr_cc[3] = 0u;
  ctx->scr_cc[4] = 0u; ctx->scr_cc[5] = mid; ctx->scr_cc[6] = 0u;  ctx->scr_cc[7] = 0u;
  ctx->scr_cc[8] = 0u; ctx->scr_cc[9] = z;   ctx->scr_cc[10] = 0u; ctx->scr_cc[11] = 0u;
  ctx->scr_eqs[0] = 0u; ctx->scr_eqs[1] = 1u; ctx->scr_eqs[2] = 1u; ctx->scr_eqs[3] = 2u;
  ctx->scr_lits[0] = l0; ctx->scr_lits[1] = l1; ctx->scr_lits[2] = l2;
  bve_push_cc_step(ctx, dag_mk_or(d, ctx->scr_lits, 3u), 3u, 2u, 0u, 2u);
}

void bv_elim_saturate_arrays(BvElimCtx *ctx) {
  DagView *d = &ctx->dag;
  u32 orig_stores = 0u; bool has_arr_eq = false;
  for (u32 i = 0u; i < ctx->orig_nn; i = i + 1u) {
    u32 op = node_op(d->nodes[i]); u32 ar = node_ar(d->nodes[i]);
    if (op == OP_ARRAY_STORE) { orig_stores = orig_stores + 1u; }
    if (op == OP_ITE && arr_is_array_term(d, i)) { has_arr_eq = true; }
    if ((op == OP_EQ || op == OP_DISTINCT) && ar == AR_INLINE2 &&
        arr_is_array_term(d, d->nodes[i].a0)) { has_arr_eq = true; }
  }
  if (has_arr_eq && orig_stores > 32u) { ctx->approx_sat = 1u; }
  bool conv = false;
  for (u32 round = 0u; round < 64u && ctx->oom == 0u; round = round + 1u) {
    u32 snap_nn = d->n_nodes; u32 snap_st = ctx->n_steps; u32 snap_ex = ctx->n_extra;
    for (u32 i = 0u; i < snap_nn && ctx->oom == 0u; i = i + 1u) {
      NodeRec const &nd = d->nodes[i]; u32 op = node_op(nd); u32 ar = node_ar(nd);
      if (op == OP_ITE && ar == AR_POOLED && nd.a1 == 3u && arr_is_array_term(d, i) &&
          bve_dedup_ins(ctx, i, 0u, DEDUP_ARRITE)) {
        u32 c = d->pool[nd.a0]; u32 t1 = d->pool[nd.a0 + 1u]; u32 t2 = d->pool[nd.a0 + 2u];
        ctx->scr_lits[0] = dag_mk_node(d, OP_NOT, AR_INLINE1, c, 0u, d->bool_sort);
        ctx->scr_lits[1] = dag_mk_eq_node(d, i, t1);
        bve_push_extra_only(ctx, dag_mk_or(d, ctx->scr_lits, 2u));
        ctx->scr_lits[0] = c; ctx->scr_lits[1] = dag_mk_eq_node(d, i, t2);
        bve_push_extra_only(ctx, dag_mk_or(d, ctx->scr_lits, 2u));
      }
      if ((op == OP_EQ || op == OP_DISTINCT) && ar == AR_INLINE2 && arr_is_array_term(d, nd.a0)) {
        u32 a = nd.a0; u32 b = nd.a1;
        if (node_op(d->nodes[a]) == OP_ARRAY_STORE && d->nodes[a].a1 == 3u &&
            dag_mk_array_select(d, a, d->pool[d->nodes[a].a0 + 1u]) == CPC_NONE_ID) {
          ctx->oom = 1u; break;
        }
        if (node_op(d->nodes[b]) == OP_ARRAY_STORE && d->nodes[b].a1 == 3u &&
            dag_mk_array_select(d, b, d->pool[d->nodes[b].a0 + 1u]) == CPC_NONE_ID) {
          ctx->oom = 1u; break;
        }
        if (op == OP_EQ && a == b) {
          if (bve_dedup_ins(ctx, i, 0u, DEDUP_ARREQ)) {
            ctx->scr_map[0] = a;
            ctx->scr_cc[0] = 0u; ctx->scr_cc[1] = a; ctx->scr_cc[2] = 0u; ctx->scr_cc[3] = 0u;
            bve_push_cc_step(ctx, i, 1u, 0u, 0u, 0u);
          }
        } else {
          if (i < ctx->orig_nn) {
            u32 k = dag_mk_array_deq_diff(d, a, b);
            u32 sa = (k != CPC_NONE_ID) ? dag_mk_array_select(d, a, k) : CPC_NONE_ID;
            u32 sb = (k != CPC_NONE_ID) ? dag_mk_array_select(d, b, k) : CPC_NONE_ID;
            if (sa == CPC_NONE_ID || sb == CPC_NONE_ID) { ctx->oom = 1u; break; }
            if (op == OP_DISTINCT) {
              if (bve_dedup_ins(ctx, i, 0u, DEDUP_EXT_DQ)) {
                u32 n_eq = dag_mk_neq_node(d, sa, sb);
                u32 imp = (n_eq != CPC_NONE_ID)
                            ? dag_mk_node(d, OP_IMPLIES, AR_INLINE2, i, n_eq, d->bool_sort)
                            : CPC_NONE_ID;
                bve_push_arr_step(ctx, STEP_ARRAYS_EXT, imp);
              }
              if (a != b) { bve_emit_arr_pair_cc(ctx, a, b, i, dag_mk_eq_node(d, a, b)); }
            }
            if (a != b && bve_dedup_ins(ctx, a, b, DEDUP_EXT_EQ)) {
              ctx->scr_lits[0] = dag_mk_eq_node(d, a, b);
              ctx->scr_lits[1] = dag_mk_neq_node(d, sa, sb);
              bve_push_arr_step(ctx, STEP_ARRAYS_EXT, dag_mk_or(d, ctx->scr_lits, 2u));
            }
          }
          for (u32 s = 0u; op == OP_EQ && a != b && s < d->n_nodes && ctx->oom == 0u; s = s + 1u) {
            if (node_op(d->nodes[s]) != OP_ARRAY_SELECT || node_ar(d->nodes[s]) != AR_INLINE2) {
              continue;
            }
            u32 s_arr = d->nodes[s].a0; u32 s_idx = d->nodes[s].a1;
            if (s_arr == a || s_arr == b) {
              u32 sa_j = (s_arr == a) ? s : dag_mk_array_select(d, a, s_idx);
              u32 sb_j = (s_arr == b) ? s : dag_mk_array_select(d, b, s_idx);
              if (sa_j == CPC_NONE_ID || sb_j == CPC_NONE_ID) { ctx->oom = 1u; break; }
              if (bve_dedup_ins(ctx, i, s_idx, DEDUP_ARR_CONG)) {
                ctx->scr_lits[0] = dag_mk_node(d, OP_NOT, AR_INLINE1, i, 0u, d->bool_sort);
                ctx->scr_lits[1] = dag_mk_eq_node(d, sa_j, sb_j);
                bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_or(d, ctx->scr_lits, 2u));
              }
            }
          }
        }
      }
    }
    if (has_arr_eq && orig_stores <= 32u && ctx->oom == 0u) {
      u32 mid_nn = d->n_nodes;
      for (u32 st_i = 0u; st_i < ctx->orig_nn && ctx->oom == 0u; st_i = st_i + 1u) {
        if (node_op(d->nodes[st_i]) != OP_ARRAY_STORE || d->nodes[st_i].a1 != 3u) { continue; }
        u32 spo = d->nodes[st_i].a0; u32 base = d->pool[spo]; u32 widx = d->pool[spo + 1u];
        if (dag_mk_array_select(d, st_i, widx) == CPC_NONE_ID) { ctx->oom = 1u; break; }
        for (u32 s = 0u; s < mid_nn && ctx->oom == 0u; s = s + 1u) {
          if (node_op(d->nodes[s]) == OP_ARRAY_SELECT && node_ar(d->nodes[s]) == AR_INLINE2 &&
              d->nodes[s].a0 == base && d->nodes[s].a1 != widx) {
            if (dag_mk_array_select(d, st_i, d->nodes[s].a1) == CPC_NONE_ID) {
              ctx->oom = 1u; break;
            }
          }
        }
      }
    }
    for (u32 i = 0u; i < d->n_nodes && ctx->oom == 0u; i = i + 1u) {
      if (node_op(d->nodes[i]) != OP_ARRAY_SELECT || node_ar(d->nodes[i]) != AR_INLINE2) {
        continue;
      }
      u32 arr = d->nodes[i].a0; u32 j = d->nodes[i].a1;
      u32 aop = node_op(d->nodes[arr]); u32 aar = node_ar(d->nodes[arr]);
      if (aop == OP_ARRAY_CONST && aar == AR_INLINE1) {
        if (bve_dedup_ins(ctx, i, 0u, DEDUP_CONST)) {
          bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_eq_node(d, i, d->nodes[arr].a0));
        }
      } else if (aop == OP_ARRAY_STORE && aar == AR_POOLED && d->nodes[arr].a1 == 3u) {
        u32 spo = d->nodes[arr].a0;
        u32 base = d->pool[spo]; u32 idx = d->pool[spo + 1u]; u32 val = d->pool[spo + 2u];
        if (idx == j) {
          if (bve_dedup_ins(ctx, i, 0u, DEDUP_ROW1)) {
            bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_eq_node(d, i, val));
          }
        } else {
          if (!bve_indices_provably_neq(ctx, idx, j) && bve_dedup_ins(ctx, i, 1u, DEDUP_ROW1)) {
            ctx->scr_lits[0] = dag_mk_neq_node(d, idx, j);
            ctx->scr_lits[1] = dag_mk_eq_node(d, i, val);
            bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_or(d, ctx->scr_lits, 2u));
          }
          if (bve_dedup_ins(ctx, i, 0u, DEDUP_ROW2)) {
            u32 sr = dag_mk_array_select(d, base, j);
            if (sr == CPC_NONE_ID) { ctx->oom = 1u; break; }
            ctx->scr_lits[0] = dag_mk_eq_node(d, i, sr);
            ctx->scr_lits[1] = dag_mk_eq_node(d, idx, j);
            bve_push_arr_step(ctx, STEP_ARRAYS_ROW, dag_mk_or(d, ctx->scr_lits, 2u));
          }
        }
      }
    }
    u32 cur_nn = d->n_nodes;
    for (u32 i = 0u; i < cur_nn && ctx->oom == 0u; i = i + 1u) {
      if (node_op(d->nodes[i]) != OP_EQ || node_ar(d->nodes[i]) != AR_INLINE2 ||
          !arr_is_array_term(d, d->nodes[i].a0) || d->nodes[i].a0 == d->nodes[i].a1) { continue; }
      u32 a0 = d->nodes[i].a0; u32 a1 = d->nodes[i].a1;
      for (u32 j = i + 1u; j < cur_nn && ctx->oom == 0u; j = j + 1u) {
        if (node_op(d->nodes[j]) != OP_EQ || node_ar(d->nodes[j]) != AR_INLINE2 ||
            !arr_is_array_term(d, d->nodes[j].a0) || d->nodes[j].a0 == d->nodes[j].a1) { continue; }
        u32 b0 = d->nodes[j].a0; u32 b1 = d->nodes[j].a1;
        if (a0 == b1 && a1 == b0) {
          bve_emit_arr_pair_cc(ctx, a0, a1,
                               dag_mk_node(d, OP_NOT, AR_INLINE1, i, 0u, d->bool_sort), j);
          bve_emit_arr_pair_cc(ctx, b0, b1,
                               dag_mk_node(d, OP_NOT, AR_INLINE1, j, 0u, d->bool_sort), i);
        } else if (a1 == b0) { bve_emit_arr_trans_cc(ctx, i, j, a0, a1, b1); }
        else if (a1 == b1) { bve_emit_arr_trans_cc(ctx, i, j, a0, a1, b0); }
        else if (a0 == b0) { bve_emit_arr_trans_cc(ctx, i, j, a1, a0, b1); }
        else if (a0 == b1) { bve_emit_arr_trans_cc(ctx, i, j, a1, a0, b0); }
      }
    }
    u32 fin_nn = d->n_nodes;
    for (u32 s1 = 0u; s1 < fin_nn && ctx->oom == 0u; s1 = s1 + 1u) {
      if (node_op(d->nodes[s1]) != OP_ARRAY_SELECT || node_ar(d->nodes[s1]) != AR_INLINE2) {
        continue;
      }
      u32 arr = d->nodes[s1].a0; u32 aop = node_op(d->nodes[arr]);
      if (aop == OP_ARRAY_STORE || aop == OP_ARRAY_CONST) { continue; }
      u32 i1 = d->nodes[s1].a1;
      for (u32 s2 = s1 + 1u; s2 < fin_nn && ctx->oom == 0u; s2 = s2 + 1u) {
        if (node_op(d->nodes[s2]) != OP_ARRAY_SELECT || node_ar(d->nodes[s2]) != AR_INLINE2 ||
            d->nodes[s2].a0 != arr) { continue; }
        u32 i2 = d->nodes[s2].a1;
        if (i1 != i2 && !bve_indices_provably_neq(ctx, i1, i2) &&
            bve_dedup_ins(ctx, s1, s2, DEDUP_CONG)) {
          ctx->scr_lits[0] = dag_mk_neq_node(d, i1, i2);
          ctx->scr_lits[1] = dag_mk_eq_node(d, s1, s2);
          bve_push_arr_step(ctx, STEP_ARRAYS_ROW1, dag_mk_or(d, ctx->scr_lits, 2u));
        }
      }
    }
    if (d->n_nodes == snap_nn && ctx->n_steps == snap_st && ctx->n_extra == snap_ex) {
      conv = true; break;
    }
  }
  if (!conv) { ctx->oom = 1u; }
}

static u32 bve_intern_cc_leaf(BvElimCtx *ctx, u32 n_cc, u32 tid) {
  for (u32 u = 0u; u < n_cc; u = u + 1u) { if (ctx->scr_map[u] == tid) { return u; } }
  ctx->scr_map[n_cc] = tid;
  ctx->scr_cc[n_cc * 4u] = 0u;     ctx->scr_cc[n_cc * 4u + 1u] = tid;
  ctx->scr_cc[n_cc * 4u + 2u] = 0u; ctx->scr_cc[n_cc * 4u + 3u] = 0u;
  return n_cc;
}

void bv_elim_saturate_uf(BvElimCtx *ctx) {
  DagView *d = &ctx->dag; u32 nn = d->n_nodes;
  for (u32 t1 = 0u; t1 < nn && ctx->oom == 0u; t1 = t1 + 1u) {
    if (node_ar(d->nodes[t1]) != AR_SYM_APP || d->nodes[t1].a1 < 2u) { continue; }
    u32 p1 = d->nodes[t1].a0; u32 ar = d->nodes[t1].a1 - 1u; u32 sy = d->pool[p1];
    for (u32 t2 = t1 + 1u; t2 < nn && ctx->oom == 0u; t2 = t2 + 1u) {
      if (node_ar(d->nodes[t2]) != AR_SYM_APP || d->nodes[t2].a1 != ar + 1u) { continue; }
      u32 p2 = d->nodes[t2].a0;
      if (d->pool[p2] != sy || ar > 8u || !bve_dedup_ins(ctx, t1, t2, DEDUP_UF_ACK)) { continue; }
      u32 n_lits = 0u; bool vac = false;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 xk = d->pool[p1 + 1u + k]; u32 yk = d->pool[p2 + 1u + k];
        if (xk == yk) { continue; }
        if (bve_indices_provably_neq(ctx, xk, yk)) { vac = true; break; }
        ctx->scr_lits[n_lits] = dag_mk_neq_node(d, xk, yk); n_lits = n_lits + 1u;
      }
      if (vac) { continue; }
      ctx->scr_lits[n_lits] = dag_mk_eq_node(d, t1, t2); n_lits = n_lits + 1u;
      u32 concl = (n_lits == 1u) ? ctx->scr_lits[0] : dag_mk_or(d, ctx->scr_lits, n_lits);
      if (ar > 2u) { bve_push_extra_only(ctx, concl); continue; }
      u32 n_cc = 0u;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 u = bve_intern_cc_leaf(ctx, n_cc, d->pool[p1 + 1u + k]);
        if (u == n_cc) { n_cc = n_cc + 1u; }
        ctx->scr_map[12u + k] = u;
      }
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 u = bve_intern_cc_leaf(ctx, n_cc, d->pool[p2 + 1u + k]);
        if (u == n_cc) { n_cc = n_cc + 1u; }
        ctx->scr_map[14u + k] = u;
      }
      u32 i10 = ctx->scr_map[12]; u32 i11 = (ar == 2u) ? ctx->scr_map[13] : 0u;
      u32 i20 = ctx->scr_map[14]; u32 i21 = (ar == 2u) ? ctx->scr_map[15] : 0u;
      u32 u1 = n_cc; ctx->scr_map[u1] = t1;
      ctx->scr_cc[u1 * 4u] = ar; ctx->scr_cc[u1 * 4u + 1u] = sy;
      ctx->scr_cc[u1 * 4u + 2u] = i10; ctx->scr_cc[u1 * 4u + 3u] = i11;
      u32 u2 = u1 + 1u; ctx->scr_map[u2] = t2;
      ctx->scr_cc[u2 * 4u] = ar; ctx->scr_cc[u2 * 4u + 1u] = sy;
      ctx->scr_cc[u2 * 4u + 2u] = i20; ctx->scr_cc[u2 * 4u + 3u] = i21;
      n_cc = u2 + 1u; u32 n_eqs = 0u;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        if (ctx->scr_map[12u + k] != ctx->scr_map[14u + k]) {
          ctx->scr_eqs[n_eqs * 2u] = ctx->scr_map[12u + k];
          ctx->scr_eqs[n_eqs * 2u + 1u] = ctx->scr_map[14u + k];
          n_eqs = n_eqs + 1u;
        }
      }
      bve_push_cc_step(ctx, concl, n_cc, n_eqs, u1, u2);
    }
  }
}

} // namespace sundance::bvelim
"

/-! ## 4a. `"ABVM"` Array Map Helpers & SAT Model Emitter (`bv_elim_model_emit`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_elim_model_emit "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

static u32 abv_uf_find(u32 *uf, u32 x) {
  u32 r = x;
  while (uf[r] != r) { r = uf[r]; }
  while (uf[x] != r) { u32 nx = uf[x]; uf[x] = r; x = nx; }
  return r;
}

u32 abv_val_to_limb_off(AbvEvalSt &st, AbvVal const &v) {
  if (v.kind == AVAL_BV) { return v.off; }
  u32 o = abv_alloc_limbs(st, 1u);
  if (st.oom == 0u) { st.limbs[o] = (v.width != 0u) ? 1ULL : 0ULL; }
  return o;
}

u32 abv_mk_arr_map(AbvEvalSt &st, u32 asid, u32 def_off, u32 base_mid,
                   u32 set_ioff, u32 set_voff) {
  u32 il = abv_limbs_for_sort(st.pv, st.pv.sort_a(asid));
  u32 el = abv_limbs_for_sort(st.pv, st.pv.sort_b(asid));
  if (st.oom != 0u || il == 0u || el == 0u || st.n_arr_maps >= st.cap_arr_maps) {
    st.oom = 1u; return CPC_NONE_ID;
  }
  u32 mid = st.n_arr_maps; st.n_arr_maps = mid + 1u;
  u32 use_def = (base_mid != CPC_NONE_ID) ? st.arr_maps[base_mid].def_off : def_off;
  u32 poff = st.n_arr_pairs; u32 np = 0u;
  if (base_mid != CPC_NONE_ID) {
    AbvArrMap const &bm = st.arr_maps[base_mid];
    for (u32 p = 0u; p < bm.n_pairs; p = p + 1u) {
      AbvArrPair const &bp = st.arr_pairs[bm.pairs_off + p];
      if (set_ioff != CPC_NONE_ID && abv_limbs_eq(st.limbs + bp.idx_off, st.limbs + set_ioff, il)) {
        continue;
      }
      if (st.n_arr_pairs >= st.cap_arr_pairs) { st.oom = 1u; return CPC_NONE_ID; }
      AbvArrPair &cp = st.arr_pairs[st.n_arr_pairs];
      cp.idx_off = bp.idx_off; cp.val_off = bp.val_off;
      st.n_arr_pairs = st.n_arr_pairs + 1u; np = np + 1u;
    }
  }
  if (set_ioff != CPC_NONE_ID && !abv_limbs_eq(st.limbs + set_voff, st.limbs + use_def, el)) {
    if (st.n_arr_pairs >= st.cap_arr_pairs) { st.oom = 1u; return CPC_NONE_ID; }
    AbvArrPair &np_r = st.arr_pairs[st.n_arr_pairs];
    np_r.idx_off = set_ioff; np_r.val_off = set_voff;
    st.n_arr_pairs = st.n_arr_pairs + 1u; np = np + 1u;
  }
  AbvArrMap &m = st.arr_maps[mid];
  m.arr_sid = asid; m.idx_limbs = il; m.elem_limbs = el;
  m.def_off = use_def; m.pairs_off = poff; m.n_pairs = np;
  return mid;
}

u32 abv_arr_lookup(AbvEvalSt const &st, u32 mid, u32 ioff) {
  AbvArrMap const &m = st.arr_maps[mid];
  for (u32 p = 0u; p < m.n_pairs; p = p + 1u) {
    AbvArrPair const &pr = st.arr_pairs[m.pairs_off + p];
    if (abv_limbs_eq(st.limbs + pr.idx_off, st.limbs + ioff, m.idx_limbs)) { return pr.val_off; }
  }
  return m.def_off;
}

bool abv_arr_maps_eq(AbvEvalSt const &st, u32 m1, u32 m2) {
  if (m1 == m2) { return true; }
  AbvArrMap const &a = st.arr_maps[m1]; AbvArrMap const &b = st.arr_maps[m2];
  if (a.arr_sid != b.arr_sid) { return false; }
  u32 el = a.elem_limbs; u32 il = a.idx_limbs;
  if (abv_limbs_eq(st.limbs + a.def_off, st.limbs + b.def_off, el)) {
    if (a.n_pairs != b.n_pairs) { return false; }
    for (u32 p = 0u; p < a.n_pairs; p = p + 1u) {
      AbvArrPair const &ap = st.arr_pairs[a.pairs_off + p];
      if (!abv_limbs_eq(st.limbs + ap.val_off, st.limbs + abv_arr_lookup(st, m2, ap.idx_off), el)) {
        return false;
      }
    }
    return true;
  }
  u32 isid = st.pv.sort_a(a.arr_sid);
  u64 dom = (st.pv.sort_kind(isid) == SORT_BOOL) ? 2ULL
          : ((st.pv.sort_a(isid) < 62u) ? (1ULL << st.pv.sort_a(isid)) : 0xFFFFFFFFFFFFFFFFULL);
  if (static_cast<u64>(a.n_pairs) + static_cast<u64>(b.n_pairs) < dom) { return false; }
  for (u32 p = 0u; p < a.n_pairs; p = p + 1u) {
    AbvArrPair const &ap = st.arr_pairs[a.pairs_off + p];
    if (!abv_limbs_eq(st.limbs + ap.val_off, st.limbs + abv_arr_lookup(st, m2, ap.idx_off), el)) {
      return false;
    }
  }
  u64 uniq = static_cast<u64>(a.n_pairs);
  for (u32 q = 0u; q < b.n_pairs; q = q + 1u) {
    AbvArrPair const &bp = st.arr_pairs[b.pairs_off + q];
    if (!abv_limbs_eq(st.limbs + bp.val_off, st.limbs + abv_arr_lookup(st, m1, bp.idx_off), el)) {
      return false;
    }
    bool in_a = false;
    for (u32 p = 0u; p < a.n_pairs; p = p + 1u) {
      if (abv_limbs_eq(st.limbs + st.arr_pairs[a.pairs_off + p].idx_off,
                       st.limbs + bp.idx_off, il)) {
        in_a = true; break;
      }
    }
    if (!in_a) { uniq = uniq + 1ULL; }
  }
  return uniq == dom;
}

static void abv_read_ks_slot(AbvEvalSt &st, const u8 *bvp32, const u8 *ks_work, u32 slot, u32 tid) {
  u32 vw = bv::read_u32_le(bvp32, 32ULL + static_cast<u64>(slot) * 8ULL + 4ULL);
  bool is_triv = (bv::read_u64_le(ks_work, 0ULL) == bv::BV_TRIVIAL_SAT_SENTINEL);
  u64 mv = is_triv ? 0ULL : bv::read_u64_le(ks_work + bv::KISSAT_M6_EXT_BYTES, 0ULL);
  const i8 *vals = is_triv ? nullptr : reinterpret_cast<const i8 *>(
      bv::read_u64_le(ks_work + bv::KISSAT_M6_EXT_BYTES, bv::KISSAT_VALUES_OFF));
  u32 cur_atom = 1u;
  for (u32 k = 0u; k < slot; k = k + 1u) {
    cur_atom = cur_atom + bv::read_u32_le(bvp32, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
  }
  if (st.pv.node_sort_kind(tid) == SORT_BOOL) {
    u64 at = static_cast<u64>(cur_atom);
    u32 bv = (!is_triv && vals != nullptr && at < mv && vals[at << 1] > static_cast<i8>(0))
               ? 1u : 0u;
    abv_set_bool(st.vals[tid], bv); return;
  }
  u32 nl = (vw + 63u) >> 6;
  u32 off = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return; }
  for (u32 l = 0u; l < nl; l = l + 1u) {
    u64 limb = 0ULL; u32 bb = l << 6;
    for (u32 b = 0u; b < 64u && (bb + b) < vw; b = b + 1u) {
      u64 at = static_cast<u64>(cur_atom + bb + b);
      if (!is_triv && vals != nullptr && at < mv && vals[at << 1] > static_cast<i8>(0)) {
        limb = limb | (1ULL << b);
      }
    }
    st.limbs[off + l] = limb;
  }
  abv_set_bv(st.vals[tid], vw, off, nl);
}

u64 abv_emit_model_from_kissat(const u8 *ext_prob, u64 ext_plen, u32 orig_nsy,
                               const u8 *bvp32_ptr, const u8 *ks_work,
                               const u64 *out_and_scratch_pair) {
  u8 *out_ptr = reinterpret_cast<u8 *>(out_and_scratch_pair[0]);
  u64 out_cap = out_and_scratch_pair[1];
  u8 *scr_ptr = reinterpret_cast<u8 *>(out_and_scratch_pair[2]);
  u64 scr_cap = out_and_scratch_pair[3];
  if (scr_cap < sizeof(AbvEvalSt) + 4096ULL) { return 0ULL; }
  AbvEvalSt *sp = reinterpret_cast<AbvEvalSt *>(bv::align8_u64(reinterpret_cast<u64>(scr_ptr)));
  u64 st_off = reinterpret_cast<u64>(sp) - reinterpret_cast<u64>(scr_ptr) + sizeof(AbvEvalSt);
  if (!abv_init_eval_st(*sp, ext_prob, ext_plen, scr_ptr + st_off, scr_cap - st_off)) {
    return 0ULL;
  }
  AbvEvalSt &st = *sp;
  for (u32 i = 0u; i < st.pv.n_nodes; i = i + 1u) {
    st.tid_vslot[i] = CPC_NONE_ID; st.arr_uf[i] = i;
    st.cls_const[i] = CPC_NONE_ID; st.cls_store[i] = CPC_NONE_ID; st.cls_map[i] = CPC_NONE_ID;
  }
  u32 nv = bv::read_u32_le(bvp32_ptr, 8ULL);
  u64 bvp_bytes = (8ULL + (static_cast<u64>(nv) << 1) + bv::read_u32_le(bvp32_ptr, 16ULL) +
                   static_cast<u64>(bv::read_u32_le(bvp32_ptr, 12ULL)) * 5ULL) << 2;
  const u8 *vmap = bvp32_ptr + bv::align8_u64(bvp_bytes) + 16ULL;
  for (u32 v = 0u; v < nv; v = v + 1u) {
    u32 vt = bv::read_u32_le(vmap, static_cast<u64>(v) * 4ULL);
    if (vt < st.pv.n_nodes) {
      st.tid_vslot[vt] = v; st.reach[vt] = 1u;
      abv_read_ks_slot(st, bvp32_ptr, ks_work, v, vt);
    }
  }
  u32 r_i = st.pv.n_nodes;
  while (r_i > 0u) {
    r_i = r_i - 1u;
    if (st.reach[r_i] == 0u) { continue; }
    u32 nc = st.pv.child_count(r_i);
    for (u32 k = 0u; k < nc; k = k + 1u) { st.reach[st.pv.child_at(r_i, k)] = 1u; }
  }
  for (u32 i = 0u; i < st.pv.n_nodes && st.oom == 0u; i = i + 1u) {
    if (st.reach[i] == 0u) { continue; }
    u32 op = st.pv.node_op(i); u32 ar = st.pv.node_ar(i); u32 sk = st.pv.node_sort_kind(i);
    if (st.tid_vslot[i] != CPC_NONE_ID) {
      if (op == OP_SYM_REF && ar == AR_SYM_REF) {
        abv_copy_val(st.sym_vals[st.pv.node_a0(i)], st.vals[i]);
      }
      continue;
    }
    if (sk == SORT_INT || sk == SORT_ARRAY) { continue; }
    if ((op == OP_SYM_REF && ar == AR_SYM_REF) || ar == AR_SYM_APP ||
        op == OP_ARRAY_SELECT || op == OP_ARRAY_DEQ_DIFF) {
      if (sk == SORT_BOOL) { abv_set_bool(st.vals[i], 0u); }
      else { u32 w = st.pv.node_bv_width(i); u32 nl = (w + 63u) >> 6;
             abv_set_bv(st.vals[i], w, abv_alloc_limbs(st, nl), nl); }
      if (op == OP_SYM_REF && ar == AR_SYM_REF) {
        abv_copy_val(st.sym_vals[st.pv.node_a0(i)], st.vals[i]);
      }
      continue;
    }
    if ((op == OP_EQ || op == OP_DISTINCT) && st.pv.child_count(i) >= 2u &&
        st.pv.node_sort_kind(st.pv.child_at(i, 0u)) != SORT_INT) {
      bool is_d = (op == OP_DISTINCT); u32 nc = st.pv.child_count(i); bool res = true;
      if (st.pv.node_sort_kind(st.pv.child_at(i, 0u)) == SORT_ARRAY) {
        abv_set_bool(st.vals[i], 0u); continue;
      }
      for (u32 a = 0u; a < (is_d ? nc : (nc - 1u)) && res; a = a + 1u) {
        for (u32 b = a + 1u; b < (is_d ? nc : (a + 2u)) && res; b = b + 1u) {
          AbvVal const &va = st.vals[st.pv.child_at(i, a)];
          AbvVal const &vb = st.vals[st.pv.child_at(i, b)];
          bool eq = (va.kind == AVAL_BOOL) ? (va.width == vb.width)
                  : abv_limbs_eq(st.limbs + va.off, st.limbs + vb.off, va.n_limbs);
          if (is_d ? eq : !eq) { res = false; }
        }
      }
      abv_set_bool(st.vals[i], res ? 1u : 0u); continue;
    }
    abv_eval_bv_or_bool_core(st, i);
  }
  for (u32 i = 0u; i < st.pv.n_nodes; i = i + 1u) {
    if (st.reach[i] == 0u) { continue; }
    u32 op = st.pv.node_op(i);
    if (op == OP_EQ && st.pv.node_ar(i) == AR_INLINE2 &&
        st.pv.node_sort_kind(st.pv.child_at(i, 0u)) == SORT_ARRAY &&
        st.tid_vslot[i] != CPC_NONE_ID && st.vals[i].width != 0u) {
      u32 ra = abv_uf_find(st.arr_uf, st.pv.node_a0(i));
      u32 rb = abv_uf_find(st.arr_uf, st.pv.node_a1(i));
      if (ra != rb) { st.arr_uf[rb] = ra; }
    }
    if (op == OP_ITE && st.pv.node_ar(i) == AR_POOLED && st.pv.node_sort_kind(i) == SORT_ARRAY) {
      u32 br = st.pv.child_at(i, (st.vals[st.pv.child_at(i, 0u)].width != 0u) ? 1u : 2u);
      u32 ra = abv_uf_find(st.arr_uf, i); u32 rb = abv_uf_find(st.arr_uf, br);
      if (ra != rb) { st.arr_uf[rb] = ra; }
    }
  }
  for (u32 i = 0u; i < st.pv.n_nodes; i = i + 1u) {
    if (st.reach[i] == 0u || st.pv.node_sort_kind(i) != SORT_ARRAY) { continue; }
    u32 c = abv_uf_find(st.arr_uf, i); u32 op = st.pv.node_op(i);
    if (op == OP_ARRAY_CONST) { st.cls_const[c] = i; }
    else if (op == OP_ARRAY_STORE && st.cls_store[c] == CPC_NONE_ID &&
             abv_uf_find(st.arr_uf, st.pv.child_at(i, 0u)) != c) { st.cls_store[c] = i; }
  }
  for (u32 p = 0u; p < 16u; p = p + 1u) {
    bool chg = false;
    for (u32 i = 0u; i < st.pv.n_nodes; i = i + 1u) {
      if (st.reach[i] == 0u || st.pv.node_op(i) != OP_ARRAY_STORE) { continue; }
      u32 cs = abv_uf_find(st.arr_uf, i);
      u32 cb = abv_uf_find(st.arr_uf, st.pv.child_at(i, 0u));
      if (st.cls_const[cs] != CPC_NONE_ID && st.cls_const[cb] == CPC_NONE_ID &&
          st.cls_store[cb] == CPC_NONE_ID) {
        st.cls_const[cb] = st.cls_const[cs]; chg = true;
      }
    }
    if (!chg) { break; }
  }
  for (u32 pass = 0u; pass <= st.pv.n_nodes && st.oom == 0u; pass = pass + 1u) {
    bool prog = false;
    for (u32 c = 0u; c < st.pv.n_nodes && st.oom == 0u; c = c + 1u) {
      if (st.pv.node_sort_kind(c) != SORT_ARRAY || abv_uf_find(st.arr_uf, c) != c ||
          st.cls_done[c] != 0u) { continue; }
      u32 asid = st.pv.node_sort(c); u32 el = abv_limbs_for_sort(st.pv, st.pv.sort_b(asid));
      u32 mid = CPC_NONE_ID;
      if (st.cls_const[c] != CPC_NONE_ID) {
        mid = abv_mk_arr_map(st, asid, abv_val_to_limb_off(st,
                st.vals[st.pv.node_a0(st.cls_const[c])]), CPC_NONE_ID, CPC_NONE_ID, CPC_NONE_ID);
      } else if (st.cls_store[c] != CPC_NONE_ID && pass < st.pv.n_nodes) {
        u32 st_t = st.cls_store[c]; u32 bc = abv_uf_find(st.arr_uf, st.pv.child_at(st_t, 0u));
        if (st.cls_done[bc] == 0u) { continue; }
        mid = abv_mk_arr_map(st, asid, 0u, st.cls_map[bc],
                             abv_val_to_limb_off(st, st.vals[st.pv.child_at(st_t, 1u)]),
                             abv_val_to_limb_off(st, st.vals[st.pv.child_at(st_t, 2u)]));
      } else {
        mid = abv_mk_arr_map(st, asid, abv_alloc_limbs(st, el), CPC_NONE_ID,
                             CPC_NONE_ID, CPC_NONE_ID);
      }
      for (u32 s = 0u; s < st.pv.n_nodes && st.oom == 0u; s = s + 1u) {
        if (st.pv.node_op(s) == OP_ARRAY_SELECT && st.tid_vslot[s] != CPC_NONE_ID &&
            abv_uf_find(st.arr_uf, st.pv.node_a0(s)) == c) {
          mid = abv_mk_arr_map(st, asid, 0u, mid,
                               abv_val_to_limb_off(st, st.vals[st.pv.node_a1(s)]),
                               abv_val_to_limb_off(st, st.vals[s]));
        }
      }
      st.cls_map[c] = mid; st.cls_done[c] = 1u; prog = true;
    }
    if (!prog && pass < st.pv.n_nodes) { pass = st.pv.n_nodes - 1u; }
  }
  if (st.oom != 0u || out_cap < 16ULL) { return 0ULL; }
  u64 pos = 16ULL; u32 n_ent = 0u;
  for (u32 y = 0u; y < orig_nsy; y = y + 1u) {
    u64 yo = st.pv.sym_off + static_cast<u64>(y) * 16ULL;
    u32 ka = bv::read_u32_le(st.pv.base, yo + 4ULL);
    u32 rsid = bv::read_u32_le(st.pv.base, yo + 8ULL);
    u32 poff = bv::read_u32_le(st.pv.base, yo + 12ULL);
    u32 sy_ar = ka >> 8; u32 rsk = st.pv.sort_kind(rsid);
    if ((ka & 0xFFu) != 0u) { continue; }
    if (sy_ar == 0u && rsk == SORT_BOOL) {
      if (pos + 16ULL > out_cap) { return 0ULL; }
      u32 bv = (st.sym_vals[y].kind == AVAL_BOOL) ? st.sym_vals[y].width : 0u;
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 0u);
      bv::write_u32_le(out_ptr, pos + 8ULL, bv); bv::write_u32_le(out_ptr, pos + 12ULL, 0u);
      pos = pos + 16ULL; n_ent = n_ent + 1u;
    } else if (sy_ar == 0u && rsk == SORT_BV) {
      u32 w = st.pv.sort_a(rsid); u32 nl = (w + 63u) >> 6;
      if (pos + 16ULL + static_cast<u64>(nl) * 8ULL > out_cap) { return 0ULL; }
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 1u);
      bv::write_u32_le(out_ptr, pos + 8ULL, w); bv::write_u32_le(out_ptr, pos + 12ULL, nl);
      pos = pos + 16ULL;
      for (u32 l = 0u; l < nl; l = l + 1u) {
        u64 lv = (st.sym_vals[y].kind == AVAL_BV) ? st.limbs[st.sym_vals[y].off + l] : 0ULL;
        bv::write_u64_le(out_ptr, pos, lv); pos = pos + 8ULL;
      }
      n_ent = n_ent + 1u;
    } else if (sy_ar == 0u && rsk == SORT_ARRAY) {
      u32 el = abv_limbs_for_sort(st.pv, st.pv.sort_b(rsid));
      u32 il = abv_limbs_for_sort(st.pv, st.pv.sort_a(rsid));
      u32 mid = CPC_NONE_ID;
      for (u32 t = 0u; t < st.pv.n_nodes; t = t + 1u) {
        if (st.pv.node_op(t) == OP_SYM_REF && st.pv.node_a0(t) == y) {
          mid = st.cls_map[abv_uf_find(st.arr_uf, t)]; break;
        }
      }
      u32 np = (mid != CPC_NONE_ID) ? st.arr_maps[mid].n_pairs : 0u;
      u32 pay_w = el + np * (il + el);
      if (pos + 16ULL + static_cast<u64>(pay_w) * 8ULL > out_cap) { return 0ULL; }
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 3u);
      bv::write_u32_le(out_ptr, pos + 8ULL, np); bv::write_u32_le(out_ptr, pos + 12ULL, pay_w);
      pos = pos + 16ULL;
      for (u32 l = 0u; l < el; l = l + 1u) {
        u64 dv = (mid != CPC_NONE_ID) ? st.limbs[st.arr_maps[mid].def_off + l] : 0ULL;
        bv::write_u64_le(out_ptr, pos, dv); pos = pos + 8ULL;
      }
      for (u32 p = 0u; p < np; p = p + 1u) {
        AbvArrPair const &pr = st.arr_pairs[st.arr_maps[mid].pairs_off + p];
        for (u32 l = 0u; l < il; l = l + 1u) {
          bv::write_u64_le(out_ptr, pos, st.limbs[pr.idx_off + l]); pos = pos + 8ULL;
        }
        for (u32 l = 0u; l < el; l = l + 1u) {
          bv::write_u64_le(out_ptr, pos, st.limbs[pr.val_off + l]); pos = pos + 8ULL;
        }
      }
      n_ent = n_ent + 1u;
    } else if (sy_ar > 0u && sy_ar <= 8u && (rsk == SORT_BOOL || rsk == SORT_BV)) {
      u32 row_l = abv_limbs_for_sort(st.pv, rsid);
      for (u32 k = 0u; k < sy_ar; k = k + 1u) {
        row_l = row_l + abv_limbs_for_sort(st.pv, st.pv.get_pool(poff + k));
      }
      u32 nrows = 0u;
      for (u32 t = 0u; t < st.pv.n_nodes; t = t + 1u) {
        if (st.pv.node_ar(t) == AR_SYM_APP && st.tid_vslot[t] != CPC_NONE_ID &&
            st.pv.get_pool(st.pv.node_a0(t)) == y) { nrows = nrows + 1u; }
      }
      if (nrows > 65535u || pos + 16ULL + static_cast<u64>(nrows) * row_l * 8ULL > out_cap) {
        return 0ULL;
      }
      bv::write_u32_le(out_ptr, pos, y); bv::write_u32_le(out_ptr, pos + 4ULL, 2u);
      bv::write_u32_le(out_ptr, pos + 8ULL, sy_ar | (nrows << 16));
      bv::write_u32_le(out_ptr, pos + 12ULL, row_l);
      pos = pos + 16ULL;
      for (u32 t = 0u; t < st.pv.n_nodes; t = t + 1u) {
        if (st.pv.node_ar(t) != AR_SYM_APP || st.tid_vslot[t] == CPC_NONE_ID ||
            st.pv.get_pool(st.pv.node_a0(t)) != y) { continue; }
        for (u32 k = 0u; k < sy_ar; k = k + 1u) {
          u32 c = st.pv.child_at(t, k); u32 al = abv_limbs_for_sort(st.pv, st.pv.node_sort(c));
          u32 ao = abv_val_to_limb_off(st, st.vals[c]); if (st.oom != 0u) { return 0ULL; }
          for (u32 l = 0u; l < al; l = l + 1u) {
            bv::write_u64_le(out_ptr, pos, st.limbs[ao + l]); pos = pos + 8ULL;
          }
        }
        u32 rl = abv_limbs_for_sort(st.pv, rsid);
        u32 ro = abv_val_to_limb_off(st, st.vals[t]); if (st.oom != 0u) { return 0ULL; }
        for (u32 l = 0u; l < rl; l = l + 1u) {
          bv::write_u64_le(out_ptr, pos, st.limbs[ro + l]); pos = pos + 8ULL;
        }
      }
      n_ent = n_ent + 1u;
    }
  }
  if (pos > 0xFFFFFFFFULL) { return 0ULL; }
  bv::write_u32_le(out_ptr, 0ULL,  ABVM_MAGIC_U32);
  bv::write_u32_le(out_ptr, 4ULL,  ABVM_VERSION_U32);
  bv::write_u32_le(out_ptr, 8ULL,  n_ent);
  bv::write_u32_le(out_ptr, 12ULL, static_cast<u32>(pos));
  return pos;
}

} // namespace sundance::bvelim
"

/-! ## 4b. Independent Fail-Closed `"ABVM"` Model Validator (`bv_elim_model_val`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_elim_model_val "
#include \"sundance_bv_elim.hpp\"

namespace sundance::bvelim {

static bool abv_check_sort_limbs(bv::ProbView const &pv, u32 sid, const u64 *p) {
  u32 sk = pv.sort_kind(sid);
  if (sk == SORT_BOOL) { return p[0] <= 1ULL; }
  if (sk != SORT_BV) { return false; }
  u32 w = pv.sort_a(sid); u32 nl = (w + 63u) >> 6; u32 r = w & 63u;
  return (r == 0u) || ((p[nl - 1u] >> r) == 0ULL);
}

static void abv_copy_limbs_val(AbvEvalSt &st, u32 tid, u32 sid, u32 src_off) {
  if (st.pv.sort_kind(sid) == SORT_BOOL) {
    abv_set_bool(st.vals[tid], static_cast<u32>(st.limbs[src_off]));
    return;
  }
  u32 w = st.pv.sort_a(sid); u32 rl = (w + 63u) >> 6;
  u32 o = abv_alloc_limbs(st, rl);
  if (st.oom == 0u) {
    for (u32 l = 0u; l < rl; l = l + 1u) { st.limbs[o + l] = st.limbs[src_off + l]; }
  }
  abv_set_bv(st.vals[tid], w, o, rl);
}

static bool abv_load_abvm(AbvEvalSt &st, const u8 *mdl, u64 mlen) {
  if (mlen < 16ULL || bv::read_u32_le(mdl, 0ULL) != ABVM_MAGIC_U32 ||
      bv::read_u32_le(mdl, 4ULL) != ABVM_VERSION_U32) { return false; }
  u32 n_ent = bv::read_u32_le(mdl, 8ULL);
  u64 tot   = static_cast<u64>(bv::read_u32_le(mdl, 12ULL));
  if (tot < 16ULL || tot > mlen || (tot & 7ULL) != 0ULL) { return false; }
  u64 pos = 16ULL;
  for (u32 e = 0u; e < n_ent; e = e + 1u) {
    if (pos + 16ULL > tot) { return false; }
    u32 sy = bv::read_u32_le(mdl, pos); u32 kind = bv::read_u32_le(mdl, pos + 4ULL);
    u32 w2 = bv::read_u32_le(mdl, pos + 8ULL); u32 w3 = bv::read_u32_le(mdl, pos + 12ULL);
    pos = pos + 16ULL;
    if (sy >= st.pv.n_syms) { return false; }
    u64 yo = st.pv.sym_off + static_cast<u64>(sy) * 16ULL;
    u32 ka = bv::read_u32_le(st.pv.base, yo + 4ULL);
    u32 rsid = bv::read_u32_le(st.pv.base, yo + 8ULL);
    u32 poff = bv::read_u32_le(st.pv.base, yo + 12ULL);
    if (kind == 0u) {
      if ((ka >> 8) != 0u || st.pv.sort_kind(rsid) != SORT_BOOL || w2 > 1u || w3 != 0u) {
        return false;
      }
      abv_set_bool(st.sym_vals[sy], w2);
    } else if (kind == 1u) {
      u32 nl = (w2 + 63u) >> 6;
      if ((ka >> 8) != 0u || st.pv.sort_kind(rsid) != SORT_BV || st.pv.sort_a(rsid) != w2 ||
          w3 != nl || pos + static_cast<u64>(nl) * 8ULL > tot) { return false; }
      u32 off = abv_alloc_limbs(st, nl); if (st.oom != 0u) { return false; }
      for (u32 l = 0u; l < nl; l = l + 1u) {
        st.limbs[off + l] = bv::read_u64_le(mdl, pos); pos = pos + 8ULL;
      }
      if (!abv_check_sort_limbs(st.pv, rsid, st.limbs + off)) { return false; }
      abv_set_bv(st.sym_vals[sy], w2, off, nl);
    } else if (kind == 2u) {
      u32 ar = w2 & 0xFFFFu; u32 nr = w2 >> 16;
      if (ar == 0u || ar > 8u || (ka >> 8) != ar) { return false; }
      u32 arg_l = 0u;
      for (u32 k = 0u; k < ar; k = k + 1u) {
        u32 al = abv_limbs_for_sort(st.pv, st.pv.get_pool(poff + k));
        if (al == 0u) { return false; }
        arg_l = arg_l + al;
      }
      u32 ret_l = abv_limbs_for_sort(st.pv, rsid);
      if (ret_l == 0u || w3 != arg_l + ret_l || pos + static_cast<u64>(nr) * w3 * 8ULL > tot) {
        return false;
      }
      u32 doff = abv_alloc_limbs(st, nr * w3 + 1u); if (st.oom != 0u) { return false; }
      for (u32 r = 0u; r < nr; r = r + 1u) {
        u32 ro = doff + r * w3;
        for (u32 l = 0u; l < w3; l = l + 1u) {
          st.limbs[ro + l] = bv::read_u64_le(mdl, pos); pos = pos + 8ULL;
        }
        u32 ao = ro;
        for (u32 k = 0u; k < ar; k = k + 1u) {
          u32 asid = st.pv.get_pool(poff + k);
          if (!abv_check_sort_limbs(st.pv, asid, st.limbs + ao)) { return false; }
          ao = ao + abv_limbs_for_sort(st.pv, asid);
        }
        if (!abv_check_sort_limbs(st.pv, rsid, st.limbs + ro + arg_l)) { return false; }
        for (u32 pr = 0u; pr < r; pr = pr + 1u) {
          u32 po = doff + pr * w3;
          if (abv_limbs_eq(st.limbs + po, st.limbs + ro, arg_l) &&
              !abv_limbs_eq(st.limbs + po + arg_l, st.limbs + ro + arg_l, ret_l)) {
            return false;
          }
        }
      }
      AbvUfTab &ut = st.uf_tabs[sy];
      ut.arity = ar; ut.nrows = nr; ut.row_limbs = w3; ut.arg_limbs = arg_l; ut.data_off = doff;
    } else if (kind == 3u) {
      if ((ka >> 8) != 0u || st.pv.sort_kind(rsid) != SORT_ARRAY) { return false; }
      u32 isid = st.pv.sort_a(rsid); u32 esid = st.pv.sort_b(rsid);
      u32 il = abv_limbs_for_sort(st.pv, isid); u32 el = abv_limbs_for_sort(st.pv, esid);
      if (il == 0u || el == 0u || w3 != el + w2 * (il + el) ||
          pos + static_cast<u64>(w3) * 8ULL > tot) { return false; }
      u32 doff = abv_alloc_limbs(st, el); if (st.oom != 0u) { return false; }
      for (u32 l = 0u; l < el; l = l + 1u) {
        st.limbs[doff + l] = bv::read_u64_le(mdl, pos); pos = pos + 8ULL;
      }
      if (!abv_check_sort_limbs(st.pv, esid, st.limbs + doff)) { return false; }
      u32 mid = abv_mk_arr_map(st, rsid, doff, CPC_NONE_ID, CPC_NONE_ID, CPC_NONE_ID);
      u32 seen_p = st.n_arr_pairs;
      for (u32 p = 0u; p < w2; p = p + 1u) {
        u32 io = abv_alloc_limbs(st, il); u32 vo = abv_alloc_limbs(st, el);
        if (st.oom != 0u) { return false; }
        for (u32 l = 0u; l < il; l = l + 1u) {
          st.limbs[io + l] = bv::read_u64_le(mdl, pos); pos = pos + 8ULL;
        }
        for (u32 l = 0u; l < el; l = l + 1u) {
          st.limbs[vo + l] = bv::read_u64_le(mdl, pos); pos = pos + 8ULL;
        }
        if (!abv_check_sort_limbs(st.pv, isid, st.limbs + io) ||
            !abv_check_sort_limbs(st.pv, esid, st.limbs + vo)) { return false; }
        for (u32 q = seen_p; q < st.n_arr_pairs; q = q + 1u) {
          if (abv_limbs_eq(st.limbs + st.arr_pairs[q].idx_off, st.limbs + io, il) &&
              !abv_limbs_eq(st.limbs + st.arr_pairs[q].val_off, st.limbs + vo, el)) {
            return false;
          }
        }
        mid = abv_mk_arr_map(st, rsid, 0u, mid, io, vo);
        if (st.oom != 0u) { return false; }
      }
      abv_set_arr(st.sym_vals[sy], mid);
    } else { return false; }
  }
  return pos == tot;
}

extern \"C\" u64 sundance_validate_abv_model(const u8 *prob_ptr, u64 prob_len,
                                             const u8 *mdl_ptr, u64 mdl_len,
                                             u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || mdl_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + sizeof(AbvEvalSt) + 8192ULL) { return 0ULL; }
  AbvEvalSt *sp = reinterpret_cast<AbvEvalSt *>(waddr);
  if (!abv_init_eval_st(*sp, prob_ptr, prob_len, reinterpret_cast<u8 *>(waddr + sizeof(AbvEvalSt)),
                        work_cap - pad - sizeof(AbvEvalSt))) {
    return 0ULL;
  }
  AbvEvalSt &st = *sp;
  if (!abv_load_abvm(st, mdl_ptr, mdl_len) || st.oom != 0u) { return 0ULL; }
  for (u32 y = 0u; y < st.pv.n_syms && st.oom == 0u; y = y + 1u) {
    u64 yo = st.pv.sym_off + static_cast<u64>(y) * 16ULL;
    u32 ka = bv::read_u32_le(st.pv.base, yo + 4ULL);
    u32 rsid = bv::read_u32_le(st.pv.base, yo + 8ULL);
    if ((ka & 0xFFu) != 0u || (ka >> 8) != 0u || st.sym_vals[y].kind != AVAL_UNK) { continue; }
    u32 rsk = st.pv.sort_kind(rsid);
    if (rsk == SORT_BOOL) { abv_set_bool(st.sym_vals[y], 0u); }
    else if (rsk == SORT_BV) {
      u32 w = st.pv.sort_a(rsid); u32 nl = (w + 63u) >> 6;
      abv_set_bv(st.sym_vals[y], w, abv_alloc_limbs(st, nl), nl);
    } else if (rsk == SORT_ARRAY) {
      u32 el = abv_limbs_for_sort(st.pv, st.pv.sort_b(rsid));
      u32 mid = abv_mk_arr_map(st, rsid, abv_alloc_limbs(st, el), CPC_NONE_ID,
                               CPC_NONE_ID, CPC_NONE_ID);
      abv_set_arr(st.sym_vals[y], mid);
    }
  }
  for (u32 i = 0u; i < st.pv.n_nodes && st.oom == 0u; i = i + 1u) {
    if (st.reach[i] == 0u) { continue; }
    u32 op = st.pv.node_op(i); u32 ar = st.pv.node_ar(i);
    u32 sid = st.pv.node_sort(i); u32 sk = st.pv.sort_kind(sid); u32 nc = st.pv.child_count(i);
    if (sk == SORT_INT) { continue; }
    if (op == OP_SYM_REF && ar == AR_SYM_REF) {
      abv_copy_val(st.vals[i], st.sym_vals[st.pv.node_a0(i)]);
    }
    else if (ar == AR_SYM_APP) {
      u32 sy = st.pv.get_pool(st.pv.node_a0(i)); AbvUfTab const &ut = st.uf_tabs[sy];
      u32 rl = abv_limbs_for_sort(st.pv, sid);
      u32 roff = (ut.nrows > 0u) ? (ut.data_off + ut.arg_limbs) : abv_alloc_limbs(st, rl);
      for (u32 r = 0u; r < ut.nrows; r = r + 1u) {
        u32 base = ut.data_off + r * ut.row_limbs; u32 ao = base; bool m = true;
        for (u32 k = 0u; k < nc && m; k = k + 1u) {
          AbvVal const &vk = st.vals[st.pv.child_at(i, k)];
          if (vk.kind == AVAL_UNK) { return 0ULL; }
          u32 kl = (vk.kind == AVAL_BV) ? vk.n_limbs : 1u;
          u32 ko = abv_val_to_limb_off(st, vk);
          if (!abv_limbs_eq(st.limbs + ao, st.limbs + ko, kl)) { m = false; }
          ao = ao + kl;
        }
        if (m) { roff = base + ut.arg_limbs; break; }
      }
      abv_copy_limbs_val(st, i, sid, roff);
    } else if (op == OP_ARRAY_CONST && nc == 1u) {
      AbvVal const &v0 = st.vals[st.pv.node_a0(i)];
      if (v0.kind == AVAL_UNK) { return 0ULL; }
      abv_set_arr(st.vals[i], abv_mk_arr_map(st, sid, abv_val_to_limb_off(st, v0),
                                             CPC_NONE_ID, CPC_NONE_ID, CPC_NONE_ID));
    } else if (op == OP_ARRAY_STORE && nc == 3u) {
      AbvVal const &va = st.vals[st.pv.child_at(i, 0u)];
      AbvVal const &vi = st.vals[st.pv.child_at(i, 1u)];
      AbvVal const &vv = st.vals[st.pv.child_at(i, 2u)];
      if (va.kind != AVAL_ARR || vi.kind == AVAL_UNK || vv.kind == AVAL_UNK) { return 0ULL; }
      abv_set_arr(st.vals[i], abv_mk_arr_map(st, sid, 0u, va.off,
                    abv_val_to_limb_off(st, vi), abv_val_to_limb_off(st, vv)));
    } else if (op == OP_ARRAY_SELECT && nc == 2u) {
      AbvVal const &va = st.vals[st.pv.node_a0(i)]; AbvVal const &vi = st.vals[st.pv.node_a1(i)];
      if (va.kind != AVAL_ARR || vi.kind == AVAL_UNK) { return 0ULL; }
      u32 vo = abv_arr_lookup(st, va.off, abv_val_to_limb_off(st, vi));
      abv_copy_limbs_val(st, i, sid, vo);
    } else if (op == OP_ARRAY_DEQ_DIFF && nc == 2u) {
      AbvVal const &va = st.vals[st.pv.node_a0(i)]; AbvVal const &vb = st.vals[st.pv.node_a1(i)];
      if (va.kind != AVAL_ARR || vb.kind != AVAL_ARR) { return 0ULL; }
      AbvArrMap const &ma = st.arr_maps[va.off]; AbvArrMap const &mb = st.arr_maps[vb.off];
      u32 rl = ma.idx_limbs; u32 el = ma.elem_limbs; u32 wo = abv_alloc_limbs(st, rl);
      for (u32 p = 0u; p < ma.n_pairs; p = p + 1u) {
        u32 io = st.arr_pairs[ma.pairs_off + p].idx_off;
        if (!abv_limbs_eq(st.limbs + st.arr_pairs[ma.pairs_off + p].val_off,
                          st.limbs + abv_arr_lookup(st, vb.off, io), el)) { wo = io; break; }
      }
      for (u32 p = 0u; p < mb.n_pairs; p = p + 1u) {
        u32 io = st.arr_pairs[mb.pairs_off + p].idx_off;
        if (!abv_limbs_eq(st.limbs + st.arr_pairs[mb.pairs_off + p].val_off,
                          st.limbs + abv_arr_lookup(st, va.off, io), el)) { wo = io; break; }
      }
      abv_copy_limbs_val(st, i, sid, wo);
    } else if ((op == OP_EQ || op == OP_DISTINCT) && nc >= 2u &&
               st.pv.node_sort_kind(st.pv.child_at(i, 0u)) != SORT_INT) {
      bool is_d = (op == OP_DISTINCT); bool res = true;
      for (u32 a = 0u; a < (is_d ? nc : (nc - 1u)) && res; a = a + 1u) {
        for (u32 b = a + 1u; b < (is_d ? nc : (a + 2u)) && res; b = b + 1u) {
          AbvVal const &va = st.vals[st.pv.child_at(i, a)];
          AbvVal const &vb = st.vals[st.pv.child_at(i, b)];
          if (va.kind == AVAL_UNK || va.kind != vb.kind) { return 0ULL; }
          bool eq = (va.kind == AVAL_BOOL) ? (va.width == vb.width)
                  : ((va.kind == AVAL_ARR) ? abv_arr_maps_eq(st, va.off, vb.off)
                  : abv_limbs_eq(st.limbs + va.off, st.limbs + vb.off, va.n_limbs));
          if (is_d ? eq : !eq) { res = false; }
        }
      }
      abv_set_bool(st.vals[i], res ? 1u : 0u);
    } else { abv_eval_bv_or_bool_core(st, i); }
  }
  if (st.oom != 0u) { return 0ULL; }
  for (u32 a = 0u; a < st.pv.n_asserts; a = a + 1u) {
    AbvVal const &av = st.vals[st.pv.get_assert(a)];
    if (av.kind != AVAL_BOOL || av.width != 1u) { return 0ULL; }
  }
  return 1ULL;
}

} // namespace sundance::bvelim
"

/-! ## 5. `PROB'` / `CPCP` Serialization & `SCPR` Solver (`bv_elim_solve`) -/

cpp0_decl! (wf := true, prune_inline := true) bv_elim_solve "
#include \"sundance_bv_elim.hpp\"

extern \"C\" {
  bool bv_validate(const u8 *prog_ptr, u64 prog_len);
  bool bv_init_workspace(u8 *h, u8 *work_base, u64 avail, const u8 *prog_ptr);
  bool bv_eval_program(u8 *h);
  void bv_coi_mark(u8 *h, u32 root);
  bool bv_dimacs_write(u8 *h, u32 root);
  u64  kissat_solve_bytes(const u8 *cnf_ptr, u64 cnf_len, u8 *work_ptr, u64 work_cap, u64 fuel);
  u64  lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                        u8 *work_ptr, u64 work_len);
  u64  sundance_bv_lower_sub_art_ext(const u8 *prob_ptr, u64 prob_len_and_n_extra,
                                     const u32 *extra_conjs, u8 *out_ptr, u64 out_cap,
                                     const u64 *work_pair2);
  u64  sundance_validate_abv_model(const u8 *prob_ptr, u64 prob_len,
                                   const u8 *mdl_ptr, u64 mdl_len,
                                   u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {
u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap);
}

namespace sundance::bvelim {

void bv_elim_saturate_arrays(BvElimCtx *ctx);
void bv_elim_saturate_uf(BvElimCtx *ctx);

static u64 bve_dag_hash(DagView const *d, u32 a0, u32 a1, u32 op_ar, u32 sid) {
  u32 ar = op_ar >> 16u;
  u64 h = fx_mix64((static_cast<u64>(op_ar) << 32ULL) | static_cast<u64>(sid));
  if (ar == AR_POOLED || ar == AR_SYM_APP) {
    h = h ^ fx_mix64(static_cast<u64>(a1));
    for (u32 i = 0u; i < a1; i = i + 1u) { h = fx_mix64(h ^ static_cast<u64>(d->pool[a0 + i])); }
  } else {
    h = fx_mix64(h ^ ((static_cast<u64>(a0) << 32ULL) | static_cast<u64>(a1)));
  }
  return h;
}

static BvElimCtx *bve_init_ctx(const u8 *prob_ptr, u64 prob_len, u8 *arena_ptr, u64 arena_cap) {
  u64 csz = bv::align8_u64(sizeof(BvElimCtx));
  if (arena_cap <= csz + 16384ULL) { return nullptr; }
  BvElimCtx *ctx = reinterpret_cast<BvElimCtx *>(arena_ptr);
  for (u64 z = 0ULL; z < csz; z = z + 1ULL) { arena_ptr[z] = 0u; }
  ctx->arena.init(arena_ptr + csz, arena_cap - csz);
  if (!bv::parse_and_validate_prob(prob_ptr, prob_len, ctx->pv)) { return nullptr; }
  ctx->orig_prob = prob_ptr; ctx->orig_plen = prob_len;
  ctx->orig_ns   = ctx->pv.n_sorts;   ctx->orig_nsy  = ctx->pv.n_syms;
  ctx->orig_nn   = ctx->pv.n_nodes;   ctx->orig_np   = ctx->pv.n_pool;
  ctx->orig_nlit = ctx->pv.n_lit;     ctx->orig_na   = ctx->pv.n_asserts;
  ctx->orig_nlem = ctx->pv.n_lemmas;  ctx->orig_ndt  = ctx->pv.n_dt;
  u64 rem = (ctx->arena.cap > 16384ULL) ? (ctx->arena.cap - 16384ULL) : 0ULL;
  u64 max_n64 = rem / 256ULL;
  u32 min_n = ctx->orig_nn + 64u;
  if (max_n64 < static_cast<u64>(min_n)) { return nullptr; }
  u64 target_n = static_cast<u64>(ctx->orig_nn) * 32ULL + 8192ULL;
  u32 want_n = static_cast<u32>((target_n < max_n64) ? target_n : max_n64);
  u32 cap_p = ctx->orig_np + want_n * 4u;
  if (!dag_init(&ctx->dag, &ctx->arena, ctx->orig_ns + 4u, ctx->orig_nsy + 4u, want_n, cap_p)) {
    return nullptr;
  }
  DagView *d = &ctx->dag;
  d->n_sorts = ctx->orig_ns; d->bool_sort = CPC_NONE_ID;
  for (u32 s = 0u; s < ctx->orig_ns; s = s + 1u) {
    d->sorts[s].self = s; d->sorts[s].kind = ctx->pv.sort_kind(s);
    d->sorts[s].a = ctx->pv.sort_a(s); d->sorts[s].b = ctx->pv.sort_b(s);
    if (d->sorts[s].kind == SORT_BOOL && d->bool_sort == CPC_NONE_ID) { d->bool_sort = s; }
  }
  if (d->bool_sort == CPC_NONE_ID) { d->bool_sort = dag_add_sort(d, SORT_BOOL, 0u, 0u); }
  d->n_syms = ctx->orig_nsy;
  for (u32 y = 0u; y < ctx->orig_nsy; y = y + 1u) {
    u64 yo = ctx->pv.sym_off + static_cast<u64>(y) * 16ULL;
    d->syms[y].self = y;
    d->syms[y].kind_arity = bv::read_u32_le(prob_ptr, yo + 4ULL);
    d->syms[y].ret_sort   = bv::read_u32_le(prob_ptr, yo + 8ULL);
    d->syms[y].pool_off   = bv::read_u32_le(prob_ptr, yo + 12ULL);
  }
  d->n_pool = ctx->orig_np;
  for (u32 p = 0u; p < ctx->orig_np; p = p + 1u) { d->pool[p] = ctx->pv.get_pool(p); }
  d->n_nodes = ctx->orig_nn;
  u32 hcap = d->hc_mask + 1u;
  for (u32 i = 0u; i < ctx->orig_nn; i = i + 1u) {
    u32 a0 = ctx->pv.node_a0(i); u32 a1 = ctx->pv.node_a1(i);
    u32 oa = ctx->pv.node_op_ar(i); u32 sid = ctx->pv.node_sort(i);
    d->nodes[i].a0 = a0; d->nodes[i].a1 = a1; d->nodes[i].op_ar = oa; d->nodes[i].sort_id = sid;
    if ((oa >> 16u) != AR_LITERAL) {
      u32 sl = static_cast<u32>(bve_dag_hash(d, a0, a1, oa, sid)) & d->hc_mask;
      for (u32 st = 0u; st < hcap; st = st + 1u) {
        if (d->hc_slots[sl] == CPC_NONE_ID) { d->hc_slots[sl] = i; break; }
        sl = (sl + 1u) & d->hc_mask;
      }
    }
  }
  d->true_term  = dag_mk_node(d, OP_BOOL_TRUE,  AR_INLINE0, 0u, 0u, d->bool_sort);
  d->false_term = dag_mk_node(d, OP_BOOL_FALSE, AR_INLINE0, 0u, 0u, d->bool_sort);
  if (d->true_term == CPC_NONE_ID || d->false_term == CPC_NONE_ID) { return nullptr; }
  u32 cap_st = want_n; u32 dcap = next_pow2_u32(cap_st * 2u);
  ctx->extra_conjs = reinterpret_cast<u32 *>(ctx->arena.alloc_bytes(cap_st * 4ULL, 4ULL));
  ctx->cert_conjs  = reinterpret_cast<u32 *>(ctx->arena.alloc_bytes(cap_st * 4ULL, 4ULL));
  ctx->steps       = reinterpret_cast<BvElimStep *>(ctx->arena.alloc_bytes(cap_st * 24ULL, 8ULL));
  ctx->dedup       = reinterpret_cast<BvElimDedup *>(ctx->arena.alloc_bytes(dcap * 16ULL, 8ULL));
  if (ctx->extra_conjs == nullptr || ctx->cert_conjs == nullptr || ctx->steps == nullptr ||
      ctx->dedup == nullptr || ctx->arena.cap <= ctx->arena.used + 1024ULL) { return nullptr; }
  u64 cc_b = (ctx->arena.cap - ctx->arena.used - 64ULL) & ~7ULL;
  if (cc_b > 0x3FFFFFFFULL) { cc_b = 0x3FFFFFF8ULL; }
  ctx->cc_aux = ctx->arena.alloc_bytes(cc_b, 8ULL);
  if (ctx->cc_aux == nullptr) { return nullptr; }
  ctx->n_extra = 0u; ctx->cap_extra = cap_st;
  ctx->n_steps = 0u; ctx->cap_steps = cap_st;
  ctx->dedup_cap = dcap; ctx->dedup_mask = dcap - 1u;
  ctx->n_cc_aux = 0u; ctx->cap_cc_aux = static_cast<u32>(cc_b);
  ctx->has_unprov = 0u; ctx->oom = 0u;
  return ctx;
}

static u64 bve_serialize_prob(BvElimCtx const *ctx, u8 *dst, u64 cap) {
  DagView const *d = &ctx->dag;
  u64 p_b   = bv::align8_u64(static_cast<u64>(d->n_pool) * 4ULL);
  u64 lit_b = static_cast<u64>(ctx->orig_nlit) * 8ULL;
  u64 a_b   = bv::align8_u64(static_cast<u64>(ctx->orig_na) * 4ULL);
  u64 lem_b = bv::align8_u64(static_cast<u64>(ctx->orig_nlem) * 4ULL);
  u64 dt_b  = bv::align8_u64(static_cast<u64>(ctx->orig_ndt) * 4ULL);
  u64 tot = 64ULL + (static_cast<u64>(d->n_sorts) + static_cast<u64>(d->n_syms) +
                     static_cast<u64>(d->n_nodes)) * 16ULL + p_b + lit_b + a_b + lem_b + dt_b;
  if (tot > cap || tot > 0x7FFFFFFFULL) { return 0ULL; }
  for (u64 z = 0ULL; z < tot; z = z + 1ULL) { dst[z] = 0u; }
  bv::write_u32_le(dst, 0ULL,  CPC_PROB_MAGIC);   bv::write_u32_le(dst, 4ULL,  CPC_WIRE_VERSION);
  bv::write_u32_le(dst, 8ULL,  d->n_sorts);       bv::write_u32_le(dst, 12ULL, d->n_syms);
  bv::write_u32_le(dst, 16ULL, d->n_nodes);       bv::write_u32_le(dst, 20ULL, d->n_pool);
  bv::write_u32_le(dst, 24ULL, ctx->orig_nlit);   bv::write_u32_le(dst, 28ULL, ctx->orig_na);
  bv::write_u32_le(dst, 32ULL, ctx->orig_nlem);   bv::write_u32_le(dst, 36ULL, ctx->orig_ndt);
  bv::write_u32_le(dst, 40ULL, static_cast<u32>(tot));
  u64 cur = 64ULL;
  for (u32 i = 0u; i < d->n_sorts; i = i + 1u) {
    bv::write_u32_le(dst, cur + 0ULL, d->sorts[i].self);
    bv::write_u32_le(dst, cur + 4ULL, d->sorts[i].kind);
    bv::write_u32_le(dst, cur + 8ULL, d->sorts[i].a);
    bv::write_u32_le(dst, cur + 12ULL, d->sorts[i].b);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < d->n_syms; i = i + 1u) {
    bv::write_u32_le(dst, cur + 0ULL, d->syms[i].self);
    bv::write_u32_le(dst, cur + 4ULL, d->syms[i].kind_arity);
    bv::write_u32_le(dst, cur + 8ULL, d->syms[i].ret_sort);
    bv::write_u32_le(dst, cur + 12ULL, d->syms[i].pool_off);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < d->n_nodes; i = i + 1u) {
    bv::write_u32_le(dst, cur + 0ULL, d->nodes[i].a0);
    bv::write_u32_le(dst, cur + 4ULL, d->nodes[i].a1);
    bv::write_u32_le(dst, cur + 8ULL, d->nodes[i].op_ar);
    bv::write_u32_le(dst, cur + 12ULL, d->nodes[i].sort_id);
    cur = cur + 16ULL;
  }
  for (u32 i = 0u; i < d->n_pool; i = i + 1u) { bv::write_u32_le(dst, cur + i * 4ULL, d->pool[i]); }
  cur = cur + p_b;
  u64 orig_tail = tot - cur;
  for (u64 b = 0ULL; b < orig_tail; b = b + 1ULL) {
    dst[cur + b] = ctx->orig_prob[ctx->pv.lit_off + b];
  }
  return tot;
}

static u64 bve_emit_cpcp_cert(BvElimCtx const *ctx, const u8 *art_aux, u64 bvp32_len,
                              u64 art_aux_len, u8 *out_ptr, u64 out_cap) {
  u32 na = ctx->orig_na; u32 nth = ctx->n_steps; u32 n_prior = na + nth;
  u32 sw = na * 5u + (4u + n_prior + 2u);
  for (u32 s = 0u; s < nth; s = s + 1u) {
    sw = sw + ((ctx->steps[s].opc == STEP_SUB_CC) ? 8u : 4u);
  }
  u64 art_end = bv::align8_u64(art_aux_len);
  u64 aux_tot = bv::align8_u64(art_end + static_cast<u64>(ctx->n_cc_aux));
  u64 aux_off = bv::align8_u64(64ULL + static_cast<u64>(sw) * 4ULL);
  u64 tot     = bv::align8_u64(aux_off + aux_tot);
  if (tot > out_cap || aux_tot > 0x7FFFFFFFULL || tot > 0xFFFFFFFFULL) { return 0ULL; }
  for (u64 z = 0ULL; z < aux_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  bv::write_u32_le(out_ptr, 0ULL,  CPC_CERT_MAGIC);
  bv::write_u32_le(out_ptr, 4ULL,  CPC_WIRE_VERSION);
  bv::write_u32_le(out_ptr, 28ULL, n_prior + 1u);
  bv::write_u32_le(out_ptr, 32ULL, sw);
  bv::write_u32_le(out_ptr, 40ULL, 65536u);
  bv::write_u32_le(out_ptr, 44ULL, static_cast<u32>(aux_tot));
  u64 spos = 64ULL;
  for (u32 k = 0u; k < na; k = k + 1u) {
    bv::write_u32_le(out_ptr, spos + 0ULL,  STEP_ASSUME);
    bv::write_u32_le(out_ptr, spos + 4ULL,  ctx->pv.get_assert(k));
    bv::write_u32_le(out_ptr, spos + 8ULL,  0u);
    bv::write_u32_le(out_ptr, spos + 12ULL, 1u);
    bv::write_u32_le(out_ptr, spos + 16ULL, k);
    spos = spos + 20ULL;
  }
  u32 cc_base = static_cast<u32>(art_end);
  for (u32 s = 0u; s < nth; s = s + 1u) {
    BvElimStep const &st = ctx->steps[s];
    u32 s_na = (st.opc == STEP_SUB_CC) ? 4u : 0u;
    bv::write_u32_le(out_ptr, spos + 0ULL,  st.opc);
    bv::write_u32_le(out_ptr, spos + 4ULL,  st.concl_tid);
    bv::write_u32_le(out_ptr, spos + 8ULL,  0u);
    bv::write_u32_le(out_ptr, spos + 12ULL, s_na);
    spos = spos + 16ULL;
    if (s_na == 4u) {
      bv::write_u32_le(out_ptr, spos + 0ULL,  cc_base + st.cc_off);
      bv::write_u32_le(out_ptr, spos + 4ULL,  st.cc_len);
      bv::write_u32_le(out_ptr, spos + 8ULL,  cc_base + st.map_off);
      bv::write_u32_le(out_ptr, spos + 12ULL, st.n_cc);
      spos = spos + 16ULL;
    }
  }
  bv::write_u32_le(out_ptr, spos + 0ULL,  STEP_SUB_ART_U32);
  bv::write_u32_le(out_ptr, spos + 4ULL,  ctx->dag.false_term);
  bv::write_u32_le(out_ptr, spos + 8ULL,  n_prior);
  bv::write_u32_le(out_ptr, spos + 12ULL, 2u);
  spos = spos + 16ULL;
  for (u32 p = 0u; p < n_prior; p = p + 1u) {
    bv::write_u32_le(out_ptr, spos, p); spos = spos + 4ULL;
  }
  bv::write_u32_le(out_ptr, spos + 0ULL, 0u);
  bv::write_u32_le(out_ptr, spos + 4ULL, static_cast<u32>(bvp32_len));
  for (u64 b = 0ULL; b < art_aux_len; b = b + 1ULL) { out_ptr[aux_off + b] = art_aux[b]; }
  for (u64 b = art_aux_len; b < art_end; b = b + 1ULL) { out_ptr[aux_off + b] = 0u; }
  for (u64 b = 0ULL; b < static_cast<u64>(ctx->n_cc_aux); b = b + 1ULL) {
    out_ptr[aux_off + art_end + b] = ctx->cc_aux[b];
  }
  for (u64 b = aux_off + art_end + ctx->n_cc_aux; b < tot; b = b + 1ULL) { out_ptr[b] = 0u; }
  return tot;
}

static u64 bve_try_solve_bvp(BvElimCtx *ctx, const u8 *eprob, u64 eplen, bool cert_only,
                             u64 fuel_and_bvp_cap, u8 *bvp_buf) {
  u32 f32 = static_cast<u32>(fuel_and_bvp_cap >> 32);
  u64 bvp_cap = fuel_and_bvp_cap & 0xFFFFFFFFULL;
  u64 eff_fuel = (f32 == 0u) ? BVELIM_DEF_FUEL : static_cast<u64>(f32);
  u8 *sub_work = reinterpret_cast<u8 *>(ctx->wp2[0]);
  u64 sub_wcap = ctx->wp2[1];
  u32 ne = cert_only ? ctx->n_steps : ctx->n_extra;
  const u32 *ec = cert_only ? ctx->cert_conjs : ctx->extra_conjs;
  u64 bvp32_len = sundance_bv_lower_sub_art_ext(
      eprob, eplen | (static_cast<u64>(ne) << 32), ec, bvp_buf, bvp_cap, ctx->wp2);
  if (bvp32_len == 0ULL || sub_wcap < bv::KB_BV_HDR_BYTES) { return 0ULL; }
  if (!bv_validate(bvp_buf, bvp32_len) ||
      !bv_init_workspace(sub_work, sub_work, sub_wcap, bvp_buf) ||
      !bv_eval_program(sub_work)) {
    return 0ULL;
  }
  bv::KbBvHdr *h = reinterpret_cast<bv::KbBvHdr *>(sub_work);
  u32 root_lit = reinterpret_cast<const u32 *>(h->slice_off_ptr)[h->root_node];
  ctx->last_root_lit = root_lit;
  if (root_lit == 0u) { return (bvp32_len << 8) | 20ULL; }
  if (root_lit == 1u) {
    bv::write_u64_le(sub_work, 0ULL, bv::BV_TRIVIAL_SAT_SENTINEL);
    return (bvp32_len << 8) | 10ULL;
  }
  h->marks_ptr = h->aig_ptr + (static_cast<u64>(h->aig_len) << 3);
  if (h->marks_ptr > h->work_end || static_cast<u64>(h->aig_len) > h->work_end - h->marks_ptr) {
    return 0ULL;
  }
  bv_coi_mark(sub_work, root_lit);
  if (!bv_dimacs_write(sub_work, root_lit)) { return 0ULL; }
  const u8 *dptr = reinterpret_cast<const u8 *>(h->dimacs_start);
  u64 dlen = static_cast<u64>(h->dimacs_len);
  u64 kcap = h->dimacs_start - reinterpret_cast<u64>(sub_work);
  ctx->last_dstart = h->dimacs_start;
  ctx->last_dlen   = h->dimacs_len;
  ctx->last_kcap   = kcap;
  bv::write_u64_le(sub_work, 0ULL, 0ULL);
  u64 rc = kissat_solve_bytes(dptr, dlen, sub_work, kcap, eff_fuel);
  if (rc == 10ULL || rc == 20ULL) { return (bvp32_len << 8) | rc; }
  return 0ULL;
}

extern \"C\" u64 sundance_bv_elim_solve_scpr(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                             u8 *scpr_out, u64 scpr_cap,
                                             u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || scpr_out == nullptr || work_ptr == nullptr || scpr_cap < 128ULL) {
    return 0ULL;
  }
  u64 prob_len = prob_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32      = static_cast<u32>(prob_len_and_fuel >> 32);
  u64 waddr = bv::align8_u64(reinterpret_cast<u64>(work_ptr));
  u64 pad = waddr - reinterpret_cast<u64>(work_ptr);
  if (work_cap <= pad + 131072ULL) { return 0ULL; }
  u8 *wbase = reinterpret_cast<u8 *>(waddr);
  u64 avail = work_cap - pad;
  u32 est_nn = (prob_len >= 20ULL) ? bv::read_u32_le(prob_ptr, 16ULL) : 256u;
  u64 want_ctx = bv::align8_u64((static_cast<u64>(est_nn) * 24ULL + 4096ULL) * 256ULL);
  u64 max_ctx = bv::align8_u64(avail >> 2);
  u64 ctx_cap = (want_ctx < max_ctx) ? ((want_ctx < 65536ULL) ? 65536ULL : want_ctx) : max_ctx;
  u64 rem_work = avail - ctx_cap;
  u64 bvp_cap = bv::align8_u64(rem_work >> 3);
  if (bvp_cap < 32768ULL) { bvp_cap = bv::align8_u64(rem_work >> 2); }
  if (bvp_cap > 0x7FFFFFF8ULL) { bvp_cap = 0x7FFFFFF8ULL; }
  if (ctx_cap < 32768ULL || bvp_cap < 8192ULL || rem_work <= bvp_cap + 32768ULL) { return 0ULL; }
  u8 *bvp_buf  = wbase + ctx_cap;
  u8 *sub_work = bvp_buf + bvp_cap;
  u64 sub_wcap = rem_work - bvp_cap;

  BvElimCtx *ctx = bve_init_ctx(prob_ptr, prob_len, wbase, ctx_cap);
  if (ctx == nullptr) { return 0ULL; }
  bv_elim_saturate_arrays(ctx);
  bv_elim_saturate_uf(ctx);
  if (ctx->oom != 0u) { return 0ULL; }

  for (u64 i = 0ULL; i < 32ULL; i = i + 1ULL) { scpr_out[i] = 0u; }
  u64 eplen = bve_serialize_prob(ctx, scpr_out + 32ULL, scpr_cap - 32ULL);
  u64 pay_off = bv::align8_u64(32ULL + eplen);
  if (eplen == 0ULL || pay_off >= scpr_cap) { return 0ULL; }
  for (u64 z = 32ULL + eplen; z < pay_off; z = z + 1ULL) { scpr_out[z] = 0u; }
  u8 *pay = scpr_out + pay_off; u64 pay_cap = scpr_cap - pay_off;

  ctx->wp2[0] = reinterpret_cast<u64>(sub_work);
  ctx->wp2[1] = sub_wcap;
  u64 fb = bvp_cap | (static_cast<u64>(f32) << 32);
  u64 res = bve_try_solve_bvp(ctx, scpr_out + 32ULL, eplen, false, fb, bvp_buf);
  u64 rc = res & 0xFFULL;
  u64 bvp32_len = res >> 8;

  if (rc == 10ULL) {
    u32 orig_nsy = ctx->orig_nsy;
    u32 approx_sat = ctx->approx_sat;
    u64 ks_save_cap = bv::align8_u64(sub_wcap >> 1);
    u64 *pair4 = reinterpret_cast<u64 *>(wbase);
    pair4[0] = reinterpret_cast<u64>(pay);
    pair4[1] = pay_cap;
    pair4[2] = reinterpret_cast<u64>(sub_work + ks_save_cap);
    pair4[3] = sub_wcap - ks_save_cap;
    if (bv::read_u64_le(sub_work, 0ULL) != bv::BV_TRIVIAL_SAT_SENTINEL) {
      const u8 *kh = sub_work + bv::KISSAT_M6_EXT_BYTES;
      u64 mv = bv::read_u64_le(kh, 0ULL);
      u64 val_ptr = bv::read_u64_le(kh, bv::KISSAT_VALUES_OFF);
      u64 need_end = val_ptr + (mv << 1) + 64ULL - reinterpret_cast<u64>(sub_work);
      if (val_ptr >= reinterpret_cast<u64>(sub_work) && need_end < sub_wcap) {
        u64 sc = bv::align8_u64(need_end);
        if (sc + 16384ULL <= sub_wcap) {
          pair4[2] = reinterpret_cast<u64>(sub_work + sc);
          pair4[3] = sub_wcap - sc;
        } else { return 0ULL; }
      }
    }
    u64 mlen = abv_emit_model_from_kissat(scpr_out + 32ULL, eplen, orig_nsy,
                                          bvp_buf, sub_work, pair4);
    if (mlen == 0ULL) { return 0ULL; }
    if (approx_sat != 0u &&
        sundance_validate_abv_model(prob_ptr, prob_len, pay, mlen,
                                    reinterpret_cast<u8 *>(pair4[2]), pair4[3]) != 1ULL) {
      return 0ULL;
    }
    bv::write_u32_le(scpr_out, 0ULL,  bv::SCPR_RES_MAGIC);
    bv::write_u32_le(scpr_out, 4ULL,  10u);
    bv::write_u32_le(scpr_out, 8ULL,  32u);
    bv::write_u32_le(scpr_out, 12ULL, static_cast<u32>(eplen));
    bv::write_u32_le(scpr_out, 16ULL, static_cast<u32>(pay_off));
    bv::write_u32_le(scpr_out, 20ULL, static_cast<u32>(mlen));
    bv::write_u32_le(scpr_out, 24ULL, 0u);
    bv::write_u32_le(scpr_out, 28ULL, 0u);
    return 10ULL;
  }

  if (rc == 20ULL) {
    if (ctx->has_unprov != 0u) {
      res = bve_try_solve_bvp(ctx, scpr_out + 32ULL, eplen, true, fb, bvp_buf);
      if ((res & 0xFFULL) != 20ULL) { return 0ULL; }
      bvp32_len = res >> 8;
    }
    u64 tail_off = bv::align8_u64(bvp32_len);
    u64 lrat_off = static_cast<u64>(bv::read_u32_le(bvp_buf, tail_off + 8ULL));
    u64 art_end = lrat_off;
    if (ctx->last_root_lit == 0u) {
      bv::write_u32_le(bvp_buf, tail_off + 12ULL, 0u);
    } else {
      if (lrat_off >= bvp_cap) { return 0ULL; }
      const u8 *dptr = reinterpret_cast<const u8 *>(ctx->last_dstart);
      u64 dlen = static_cast<u64>(ctx->last_dlen);
      u64 kcap = ctx->last_kcap;
      u64 lcap = bvp_cap - lrat_off;
      if (lcap > 0x7FFFFFFFULL) { lcap = 0x7FFFFFFFULL; }
      u64 lrat_len = bv::capture_binary_lrat_fueled(
          dptr, dlen, bvp_buf + lrat_off, lcap | (static_cast<u64>(f32) << 32), sub_work, kcap);
      if (lrat_len == 0ULL ||
          lrat_check_bytes(dptr, dlen, bvp_buf + lrat_off, lrat_len, sub_work, kcap) != 1ULL) {
        return 0ULL;
      }
      art_end = bv::align8_u64(lrat_off + lrat_len);
      if (art_end > bvp_cap) { return 0ULL; }
      for (u64 z = lrat_off + lrat_len; z < art_end; z = z + 1ULL) { bvp_buf[z] = 0u; }
      bv::write_u32_le(bvp_buf, tail_off + 12ULL, static_cast<u32>(lrat_len));
    }
    u64 clen = bve_emit_cpcp_cert(ctx, bvp_buf, bvp32_len, art_end, pay, pay_cap);
    if (clen == 0ULL) { return 0ULL; }
    bv::write_u32_le(scpr_out, 0ULL,  bv::SCPR_RES_MAGIC);
    bv::write_u32_le(scpr_out, 4ULL,  20u);
    bv::write_u32_le(scpr_out, 8ULL,  32u);
    bv::write_u32_le(scpr_out, 12ULL, static_cast<u32>(eplen));
    bv::write_u32_le(scpr_out, 16ULL, static_cast<u32>(pay_off));
    bv::write_u32_le(scpr_out, 20ULL, static_cast<u32>(clen));
    bv::write_u32_le(scpr_out, 24ULL, bv::read_u32_le(pay, 28ULL));
    bv::write_u32_le(scpr_out, 28ULL, 2u);
    return 20ULL;
  }
  return 0ULL;
}

} // namespace sundance::bvelim
"

/-- Callee-first topological function list of `Sundance.Src.BvTheoryElim`. -/
def bvTheoryElimFns : List Fn :=
  bv_elim_bv_ops_fns ++ bv_elim_bv_preds_fns ++ bv_elim_axioms_fns ++
  bv_elim_model_emit_fns ++ bv_elim_model_val_fns ++ bv_elim_solve_fns

end -- @[expose] public section

#guard bvTheoryElimFns.all (fun f => f.as.length <= 6)
#guard (bvTheoryElimFns.map Fn.name).eraseDups.length == bvTheoryElimFns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

/-- Every function in `bvTheoryElimFns` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem bvTheoryElimFns_wf : ∀ f ∈ bvTheoryElimFns, f.Wf := by
  have h := append_wf bv_elim_bv_ops_fns_wf bv_elim_bv_preds_fns_wf
  have h := append_wf h bv_elim_axioms_fns_wf
  have h := append_wf h bv_elim_model_emit_fns_wf
  have h := append_wf h bv_elim_model_val_fns_wf
  exact append_wf h bv_elim_solve_fns_wf

end

end LeanQbe.T.Examples.Sundance.Src
