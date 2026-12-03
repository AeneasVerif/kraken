/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.Src.Header
import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.Src.Header

/-!
# CEC v2 Parsing, Workspace Layout, CEX Checking & Driver (`Cec/Src/Driver.lean`)

Implements `cec_driver_fns` (`12` C0 functions, `<= 40` LOC each, `<= 6` args each):
- Workspace partitioning with I1/I2/I4 fixes (`cec_compute_layout`, `cec_init_tables`).
- `CEC2` problem parsing (`cec_parse_gates`, `cec_parse_outs`, `cec_parse_problem`).
- Deterministic CEX verification (`cec_eval_orig_cex`, `cec_check_cex_pi`).
- `CEH2` hint execution & empty-hints fallback (`cec_exec_hint_op`, `cec_check_empty_hints`).
- Entrypoints (`cec_init_ctx`, `cec_run_ctx`, `cec_check_bytes`).

Strictly data-pure (`0` proof/spec/lemma/ISA/LRAT/ARiSCA imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Src.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Src

@[expose] public section

cec_c0! cec_driver "
#include \"cec_internal.h\"

extern u32 cec_rd32(const u8 *p);
extern cec_bool_u32 cec_next_u32(CecCtx *cx);
extern cec_bool_u32 cec_hint_u32(CecCtx *cx);
extern bool cec_strash_step(CecCtx *cx, u32 stop_node);
extern bool cec_init_kitten(CecCtx *cx);
extern bool cec_cone_refute(CecCtx *cx, u32 lhs, u32 rhs, u32 n_cone, u64 tick_lim);
extern bool cec_check_equiv_sat(CecCtx *cx, u32 target, u32 ref_lit, u32 flags, u32 n_cone);
extern bool cec_check_equiv_sim(CecCtx *cx, u32 target, u32 ref_lit, u32 flags,
                                u32 n_cut, u32 n_cone);
extern u32 cec_fold_miter_xor(CecCtx *cx);
extern bool cec_check_output_sat(CecCtx *cx, u32 n_cone);

bool cec_compute_layout(CecCtx *cx) {
  u32 ht_cap = 16u;
  u32 need_ht = 2u * cx->new_cap;
  while (ht_cap < need_ht) {
    if (ht_cap >= 0x10000000u) { return false; }
    ht_cap = ht_cap * 2u;
  }
  cx->ht_cap = ht_cap;
  u64 p = cx->work_base + CEC_CTX_BYTES;
  u64 vec4 = (u64)cx->new_cap * 4ULL;
  u64 orig_bytes = (u64)cx->orig_len * 8ULL;
  u64 new_bytes = (u64)cx->new_cap * 8ULL;
  u64 subst_bytes = (((u64)cx->orig_len * 4ULL) + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 ht_bytes = (((u64)ht_cap * 4ULL) + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 out_bytes = (u64)cx->n_out * 8ULL;
  u64 need = orig_bytes + new_bytes + subst_bytes + ht_bytes + out_bytes + (3ULL * vec4) + 16ULL;
  if (p > cx->work_end || (cx->work_end - p) < need + 128ULL) { return false; }
  cx->orig_aig = p;      p = p + orig_bytes;
  cx->new_aig = p;       p = p + new_bytes;
  cx->subst = p;         p = p + subst_bytes;
  cx->ht = p;            p = p + ht_bytes;
  cx->out_pairs = p;     p = p + out_bytes;
  cx->node_to_local = p; p = p + vec4;
  cx->local_to_node = p; p = p + vec4;
  cx->cone_buf = p;      p = p + vec4;
  cx->lits_buf = p;      p = p + 16ULL;
  u64 rem = cx->work_end - p;
  u64 want_dim = 128ULL * (u64)cx->new_cap + 128ULL;
  if (want_dim > CEC_DIMACS_BOUND) { want_dim = CEC_DIMACS_BOUND; }
  u64 max_dim = rem >> 1;
  if (rem >= CEC_KITTEN_MIN_AVAIL + 65536ULL) { max_dim = rem - CEC_KITTEN_MIN_AVAIL; }
  if (want_dim > max_dim) { want_dim = max_dim; }
  want_dim = want_dim & 0xFFFFFFFFFFFFFFF8ULL;
  if (want_dim < 64ULL || rem <= want_dim) { return false; }
  cx->dimacs_buf = p;
  cx->dimacs_cap = (u32)want_dim;
  cx->sub_work = p + want_dim;
  return true;
}

void cec_init_tables(CecCtx *cx) {
  u32 *sub = (u32 *)cx->subst;
  u32 i = 0u;
  sub[0] = 0u;
  i = 1u;
  while (i <= cx->n_pi) {
    sub[i] = 2u * i;
    i = i + 1u;
  }
  while (i < cx->orig_len) {
    sub[i] = CEC_NONE;
    i = i + 1u;
  }
  u32 *ht = (u32 *)cx->ht;
  i = 0u;
  while (i < cx->ht_cap) {
    ht[i] = CEC_NONE;
    i = i + 1u;
  }
  u32 *n2l = (u32 *)cx->node_to_local;
  i = 0u;
  while (i < cx->new_cap) {
    n2l[i] = CEC_NONE;
    i = i + 1u;
  }
  cx->cur = cx->n_pi + 1u;
  cx->new_len = cx->n_pi + 1u;
  cx->out_ok = 0u;
  cx->cex_found = 0u;
}

bool cec_parse_gates(CecCtx *cx) {
  u64 *orig = (u64 *)cx->orig_aig;
  u32 g = cx->n_pi + 1u;
  bool ok = false;
  u32 l0 = 0u;
  u32 l1 = 0u;
  while (g < cx->orig_len) {
    C0_TIE2(ok, l0, cec_next_u32(cx));
    if (!ok) { return false; }
    C0_TIE2(ok, l1, cec_next_u32(cx));
    if (!ok) { return false; }
    if ((l0 >> 1) >= g || (l1 >> 1) >= g) { return false; }
    orig[g] = ((u64)l0) | (((u64)l1) << 32);
    g = g + 1u;
  }
  return true;
}

bool cec_parse_outs(CecCtx *cx) {
  u64 *opairs = (u64 *)cx->out_pairs;
  u32 j = 0u;
  bool ok = false;
  u32 ol = 0u;
  u32 or_ = 0u;
  while (j < cx->n_out) {
    C0_TIE2(ok, ol, cec_next_u32(cx));
    if (!ok) { return false; }
    C0_TIE2(ok, or_, cec_next_u32(cx));
    if (!ok) { return false; }
    if ((ol >> 1) >= cx->orig_len || (or_ >> 1) >= cx->orig_len) { return false; }
    opairs[j] = ((u64)ol) | (((u64)or_) << 32);
    j = j + 1u;
  }
  return cx->pos_ptr == cx->prob_end;
}

bool cec_parse_problem(CecCtx *cx) {
  bool ok = false;
  u32 magic = 0u;
  u32 ver = 0u;
  u32 n_pi = 0u;
  u32 n_gates = 0u;
  u32 n_out = 0u;
  C0_TIE2(ok, magic, cec_next_u32(cx));
  if (!ok || magic != CEC2_MAGIC) { return false; }
  C0_TIE2(ok, ver, cec_next_u32(cx));
  if (!ok || ver != CEC2_VERSION) { return false; }
  C0_TIE2(ok, n_pi, cec_next_u32(cx));
  if (!ok || n_pi >= CEC_MAX_NODES - 1u) { return false; }
  C0_TIE2(ok, n_gates, cec_next_u32(cx));
  if (!ok || n_gates >= CEC_MAX_NODES - 1u - n_pi) { return false; }
  C0_TIE2(ok, n_out, cec_next_u32(cx));
  if (!ok || n_out == 0u || n_out > CEC_MAX_OUT) { return false; }
  cx->n_pi = n_pi;
  cx->n_gates = n_gates;
  cx->orig_len = n_pi + 1u + n_gates;
  cx->n_out = n_out;
  cx->new_cap = (cx->orig_len + 4u * n_out + 1u) & 0xFFFFFFFEu;
  if (!cec_compute_layout(cx)) { return false; }
  cec_init_tables(cx);
  if (!cec_parse_gates(cx)) { return false; }
  return cec_parse_outs(cx);
}

bool cec_eval_orig_cex(CecCtx *cx, u32 n_words, u64 bits_ptr) {
  u32 *eval = (u32 *)cx->local_to_node;
  u64 *orig = (u64 *)cx->orig_aig;
  eval[0] = 0u;
  u32 i = 1u;
  while (i <= cx->n_pi) {
    u32 k = i - 1u;
    u32 widx = k >> 5;
    u32 bit = 0u;
    if (widx < n_words) {
      u32 w = cec_rd32((const u8 *)(bits_ptr + (u64)widx * 4ULL));
      bit = (w >> (k & 31u)) & 1u;
    }
    eval[i] = bit;
    i = i + 1u;
  }
  while (i < cx->orig_len) {
    u64 gate = orig[i];
    u32 l0 = (u32)(gate & 0xFFFFFFFFULL);
    u32 l1 = (u32)(gate >> 32);
    eval[i] = (eval[l0 >> 1] ^ (l0 & 1u)) & (eval[l1 >> 1] ^ (l1 & 1u));
    i = i + 1u;
  }
  u64 *opairs = (u64 *)cx->out_pairs;
  u32 j = 0u;
  while (j < cx->n_out) {
    u64 pair = opairs[j];
    u32 ol = (u32)(pair & 0xFFFFFFFFULL);
    u32 or_ = (u32)(pair >> 32);
    u32 vl = eval[ol >> 1] ^ (ol & 1u);
    u32 vr = eval[or_ >> 1] ^ (or_ & 1u);
    if (vl != vr) { return true; }
    j = j + 1u;
  }
  return false;
}

bool cec_check_cex_pi(CecCtx *cx, u32 op_len) {
  if (op_len < 4u || ((op_len - 4u) & 3u) != 0u) { return false; }
  bool ok = false;
  u32 n_words = 0u;
  C0_TIE2(ok, n_words, cec_hint_u32(cx));
  if (!ok || n_words != ((op_len - 4u) >> 2)) { return false; }
  u64 byte_len = (u64)n_words * 4ULL;
  if (cx->hints_pos > cx->hints_end || (cx->hints_end - cx->hints_pos) < byte_len) {
    return false;
  }
  u64 bits_ptr = cx->hints_pos;
  cx->hints_pos = bits_ptr + byte_len;
  if (!cec_eval_orig_cex(cx, n_words, bits_ptr)) { return false; }
  cx->cex_found = 1u;
  return true;
}

bool cec_exec_hint_op(CecCtx *cx) {
  if (cx->out_ok != 0u || cx->cex_found != 0u) { return false; }
  bool ok = false;
  u32 tag = 0u;
  u32 op_len = 0u;
  C0_TIE2(ok, tag, cec_hint_u32(cx));
  if (!ok) { return false; }
  C0_TIE2(ok, op_len, cec_hint_u32(cx));
  if (!ok) { return false; }
  if (tag == CEC_OP_STRASH) {
    if (op_len != 4u) { return false; }
    u32 stop_node = 0u;
    C0_TIE2(ok, stop_node, cec_hint_u32(cx));
    return ok && cec_strash_step(cx, stop_node);
  }
  if (tag == CEC_OP_EQUIV_SAT) {
    if (op_len < 16u || ((op_len - 16u) & 3u) != 0u) { return false; }
    u32 target = 0u; u32 ref_lit = 0u; u32 flags = 0u; u32 n_cone = 0u;
    C0_TIE2(ok, target, cec_hint_u32(cx));  if (!ok) { return false; }
    C0_TIE2(ok, ref_lit, cec_hint_u32(cx)); if (!ok) { return false; }
    C0_TIE2(ok, flags, cec_hint_u32(cx));   if (!ok) { return false; }
    C0_TIE2(ok, n_cone, cec_hint_u32(cx));
    if (!ok || n_cone != ((op_len - 16u) >> 2)) { return false; }
    return cec_check_equiv_sat(cx, target, ref_lit, flags, n_cone);
  }
  if (tag == CEC_OP_EQUIV_SIM) {
    if (op_len < 20u || ((op_len - 20u) & 3u) != 0u) { return false; }
    u32 target = 0u; u32 ref_lit = 0u; u32 flags = 0u; u32 n_cut = 0u; u32 n_cone = 0u;
    C0_TIE2(ok, target, cec_hint_u32(cx));  if (!ok) { return false; }
    C0_TIE2(ok, ref_lit, cec_hint_u32(cx)); if (!ok) { return false; }
    C0_TIE2(ok, flags, cec_hint_u32(cx));   if (!ok) { return false; }
    C0_TIE2(ok, n_cut, cec_hint_u32(cx));   if (!ok) { return false; }
    C0_TIE2(ok, n_cone, cec_hint_u32(cx));
    if (!ok || (u64)n_cut + (u64)n_cone != (u64)((op_len - 20u) >> 2)) { return false; }
    return cec_check_equiv_sim(cx, target, ref_lit, flags, n_cut, n_cone);
  }
  if (tag == CEC_OP_OUTPUT_SAT) {
    if (op_len < 4u || ((op_len - 4u) & 3u) != 0u) { return false; }
    u32 n_cone = 0u;
    C0_TIE2(ok, n_cone, cec_hint_u32(cx));
    if (!ok || n_cone != ((op_len - 4u) >> 2)) { return false; }
    return cec_check_output_sat(cx, n_cone);
  }
  if (tag == CEC_OP_CEX_PI) {
    return cec_check_cex_pi(cx, op_len);
  }
  return false;
}

bool cec_check_empty_hints(CecCtx *cx) {
  if (!cec_strash_step(cx, cx->orig_len)) { return false; }
  u32 acc = cec_fold_miter_xor(cx);
  if (acc == CEC_NONE) { return false; }
  u32 *cone = (u32 *)cx->cone_buf;
  u32 n_cone = cx->new_len - (cx->n_pi + 1u);
  u32 i = 0u;
  while (i < n_cone) {
    cone[i] = cx->n_pi + 1u + i;
    i = i + 1u;
  }
  if (!cec_cone_refute(cx, acc, 0u, n_cone, CEC_K6_TICK_LIM)) { return false; }
  cx->out_ok = 1u;
  return true;
}

u64 cec_init_ctx(u64 work_ptr, u64 work_cap,
                 u64 prob_ptr, u64 prob_len,
                 u64 hints_ptr, u64 hints_len) {
  if (work_ptr == 0ULL || prob_ptr == 0ULL || work_cap < CEC_CTX_BYTES) { return 0ULL; }
  if ((work_ptr & 7ULL) != 0ULL) { return 0ULL; }
  u64 work_end = work_ptr + work_cap;
  u64 prob_end = prob_ptr + prob_len;
  if (work_end < work_ptr || prob_end < prob_ptr) { return 0ULL; }
  CecCtx *cx = (CecCtx *)work_ptr;
  cx->work_base = work_ptr;
  cx->work_end = work_end;
  cx->prob_ptr = prob_ptr;
  cx->pos_ptr = prob_ptr;
  cx->prob_end = prob_end;
  cx->vm_ctx = 0ULL;
  cx->wasm_fuel = 0ULL;
  cx->sat_fuel = CEC_SAT_FUEL;
  cx->kitten_ok = 0u;
  cx->kitten_max_v = 0u;
  if (hints_len == 0ULL) {
    cx->hints_ptr = 0ULL;
    cx->hints_pos = 0ULL;
    cx->hints_end = 0ULL;
    cx->n_ops = 0u;
  } else {
    if (hints_ptr == 0ULL) { return 0ULL; }
    u64 hints_end = hints_ptr + hints_len;
    if (hints_end < hints_ptr) { return 0ULL; }
    cx->hints_ptr = hints_ptr;
    cx->hints_pos = hints_ptr;
    cx->hints_end = hints_end;
    bool ok = false;
    u32 hmag = 0u;
    u32 n_ops = 0u;
    C0_TIE2(ok, hmag, cec_hint_u32(cx));
    if (!ok || hmag != CEH2_MAGIC) { return 0ULL; }
    C0_TIE2(ok, n_ops, cec_hint_u32(cx));
    if (!ok) { return 0ULL; }
    cx->n_ops = n_ops;
  }
  if (!cec_parse_problem(cx)) { return 0ULL; }
  (void)cec_init_kitten(cx);
  return work_ptr;
}

u64 cec_run_ctx(CecCtx *cx) {
  if (cx->hints_ptr == cx->hints_end) {
    if (!cec_check_empty_hints(cx)) { return CEC_REJECT; }
    return CEC_ACCEPT;
  }
  u32 op_i = 0u;
  while (op_i < cx->n_ops) {
    if (!cec_exec_hint_op(cx)) { return CEC_REJECT; }
    op_i = op_i + 1u;
  }
  if (cx->hints_pos != cx->hints_end) { return CEC_REJECT; }
  if (cx->cex_found != 0u) { return CEC_SAT; }
  if (cx->out_ok != 0u) { return CEC_ACCEPT; }
  return CEC_REJECT;
}

u64 cec_check_bytes(u64 prob_ptr, u64 prob_len,
                    u64 hints_ptr, u64 hints_len,
                    u64 work_ptr, u64 work_cap) {
  u64 ctx_addr = cec_init_ctx(work_ptr, work_cap, prob_ptr, prob_len, hints_ptr, hints_len);
  if (ctx_addr == 0ULL) { return CEC_REJECT; }
  return cec_run_ctx((CecCtx *)ctx_addr);
}
"

theorem cec_compute_layout_wf : Func.Wf cec_compute_layout_body := by cec_wf_reify
theorem cec_init_tables_wf : Func.Wf cec_init_tables_body := by cec_wf_reify
theorem cec_parse_gates_wf : Func.Wf cec_parse_gates_body := by cec_wf_reify
theorem cec_parse_outs_wf : Func.Wf cec_parse_outs_body := by cec_wf_reify
theorem cec_parse_problem_wf : Func.Wf cec_parse_problem_body := by cec_wf_reify
theorem cec_eval_orig_cex_wf : Func.Wf cec_eval_orig_cex_body := by cec_wf_reify
theorem cec_check_cex_pi_wf : Func.Wf cec_check_cex_pi_body := by cec_wf_reify
theorem cec_exec_hint_op_wf : Func.Wf cec_exec_hint_op_body := by cec_wf_reify
theorem cec_check_empty_hints_wf : Func.Wf cec_check_empty_hints_body := by cec_wf_reify
theorem cec_init_ctx_wf : Func.Wf cec_init_ctx_body := by cec_wf_reify
theorem cec_run_ctx_wf : Func.Wf cec_run_ctx_body := by cec_wf_reify
theorem cec_check_bytes_wf : Func.Wf cec_check_bytes_body := by cec_wf_reify

end

end LeanQbe.T.Examples.Cec.Src.Driver
