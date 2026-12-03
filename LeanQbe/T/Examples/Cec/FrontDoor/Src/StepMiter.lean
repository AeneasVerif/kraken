/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab

/-!
# `RMAP1` Scanner, `CEC2` Step-Miter Emitter & Driver (`Cec/FrontDoor/Src/StepMiter.lean`)

Implements:
- Reducer functions (`fd_step_fns`, zero externs to Kissat/Kitten):
  `fd_scan_rmap`, `fd_setup_layout`, `fd_fill_tables`, `fd_emit_po_pairs`,
  `fd_emit_latch_pairs`, `fd_init_ctx`, `cec_build_aiger_step_miter`.
- End-to-end verified pair checker (`fd_pair_fns`, calls `cec_check_bytes` as `Extern`):
  `cec_check_aiger_pair`.

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! fd_step "
#include \"cec_frontdoor_internal.h\"

extern u32 fd_rd32(const u8 *p);
extern void fd_wr32(u8 *p, u32 v);
extern bool fd_parse_aig_hdr(FdCtx *cx, u32 is_impl);
extern u32 fd_remap_gold_lit(const FdCtx *cx, u32 l);
extern u32 fd_remap_impl_lit(const FdCtx *cx, u32 l);
extern bool fd_parse_latches(FdCtx *cx, u32 is_impl);
extern bool fd_parse_outs(FdCtx *cx, u32 is_impl);
extern bool fd_emit_ands(FdCtx *cx, u32 is_impl);

bool fd_scan_rmap(FdCtx *cx) {
  if (cx->rmap_len == 0ULL) {
    if (cx->L0 != cx->L1) { return false; }
    cx->n_free = 0u;
    cx->n_mapped = cx->L1;
    cx->n_pi_const = 0u;
    return true;
  }
  const u8 *rb = (const u8 *)cx->rmap_ptr;
  if (cx->rmap_len < 16ULL) { return false; }
  if (fd_rd32(rb) != FD_RMAP_MAGIC || fd_rd32(rb + 4ULL) != FD_RMAP_VERSION) { return false; }
  if (fd_rd32(rb + 8ULL) != cx->L1) { return false; }
  u32 n_pc = fd_rd32(rb + 12ULL);
  if (cx->rmap_len != 16ULL + 4ULL * (u64)cx->L1 + 8ULL * (u64)n_pc) { return false; }
  u32 nf = 0u, nm = 0u, i = 0u;
  while (i < cx->L1) {
    u32 w = fd_rd32(rb + 16ULL + 4ULL * (u64)i);
    if (w == FD_RMAP_FREE) {
      nf = nf + 1u;
    } else if (w == FD_RMAP_CONST0 || w == FD_RMAP_CONST1) {
      nm = nm + 1u;
    } else {
      if ((w >> 1) >= cx->L0) { return false; }
      nm = nm + 1u;
    }
    i = i + 1u;
  }
  u32 k = 0u, prev = 0u, has_prev = 0u;
  u64 pc_base = 16ULL + 4ULL * (u64)cx->L1;
  while (k < n_pc) {
    u32 pi = fd_rd32(rb + pc_base + 8ULL * (u64)k);
    u32 val = fd_rd32(rb + pc_base + 8ULL * (u64)k + 4ULL);
    if (pi >= cx->I0 || val > 1u || (has_prev != 0u && pi <= prev)) { return false; }
    prev = pi;
    has_prev = 1u;
    k = k + 1u;
  }
  cx->n_free = nf;
  cx->n_mapped = nm;
  cx->n_pi_const = n_pc;
  return true;
}

bool fd_setup_layout(FdCtx *cx) {
  u64 n_pi64 = (u64)cx->I0 + (u64)cx->L0 + (u64)cx->n_free;
  u64 n_g64 = (u64)cx->A0 + (u64)cx->A1;
  u64 raw_o64 = (u64)cx->O0 + (u64)cx->n_mapped;
  u64 n_o64 = (raw_o64 == 0ULL ? 1ULL : raw_o64);
  if (n_o64 > (u64)FD_CEC_MAX_OUT) { return false; }
  if (n_pi64 + 1ULL + n_g64 >= (u64)FD_CEC_MAX_NODES) { return false; }
  u64 cec2_len = 20ULL + 8ULL * n_g64 + 8ULL * n_o64;
  u64 off = (cec2_len + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_pi = (4ULL * (u64)cx->I0 + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_r1 = (4ULL * (u64)cx->L1 + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_l0 = (4ULL * (u64)cx->L0 + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_o0 = (4ULL * (u64)cx->O0 + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 need = off + sz_pi + sz_r1 + sz_l0 + sz_o0 + sz_r1 + sz_o0;
  u64 ctx_addr = (u64)cx;
  if (ctx_addr < cx->work_ptr || ctx_addr - cx->work_ptr < need) { return false; }
  u64 p = cx->work_ptr + off;
  cx->n_pi_m = (u32)n_pi64;
  cx->n_gates_m = (u32)n_g64;
  cx->n_out_m = (u32)n_o64;
  cx->cec2_len = cec2_len;
  cx->pi_val = p;           p = p + sz_pi;
  cx->remap1_latch = p; p = p + sz_r1;
  cx->lnxt0 = p;        p = p + sz_l0;
  cx->out0 = p;         p = p + sz_o0;
  cx->lnxt1 = p;        p = p + sz_r1;
  cx->out1 = p;
  return true;
}

void fd_fill_tables(FdCtx *cx) {
  u32 *pv = (u32 *)cx->pi_val;
  u32 i = 0u;
  while (i < cx->I0) {
    pv[i] = FD_NONE;
    i = i + 1u;
  }
  u32 *r1 = (u32 *)cx->remap1_latch;
  if (cx->rmap_len == 0ULL) {
    u32 j = 0u;
    while (j < cx->L1) {
      r1[j] = 2u * (cx->I0 + 1u + j);
      j = j + 1u;
    }
    return;
  }
  const u8 *rb = (const u8 *)cx->rmap_ptr;
  u32 free_k = 0u, j = 0u;
  while (j < cx->L1) {
    u32 w = fd_rd32(rb + 16ULL + 4ULL * (u64)j);
    if (w == FD_RMAP_FREE) {
      r1[j] = 2u * (cx->I0 + cx->L0 + 1u + free_k);
      free_k = free_k + 1u;
    } else if (w == FD_RMAP_CONST0) {
      r1[j] = 0u;
    } else if (w == FD_RMAP_CONST1) {
      r1[j] = 1u;
    } else {
      r1[j] = 2u * (cx->I0 + 1u + (w >> 1)) ^ (w & 1u);
    }
    j = j + 1u;
  }
  u64 pc_base = 16ULL + 4ULL * (u64)cx->L1;
  u32 k = 0u;
  while (k < cx->n_pi_const) {
    u32 pi = fd_rd32(rb + pc_base + 8ULL * (u64)k);
    u32 val = fd_rd32(rb + pc_base + 8ULL * (u64)k + 4ULL);
    pv[pi] = val;
    k = k + 1u;
  }
}

void fd_emit_po_pairs(FdCtx *cx) {
  u8 *hdr = (u8 *)cx->work_ptr;
  fd_wr32(hdr, FD_CEC2_MAGIC);
  fd_wr32(hdr + 4ULL, FD_CEC2_VERSION);
  fd_wr32(hdr + 8ULL, cx->n_pi_m);
  fd_wr32(hdr + 12ULL, cx->n_gates_m);
  fd_wr32(hdr + 16ULL, cx->n_out_m);
  const u32 *o0 = (const u32 *)cx->out0;
  const u32 *o1 = (const u32 *)cx->out1;
  u64 dst_base = cx->work_ptr + 20ULL + 8ULL * (u64)cx->n_gates_m;
  u32 j = 0u;
  while (j < cx->O0) {
    u8 *dst = (u8 *)(dst_base + 8ULL * (u64)j);
    fd_wr32(dst, fd_remap_gold_lit(cx, o0[j]));
    fd_wr32(dst + 4ULL, fd_remap_impl_lit(cx, o1[j]));
    j = j + 1u;
  }
}

void fd_emit_latch_pairs(FdCtx *cx) {
  const u32 *l0 = (const u32 *)cx->lnxt0;
  const u32 *l1 = (const u32 *)cx->lnxt1;
  u64 dst_base = cx->work_ptr + 20ULL + 8ULL * (u64)cx->n_gates_m + 8ULL * (u64)cx->O0;
  if (cx->O0 + cx->n_mapped == 0u) {
    fd_wr32((u8 *)dst_base, 0u);
    fd_wr32((u8 *)(dst_base + 4ULL), 0u);
    return;
  }
  const u8 *rb = (const u8 *)cx->rmap_ptr;
  u32 i = 0u, m_k = 0u;
  while (i < cx->L1) {
    u32 w = (cx->rmap_len == 0ULL ? (2u * i) : fd_rd32(rb + 16ULL + 4ULL * (u64)i));
    if (w != FD_RMAP_FREE) {
      u32 lhs = 0u;
      if (w == FD_RMAP_CONST0) {
        lhs = 0u;
      } else if (w == FD_RMAP_CONST1) {
        lhs = 1u;
      } else {
        lhs = fd_remap_gold_lit(cx, l0[w >> 1]) ^ (w & 1u);
      }
      u32 rhs = fd_remap_impl_lit(cx, l1[i]);
      u8 *dst = (u8 *)(dst_base + 8ULL * (u64)m_k);
      fd_wr32(dst, lhs);
      fd_wr32(dst + 4ULL, rhs);
      m_k = m_k + 1u;
    }
    i = i + 1u;
  }
}

u64 fd_init_ctx(u64 desc_ptr) {
  if (desc_ptr == 0ULL) { return 0ULL; }
  const CecPairDesc *d = (const CecPairDesc *)desc_ptr;
  u64 w_ptr = d->work_ptr, w_cap = d->work_cap;
  if (w_ptr == 0ULL || (w_ptr & 7ULL) != 0ULL || w_cap < FD_CTX_BYTES) { return 0ULL; }
  u64 w_end = w_ptr + w_cap;
  if (w_end < w_ptr) { return 0ULL; }
  u64 aligned_end = w_end & 0xFFFFFFFFFFFFFFF8ULL;
  if (aligned_end < w_ptr + FD_CTX_BYTES) { return 0ULL; }
  if (d->aig0_ptr == 0ULL || d->aig1_ptr == 0ULL) { return 0ULL; }
  if (d->aig0_ptr + d->aig0_len < d->aig0_ptr) { return 0ULL; }
  if (d->aig1_ptr + d->aig1_len < d->aig1_ptr) { return 0ULL; }
  if (d->rmap_len != 0ULL &&
      (d->rmap_ptr == 0ULL || d->rmap_ptr + d->rmap_len < d->rmap_ptr)) {
    return 0ULL;
  }
  u64 ctx_addr = aligned_end - FD_CTX_BYTES;
  FdCtx *cx = (FdCtx *)ctx_addr;
  cx->aig0_ptr = d->aig0_ptr; cx->aig0_len = d->aig0_len; cx->pos0 = 0ULL;
  cx->aig1_ptr = d->aig1_ptr; cx->aig1_len = d->aig1_len; cx->pos1 = 0ULL;
  cx->rmap_ptr = d->rmap_ptr; cx->rmap_len = d->rmap_len;
  cx->work_ptr = w_ptr; cx->work_cap = w_cap;
  if (!fd_parse_aig_hdr(cx, 0u) || !fd_parse_aig_hdr(cx, 1u)) { return 0ULL; }
  if (cx->I0 != cx->I1 || cx->O0 != cx->O1 || cx->O0 > FD_CEC_MAX_OUT) { return 0ULL; }
  if (!fd_scan_rmap(cx) || !fd_setup_layout(cx)) { return 0ULL; }
  return ctx_addr;
}

u64 cec_build_aiger_step_miter(u64 desc_ptr) {
  u64 ctx_addr = fd_init_ctx(desc_ptr);
  if (ctx_addr == 0ULL) { return 0ULL; }
  FdCtx *cx = (FdCtx *)ctx_addr;
  fd_fill_tables(cx);
  if (!fd_parse_latches(cx, 0u) || !fd_parse_outs(cx, 0u) || !fd_emit_ands(cx, 0u)) {
    return 0ULL;
  }
  if (!fd_parse_latches(cx, 1u) || !fd_parse_outs(cx, 1u) || !fd_emit_ands(cx, 1u)) {
    return 0ULL;
  }
  fd_emit_po_pairs(cx);
  fd_emit_latch_pairs(cx);
  return cx->cec2_len;
}
"

fd_c0! fd_pair "
#include \"cec_frontdoor_internal.h\"

extern u64 cec_build_aiger_step_miter(u64 desc_ptr);
extern u64 cec_check_bytes(u64 prob_ptr, u64 prob_len,
                           u64 hints_ptr, u64 hints_len,
                           u64 work_ptr, u64 work_cap);

u64 cec_check_aiger_pair(u64 desc_ptr, u64 hints_ptr, u64 hints_len) {
  if (desc_ptr == 0ULL) { return FD_REJECT; }
  const CecPairDesc *d = (const CecPairDesc *)desc_ptr;
  u64 w_ptr = d->work_ptr;
  u64 w_cap = d->work_cap;
  u64 cec2_len = cec_build_aiger_step_miter(desc_ptr);
  if (cec2_len == 0ULL) { return FD_REJECT; }
  u64 off = (cec2_len + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (off >= w_cap) { return FD_REJECT; }
  return cec_check_bytes(w_ptr, cec2_len, hints_ptr, hints_len, w_ptr + off, w_cap - off);
}
"

theorem fd_scan_rmap_wf : Func.Wf fd_scan_rmap_body := by fd_wf_reify
theorem fd_setup_layout_wf : Func.Wf fd_setup_layout_body := by fd_wf_reify
theorem fd_fill_tables_wf : Func.Wf fd_fill_tables_body := by fd_wf_reify
theorem fd_emit_po_pairs_wf : Func.Wf fd_emit_po_pairs_body := by fd_wf_reify
theorem fd_emit_latch_pairs_wf : Func.Wf fd_emit_latch_pairs_body := by fd_wf_reify
theorem fd_init_ctx_wf : Func.Wf fd_init_ctx_body := by fd_wf_reify
theorem cec_build_aiger_step_miter_wf : Func.Wf cec_build_aiger_step_miter_body := by fd_wf_reify
theorem cec_check_aiger_pair_wf : Func.Wf cec_check_aiger_pair_body := by fd_wf_reify

end

end LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
