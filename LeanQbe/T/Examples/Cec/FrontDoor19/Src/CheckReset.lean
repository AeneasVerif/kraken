/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Parse19

/-!
# AIGER 1.9 Reset Checker & Step-Miter Driver (`Cec/FrontDoor19/Src/CheckReset.lean`)

Implements:
- `fd19_reset_fns` (`5` C0 functions, `<= 45` LOC each, `<= 6` args each):
  - `fd19_latch_rst`: parses one latch line returning `(ok, p_next, rst_class)` with `0/1/2(undef)`.
  - `fd19_scan_gold_resets`: writes gold latch reset classes into the `lnxt0` scratch array
    without advancing `pos0`.
  - `fd19_check_resets`: checks `ResetCompat` across all impl latches against `lnxt0` + `RMAP1`
    without advancing `pos1` (`0`/`1` definite reset match modulo `inv`; rejects uninit on
    `.goldBit`; checks `.constVal`).
  - `fd19_init_ctx`: validates `CecPairDesc`, parses 1.9 headers (`C == 0`), scans `RMAP1`,
    computes layout, and enforces `fd19_check_resets`.
  - `cec_build_aiger19_step_miter`: initializes, fills tables, parses latches/outs, skips B/J/F,
    emits ANDs/POs/latch pairs into `CEC2`.
- `fd19_pair_fns` (`cec_check_aiger19_pair`, calls external `cec_check_bytes`).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! fd19_reset "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"

extern u32 fd_rd32(const u8 *p);
extern fd_bool_u64 fd_pch(const u8 *b, u64 n, u64 pos, u8 c);
extern fd_bool_u64_u32 fd_pnum(const u8 *b, u64 n, u64 pos);
extern bool fd19_parse_hdr(FdCtx *cx, u32 is_impl);
extern bool fd19_skip_props(FdCtx *cx, u32 is_impl);
extern bool fd_scan_rmap(FdCtx *cx);
extern bool fd_setup_layout(FdCtx *cx);
extern void fd_fill_tables(FdCtx *cx);
extern bool fd_parse_latches(FdCtx *cx, u32 is_impl);
extern bool fd_parse_outs(FdCtx *cx, u32 is_impl);
extern bool fd_emit_ands(FdCtx *cx, u32 is_impl);
extern void fd_emit_po_pairs(FdCtx *cx);
extern void fd_emit_latch_pairs(FdCtx *cx);

fd_bool_u64_u32 fd19_latch_rst(const u8 *b, u64 n, u64 p, u32 I, u32 idx, u32 maxlit) {
  bool ok = false;
  u32 nxt = 0u, rst = 0u;
  C0_TIE3(ok, p, nxt, fd_pnum(b, n, p));
  if (!ok || nxt > maxlit || p >= n) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  u8 ch = b[p];
  p = p + 1ULL;
  if (ch == (u8)10) { return C0_TUP3(fd_bool_u64_u32, true, p, 0u); }
  if (ch != (u8)32) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE3(ok, p, rst, fd_pnum(b, n, p));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
  if (!ok) { return C0_TUP3(fd_bool_u64_u32, false, p, 0u); }
  if (rst == 0u) { return C0_TUP3(fd_bool_u64_u32, true, p, 0u); }
  if (rst == 1u) { return C0_TUP3(fd_bool_u64_u32, true, p, 1u); }
  if (rst == 2u * (I + 1u + idx)) { return C0_TUP3(fd_bool_u64_u32, true, p, 2u); }
  return C0_TUP3(fd_bool_u64_u32, false, p, 0u);
}

bool fd19_scan_gold_resets(FdCtx *cx) {
  const u8 *b0 = (const u8 *)cx->aig0_ptr;
  u64 n0 = cx->aig0_len, p0 = cx->pos0;
  u32 L0 = cx->L0, I0 = cx->I0, max0 = 2u * cx->M0 + 1u;
  u32 *g_rst = (u32 *)cx->lnxt0;
  bool ok = false;
  u32 cls = 0u, i = 0u;
  while (i < L0) {
    C0_TIE3(ok, p0, cls, fd19_latch_rst(b0, n0, p0, I0, i, max0));
    if (!ok) { return false; }
    g_rst[i] = cls;
    i = i + 1u;
  }
  return true;
}

bool fd19_check_resets(FdCtx *cx) {
  if (!fd19_scan_gold_resets(cx)) { return false; }
  const u8 *b1 = (const u8 *)cx->aig1_ptr;
  u64 n1 = cx->aig1_len, p1 = cx->pos1;
  u32 L1 = cx->L1, I1 = cx->I1, max1 = 2u * cx->M1 + 1u;
  const u32 *g_rst = (const u32 *)cx->lnxt0;
  const u8 *rb = (const u8 *)cx->rmap_ptr;
  bool ok = false;
  u32 cls = 0u, j = 0u;
  while (j < L1) {
    C0_TIE3(ok, p1, cls, fd19_latch_rst(b1, n1, p1, I1, j, max1));
    if (!ok) { return false; }
    u32 w = (cx->rmap_len == 0ULL ? (2u * j) : fd_rd32(rb + 16ULL + 4ULL * (u64)j));
    if (w == FD_RMAP_CONST0) {
      if (cls != 0u) { return false; }
    } else if (w == FD_RMAP_CONST1) {
      if (cls != 1u) { return false; }
    } else if (w != FD_RMAP_FREE) {
      u32 gr = g_rst[w >> 1];
      if (cls > 1u || gr > 1u || (cls ^ (w & 1u)) != gr) { return false; }
    }
    j = j + 1u;
  }
  return true;
}

u64 fd19_init_ctx(u64 desc_ptr) {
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
  if (!fd19_parse_hdr(cx, 0u) || !fd19_parse_hdr(cx, 1u)) { return 0ULL; }
  if (cx->I0 != cx->I1 || cx->O0 != cx->O1 || cx->O0 > FD_CEC_MAX_OUT) { return 0ULL; }
  if (!fd_scan_rmap(cx) || !fd_setup_layout(cx)) { return 0ULL; }
  if (!fd19_check_resets(cx)) { return 0ULL; }
  return ctx_addr;
}

u64 cec_build_aiger19_step_miter(u64 desc_ptr) {
  u64 ctx_addr = fd19_init_ctx(desc_ptr);
  if (ctx_addr == 0ULL) { return 0ULL; }
  FdCtx *cx = (FdCtx *)ctx_addr;
  fd_fill_tables(cx);
  if (!fd_parse_latches(cx, 0u) || !fd_parse_outs(cx, 0u) ||
      !fd19_skip_props(cx, 0u) || !fd_emit_ands(cx, 0u)) {
    return 0ULL;
  }
  if (!fd_parse_latches(cx, 1u) || !fd_parse_outs(cx, 1u) ||
      !fd19_skip_props(cx, 1u) || !fd_emit_ands(cx, 1u)) {
    return 0ULL;
  }
  fd_emit_po_pairs(cx);
  fd_emit_latch_pairs(cx);
  return cx->cec2_len;
}
"

fd_c0! (postlude := false) fd19_pair "
#include \"cec_frontdoor_internal.h\"

extern u64 cec_build_aiger19_step_miter(u64 desc_ptr);
extern u64 cec_check_bytes(u64 prob_ptr, u64 prob_len,
                           u64 hints_ptr, u64 hints_len,
                           u64 work_ptr, u64 work_cap);

u64 cec_check_aiger19_pair(u64 desc_ptr, u64 hints_ptr, u64 hints_len) {
  if (desc_ptr == 0ULL) { return FD_REJECT; }
  const CecPairDesc *d = (const CecPairDesc *)desc_ptr;
  u64 w_ptr = d->work_ptr;
  u64 w_cap = d->work_cap;
  u64 cec2_len = cec_build_aiger19_step_miter(desc_ptr);
  if (cec2_len == 0ULL) { return FD_REJECT; }
  u64 off = (cec2_len + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  if (off >= w_cap) { return FD_REJECT; }
  return cec_check_bytes(w_ptr, cec2_len, hints_ptr, hints_len, w_ptr + off, w_cap - off);
}
"

theorem cec_check_aiger19_pair_wf : Func.Wf cec_check_aiger19_pair_body := by fd_wf_reify

end

end LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
