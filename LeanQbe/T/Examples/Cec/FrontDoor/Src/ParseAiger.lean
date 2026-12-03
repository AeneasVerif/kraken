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
# Binary AIGER 1.0/1.9 Streaming Parser & Gate Remapper (`Cec/FrontDoor/Src/ParseAiger.lean`)

Implements `fd_aig_fns` (`6` C0 functions, `<= 45` LOC each, `<= 6` args each):
- `fd_parse_aig_hdr`: parses `"aig M I L O A\n"` and checks `M <= FD_AIGER_MAX_M` and `M == I+L+A`.
- `fd_remap_gold_lit` / `fd_remap_impl_lit`: deterministic step-miter literal remappers.
- `fd_parse_latches`: parses `L` AIGER 1.0/1.9 latches (`<nxt> [0|1|2*(I+1+i)]\n`).
- `fd_parse_outs`: parses `O` output literals (`<lit>\n`, `lit <= 2*M+1`).
- `fd_emit_ands`: parses `A` delta-varint AND gates and streams remapped `CEC2` gates.

Strictly data-pure (`0` proof/spec/lemma/Kissat/Kitten dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! fd_aig "
#include \"cec_frontdoor_internal.h\"

extern void fd_wr32(u8 *p, u32 v);
extern fd_bool_u64 fd_pch(const u8 *b, u64 n, u64 pos, u8 c);
extern fd_bool_u64_u32 fd_pnum(const u8 *b, u64 n, u64 pos);
extern fd_bool_u64_u32 fd_pvarint(const u8 *b, u64 n, u64 pos);

bool fd_parse_aig_hdr(FdCtx *cx, u32 is_impl) {
  const u8 *b = (const u8 *)(is_impl == 0u ? cx->aig0_ptr : cx->aig1_ptr);
  u64 n = (is_impl == 0u ? cx->aig0_len : cx->aig1_len);
  u64 p = 0ULL;
  bool ok = false;
  u32 M = 0u, I = 0u, L = 0u, O = 0u, A = 0u;
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)97));  if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)105)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)103)); if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, M, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, I, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, L, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, O, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)32));  if (!ok) { return false; }
  C0_TIE3(ok, p, A, fd_pnum(b, n, p));      if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));  if (!ok) { return false; }
  if (M > FD_AIGER_MAX_M) { return false; }
  if ((u64)M != (u64)I + (u64)L + (u64)A) { return false; }
  if (is_impl == 0u) {
    cx->M0 = M; cx->I0 = I; cx->L0 = L; cx->O0 = O; cx->A0 = A; cx->pos0 = p;
  } else {
    cx->M1 = M; cx->I1 = I; cx->L1 = L; cx->O1 = O; cx->A1 = A; cx->pos1 = p;
  }
  return true;
}

u32 fd_remap_gold_lit(const FdCtx *cx, u32 l) {
  u32 nd = l >> 1;
  u32 inv = l & 1u;
  u32 I0 = cx->I0;
  u32 L0 = cx->L0;
  u32 rn = 0u;
  if (nd == 0u) {
    rn = 0u;
  } else if (nd <= I0) {
    u32 pv = ((const u32 *)cx->pi_val)[nd - 1u];
    rn = (pv == FD_NONE) ? (2u * nd) : pv;
  } else if (nd <= I0 + L0) {
    rn = 2u * nd;
  } else {
    rn = 2u * (cx->n_pi_m + 1u + (nd - (I0 + L0 + 1u)));
  }
  return rn ^ inv;
}

u32 fd_remap_impl_lit(const FdCtx *cx, u32 l) {
  u32 nd = l >> 1;
  u32 inv = l & 1u;
  u32 I0 = cx->I0;
  u32 L1 = cx->L1;
  u32 rn = 0u;
  if (nd == 0u) {
    rn = 0u;
  } else if (nd <= I0) {
    u32 pv = ((const u32 *)cx->pi_val)[nd - 1u];
    rn = (pv == FD_NONE) ? (2u * nd) : pv;
  } else if (nd <= I0 + L1) {
    rn = ((const u32 *)cx->remap1_latch)[nd - (I0 + 1u)];
  } else {
    rn = 2u * (cx->n_pi_m + 1u + cx->A0 + (nd - (I0 + L1 + 1u)));
  }
  return rn ^ inv;
}

bool fd_parse_latches(FdCtx *cx, u32 is_impl) {
  const u8 *b = (const u8 *)(is_impl == 0u ? cx->aig0_ptr : cx->aig1_ptr);
  u64 n = (is_impl == 0u ? cx->aig0_len : cx->aig1_len);
  u64 p = (is_impl == 0u ? cx->pos0 : cx->pos1);
  u32 I = (is_impl == 0u ? cx->I0 : cx->I1);
  u32 L = (is_impl == 0u ? cx->L0 : cx->L1);
  u32 maxlit = 2u * (is_impl == 0u ? cx->M0 : cx->M1) + 1u;
  u32 *lnxt = (u32 *)(is_impl == 0u ? cx->lnxt0 : cx->lnxt1);
  u32 idx = 0u;
  bool ok = false;
  u32 nxt = 0u, rst = 0u;
  while (idx < L) {
    C0_TIE3(ok, p, nxt, fd_pnum(b, n, p));
    if (!ok || nxt > maxlit || p >= n) { return false; }
    u8 ch = b[p];
    p = p + 1ULL;
    if (ch == (u8)32) {
      C0_TIE3(ok, p, rst, fd_pnum(b, n, p));
      if (!ok) { return false; }
      C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
      if (!ok) { return false; }
      if (rst != 0u && rst != 1u && rst != 2u * (I + 1u + idx)) { return false; }
    } else if (ch != (u8)10) {
      return false;
    }
    lnxt[idx] = nxt;
    idx = idx + 1u;
  }
  if (is_impl == 0u) { cx->pos0 = p; } else { cx->pos1 = p; }
  return true;
}

bool fd_parse_outs(FdCtx *cx, u32 is_impl) {
  const u8 *b = (const u8 *)(is_impl == 0u ? cx->aig0_ptr : cx->aig1_ptr);
  u64 n = (is_impl == 0u ? cx->aig0_len : cx->aig1_len);
  u64 p = (is_impl == 0u ? cx->pos0 : cx->pos1);
  u32 O = (is_impl == 0u ? cx->O0 : cx->O1);
  u32 maxlit = 2u * (is_impl == 0u ? cx->M0 : cx->M1) + 1u;
  u32 *outs = (u32 *)(is_impl == 0u ? cx->out0 : cx->out1);
  u32 j = 0u;
  bool ok = false;
  u32 lit = 0u;
  while (j < O) {
    C0_TIE3(ok, p, lit, fd_pnum(b, n, p));
    if (!ok || lit > maxlit) { return false; }
    C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
    if (!ok) { return false; }
    outs[j] = lit;
    j = j + 1u;
  }
  if (is_impl == 0u) { cx->pos0 = p; } else { cx->pos1 = p; }
  return true;
}

bool fd_emit_ands(FdCtx *cx, u32 is_impl) {
  const u8 *b = (const u8 *)(is_impl == 0u ? cx->aig0_ptr : cx->aig1_ptr);
  u64 n = (is_impl == 0u ? cx->aig0_len : cx->aig1_len);
  u64 p = (is_impl == 0u ? cx->pos0 : cx->pos1);
  u32 I = (is_impl == 0u ? cx->I0 : cx->I1);
  u32 L = (is_impl == 0u ? cx->L0 : cx->L1);
  u32 A = (is_impl == 0u ? cx->A0 : cx->A1);
  u64 dst_base = cx->work_ptr + 20ULL + (is_impl == 0u ? 0ULL : 8ULL * (u64)cx->A0);
  u32 j = 0u;
  bool ok = false;
  u32 d0 = 0u, d1 = 0u;
  while (j < A) {
    u32 lhs = 2u * (I + L + 1u + j);
    C0_TIE3(ok, p, d0, fd_pvarint(b, n, p));
    if (!ok || d0 == 0u || d0 > lhs) { return false; }
    u32 r0 = lhs - d0;
    C0_TIE3(ok, p, d1, fd_pvarint(b, n, p));
    if (!ok || d1 > r0) { return false; }
    u32 r1 = r0 - d1;
    u32 m1 = (is_impl == 0u ? fd_remap_gold_lit(cx, r1) : fd_remap_impl_lit(cx, r1));
    u32 m0 = (is_impl == 0u ? fd_remap_gold_lit(cx, r0) : fd_remap_impl_lit(cx, r0));
    u8 *dst = (u8 *)(dst_base + 8ULL * (u64)j);
    fd_wr32(dst, m1);
    fd_wr32(dst + 4ULL, m0);
    j = j + 1u;
  }
  if (is_impl == 0u) { cx->pos0 = p; } else { cx->pos1 = p; }
  return true;
}
"

theorem fd_parse_aig_hdr_wf : Func.Wf fd_parse_aig_hdr_body := by fd_wf_reify
theorem fd_remap_gold_lit_wf : Func.Wf fd_remap_gold_lit_body := by fd_wf_reify
theorem fd_remap_impl_lit_wf : Func.Wf fd_remap_impl_lit_body := by fd_wf_reify
theorem fd_parse_latches_wf : Func.Wf fd_parse_latches_body := by fd_wf_reify
theorem fd_parse_outs_wf : Func.Wf fd_parse_outs_body := by fd_wf_reify
theorem fd_emit_ands_wf : Func.Wf fd_emit_ands_body := by fd_wf_reify

end

end LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
