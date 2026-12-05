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
import LeanQbe.T.Examples.Cec.Witness.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.Witness.Src.Header

/-!
# Witness Checker AIGER 1.9 Loader (`Cec/Witness/Src/ParseAig.lean`)

Implements `wc_aig_fns` (`8` C0 functions, `<= 45` LOC each, `<= 6` args each):
- `wc_init`: reads `WitDesc`, validates pointers/overflow/alignment, and initializes `WcCtx` at
  the head of the scratch buffer.
- `wc_parse_hdr`: parses `"aig M I L O A[ B[ C[ J[ F]]]]\n"` (allowing `C >= 0`) via
  `fd_pch`, `fd_pnum`, and `fd19_hdr_tail`.
- `wc_layout`: checks `work_cap` and carves aligned scratch pointers in `WcCtx`.
- `wc_load_latches`: loads `lnxt[0..L-1]` and reset classes `lrst[0..L-1]` (`0/1/2`).
- `wc_load_lits`: loads `cnt` literal lines into `dst` (`<= 2*M+1`).
- `wc_skip_jf`: skips justice sizes/literals and fairness literals via `fd19_sum_sizes` /
  `fd19_skip_lits`.
- `wc_load_ands`: decodes `A` delta-varint AND gates into `(r1, r0)` pairs in `ands[0..2A-1]`.
- `wc_load_aiger`: sequences latches, outputs/`B`, `C`, `J`/`F`, and ANDs.

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Src.ParseAig

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! wc_aig "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"
#include \"cec_witness_internal.h\"

extern fd_bool_u64 fd_pch(const u8 *b, u64 n, u64 pos, u8 c);
extern fd_bool_u64_u32 fd_pnum(const u8 *b, u64 n, u64 pos);
extern fd_bool_u64_u32 fd_pvarint(const u8 *b, u64 n, u64 pos);
extern fd_bool_u64_u32 fd19_hdr_tail(const u8 *b, u64 n, u64 pos, u32 target);
extern fd_bool_u64 fd19_skip_lits(const u8 *b, u64 n, u64 p, u64 cnt, u32 maxlit);
extern fd19_bool_u64_u64 fd19_sum_sizes(const u8 *b, u64 n, u64 p, u32 cnt);

u64 wc_init(u64 desc_ptr) {
  if (desc_ptr == 0ULL) { return 0ULL; }
  const WitDesc *d = (const WitDesc *)desc_ptr;
  u64 a_ptr = d->aig_ptr, a_len = d->aig_len;
  u64 w_ptr = d->wit_ptr, w_len = d->wit_len;
  u64 wk_ptr = d->work_ptr, wk_cap = d->work_cap;
  if (a_ptr == 0ULL || w_ptr == 0ULL || wk_ptr == 0ULL) { return 0ULL; }
  if ((wk_ptr & 7ULL) != 0ULL || wk_cap < WC_CTX_BYTES) { return 0ULL; }
  if (a_ptr + a_len < a_ptr) { return 0ULL; }
  if (w_ptr + w_len < w_ptr) { return 0ULL; }
  if (wk_ptr + wk_cap < wk_ptr) { return 0ULL; }
  WcCtx *cx = (WcCtx *)wk_ptr;
  cx->aig_ptr = a_ptr; cx->aig_len = a_len; cx->aig_pos = 0ULL;
  cx->wit_ptr = w_ptr; cx->wit_len = w_len; cx->wit_pos = 0ULL;
  cx->work_ptr = wk_ptr; cx->work_cap = wk_cap;
  return wk_ptr;
}

bool wc_parse_hdr(WcCtx *cx) {
  const u8 *b = (const u8 *)cx->aig_ptr;
  u64 n = cx->aig_len, p = 0ULL, p_end = 0ULL;
  bool ok = false;
  u32 M = 0u, I = 0u, L = 0u, O = 0u, A = 0u;
  u32 B = 0u, C = 0u, J = 0u, F = 0u;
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
  C0_TIE3(ok, p_end, B, fd19_hdr_tail(b, n, p, 0u)); if (!ok) { return false; }
  C0_TIE3(ok, p_end, C, fd19_hdr_tail(b, n, p, 1u)); if (!ok) { return false; }
  C0_TIE3(ok, p_end, J, fd19_hdr_tail(b, n, p, 2u)); if (!ok) { return false; }
  C0_TIE3(ok, p_end, F, fd19_hdr_tail(b, n, p, 3u)); if (!ok) { return false; }
  if (M > WC_AIGER_MAX_M) { return false; }
  if ((u64)M != (u64)I + (u64)L + (u64)A) { return false; }
  cx->M = M; cx->I = I; cx->L = L; cx->O = O; cx->A = A;
  cx->B = B; cx->C = C; cx->J = J; cx->F = F;
  cx->n_bad = (B == 0u ? O : B);
  cx->aig_pos = p_end;
  return true;
}

bool wc_layout(WcCtx *cx) {
  u64 sz_lnxt = (4ULL * (u64)cx->L + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_lrst = ((u64)cx->L + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_bad  = (4ULL * (u64)cx->n_bad + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_cons = (4ULL * (u64)cx->C + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_ands = 8ULL * (u64)cx->A;
  u64 sz_val  = ((u64)cx->M + 8ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 sz_st   = ((u64)cx->L + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 need = WC_CTX_BYTES + sz_lnxt + sz_lrst + sz_bad + sz_cons + sz_ands + sz_val + sz_st;
  if (need > cx->work_cap) { return false; }
  u64 p = cx->work_ptr + WC_CTX_BYTES;
  cx->lnxt = p;  p = p + sz_lnxt;
  cx->lrst = p;  p = p + sz_lrst;
  cx->bad  = p;  p = p + sz_bad;
  cx->cons = p;  p = p + sz_cons;
  cx->ands = p;  p = p + sz_ands;
  cx->val  = p;  p = p + sz_val;
  cx->state = p;
  return true;
}

bool wc_load_latches(WcCtx *cx) {
  const u8 *b = (const u8 *)cx->aig_ptr;
  u64 n = cx->aig_len, p = cx->aig_pos;
  u32 I = cx->I, L = cx->L, maxlit = 2u * cx->M + 1u;
  u32 *lnxt = (u32 *)cx->lnxt;
  u8 *lrst = (u8 *)cx->lrst;
  u32 idx = 0u, nxt = 0u, rst = 0u;
  bool ok = false;
  while (idx < L) {
    C0_TIE3(ok, p, nxt, fd_pnum(b, n, p));
    if (!ok || nxt > maxlit || p >= n) { return false; }
    u8 ch = b[p];
    p = p + 1ULL;
    u8 cls = (u8)0;
    if (ch == (u8)32) {
      C0_TIE3(ok, p, rst, fd_pnum(b, n, p));
      if (!ok) { return false; }
      C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
      if (!ok) { return false; }
      if (rst == 0u) { cls = (u8)0; }
      else if (rst == 1u) { cls = (u8)1; }
      else if (rst == 2u * (I + 1u + idx)) { cls = (u8)2; }
      else { return false; }
    } else if (ch != (u8)10) {
      return false;
    }
    lnxt[idx] = nxt;
    lrst[idx] = cls;
    idx = idx + 1u;
  }
  cx->aig_pos = p;
  return true;
}

bool wc_load_lits(WcCtx *cx, u64 dst_ptr, u32 cnt) {
  const u8 *b = (const u8 *)cx->aig_ptr;
  u64 n = cx->aig_len, p = cx->aig_pos;
  u32 maxlit = 2u * cx->M + 1u;
  u32 *dst = (u32 *)dst_ptr;
  u32 j = 0u, lit = 0u;
  bool ok = false;
  while (j < cnt) {
    C0_TIE3(ok, p, lit, fd_pnum(b, n, p));
    if (!ok || lit > maxlit) { return false; }
    C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
    if (!ok) { return false; }
    dst[j] = lit;
    j = j + 1u;
  }
  cx->aig_pos = p;
  return true;
}

bool wc_skip_jf(WcCtx *cx) {
  const u8 *b = (const u8 *)cx->aig_ptr;
  u64 n = cx->aig_len, p = cx->aig_pos, jtot = 0ULL;
  u32 maxlit = 2u * cx->M + 1u;
  bool ok = false;
  C0_TIE3(ok, p, jtot, fd19_sum_sizes(b, n, p, cx->J));
  if (!ok) { return false; }
  C0_TIE2(ok, p, fd19_skip_lits(b, n, p, jtot, maxlit));
  if (!ok) { return false; }
  C0_TIE2(ok, p, fd19_skip_lits(b, n, p, (u64)cx->F, maxlit));
  if (!ok) { return false; }
  cx->aig_pos = p;
  return true;
}

bool wc_load_ands(WcCtx *cx) {
  const u8 *b = (const u8 *)cx->aig_ptr;
  u64 n = cx->aig_len, p = cx->aig_pos;
  u32 I = cx->I, L = cx->L, A = cx->A;
  u32 *ands = (u32 *)cx->ands;
  u32 j = 0u, d0 = 0u, d1 = 0u;
  bool ok = false;
  while (j < A) {
    u32 lhs = 2u * (I + L + 1u + j);
    C0_TIE3(ok, p, d0, fd_pvarint(b, n, p));
    if (!ok || d0 == 0u || d0 > lhs) { return false; }
    u32 r0 = lhs - d0;
    C0_TIE3(ok, p, d1, fd_pvarint(b, n, p));
    if (!ok || d1 > r0) { return false; }
    u32 r1 = r0 - d1;
    ands[2u * j] = r1;
    ands[2u * j + 1u] = r0;
    j = j + 1u;
  }
  cx->aig_pos = p;
  return true;
}

bool wc_load_aiger(WcCtx *cx) {
  if (!wc_load_latches(cx)) { return false; }
  if (cx->B == 0u) {
    if (!wc_load_lits(cx, cx->bad, cx->O)) { return false; }
  } else {
    const u8 *b = (const u8 *)cx->aig_ptr;
    u64 n = cx->aig_len, p = cx->aig_pos;
    u32 maxlit = 2u * cx->M + 1u;
    bool ok = false;
    C0_TIE2(ok, p, fd19_skip_lits(b, n, p, (u64)cx->O, maxlit));
    if (!ok) { return false; }
    cx->aig_pos = p;
    if (!wc_load_lits(cx, cx->bad, cx->B)) { return false; }
  }
  if (!wc_load_lits(cx, cx->cons, cx->C)) { return false; }
  if (!wc_skip_jf(cx)) { return false; }
  return wc_load_ands(cx);
}
"

end

end LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
