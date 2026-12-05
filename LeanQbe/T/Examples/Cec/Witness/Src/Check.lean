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
# HWMCC Safety-Witness Parser, Simulator & Entry Point (`Cec/Witness/Src/Check.lean`)

Implements `wc_chk_fns` (`9` C0 functions, `<= 45` LOC each, `<= 6` args each):
- `wc_wit_head`: parses `"1\nb<prop>\n"` and checks `prop < n_bad`.
- `wc_parse_bits`: parses `cnt` bits (`'0'|'1'|'x'`, `x -> 0`) + `'\n'` into `dst`.
- `wc_init_state`: parses `L` init bits + `'\n'`, enforcing constant resets (`x -> reset`).
- `wc_eval_frame`: evaluates `val[0]=0`, copies `state` to `val[I+1..I+L]`, evaluates `A` ANDs.
- `wc_check_cons`: checks all `C` constraint literals evaluate to `1` in `val`.
- `wc_step_state`: updates `state[j] := lit(val, lnxt[j])` in place.
- `wc_drain_frames`: parses remaining frames after hit until `'.'` terminator.
- `wc_run_frames`: simulates witness frames until bad hit + drain (`10`) or reject (`0`).
- `aig_check_witness`: standalone top-level entry returning `10` (valid UNSAFE) or `0` (reject).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Src.Check

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! wc_chk "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"
#include \"cec_witness_internal.h\"

extern fd_bool_u64 fd_pch(const u8 *b, u64 n, u64 pos, u8 c);
extern fd_bool_u64_u32 fd_pnum(const u8 *b, u64 n, u64 pos);
extern u64 wc_init(u64 desc_ptr);
extern bool wc_parse_hdr(WcCtx *cx);
extern bool wc_layout(WcCtx *cx);
extern bool wc_load_aiger(WcCtx *cx);

bool wc_wit_head(WcCtx *cx) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u64 n = cx->wit_len, p = 0ULL;
  bool ok = false;
  u32 prop = 0u;
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)49));  if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));  if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)98));  if (!ok) { return false; }
  C0_TIE3(ok, p, prop, fd_pnum(b, n, p));   if (!ok) { return false; }
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));  if (!ok) { return false; }
  if (prop >= cx->n_bad) { return false; }
  cx->prop = prop;
  cx->wit_pos = p;
  return true;
}

bool wc_parse_bits(WcCtx *cx, u64 dst_ptr, u32 cnt) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u64 n = cx->wit_len, p = cx->wit_pos;
  u8 *dst = (u8 *)dst_ptr;
  u32 j = 0u;
  while (j < cnt) {
    if (p >= n) { return false; }
    u8 c = b[p];
    p = p + 1ULL;
    if (c == (u8)48 || c == (u8)120) {
      dst[j] = (u8)0;
    } else if (c == (u8)49) {
      dst[j] = (u8)1;
    } else {
      return false;
    }
    j = j + 1u;
  }
  bool ok = false;
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
  if (!ok) { return false; }
  cx->wit_pos = p;
  return true;
}

bool wc_init_state(WcCtx *cx) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u64 n = cx->wit_len, p = cx->wit_pos;
  u32 L = cx->L;
  const u8 *lrst = (const u8 *)cx->lrst;
  u8 *st = (u8 *)cx->state;
  u32 j = 0u;
  while (j < L) {
    if (p >= n) { return false; }
    u8 c = b[p];
    p = p + 1ULL;
    u8 r = lrst[j];
    if (c == (u8)48) {
      if (r == (u8)1) { return false; }
      st[j] = (u8)0;
    } else if (c == (u8)49) {
      if (r == (u8)0) { return false; }
      st[j] = (u8)1;
    } else if (c == (u8)120) {
      st[j] = (r == (u8)1 ? (u8)1 : (u8)0);
    } else {
      return false;
    }
    j = j + 1u;
  }
  bool ok = false;
  C0_TIE2(ok, p, fd_pch(b, n, p, (u8)10));
  if (!ok) { return false; }
  cx->wit_pos = p;
  return true;
}

void wc_eval_frame(WcCtx *cx) {
  u32 I = cx->I, L = cx->L, A = cx->A;
  u8 *val = (u8 *)cx->val;
  const u8 *st = (const u8 *)cx->state;
  const u32 *ands = (const u32 *)cx->ands;
  val[0] = (u8)0;
  u32 j = 0u;
  while (j < L) {
    val[I + 1u + j] = st[j];
    j = j + 1u;
  }
  j = 0u;
  while (j < A) {
    u32 l1 = ands[2u * j];
    u32 l0 = ands[2u * j + 1u];
    u8 v1 = val[l1 >> 1] ^ (u8)(l1 & 1u);
    u8 v0 = val[l0 >> 1] ^ (u8)(l0 & 1u);
    val[I + L + 1u + j] = v1 & v0;
    j = j + 1u;
  }
}

bool wc_check_cons(WcCtx *cx) {
  u32 C = cx->C;
  const u32 *cons = (const u32 *)cx->cons;
  const u8 *val = (const u8 *)cx->val;
  u32 j = 0u;
  while (j < C) {
    u32 l = cons[j];
    if ((val[l >> 1] ^ (u8)(l & 1u)) == (u8)0) { return false; }
    j = j + 1u;
  }
  return true;
}

void wc_step_state(WcCtx *cx) {
  u32 L = cx->L;
  const u32 *lnxt = (const u32 *)cx->lnxt;
  const u8 *val = (const u8 *)cx->val;
  u8 *st = (u8 *)cx->state;
  u32 j = 0u;
  while (j < L) {
    u32 l = lnxt[j];
    st[j] = val[l >> 1] ^ (u8)(l & 1u);
    j = j + 1u;
  }
}

bool wc_drain_frames(WcCtx *cx) {
  const u8 *wb = (const u8 *)cx->wit_ptr;
  u64 wn = cx->wit_len;
  while (cx->wit_pos < wn) {
    if (wb[cx->wit_pos] == (u8)46) { return true; }
    if (!wc_parse_bits(cx, cx->val + 1ULL, cx->I)) { return false; }
  }
  return false;
}

u64 wc_run_frames(WcCtx *cx) {
  const u8 *wb = (const u8 *)cx->wit_ptr;
  u64 wn = cx->wit_len;
  const u32 *bad = (const u32 *)cx->bad;
  u32 bl = bad[cx->prop];
  while (cx->wit_pos < wn) {
    if (wb[cx->wit_pos] == (u8)46) { return WC_REJECT; }
    if (!wc_parse_bits(cx, cx->val + 1ULL, cx->I)) { return WC_REJECT; }
    wc_eval_frame(cx);
    if (!wc_check_cons(cx)) { return WC_REJECT; }
    const u8 *val = (const u8 *)cx->val;
    if ((val[bl >> 1] ^ (u8)(bl & 1u)) != (u8)0) {
      if (wc_drain_frames(cx)) { return WC_SAT; }
      return WC_REJECT;
    }
    wc_step_state(cx);
  }
  return WC_REJECT;
}

u64 aig_check_witness(u64 desc_ptr) {
  u64 ctx_addr = wc_init(desc_ptr);
  if (ctx_addr == 0ULL) { return WC_REJECT; }
  WcCtx *cx = (WcCtx *)ctx_addr;
  if (!wc_parse_hdr(cx) || !wc_layout(cx) || !wc_load_aiger(cx)) { return WC_REJECT; }
  if (!wc_wit_head(cx) || !wc_init_state(cx)) { return WC_REJECT; }
  return wc_run_frames(cx);
}
"

end

end LeanQbe.T.Examples.Cec.Witness.Src.Check
