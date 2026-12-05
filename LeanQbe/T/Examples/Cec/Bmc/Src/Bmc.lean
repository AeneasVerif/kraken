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
import LeanQbe.T.Examples.Cec.Bmc.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.Witness.Src.Header
meta import LeanQbe.T.Examples.Cec.Bmc.Src.Header

/-!
# AIGER 1.9 `k`-Step BMC Unroller & Driver (`Cec/Bmc/Src/Bmc.lean`)

Implements `bmc_core_fns` (`9` C0 functions, `<= 45` LOC each, `<= 6` args each):
- `bmc_init`: reads `BmcDesc`, validates pointers/overflow/alignment, and initializes the
  reused `WcCtx` at the head of the scratch buffer.
- `bmc_setup`: after the reused witness-checker loaders, checks `prop < |badLits|` and the
  `u64` size bounds (`k + 1 <= 2^20`, `n_pi + 1 + n_gates < 2^26`), carves `BmcCtx`, two
  latch maps and the `CEC2` buffer from the arena tail, and writes the `CEC2` header.
- `bmc_lmap0`: frame-0 latch literals (`0`, `1`, or a fresh primary input for `undef`).
- `bmc_remap`: maps a source literal into the unrolled `CEC2` AIG at one frame.
- `bmc_emit_ands`: emits the `A` remapped AND gates of one frame.
- `bmc_emit_guard`: emits the `C` constraint-guard gates and the bad gate of one frame.
- `bmc_advance`: next-frame latch map `ln[j] := remap(lnxt[j])`.
- `bmc_frame`: one full frame (ANDs, guards, bad gate, output pair, latch-map advance).
- `bmc_build`: sequences the whole unrolling, returns `(ok, cec2_ptr, cec2_len)`.

and `bmc_top_fns` (`aig_bmc`, calls `cec_check_bytes` as extern).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Bmc.Src.Bmc

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! bmc_core "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"
#include \"cec_witness_internal.h\"
#include \"cec_bmc_internal.h\"

extern bool wc_parse_hdr(WcCtx *cx);
extern bool wc_layout(WcCtx *cx);
extern bool wc_load_aiger(WcCtx *cx);

u64 bmc_init(u64 desc_ptr) {
  if (desc_ptr == 0ULL) { return 0ULL; }
  const BmcDesc *d = (const BmcDesc *)desc_ptr;
  u64 a_ptr = d->aig_ptr, a_len = d->aig_len;
  u64 wk_ptr = d->work_ptr, wk_cap = d->work_cap;
  if (a_ptr == 0ULL || wk_ptr == 0ULL) { return 0ULL; }
  if ((wk_ptr & 7ULL) != 0ULL || wk_cap < WC_CTX_BYTES) { return 0ULL; }
  if (a_ptr + a_len < a_ptr) { return 0ULL; }
  if (wk_ptr + wk_cap < wk_ptr) { return 0ULL; }
  WcCtx *cx = (WcCtx *)wk_ptr;
  cx->aig_ptr = a_ptr; cx->aig_len = a_len; cx->aig_pos = 0ULL;
  cx->wit_ptr = 0ULL; cx->wit_len = 0ULL; cx->wit_pos = 0ULL;
  cx->work_ptr = wk_ptr; cx->work_cap = wk_cap;
  return wk_ptr;
}

u64 bmc_setup(const WcCtx *cx, u64 desc_ptr) {
  const BmcDesc *d = (const BmcDesc *)desc_ptr;
  u32 prop = d->prop, k = d->k;
  if (prop >= cx->n_bad) { return 0ULL; }
  u64 n_o = (u64)k + 1ULL;
  if (n_o > BMC_MAX_OUT) { return 0ULL; }
  u64 blk = (u64)cx->A + (u64)cx->C + 1ULL;
  u64 n_pi = n_o * (u64)cx->I + (u64)cx->L;
  u64 n_g = n_o * blk;
  if (n_pi + 1ULL + n_g >= BMC_MAX_NODES) { return 0ULL; }
  u64 sz_lm = 4ULL * (u64)cx->L;
  u64 cec2_len = 20ULL + 8ULL * n_g + 8ULL * n_o;
  u64 tail = cx->state + (((u64)cx->L + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL);
  u64 avail = cx->work_ptr + cx->work_cap - tail;
  if (BMC_CTX_BYTES + sz_lm + sz_lm + cec2_len > avail) { return 0ULL; }
  u64 lm0 = tail + BMC_CTX_BYTES;
  u64 lm1 = lm0 + sz_lm;
  u64 cec2 = lm1 + sz_lm;
  BmcCtx *bx = (BmcCtx *)tail;
  bx->lm0 = lm0; bx->lm1 = lm1;
  bx->gate0 = cec2 + 20ULL; bx->out0 = cec2 + 20ULL + 8ULL * n_g;
  bx->n_pi = (u32)n_pi; bx->blk = (u32)blk; bx->prop = prop; bx->k = k;
  u32 *h = (u32 *)cec2;
  h[0] = BMC_CEC2_MAGIC;
  h[1] = BMC_CEC2_VERSION;
  h[2] = (u32)n_pi;
  h[3] = (u32)n_g;
  h[4] = (u32)n_o;
  return tail;
}

void bmc_lmap0(const WcCtx *cx, const BmcCtx *bx) {
  u32 L = cx->L;
  const u8 *lrst = (const u8 *)cx->lrst;
  u32 *lm = (u32 *)bx->lm0;
  u32 pi0 = bx->n_pi + 1u - L;
  u32 j = 0u;
  while (j < L) {
    u8 r = lrst[j];
    u32 v = 2u * (pi0 + j);
    if (r == (u8)0) { v = 0u; } else if (r == (u8)1) { v = 1u; }
    lm[j] = v;
    j = j + 1u;
  }
}

u32 bmc_remap(const WcCtx *cx, u64 lm_ptr, u32 pib, u32 base, u32 l) {
  const u32 *lm = (const u32 *)lm_ptr;
  u32 v = l >> 1;
  u32 c = l & 1u;
  u32 I = cx->I, L = cx->L;
  if (v == 0u) { return c; }
  if (v <= I) { return (2u * (pib + v - 1u)) ^ c; }
  if (v <= I + L) { return lm[v - I - 1u] ^ c; }
  return (2u * (base + v - I - L - 1u)) ^ c;
}

void bmc_emit_ands(const WcCtx *cx, u64 lm, u32 pib, u32 base, u64 dp) {
  const u32 *ands = (const u32 *)cx->ands;
  u32 *dst = (u32 *)dp;
  u32 A = cx->A;
  u32 j = 0u;
  while (j < A) {
    u32 l1 = ands[2u * j];
    u32 l0 = ands[2u * j + 1u];
    u32 a = bmc_remap(cx, lm, pib, base, l1);
    u32 b = bmc_remap(cx, lm, pib, base, l0);
    dst[2u * j] = a;
    dst[2u * j + 1u] = b;
    j = j + 1u;
  }
}

u32 bmc_emit_guard(const WcCtx *cx, const BmcCtx *bx, u64 lm, u32 pib, u32 base, u32 g) {
  const u32 *cons = (const u32 *)cx->cons;
  const u32 *bad = (const u32 *)cx->bad;
  u32 A = cx->A, C = cx->C;
  u32 *dst = (u32 *)(bx->gate0 + 8ULL * (u64)(base - bx->n_pi - 1u + A));
  u32 j = 0u, cur = g;
  while (j < C) {
    u32 lc = cons[j];
    u32 c = bmc_remap(cx, lm, pib, base, lc);
    dst[2u * j] = cur;
    dst[2u * j + 1u] = c;
    cur = 2u * (base + A + j);
    j = j + 1u;
  }
  u32 lb = bad[bx->prop];
  u32 b = bmc_remap(cx, lm, pib, base, lb);
  dst[2u * C] = cur;
  dst[2u * C + 1u] = b;
  return cur;
}

void bmc_advance(const WcCtx *cx, u64 lm, u32 pib, u32 base, u64 ln) {
  const u32 *lnxt = (const u32 *)cx->lnxt;
  u32 *dst = (u32 *)ln;
  u32 L = cx->L;
  u32 j = 0u;
  while (j < L) {
    u32 l = lnxt[j];
    u32 v = bmc_remap(cx, lm, pib, base, l);
    dst[j] = v;
    j = j + 1u;
  }
}

u32 bmc_frame(const WcCtx *cx, const BmcCtx *bx, u32 t, u32 g, u64 lm, u64 ln) {
  u32 blk = bx->blk;
  u32 pib = 1u + t * cx->I;
  u32 base = bx->n_pi + 1u + t * blk;
  u64 dp = bx->gate0 + 8ULL * (u64)(t * blk);
  bmc_emit_ands(cx, lm, pib, base, dp);
  u32 g2 = bmc_emit_guard(cx, bx, lm, pib, base, g);
  u32 *op = (u32 *)(bx->out0 + 8ULL * (u64)t);
  op[0] = 2u * (base + blk - 1u);
  op[1] = 0u;
  bmc_advance(cx, lm, pib, base, ln);
  return g2;
}

fd19_bool_u64_u64 bmc_build(u64 desc_ptr) {
  u64 ctx_addr = bmc_init(desc_ptr);
  if (ctx_addr == 0ULL) { return C0_TUP3(fd19_bool_u64_u64, false, 0ULL, 0ULL); }
  WcCtx *cx = (WcCtx *)ctx_addr;
  if (!wc_parse_hdr(cx) || !wc_layout(cx) || !wc_load_aiger(cx)) {
    return C0_TUP3(fd19_bool_u64_u64, false, 0ULL, 0ULL);
  }
  u64 bx_addr = bmc_setup(cx, desc_ptr);
  if (bx_addr == 0ULL) { return C0_TUP3(fd19_bool_u64_u64, false, 0ULL, 0ULL); }
  const BmcCtx *bx = (const BmcCtx *)bx_addr;
  bmc_lmap0(cx, bx);
  u64 lm = bx->lm0, ln = bx->lm1, tmp = 0ULL;
  u32 k = bx->k, g = 1u, t = 0u;
  while (t <= k) {
    g = bmc_frame(cx, bx, t, g, lm, ln);
    tmp = lm; lm = ln; ln = tmp;
    t = t + 1u;
  }
  u64 n_o = (u64)k + 1ULL;
  u64 cec2_len = 20ULL + 8ULL * n_o * (u64)bx->blk + 8ULL * n_o;
  return C0_TUP3(fd19_bool_u64_u64, true, bx->gate0 - 20ULL, cec2_len);
}
"

fd_c0! (postlude := false) bmc_top "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"
#include \"cec_bmc_internal.h\"

extern fd19_bool_u64_u64 bmc_build(u64 desc_ptr);
extern u64 cec_check_bytes(u64 prob_ptr, u64 prob_len,
                           u64 hints_ptr, u64 hints_len,
                           u64 work_ptr, u64 work_cap);

u64 aig_bmc(u64 desc_ptr, u64 hints_ptr, u64 hints_len) {
  if (desc_ptr == 0ULL) { return BMC_REJECT; }
  const BmcDesc *d = (const BmcDesc *)desc_ptr;
  u64 w_end = d->work_ptr + d->work_cap;
  bool ok = false;
  u64 p_ptr = 0ULL, p_len = 0ULL;
  C0_TIE3(ok, p_ptr, p_len, bmc_build(desc_ptr));
  if (!ok) { return BMC_REJECT; }
  u64 e = p_ptr + p_len;
  if (w_end - e <= 8ULL) { return BMC_REJECT; }
  u64 cw = (e + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  return cec_check_bytes(p_ptr, p_len, hints_ptr, hints_len, cw, w_end - cw);
}
"

theorem aig_bmc_wf : Func.Wf aig_bmc_body := by fd_wf_reify

end

end LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
