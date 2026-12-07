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
import LeanQbe.T.Examples.Cec.IndInv.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.Witness.Src.Header
meta import LeanQbe.T.Examples.Cec.IndInv.Src.Header

/-!
# AIGER 1.9 Inductive-Invariant Checker C0 Source (`Cec/IndInv/Src/IndInv.lean`)

Implements `ii_core_fns` (`12` C0 functions, `<= 40` LOC each, `<= 6` args each):
- `ii_rd32`: 4-byte little-endian `u32` load.
- `ii_init`: validates ranges, 8-byte aligns `work_ptr` (supporting base-0 FastInterp!), and
  initializes `WcCtx` with `(aig_ptr, aig_len)` and `(wit_ptr := inv_ptr, wit_len := inv_len)`.
- `ii_scan_clause` / `ii_scan_inv`: single-pass `INV1` validation, latch-literal bounds check,
  syntactic Initiation check against `lrst`, and total-literal counting.
- `ii_setup`: checks `INV1` header & `CEC2` node/output/memory bounds, writes `IndInvCtx` and the
  `20`-byte `CEC2` header.
- `ii_copy_ands`: copies the `A` circuit AND gates verbatim into `gate0`.
- `ii_emit_cur_clause` / `ii_emit_cur_inv`: emits `Inv(s)` gates on current-state latches.
- `ii_emit_cons_bad`: emits `C` constraint gates + Safety gate `(guard, bad[prop])` + output `0`.
- `ii_emit_nxt_clause` / `ii_emit_nxt_inv`: emits per-clause Consecution gates + outputs `1..m`.
- `ii_build`: sequences loading, scanning, setup, and emission, returning `(ok, cec2_ptr, len)`.

and `ii_top_fns` (`aiger_indinv_check_bytes`, 6 args, calls `cec_check_bytes` as sole extern).

Strictly data-pure (`0` proof/spec/lemma dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.Src.IndInv

open LeanQbe.T
open LeanQbe.T.Examples.Cec.FrontDoor.Src

@[expose] public section

fd_c0! ii_core "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"
#include \"cec_witness_internal.h\"
#include \"cec_indinv_internal.h\"

extern bool wc_parse_hdr(WcCtx *cx);
extern bool wc_layout(WcCtx *cx);
extern bool wc_load_aiger(WcCtx *cx);

u32 ii_rd32(const u8 *b, u64 pos) {
  u32 b0 = (u32)b[pos];
  u32 b1 = (u32)b[pos + 1ULL];
  u32 b2 = (u32)b[pos + 2ULL];
  u32 b3 = (u32)b[pos + 3ULL];
  return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

u64 ii_init(u64 aig_ptr, u64 aig_len, u64 inv_ptr, u64 inv_len,
            u64 work_ptr, u64 work_cap) {
  if (aig_ptr + aig_len < aig_ptr) { return 0ULL; }
  if (inv_ptr + inv_len < inv_ptr) { return 0ULL; }
  if (work_ptr + work_cap < work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_ptr == 0ULL) { pad = 8ULL; }
  if (work_cap < pad + WC_CTX_BYTES) { return 0ULL; }
  u64 w = work_ptr + pad;
  WcCtx *cx = (WcCtx *)w;
  cx->aig_ptr = aig_ptr; cx->aig_len = aig_len; cx->aig_pos = 0ULL;
  cx->wit_ptr = inv_ptr; cx->wit_len = inv_len; cx->wit_pos = 0ULL;
  cx->work_ptr = w; cx->work_cap = work_cap - pad;
  return w;
}

bool ii_scan_clause(const WcCtx *cx, u64 pos, u32 len) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  const u8 *lrst = (const u8 *)cx->lrst;
  u32 L = cx->L;
  u32 j = 0u;
  bool sat = false;
  while (j < len) {
    u32 lit = ii_rd32(b, pos + 4ULL * (u64)j);
    u32 v = lit >> 1;
    if (v >= L) { return false; }
    u8 r = lrst[v];
    if ((r == (u8)0 && (lit & 1u) == 1u) || (r == (u8)1 && (lit & 1u) == 0u)) {
      sat = true;
    }
    j = j + 1u;
  }
  return sat;
}

fd_bool_u64 ii_scan_inv(const WcCtx *cx, u32 n_cl) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u64 n = cx->wit_len;
  u64 pos = 16ULL, total = 0ULL;
  u32 r = 0u;
  while (r < n_cl) {
    if (n - pos < 4ULL) { return C0_TUP2(fd_bool_u64, false, 0ULL); }
    u32 len = ii_rd32(b, pos);
    pos = pos + 4ULL;
    u64 blen = 4ULL * (u64)len;
    if (blen > n - pos) { return C0_TUP2(fd_bool_u64, false, 0ULL); }
    if (!ii_scan_clause(cx, pos, len)) { return C0_TUP2(fd_bool_u64, false, 0ULL); }
    pos = pos + blen;
    total = total + (u64)len;
    r = r + 1u;
  }
  if (pos != n) { return C0_TUP2(fd_bool_u64, false, 0ULL); }
  return C0_TUP2(fd_bool_u64, true, total);
}

u64 ii_setup(const WcCtx *cx) {
  if (cx->wit_len < 16ULL) { return 0ULL; }
  const u8 *b = (const u8 *)cx->wit_ptr;
  u32 magic = ii_rd32(b, 0ULL);
  u32 ver = ii_rd32(b, 4ULL);
  u32 prop = ii_rd32(b, 8ULL);
  u32 n_cl = ii_rd32(b, 12ULL);
  if (magic != INDINV_MAGIC || ver != INDINV_VERSION || prop >= cx->n_bad) { return 0ULL; }
  bool ok = false;
  u64 n_lits = 0ULL;
  C0_TIE2(ok, n_lits, ii_scan_inv(cx, n_cl));
  if (!ok) { return 0ULL; }
  u64 n_o = 1ULL + (u64)n_cl;
  if (n_o > INDINV_MAX_OUT || n_lits >= INDINV_MAX_NODES) { return 0ULL; }
  u64 n_pi = (u64)cx->I + (u64)cx->L;
  u64 n_g = (u64)cx->A + (u64)cx->C + 1ULL + (u64)n_cl + 2ULL * n_lits;
  if (n_pi + 1ULL + n_g >= INDINV_MAX_NODES) { return 0ULL; }
  u64 cec2_len = 20ULL + 8ULL * n_g + 8ULL * n_o;
  u64 tail = cx->state + (((u64)cx->L + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL);
  u64 avail = cx->work_ptr + cx->work_cap - tail;
  if (INDINV_CTX_BYTES + cec2_len > avail) { return 0ULL; }
  u64 cec2 = tail + INDINV_CTX_BYTES;
  IndInvCtx *ix = (IndInvCtx *)tail;
  ix->gate0 = cec2 + 20ULL;
  ix->out0 = cec2 + 20ULL + 8ULL * n_g;
  ix->prop = prop; ix->n_clauses = n_cl; ix->n_lits = (u32)n_lits;
  ix->n_pi = (u32)n_pi; ix->n_gates = (u32)n_g; ix->n_out = (u32)n_o;
  u32 *h = (u32 *)cec2;
  h[0] = INDINV_CEC2_MAGIC; h[1] = INDINV_CEC2_VERSION;
  h[2] = (u32)n_pi; h[3] = (u32)n_g; h[4] = (u32)n_o;
  return tail;
}

void ii_copy_ands(const WcCtx *cx, const IndInvCtx *ix) {
  const u32 *ands = (const u32 *)cx->ands;
  u32 *dst = (u32 *)ix->gate0;
  u32 A = cx->A, j = 0u;
  while (j < A) {
    dst[2u * j] = ands[2u * j];
    dst[2u * j + 1u] = ands[2u * j + 1u];
    j = j + 1u;
  }
}

u32 ii_emit_cur_clause(const WcCtx *cx, u64 dp, u64 pos, u32 len, u32 nd) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u32 *dst = (u32 *)dp;
  u32 I = cx->I, j = 0u, acc = 1u;
  while (j < len) {
    u32 lit = ii_rd32(b, pos + 4ULL * (u64)j);
    u32 l_cur = (2u * (I + 1u + (lit >> 1))) ^ ((lit & 1u) ^ 1u);
    dst[2u * j] = acc;
    dst[2u * j + 1u] = l_cur;
    acc = 2u * (nd + j);
    j = j + 1u;
  }
  return acc;
}

ii_u32_u32 ii_emit_cur_inv(const WcCtx *cx, const IndInvCtx *ix, u32 nd0) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u32 n_cl = ix->n_clauses, n_pi = ix->n_pi;
  u64 g0 = ix->gate0, pos = 16ULL;
  u32 r = 0u, inv = 1u, nd = nd0;
  while (r < n_cl) {
    u32 len = ii_rd32(b, pos);
    pos = pos + 4ULL;
    u64 dp = g0 + 8ULL * (u64)(nd - n_pi - 1u);
    u32 neg = ii_emit_cur_clause(cx, dp, pos, len, nd);
    u32 *cg = (u32 *)(dp + 8ULL * (u64)len);
    cg[0] = inv;
    cg[1] = neg ^ 1u;
    inv = 2u * (nd + len);
    nd = nd + len + 1u;
    pos = pos + 4ULL * (u64)len;
    r = r + 1u;
  }
  return C0_TUP2(ii_u32_u32, inv, nd);
}

ii_u32_u32 ii_emit_cons_bad(const WcCtx *cx, const IndInvCtx *ix, u32 inv_cur, u32 nd0) {
  const u32 *cons = (const u32 *)cx->cons;
  const u32 *bad = (const u32 *)cx->bad;
  u32 C = cx->C;
  u32 *dst = (u32 *)(ix->gate0 + 8ULL * (u64)(nd0 - ix->n_pi - 1u));
  u32 j = 0u, cur = inv_cur;
  while (j < C) {
    dst[2u * j] = cur;
    dst[2u * j + 1u] = cons[j];
    cur = 2u * (nd0 + j);
    j = j + 1u;
  }
  dst[2u * C] = cur;
  dst[2u * C + 1u] = bad[ix->prop];
  u32 *op = (u32 *)ix->out0;
  op[0] = 2u * (nd0 + C);
  op[1] = 0u;
  return C0_TUP2(ii_u32_u32, cur, nd0 + C + 1u);
}

u32 ii_emit_nxt_clause(const WcCtx *cx, u64 dp, u64 pos, u32 len, u32 nd, u32 guard) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  const u32 *lnxt = (const u32 *)cx->lnxt;
  u32 *dst = (u32 *)dp;
  u32 j = 0u, acc = guard;
  while (j < len) {
    u32 lit = ii_rd32(b, pos + 4ULL * (u64)j);
    u32 l_nxt = lnxt[lit >> 1] ^ ((lit & 1u) ^ 1u);
    dst[2u * j] = acc;
    dst[2u * j + 1u] = l_nxt;
    acc = 2u * (nd + j);
    j = j + 1u;
  }
  return acc;
}

void ii_emit_nxt_inv(const WcCtx *cx, const IndInvCtx *ix, u32 guard, u32 nd0) {
  const u8 *b = (const u8 *)cx->wit_ptr;
  u32 n_cl = ix->n_clauses, n_pi = ix->n_pi;
  u64 g0 = ix->gate0, pos = 16ULL;
  u32 *op = (u32 *)ix->out0;
  u32 r = 0u, nd = nd0;
  while (r < n_cl) {
    u32 len = ii_rd32(b, pos);
    pos = pos + 4ULL;
    u64 dp = g0 + 8ULL * (u64)(nd - n_pi - 1u);
    u32 viol = ii_emit_nxt_clause(cx, dp, pos, len, nd, guard);
    op[2u * (1u + r)] = viol;
    op[2u * (1u + r) + 1u] = 0u;
    nd = nd + len;
    pos = pos + 4ULL * (u64)len;
    r = r + 1u;
  }
}

fd19_bool_u64_u64 ii_build(u64 aig_ptr, u64 aig_len, u64 inv_ptr, u64 inv_len,
                           u64 work_ptr, u64 work_cap) {
  u64 ctx_addr = ii_init(aig_ptr, aig_len, inv_ptr, inv_len, work_ptr, work_cap);
  if (ctx_addr == 0ULL) { return C0_TUP3(fd19_bool_u64_u64, false, 0ULL, 0ULL); }
  WcCtx *cx = (WcCtx *)ctx_addr;
  if (!wc_parse_hdr(cx) || !wc_layout(cx) || !wc_load_aiger(cx)) {
    return C0_TUP3(fd19_bool_u64_u64, false, 0ULL, 0ULL);
  }
  u64 ix_addr = ii_setup(cx);
  if (ix_addr == 0ULL) { return C0_TUP3(fd19_bool_u64_u64, false, 0ULL, 0ULL); }
  const IndInvCtx *ix = (const IndInvCtx *)ix_addr;
  ii_copy_ands(cx, ix);
  u32 nd = ix->n_pi + 1u + cx->A;
  u32 inv_cur = 1u, guard = 1u;
  C0_TIE2(inv_cur, nd, ii_emit_cur_inv(cx, ix, nd));
  C0_TIE2(guard, nd, ii_emit_cons_bad(cx, ix, inv_cur, nd));
  ii_emit_nxt_inv(cx, ix, guard, nd);
  u64 cec2_len = 20ULL + 8ULL * (u64)ix->n_gates + 8ULL * (u64)ix->n_out;
  return C0_TUP3(fd19_bool_u64_u64, true, ix->gate0 - 20ULL, cec2_len);
}
"

fd_c0! (postlude := false) ii_top "
#include \"cec_frontdoor_internal.h\"
#include \"cec_frontdoor19_internal.h\"
#include \"cec_indinv_internal.h\"

extern fd19_bool_u64_u64 ii_build(u64 aig_ptr, u64 aig_len, u64 inv_ptr, u64 inv_len,
                                  u64 work_ptr, u64 work_cap);
extern u64 cec_check_bytes(u64 prob_ptr, u64 prob_len,
                           u64 hints_ptr, u64 hints_len,
                           u64 work_ptr, u64 work_cap);

u64 aiger_indinv_check_bytes(u64 aig_ptr, u64 aig_len,
                             u64 inv_ptr, u64 inv_len,
                             u64 work_ptr, u64 work_cap) {
  bool ok = false;
  u64 p_ptr = 0ULL, p_len = 0ULL;
  C0_TIE3(ok, p_ptr, p_len, ii_build(aig_ptr, aig_len, inv_ptr, inv_len, work_ptr, work_cap));
  if (!ok) { return INDINV_REJECT; }
  u64 w_end = work_ptr + work_cap;
  u64 e = p_ptr + p_len;
  if (w_end - e <= 8ULL) { return INDINV_REJECT; }
  u64 cw = (e + 7ULL) & 0xFFFFFFFFFFFFFFF8ULL;
  u64 rc = cec_check_bytes(p_ptr, p_len, 0ULL, 0ULL, cw, w_end - cw);
  if (rc == INDINV_ACCEPT) { return INDINV_ACCEPT; }
  return INDINV_REJECT;
}
"

theorem aiger_indinv_check_bytes_wf : Func.Wf aiger_indinv_check_bytes_body := by fd_wf_reify

end

end LeanQbe.T.Examples.Cec.IndInv.Src.IndInv
