/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.GrindCheckers.Common.Elab

/-!
# `GrindCheckers.CommRing.Bv64Prog`: Profile A (`BitVec 64` Native `u64`, Zero BigNum) C0 Checker

Acyclic, `<= 6` args, `0` externs, `0` malloc, `canon3BufAbi`-compatible C0 direct polynomial
normalizer (`Mode 0: RING_EQ`) + opaque-certificate ideal checker (`Mode 1: IDEAL_EQ`,
`Mode 2: IDEAL_UNSAT`) over `BitVec 64` (native wrapping `u64`, zero BigNum overhead).

Workspace layout inside `work[0 .. 2048 + 8 * unit - 1]` (`unit >= 64`):
* `hdr` (`[0, 2048)`):
  - `0`: `mon_top` (`1 .. 2*unit`), `1`: `term_top` (`0 .. unit`), `2`: `sp` (`0 .. 64`)
  - `3`: `n_hyps` (`0 .. 256`), `4`: `n_steps` (`0 .. 512`)
  - `5`: `res_base`, `6`: `res_len` (scratch return pair for `crp_bv64_mul_slices`)
  - `64..127`: `stk_base[64]`, `128..191`: `stk_len[64]`, `192..255`: `stk_ideal[64]`
  - `256..511`: `hyp_base[256]`, `512..767`: `hyp_len[256]`
  - `768..1279`: `step_base[512]`, `1280..1791`: `step_len[512]`
* `pool` (`[2048, 2048 + 2*unit)`), `tmon` (`+2*unit`), `tcoef` (`+3*unit`),
  `tmp_mon` (`+4*unit`), `tmp_coef` (`+5*unit`), `ix` (`+6*unit`), `ix2` (`+7*unit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Frontend.C0
open Std.ExtHashMap

@[expose] public section

grind_c0! crpBv64Core "
extern i64 crp_mon_cmp(u64 *pool, u64 a, u64 b);
extern u64 crp_mon_mul(u64 *pool, u64 a, u64 b, u64 dst, u64 cap);
extern void crp_sort_ix(u64 *pool, u64 *tmon, u64 *ix, u64 *ix2, u64 n);

void crp_bv64_copy_terms(u64 *tmon, u64 *tcoef, u64 *tmp_mon, u64 *tmp_coef, u64 base, u64 k) {
  u64 t = 0ULL;
  while (t < k) {
    tmon[base + t] = tmp_mon[t];
    tcoef[base + t] = tmp_coef[t];
    t = t + 1ULL;
  }
}

u64 crp_bv64_scan_group(u64 *work, u64 unit, u64 base, u64 n, u64 i) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 *ix = tcoef + 3ULL * unit;
  u64 idx0 = ix[i];
  u64 m0 = tmon[base + idx0];
  u64 sum = tcoef[base + idx0];
  u64 j = i + 1ULL;
  while (j < n) {
    u64 idxj = ix[j];
    u64 mj = tmon[base + idxj];
    if (crp_mon_cmp(pool, mj, m0) != 0) { break; }
    sum = sum + tcoef[base + idxj];
    j = j + 1ULL;
  }
  work[14ULL] = m0;
  work[15ULL] = sum;
  return j;
}

u64 crp_bv64_combine(u64 *work, u64 unit, u64 base, u64 n) {
  if (n == 0ULL) { return 0ULL; }
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 *tmp_mon = tcoef + unit;
  u64 *tmp_coef = tmp_mon + unit;
  u64 *ix = tmp_coef + unit;
  u64 *ix2 = ix + unit;
  crp_sort_ix(pool, tmon + base, ix, ix2, n);
  u64 k = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 j = crp_bv64_scan_group(work, unit, base, n, i);
    u64 sum = work[15ULL];
    if (sum == 0ULL) {
      i = j;
      continue;
    }
    tmp_mon[k] = work[14ULL];
    tmp_coef[k] = sum;
    k = k + 1ULL;
    i = j;
  }
  crp_bv64_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k);
  return k;
}

u64 crp_bv64_op_neg(u64 *work, u64 unit) {
  u64 sp = work[2ULL];
  if (sp < 1ULL) { return 0ULL; }
  u64 abase = work[64ULL + sp - 1ULL];
  u64 alen = work[128ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (alen > unit - ttop) { return 0ULL; }
  u64 *tmon = work + 2048ULL + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 i = 0ULL;
  while (i < alen) {
    tmon[ttop + i] = tmon[abase + i];
    tcoef[ttop + i] = 0ULL - tcoef[abase + i];
    i = i + 1ULL;
  }
  work[1ULL] = ttop + alen;
  work[64ULL + sp - 1ULL] = ttop;
  work[128ULL + sp - 1ULL] = alen;
  return 1ULL;
}

u64 crp_bv64_op_addsub(u64 *work, u64 unit, u64 neg_b) {
  u64 sp = work[2ULL];
  if (sp < 2ULL) { return 0ULL; }
  u64 abase = work[64ULL + sp - 2ULL];
  u64 alen = work[128ULL + sp - 2ULL];
  u64 aid = work[192ULL + sp - 2ULL];
  u64 bbase = work[64ULL + sp - 1ULL];
  u64 blen = work[128ULL + sp - 1ULL];
  u64 bid = work[192ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (alen > unit - ttop) { return 0ULL; }
  if (blen > unit - ttop - alen) { return 0ULL; }
  u64 *tmon = work + 2048ULL + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 i = 0ULL;
  while (i < alen) {
    tmon[ttop + i] = tmon[abase + i];
    tcoef[ttop + i] = tcoef[abase + i];
    i = i + 1ULL;
  }
  u64 j = 0ULL;
  while (j < blen) {
    tmon[ttop + alen + j] = tmon[bbase + j];
    u64 c = tcoef[bbase + j];
    if (neg_b != 0ULL) {
      tcoef[ttop + alen + j] = 0ULL - c;
      j = j + 1ULL;
      continue;
    }
    tcoef[ttop + alen + j] = c;
    j = j + 1ULL;
  }
  u64 k = crp_bv64_combine(work, unit, ttop, alen + blen);
  work[1ULL] = ttop + k;
  work[2ULL] = sp - 1ULL;
  work[64ULL + sp - 2ULL] = ttop;
  work[128ULL + sp - 2ULL] = k;
  work[192ULL + sp - 2ULL] = aid & bid;
  return 1ULL;
}

u64 crp_bv64_mul_row(u64 *work, u64 unit, u64 ma, u64 ca, u64 bbase, u64 blen) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 mcap = 2ULL * unit;
  u64 mtop = work[0ULL];
  u64 ttop = work[1ULL];
  u64 cnt = work[14ULL];
  u64 rem = unit - ttop;
  u64 j = 0ULL;
  while (j < blen) {
    u64 c = ca * tcoef[bbase + j];
    if (c == 0ULL) {
      j = j + 1ULL;
      continue;
    }
    if (cnt >= rem) { return 0ULL; }
    u64 nm = crp_mon_mul(pool, ma, tmon[bbase + j], mtop, mcap);
    if (nm == 0ULL) { return 0ULL; }
    tmon[ttop + cnt] = mtop;
    tcoef[ttop + cnt] = c;
    mtop = nm;
    cnt = cnt + 1ULL;
    j = j + 1ULL;
  }
  work[0ULL] = mtop;
  work[14ULL] = cnt;
  return 1ULL;
}

u64 crp_bv64_mul_slices(u64 *work, u64 unit, u64 abase, u64 alen, u64 bbase, u64 blen) {
  u64 ttop = work[1ULL];
  if (alen == 0ULL || blen == 0ULL) {
    work[5ULL] = ttop;
    work[6ULL] = 0ULL;
    return 1ULL;
  }
  u64 *tmon = work + 2048ULL + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  work[14ULL] = 0ULL;
  u64 i = 0ULL;
  while (i < alen) {
    u64 ma = tmon[abase + i];
    u64 ca = tcoef[abase + i];
    if (crp_bv64_mul_row(work, unit, ma, ca, bbase, blen) == 0ULL) { return 0ULL; }
    i = i + 1ULL;
  }
  u64 cnt = work[14ULL];
  u64 k = crp_bv64_combine(work, unit, ttop, cnt);
  work[1ULL] = ttop + k;
  work[5ULL] = ttop;
  work[6ULL] = k;
  return 1ULL;
}

u64 crp_bv64_pow_step(u64 *work, u64 unit, u64 e) {
  if ((e & 1ULL) != 0ULL) {
    u64 rb = work[10ULL];
    u64 rl = work[11ULL];
    u64 cb = work[12ULL];
    u64 cl = work[13ULL];
    if (crp_bv64_mul_slices(work, unit, rb, rl, cb, cl) == 0ULL) { return 0ULL; }
    work[10ULL] = work[5ULL];
    work[11ULL] = work[6ULL];
  }
  if (e > 1ULL) {
    u64 cb = work[12ULL];
    u64 cl = work[13ULL];
    if (crp_bv64_mul_slices(work, unit, cb, cl, cb, cl) == 0ULL) { return 0ULL; }
    work[12ULL] = work[5ULL];
    work[13ULL] = work[6ULL];
  }
  return 1ULL;
}

u64 crp_bv64_op_pow(u64 *work, u64 unit, u64 exp) {
  u64 sp = work[2ULL];
  if (sp < 1ULL) { return 0ULL; }
  u64 cur_base = work[64ULL + sp - 1ULL];
  u64 cur_len = work[128ULL + sp - 1ULL];
  u64 aid = work[192ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (ttop >= unit) { return 0ULL; }
  u64 *tmon = work + 2048ULL + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  tmon[ttop] = 0ULL;
  tcoef[ttop] = 1ULL;
  work[1ULL] = ttop + 1ULL;
  if (exp == 0ULL) {
    work[64ULL + sp - 1ULL] = ttop;
    work[128ULL + sp - 1ULL] = 1ULL;
    work[192ULL + sp - 1ULL] = 0ULL;
    return 1ULL;
  }
  work[10ULL] = ttop;
  work[11ULL] = 1ULL;
  work[12ULL] = cur_base;
  work[13ULL] = cur_len;
  u64 e = exp;
  while (e > 0ULL) {
    if (crp_bv64_pow_step(work, unit, e) == 0ULL) { return 0ULL; }
    e = e >> 1ULL;
  }
  work[64ULL + sp - 1ULL] = work[10ULL];
  work[128ULL + sp - 1ULL] = work[11ULL];
  work[192ULL + sp - 1ULL] = aid;
  return 1ULL;
}

u64 crp_bv64_eval_step(u64 *work, u64 unit, u64 w, u64 allow_cert) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 mcap = 2ULL * unit;
  u64 op = w & 255ULL;
  u64 arg = w >> 8ULL;
  if (op == 0ULL) {
    if (arg >= 0x100000000ULL) { return 0ULL; }
    u64 sp = work[2ULL];
    u64 mtop = work[0ULL];
    u64 ttop = work[1ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (mtop + 2ULL > mcap) { return 0ULL; }
    if (ttop >= unit) { return 0ULL; }
    pool[mtop] = 1ULL;
    pool[mtop + 1ULL] = (arg << 32ULL) | 1ULL;
    tmon[ttop] = mtop;
    tcoef[ttop] = 1ULL;
    work[0ULL] = mtop + 2ULL;
    work[1ULL] = ttop + 1ULL;
    work[64ULL + sp] = ttop;
    work[128ULL + sp] = 1ULL;
    work[192ULL + sp] = 0ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 1ULL) {
    u64 sp = work[2ULL];
    u64 ttop = work[1ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (ttop >= unit) { return 0ULL; }
    u64 c = (u64)(((i64)w) >> 8);
    if (c == 0ULL) {
      work[64ULL + sp] = ttop;
      work[128ULL + sp] = 0ULL;
      work[192ULL + sp] = 0ULL;
      work[2ULL] = sp + 1ULL;
      return 1ULL;
    }
    tmon[ttop] = 0ULL;
    tcoef[ttop] = c;
    work[1ULL] = ttop + 1ULL;
    work[64ULL + sp] = ttop;
    work[128ULL + sp] = 1ULL;
    work[192ULL + sp] = 0ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 2ULL) { return crp_bv64_op_addsub(work, unit, 0ULL); }
  if (op == 3ULL) { return crp_bv64_op_addsub(work, unit, 1ULL); }
  if (op == 4ULL) { return crp_bv64_op_neg(work, unit); }
  if (op == 5ULL) {
    u64 sp = work[2ULL];
    if (sp < 2ULL) { return 0ULL; }
    u64 abase = work[64ULL + sp - 2ULL];
    u64 alen = work[128ULL + sp - 2ULL];
    u64 aid = work[192ULL + sp - 2ULL];
    u64 bbase = work[64ULL + sp - 1ULL];
    u64 blen = work[128ULL + sp - 1ULL];
    u64 bid = work[192ULL + sp - 1ULL];
    if (crp_bv64_mul_slices(work, unit, abase, alen, bbase, blen) == 0ULL) { return 0ULL; }
    work[2ULL] = sp - 1ULL;
    work[64ULL + sp - 2ULL] = work[5ULL];
    work[128ULL + sp - 2ULL] = work[6ULL];
    work[192ULL + sp - 2ULL] = aid | bid;
    return 1ULL;
  }
  if (op == 6ULL) { return crp_bv64_op_pow(work, unit, arg); }
  if (allow_cert == 0ULL) { return 0ULL; }
  if (op == 7ULL) {
    u64 sp = work[2ULL];
    u64 nh = work[3ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (arg >= nh) { return 0ULL; }
    work[64ULL + sp] = work[256ULL + arg];
    work[128ULL + sp] = work[512ULL + arg];
    work[192ULL + sp] = 1ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 8ULL) {
    u64 sp = work[2ULL];
    u64 ns = work[4ULL];
    if (sp >= 64ULL) { return 0ULL; }
    if (arg >= ns) { return 0ULL; }
    work[64ULL + sp] = work[768ULL + arg];
    work[128ULL + sp] = work[1280ULL + arg];
    work[192ULL + sp] = 1ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 9ULL) {
    u64 sp = work[2ULL];
    u64 ns = work[4ULL];
    if (sp < 1ULL) { return 0ULL; }
    if (ns >= 512ULL) { return 0ULL; }
    if (work[192ULL + sp - 1ULL] != 1ULL) { return 0ULL; }
    work[768ULL + ns] = work[64ULL + sp - 1ULL];
    work[1280ULL + ns] = work[128ULL + sp - 1ULL];
    work[4ULL] = ns + 1ULL;
    work[2ULL] = sp - 1ULL;
    return 1ULL;
  }
  return 0ULL;
}

u64 crp_bv64_eval_rpn(u64 *work, u64 unit, u64 *code, u64 len, u64 allow_cert) {
  u64 pc = 0ULL;
  while (pc < len) {
    if (crp_bv64_eval_step(work, unit, code[pc], allow_cert) == 0ULL) { return 0ULL; }
    pc = pc + 1ULL;
  }
  return 1ULL;
}

u64 crp_bv64_load_hyps(u64 *prob, u64 pwords, u64 *work, u64 unit, u64 m) {
  u64 pos = 2ULL;
  u64 hi = 0ULL;
  while (hi < m) {
    if (pos >= pwords) { return 0ULL; }
    u64 li = prob[pos];
    if (li > pwords - pos - 1ULL) { return 0ULL; }
    if (crp_bv64_eval_rpn(work, unit, prob + pos + 1ULL, li, 0ULL) == 0ULL) { return 0ULL; }
    if (work[2ULL] != 1ULL) { return 0ULL; }
    work[256ULL + hi] = work[64ULL];
    work[512ULL + hi] = work[128ULL];
    work[2ULL] = 0ULL;
    work[3ULL] = hi + 1ULL;
    pos = pos + 1ULL + li;
    hi = hi + 1ULL;
  }
  return pos;
}

u64 crp_bv64_eval_diff(u64 *prob, u64 pwords, u64 *work, u64 unit, u64 pos) {
  if (pos >= pwords) { return 0ULL; }
  u64 l0 = prob[pos];
  if (l0 > pwords - pos - 1ULL) { return 0ULL; }
  if (crp_bv64_eval_rpn(work, unit, prob + pos + 1ULL, l0, 0ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  u64 b0 = work[64ULL];
  u64 len0 = work[128ULL];
  work[2ULL] = 0ULL;
  pos = pos + 1ULL + l0;
  if (pos >= pwords) { return 0ULL; }
  u64 l1 = prob[pos];
  if (l1 > pwords - pos - 1ULL) { return 0ULL; }
  if (crp_bv64_eval_rpn(work, unit, prob + pos + 1ULL, l1, 0ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  work[65ULL] = work[64ULL];
  work[129ULL] = work[128ULL];
  work[193ULL] = 0ULL;
  work[64ULL] = b0;
  work[128ULL] = len0;
  work[192ULL] = 0ULL;
  work[2ULL] = 2ULL;
  return crp_bv64_op_addsub(work, unit, 1ULL);
}

u64 crp_bv64_check_cert_eq(u64 *cert, u64 cwords, u64 *work, u64 unit) {
  u64 gbase = work[64ULL];
  u64 glen = work[128ULL];
  work[2ULL] = 0ULL;
  if (crp_bv64_eval_rpn(work, unit, cert, cwords, 1ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  if (work[192ULL] != 1ULL) { return 0ULL; }
  work[65ULL] = gbase;
  work[129ULL] = glen;
  work[193ULL] = 0ULL;
  work[2ULL] = 2ULL;
  if (crp_bv64_op_addsub(work, unit, 1ULL) == 0ULL) { return 0ULL; }
  if (work[128ULL] == 0ULL) { return 1ULL; }
  return 0ULL;
}

u64 crp_bv64_check_cert_unsat(u64 *cert, u64 cwords, u64 *work, u64 unit) {
  if (crp_bv64_eval_rpn(work, unit, cert, cwords, 1ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  if (work[192ULL] != 1ULL) { return 0ULL; }
  if (work[128ULL] != 1ULL) { return 0ULL; }
  u64 b0 = work[64ULL];
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 2ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 m0 = tmon[b0];
  u64 c0 = tcoef[b0];
  if (pool[m0] != 0ULL) { return 0ULL; }
  if (c0 != 0ULL) { return 1ULL; }
  return 0ULL;
}

u64 crp_bv64_check_words(u64 *prob, u64 pwords, u64 *cert, u64 cwords, u64 *work, u64 wwords) {
  if (pwords < 2ULL) { return 0ULL; }
  if (wwords < 2560ULL) { return 0ULL; }
  u64 unit = (wwords - 2048ULL) >> 3ULL;
  u64 w0 = prob[0ULL];
  if ((w0 & 0xFFFFFFFFULL) != 0x31505243ULL) { return 0ULL; }
  u64 mode = w0 >> 32ULL;
  u64 n_exprs = prob[1ULL] & 0xFFFFFFFFULL;
  work[0ULL] = 1ULL;
  work[1ULL] = 0ULL;
  work[2ULL] = 0ULL;
  work[3ULL] = 0ULL;
  work[4ULL] = 0ULL;
  work[2048ULL] = 0ULL;
  if (mode == 0ULL) {
    if (n_exprs != 2ULL) { return 0ULL; }
    if (crp_bv64_eval_diff(prob, pwords, work, unit, 2ULL) == 0ULL) { return 0ULL; }
    if (work[128ULL] == 0ULL) { return 1ULL; }
    return 0ULL;
  }
  if (mode == 1ULL) {
    if (n_exprs < 2ULL) { return 0ULL; }
    u64 m = n_exprs - 2ULL;
    if (m > 256ULL) { return 0ULL; }
    u64 pos = crp_bv64_load_hyps(prob, pwords, work, unit, m);
    if (pos == 0ULL) { return 0ULL; }
    if (crp_bv64_eval_diff(prob, pwords, work, unit, pos) == 0ULL) { return 0ULL; }
    return crp_bv64_check_cert_eq(cert, cwords, work, unit);
  }
  if (mode == 2ULL) {
    if (n_exprs > 256ULL) { return 0ULL; }
    u64 pos = crp_bv64_load_hyps(prob, pwords, work, unit, n_exprs);
    if (pos == 0ULL) { return 0ULL; }
    return crp_bv64_check_cert_unsat(cert, cwords, work, unit);
  }
  return 0ULL;
}

u64 crp_bv64_check(u64 *prob, u64 prob_len, u64 *cert, u64 cert_len, u64 *work, u64 work_len) {
  if ((prob_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((cert_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((work_len & 7ULL) != 0ULL) { return 0ULL; }
  return crp_bv64_check_words(prob, prob_len >> 3ULL, cert, cert_len >> 3ULL,
    work, work_len >> 3ULL);
}
"

/-- Linked Profile A (`BitVec 64`) module: shared `crpMon` + `crpBv64Core` (`0` externs!). -/
def crpBv64Fns : List Fn := crpMon_fns ++ crpBv64Core_fns

def crpBv64Module : Module := ⟨crpBv64Fns, [], []⟩

/-! ## Profile A Workspace State Invariant & Contracts -/

/-- Disjoint 8-region decomposition of Profile A's workspace `work` (`2048 + 8 * unit` words). -/
def Bv64WorkMem (work : BitVec 64) (unit : Nat)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (m : Mem 64) : Prop :=
  hdr.length = 2048 ∧
  pool.length = 2 * unit ∧
  tmon.length = unit ∧ tcoef.length = unit ∧
  tmpMon.length = unit ∧ tmpCoef.length = unit ∧
  ix.length = unit ∧ ix2.length = unit ∧
  64 ≤ unit ∧ 2048 + 8 * unit < 2 ^ 58 ∧
  (array64 work hdr ⋆
   array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 2 * unit))) tmon ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tcoef ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tmpMon ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpCoef ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) ix ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix2) m

/-- Semantic invariant of Profile A's workspace:
* `mon_top ∈ [1, 2*unit]`, `pool[0] = 0` (unit monomial `1`)
* `term_top ≤ unit`, `sp ≤ 64`, `n_hyps ≤ 256`, `n_steps ≤ 512`
* Every stack, hypothesis, and step handle `(base, len)` lies within `[0, term_top)` and has
  valid monomial handles in `pool[0..mon_top)`. -/
def Bv64StateWf (unit : Nat) (hdr pool tmon _tcoef : List (BitVec 64)) : Prop :=
  let mtop := (hdr.getD 0 0#64).toNat
  let ttop := (hdr.getD 1 0#64).toNat
  let sp := (hdr.getD 2 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  1 ≤ mtop ∧ mtop ≤ 2 * unit ∧ pool.getD 0 0#64 = 0#64 ∧
  ttop ≤ unit ∧ sp ≤ 64 ∧ nh ≤ 256 ∧ ns ≤ 512 ∧
  (∀ k < ttop, MonValid pool mtop (tmon.getD k 0#64).toNat) ∧
  (∀ s < sp, (hdr.getD (64 + s) 0#64).toNat + (hdr.getD (128 + s) 0#64).toNat ≤ ttop ∧
    (hdr.getD (192 + s) 0#64 = 0#64 ∨ hdr.getD (192 + s) 0#64 = 1#64)) ∧
  (∀ h < nh, (hdr.getD (256 + h) 0#64).toNat + (hdr.getD (512 + h) 0#64).toNat ≤ ttop) ∧
  (∀ t < ns, (hdr.getD (768 + t) 0#64).toNat + (hdr.getD (1280 + t) 0#64).toNat ≤ ttop)

/-- Denotation of stack slot `s` in Profile A. -/
noncomputable def bv64StkDen (ctx : Context (BitVec 64))
    (hdr pool tmon tcoef : List (BitVec 64)) (s : Nat) : BitVec 64 :=
  polyDenA ctx pool (polySlice tmon tcoef (hdr.getD (64 + s) 0#64).toNat
    (hdr.getD (128 + s) 0#64).toNat)

/-- Denotation of hypothesis `h` in Profile A. -/
noncomputable def bv64HypDen (ctx : Context (BitVec 64))
    (hdr pool tmon tcoef : List (BitVec 64)) (h : Nat) : BitVec 64 :=
  polyDenA ctx pool (polySlice tmon tcoef (hdr.getD (256 + h) 0#64).toNat
    (hdr.getD (512 + h) 0#64).toNat)

/-- Denotation of step `t` in Profile A. -/
noncomputable def bv64StepDen (ctx : Context (BitVec 64))
    (hdr pool tmon tcoef : List (BitVec 64)) (t : Nat) : BitVec 64 :=
  polyDenA ctx pool (polySlice tmon tcoef (hdr.getD (768 + t) 0#64).toNat
    (hdr.getD (1280 + t) 0#64).toNat)

/-- Every `ideal`-marked stack entry and every stored step denotes `0` whenever all hypotheses
denote `0`. -/
def Bv64IdealSound (hdr pool tmon tcoef : List (BitVec 64)) : Prop :=
  ∀ (ctx : Context (BitVec 64)),
    (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
    (∀ s < (hdr.getD 2 0#64).toNat,
      hdr.getD (192 + s) 0#64 = 1#64 → bv64StkDen ctx hdr pool tmon tcoef s = 0#64) ∧
    (∀ t < (hdr.getD 4 0#64).toNat, bv64StepDen ctx hdr pool tmon tcoef t = 0#64)

/-- Append-only preservation of pool/terms/hyps/steps across operations. -/
def Bv64Extends (hdr pool tmon tcoef hdr' pool' tmon' tcoef' : List (BitVec 64)) : Prop :=
  let mtop := (hdr.getD 0 0#64).toNat
  let ttop := (hdr.getD 1 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  mtop ≤ (hdr'.getD 0 0#64).toNat ∧
  ttop ≤ (hdr'.getD 1 0#64).toNat ∧
  pool'.take mtop = pool.take mtop ∧
  tmon'.take ttop = tmon.take ttop ∧
  tcoef'.take ttop = tcoef.take ttop ∧
  hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
  ns ≤ (hdr'.getD 4 0#64).toNat ∧
  (∀ h < nh, hdr'.getD (256 + h) 0#64 = hdr.getD (256 + h) 0#64 ∧
    hdr'.getD (512 + h) 0#64 = hdr.getD (512 + h) 0#64) ∧
  (∀ t < ns, hdr'.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64 ∧
    hdr'.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64)

/-- Contract for `crp_bv64_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k)`. -/
def bv64CopyTermsSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
  fun ⟨tmon, tcoef, tmpMon, tmpCoef, base, k, ⟨⟩⟩ mem Q _ =>
    ∃ (tms tcs tmps tmpcs : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 tmon tms ⋆ array64 tcoef tcs ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
        mem ∧
      tms.length < 2 ^ 59 ∧ tcs.length < 2 ^ 59 ∧ tmps.length < 2 ^ 59 ∧ tmpcs.length < 2 ^ 59 ∧
      base.toNat + k.toNat ≤ tms.length ∧ base.toNat + k.toNat ≤ tcs.length ∧
      k.toNat ≤ tmps.length ∧ k.toNat ≤ tmpcs.length ∧
      ∀ (tms' tcs' : List (BitVec 64)) (mem' : Mem 64),
        tms'.length = tms.length → tcs'.length = tcs.length →
        (array64 tmon tms' ⋆ array64 tcoef tcs' ⋆ array64 tmpMon tmps ⋆ array64 tmpCoef tmpcs ⋆ R)
          mem' →
        tms'.take base.toNat = tms.take base.toNat →
        tcs'.take base.toNat = tcs.take base.toNat →
        (tms'.drop base.toNat).take k.toNat = tmps.take k.toNat →
        (tcs'.drop base.toNat).take k.toNat = tmpcs.take k.toNat →
        Q () mem'

/-- Contract for `crp_bv64_scan_group(work, unit, base, n, i)`. -/
def bv64ScanGroupSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, base, n, i, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (mtop : Nat)
      (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      mtop ≤ pool.length ∧
      base.toNat + n.toNat ≤ unit.toNat ∧
      i.toNat < n.toNat ∧
      (∀ u < n.toNat, (ix.getD u 0#64).toNat < n.toNat) ∧
      (∀ u < n.toNat, MonValid pool mtop (tmon.getD (base.toNat + u) 0#64).toNat) ∧
      ∀ (j : BitVec 64) (hdr' : List (BitVec 64)) (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem' →
        (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) →
        i.toNat < j.toNat → j.toNat ≤ n.toNat →
        MonValid pool mtop (hdr'.getD 14 0#64).toNat →
        (∀ ctx : Context (BitVec 64),
          (hdr'.getD 15 0#64) * monWordsDen ctx (monSlice pool (hdr'.getD 14 0#64).toNat) +
            polyDenA ctx pool (((ix.take n.toNat).drop j.toNat).map fun idx =>
              (tmon.getD (base.toNat + idx.toNat) 0#64,
               tcoef.getD (base.toNat + idx.toNat) 0#64)) =
          polyDenA ctx pool (((ix.take n.toNat).drop i.toNat).map fun idx =>
            (tmon.getD (base.toNat + idx.toNat) 0#64,
             tcoef.getD (base.toNat + idx.toNat) 0#64))) →
        Q (j, ()) mem'

/-- Contract for `crp_bv64_combine(work, unit, base, n)`: sorts & combines
  `tmon/tcoef[base..base+n)`
in-place into `[base..base+k)` (`k ≤ n`) without touching `[0..base)`, preserving `polyDenA`. -/
def bv64CombineSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, base, n, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (mtop : Nat)
      (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      mtop ≤ pool.length ∧
      base.toNat + n.toNat ≤ unit.toNat ∧
      (∀ j < n.toNat, MonValid pool mtop (tmon.getD (base.toNat + j) 0#64).toNat) ∧
      ∀ (k : BitVec 64) (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
        (∀ u, u ≠ 14 → u ≠ 15 → hdr'.getD u 0#64 = hdr.getD u 0#64) →
        k.toNat ≤ n.toNat →
        tmon'.take base.toNat = tmon.take base.toNat →
        tcoef'.take base.toNat = tcoef.take base.toNat →
        (∀ j < k.toNat, MonValid pool mtop (tmon'.getD (base.toNat + j) 0#64).toNat) →
        (∀ ctx : Context (BitVec 64),
          polyDenA ctx pool (polySlice tmon' tcoef' base.toNat k.toNat) =
            polyDenA ctx pool (polySlice tmon tcoef base.toNat n.toNat)) →
        Q (k, ()) mem'

/-- Contract for `crp_bv64_op_neg(work, unit)`. -/
def bv64OpNegSpec : Spec [i64, i64] [i64] :=
  fun ⟨work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' tmon' tcoef' : List (BitVec 64)) (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2 ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          Bv64StateWf unit.toNat hdr' pool tmon' tcoef' ∧
          Bv64IdealSound hdr' pool tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool tmon' tcoef' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat - 1,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ ctx : Context (BitVec 64),
            bv64StkDen ctx hdr' pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 1) =
              - bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_op_addsub(work, unit, neg_b)`. -/
def bv64OpAddSubSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, neg_b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
        (r ≠ 0#64 →
          2 ≤ (hdr.getD 2 0#64).toNat ∧
          Bv64StateWf unit.toNat hdr' pool tmon' tcoef' ∧
          Bv64IdealSound hdr' pool tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool tmon' tcoef' ∧
          (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat - 2,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ ctx : Context (BitVec 64),
            bv64StkDen ctx hdr' pool tmon' tcoef' ((hdr.getD 2 0#64).toNat - 2) =
              if neg_b ≠ 0#64 then
                bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) -
                  bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)
              else
                bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 2) +
                  bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_mul_row(work, unit, ma, ca, bbase, blen)`. -/
def bv64MulRowSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      let mtop := (hdr.getD 0 0#64).toNat
      let ttop := (hdr.getD 1 0#64).toNat
      let cnt := (hdr.getD 14 0#64).toNat
      1 ≤ mtop ∧ mtop ≤ 2 * unit.toNat ∧ pool.getD 0 0#64 = 0#64 ∧
      ttop + cnt ≤ unit.toNat ∧
      bbase.toNat + blen.toNat ≤ ttop ∧
      MonValid pool mtop ma.toNat ∧
      (∀ k < ttop + cnt, MonValid pool mtop (tmon.getD k 0#64).toNat) ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' : List (BitVec 64)) (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2 ⋆ R) mem' →
        (r ≠ 0#64 →
          let mtop' := (hdr'.getD 0 0#64).toNat
          let cnt' := (hdr'.getD 14 0#64).toNat
          (∀ u, u ≠ 0 → u ≠ 14 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          mtop ≤ mtop' ∧ mtop' ≤ 2 * unit.toNat ∧
          pool'.take mtop = pool.take mtop ∧
          cnt ≤ cnt' ∧ ttop + cnt' ≤ unit.toNat ∧
          tmon'.take (ttop + cnt) = tmon.take (ttop + cnt) ∧
          tcoef'.take (ttop + cnt) = tcoef.take (ttop + cnt) ∧
          (∀ k < ttop + cnt', MonValid pool' mtop' (tmon'.getD k 0#64).toNat) ∧
          (∀ ctx : Context (BitVec 64),
            polyDenA ctx pool' (polySlice tmon' tcoef' ttop cnt') =
              polyDenA ctx pool (polySlice tmon tcoef ttop cnt) +
                (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
                  polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_mul_slices(work, unit, abase, alen, bbase, blen)`. -/
def bv64MulSlicesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, abase, alen, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
        (r ≠ 0#64 →
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ ctx : Context (BitVec 64),
            polyDenA ctx pool' (polySlice tmon' tcoef' (hdr'.getD 5 0#64).toNat
              (hdr'.getD 6 0#64).toNat) =
            polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
              polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_pow_step(work, unit, e)`. -/
def bv64PowStepSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, e, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      0 < e.toNat ∧
      (hdr.getD 10 0#64).toNat + (hdr.getD 11 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      (hdr.getD 12 0#64).toNat + (hdr.getD 13 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
        (r ≠ 0#64 →
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (hdr'.getD 10 0#64).toNat + (hdr'.getD 11 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (hdr'.getD 12 0#64).toNat + (hdr'.getD 13 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ ctx : Context (BitVec 64),
            let res0 := polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
              (hdr.getD 11 0#64).toNat)
            let cur0 := polyDenA ctx pool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
              (hdr.getD 13 0#64).toNat)
            let res1 := polyDenA ctx pool' (polySlice tmon' tcoef' (hdr'.getD 10 0#64).toNat
              (hdr'.getD 11 0#64).toNat)
            let cur1 := polyDenA ctx pool' (polySlice tmon' tcoef' (hdr'.getD 12 0#64).toNat
              (hdr'.getD 13 0#64).toNat)
            res1 * cur1 ^ (e.toNat / 2) = res0 * cur0 ^ e.toNat)) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_op_pow(work, unit, exp)`. -/
def bv64OpPowSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, exp, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat - 1,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ ctx : Context (BitVec 64),
            bv64StkDen ctx hdr' pool' tmon' tcoef' ((hdr.getD 2 0#64).toNat - 1) =
              (bv64StkDen ctx hdr pool tmon tcoef ((hdr.getD 2 0#64).toNat - 1)) ^ exp.toNat)) →
        Q (r, ()) mem'

/-- List of stack denotations from top (`sp - 1`) down to `0` (matching `rpnLoopK`'s `List`). -/
noncomputable def bv64StkList (ctx : Context (BitVec 64))
    (hdr pool tmon tcoef : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => []
  | s + 1 => bv64StkDen ctx hdr pool tmon tcoef s :: bv64StkList ctx hdr pool tmon tcoef s

/-- Contract for `crp_bv64_eval_step(work, unit, w, allow_cert)`. -/
def bv64EvalStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) mem ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆ R) mem' →
        (r ≠ 0#64 →
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ ctx : Context (BitVec 64),
              bv64StkList ctx hdr' pool' tmon' tcoef' (hdr'.getD 2 0#64).toNat =
                rpnStepK ctx w.toNat
                  (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_eval_rpn(work, unit, code, len, allow_cert)`:
* Always preserves `Bv64StateWf`, `Bv64IdealSound`, and `Bv64Extends`.
* When `allow_cert = 0`, executes the exact pure RPN stream matching `rpnLoopK`! -/
def bv64EvalRpnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 cs : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
        array64 code cs ⋆ R) mem ∧
      len.toNat ≤ cs.length ∧ cs.length < 2 ^ 59 ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆
          array64 code cs ⋆ R) mem' →
        (r ≠ 0#64 →
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ ctx : Context (BitVec 64),
              bv64StkList ctx hdr' pool' tmon' tcoef' (hdr'.getD 2 0#64).toNat =
                rpnLoopK ctx len.toNat (wordStream cs)
                  (bv64StkList ctx hdr pool tmon tcoef (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Soundness property certified when `crp_bv64_check_words` / `crp_bv64_check` returns `1#64`. -/
def Bv64ProbValid (pwords : List (BitVec 64)) : Prop :=
  2 ≤ pwords.length ∧
  let w0 := pwords.getD 0 0#64
  let mode := (w0 >>> 32).toNat
  let nExprs := (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat
  let n := wordStream pwords
  (mode = 0 ∧ nExprs = 2 ∧
    ∀ ctx : Context (BitVec 64), denoteLhsK ctx n = denoteRhsK ctx n) ∨
  (mode = 1 ∧ 2 ≤ nExprs ∧
    ∀ ctx : Context (BitVec 64),
      denoteHypsK ctx (nExprs - 2) n →
      denoteGoalLhsK ctx (nExprs - 2) n = denoteGoalRhsK ctx (nExprs - 2) n) ∨
  (mode = 2 ∧
    ∀ ctx : Context (BitVec 64),
      denoteHypsK ctx nExprs n → False)

/-- Contract for `crp_bv64_load_hyps(prob, pwords, work, unit, m)`. -/
def bv64LoadHypsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ps : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
        array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧ 2 ≤ ps.length ∧
      m.toNat ≤ 256 ∧
      hdr.getD 2 0#64 = 0#64 ∧ hdr.getD 3 0#64 = 0#64 ∧ hdr.getD 4 0#64 = 0#64 ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (pos : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆
          array64 prob ps ⋆ R) mem' →
        (pos ≠ 0#64 →
          pos.toNat ≤ ps.length ∧
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          hdr'.getD 2 0#64 = 0#64 ∧
          hdr'.getD 3 0#64 = m ∧
          skipExprsK m.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat) ∧
          (∀ ctx : Context (BitVec 64),
            denoteHypsK ctx m.toNat (wordStream ps) →
            ∀ h < m.toNat, bv64HypDen ctx hdr' pool' tmon' tcoef' h = 0#64)) →
        Q (pos, ()) mem'

/-- Contract for `crp_bv64_eval_diff(prob, pwords, work, unit, pos)`. -/
def bv64EvalDiffSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ps : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
        array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆
          array64 prob ps ⋆ R) mem' →
        (r ≠ 0#64 →
          Bv64StateWf unit.toNat hdr' pool' tmon' tcoef' ∧
          Bv64IdealSound hdr' pool' tmon' tcoef' ∧
          Bv64Extends hdr pool tmon tcoef hdr' pool' tmon' tcoef' ∧
          hdr'.getD 2 0#64 = 1#64 ∧
          (∀ ctx : Context (BitVec 64),
            bv64StkDen ctx hdr' pool' tmon' tcoef' 0 =
              denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
                denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))))) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_check_cert_eq(cert, cwords, work, unit)`. -/
def bv64CheckCertEqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 cs : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
        array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 1#64 ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆
          array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ ctx : Context (BitVec 64),
            (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
            bv64StkDen ctx hdr pool tmon tcoef 0 = 0#64) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_check_cert_unsat(cert, cwords, work, unit)`. -/
def bv64CheckCertUnsatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 cs : List (BitVec 64)) (R : Mem 64 → Prop),
      (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆
        array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      Bv64StateWf unit.toNat hdr pool tmon tcoef ∧
      Bv64IdealSound hdr pool tmon tcoef ∧
      ∀ (r : BitVec 64) (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' : List (BitVec 64))
        (mem' : Mem 64),
        (Bv64WorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' ⋆
          array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ ctx : Context (BitVec 64),
            (∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64) →
            False) →
        Q (r, ()) mem'

/-- Contract for `crp_bv64_check_words`. -/
def bv64CheckWordsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ mem Q _ =>
    ∃ (ps cs ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ cs.length = cwords.toNat ∧ ws.length = wwords.toNat ∧
      ps.length < 2 ^ 58 ∧ cs.length < 2 ^ 58 ∧ ws.length < 2 ^ 58 ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
        ws'.length = ws.length →
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
        (r = 1#64 → Bv64ProbValid ps) →
        Q (r, ()) mem'

/-- Byte-buffer `canon3BufAbi` contract for `crp_bv64_check`. -/
def bv64CheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
        wb'.length = wb.length →
        (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) mem' →
        (r = 1#64 →
          ∃ ps : List (BitVec 64), bytes64 ps = pb ∧ Bv64ProbValid ps) →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
