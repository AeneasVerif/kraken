/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.MonProg
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.GrindCheckers.Common.Elab

/-!
# `GrindCheckers.CommRing.IntProg`: Profile B (General `[CommRing α]` / `Int` + `LcnfC0BigNum`)

Acyclic, `<= 6` args, `0` externs, `0` malloc, `canon3BufAbi`-compatible C0 direct polynomial
normalizer (`Mode 0: RING_EQ`) + opaque-certificate ideal checker (`Mode 1: IDEAL_EQ`,
`Mode 2: IDEAL_UNSAT`) proved sound for ANY `[Lean.Grind.CommRing α]`:

* Tagged `u64` coefficient representation:
  - `(c & 1) == 1`: inline signed 63-bit integer `((i64)c) >> 1 ∈ [-2^62, 2^62 - 1]` (zero
    allocations, zero memory reads; `1ULL` is canonical `0`).
  - `(c & 1) == 0` (`c != 0`): append-only BigNum handle at `off = c >> 1` in `bn_pool` with
    arbitrary-precision base-`2^64` arithmetic via verified `LcnfC0BigNum` (`bn_trim`, `bn_copy`,
    `bn_zero`, `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_sub`, `bn_mul`).
* Workspace layout inside `work[0 .. 2048 + 16 * unit - 1]` (`unit >= 64`):
  - `hdr` (`[0, 2048)`), `pool` (`+0`, `3*unit`), `tmon` (`+3*unit`), `tcoef` (`+4*unit`),
    `tmp_mon` (`+5*unit`), `tmp_coef` (`+6*unit`), `ix` (`+7*unit`), `ix2` (`+8*unit`),
    `bn_pool` (`+9*unit`, `4*unit`), `bn_a` (`+13*unit`), `bn_b` (`+14*unit`), `bn_out`
    (`+15*unit`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.LeanLCNF
open Std.ExtHashMap

@[expose] public section

grind_c0! crpIntCore "
extern i64 crp_mon_cmp(u64 *pool, u64 a, u64 b);
extern u64 crp_mon_mul(u64 *pool, u64 a, u64 b, u64 dst, u64 cap);
extern void crp_sort_ix(u64 *pool, u64 *tmon, u64 *ix, u64 *ix2, u64 n);
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);

u64 crp_bn_pack(u64 *work, u64 unit, u64 sign, u64 nlimbs) {
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 n = bn_trim((u64)bn_out, nlimbs);
  if (n == 0ULL) { return 1ULL; }
  if (n == 1ULL) {
    u64 v = bn_out[0ULL];
    if (sign == 0ULL) {
      if (v < 4611686018427387904ULL) {
        return (v << 1ULL) | 1ULL;
      }
    } else {
      if (v <= 4611686018427387904ULL) {
        u64 negv = 0ULL - v;
        return (negv << 1ULL) | 1ULL;
      }
    }
  }
  u64 btop = work[7ULL];
  u64 bcap = 4ULL * unit;
  if (n >= bcap || btop > bcap - 1ULL - n) { return 0ULL; }
  bn_pool[btop] = (n << 1ULL) | (sign & 1ULL);
  bn_copy((u64)(bn_pool + btop + 1ULL), (u64)bn_out, n);
  work[7ULL] = btop + 1ULL + n;
  return btop << 1ULL;
}

u64 crp_bn_unpack(u64 *bn_pool, u64 c, u64 *dst, u64 cap, u64 *sign_out) {
  if ((c & 1ULL) != 0ULL) {
    i64 sv = ((i64)c) >> 1;
    if (sv == 0) {
      *sign_out = 0ULL;
      return 0ULL;
    }
    if (cap < 1ULL) { return 0xFFFFFFFFFFFFFFFFULL; }
    if (sv > 0) {
      *sign_out = 0ULL;
      dst[0ULL] = (u64)sv;
      return 1ULL;
    }
    *sign_out = 1ULL;
    dst[0ULL] = 0ULL - (u64)sv;
    return 1ULL;
  }
  u64 off = c >> 1ULL;
  u64 hdr = bn_pool[off];
  u64 n = hdr >> 1ULL;
  if (n > cap) { return 0xFFFFFFFFFFFFFFFFULL; }
  *sign_out = hdr & 1ULL;
  bn_copy((u64)dst, (u64)(bn_pool + off + 1ULL), n);
  return n;
}

u64 crp_int_neg(u64 *work, u64 unit, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    i64 sa = ((i64)a) >> 1;
    if (sa > -4611686018427387904) {
      return (((u64)(0 - sa)) << 1ULL) | 1ULL;
    }
    u64 *bn_out = work + 2048ULL + 15ULL * unit;
    bn_out[0ULL] = 4611686018427387904ULL;
    return crp_bn_pack(work, unit, 0ULL, 1ULL);
  }
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 off = a >> 1ULL;
  u64 hdr = bn_pool[off];
  u64 n = hdr >> 1ULL;
  if (n > unit) { return 0ULL; }
  u64 sign = (hdr & 1ULL) ^ 1ULL;
  bn_copy((u64)bn_out, (u64)(bn_pool + off + 1ULL), n);
  return crp_bn_pack(work, unit, sign, n);
}

u64 crp_int_add(u64 *work, u64 unit, u64 a, u64 b) {
  if ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL) {
    i64 sa = ((i64)a) >> 1;
    i64 sb = ((i64)b) >> 1;
    i64 s = sa + sb;
    if (s >= -4611686018427387904 && s < 4611686018427387904) {
      return (((u64)s) << 1ULL) | 1ULL;
    }
  }
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_a = work + 2048ULL + 13ULL * unit;
  u64 *bn_b = work + 2048ULL + 14ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 na = crp_bn_unpack(bn_pool, a, bn_a, unit, work + 8ULL);
  if (na == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 nb = crp_bn_unpack(bn_pool, b, bn_b, unit, work + 9ULL);
  if (nb == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 sa = work[8ULL];
  u64 sb = work[9ULL];
  if (sa == sb) {
    u64 mx = (na > nb) ? na : nb;
    if (mx + 1ULL > unit) { return 0ULL; }
    u64 no = bn_add((u64)bn_a, na, (u64)bn_b, nb, (u64)bn_out);
    return crp_bn_pack(work, unit, sa, no);
  }
  i64 cmp = bn_cmp((u64)bn_a, na, (u64)bn_b, nb);
  if (cmp == 0) { return 1ULL; }
  if (cmp > 0) {
    u64 no = bn_sub((u64)bn_a, na, (u64)bn_b, nb, (u64)bn_out);
    return crp_bn_pack(work, unit, sa, no);
  }
  u64 no = bn_sub((u64)bn_b, nb, (u64)bn_a, na, (u64)bn_out);
  return crp_bn_pack(work, unit, sb, no);
}

u64 crp_int_mul(u64 *work, u64 unit, u64 a, u64 b) {
  if (a == 1ULL || b == 1ULL) { return 1ULL; }
  if ((a & 1ULL) != 0ULL && (b & 1ULL) != 0ULL) {
    i64 sa = ((i64)a) >> 1;
    i64 sb = ((i64)b) >> 1;
    if (sa > -2147483648 && sa < 2147483648 && sb > -2147483648 && sb < 2147483648) {
      i64 p = sa * sb;
      return (((u64)p) << 1ULL) | 1ULL;
    }
  }
  u64 *bn_pool = work + 2048ULL + 9ULL * unit;
  u64 *bn_a = work + 2048ULL + 13ULL * unit;
  u64 *bn_b = work + 2048ULL + 14ULL * unit;
  u64 *bn_out = work + 2048ULL + 15ULL * unit;
  u64 na = crp_bn_unpack(bn_pool, a, bn_a, unit, work + 8ULL);
  if (na == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  u64 nb = crp_bn_unpack(bn_pool, b, bn_b, unit, work + 9ULL);
  if (nb == 0xFFFFFFFFFFFFFFFFULL) { return 0ULL; }
  if (na > unit || nb > unit - na) { return 0ULL; }
  u64 no = bn_mul((u64)bn_a, na, (u64)bn_b, nb, (u64)bn_out);
  return crp_bn_pack(work, unit, work[8ULL] ^ work[9ULL], no);
}

void crp_int_copy_terms(u64 *tmon, u64 *tcoef, u64 *tmp_mon, u64 *tmp_coef, u64 base, u64 k) {
  u64 t = 0ULL;
  while (t < k) {
    tmon[base + t] = tmp_mon[t];
    tcoef[base + t] = tmp_coef[t];
    t = t + 1ULL;
  }
}

u64 crp_int_scan_group(u64 *work, u64 unit, u64 base, u64 n, u64 i) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 3ULL * unit;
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
    sum = crp_int_add(work, unit, sum, tcoef[base + idxj]);
    if (sum == 0ULL) { return 0ULL; }
    j = j + 1ULL;
  }
  work[14ULL] = m0;
  work[15ULL] = sum;
  return j;
}

u64 crp_int_combine(u64 *work, u64 unit, u64 base, u64 n) {
  if (n == 0ULL) { return 1ULL; }
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 *tmp_mon = tcoef + unit;
  u64 *tmp_coef = tmp_mon + unit;
  u64 *ix = tmp_coef + unit;
  u64 *ix2 = ix + unit;
  crp_sort_ix(pool, tmon + base, ix, ix2, n);
  u64 k = 0ULL;
  u64 i = 0ULL;
  while (i < n) {
    u64 j = crp_int_scan_group(work, unit, base, n, i);
    if (j == 0ULL) { return 0ULL; }
    u64 sum = work[15ULL];
    if (sum == 1ULL) {
      i = j;
      continue;
    }
    tmp_mon[k] = work[14ULL];
    tmp_coef[k] = sum;
    k = k + 1ULL;
    i = j;
  }
  crp_int_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k);
  return k + 1ULL;
}

u64 crp_int_op_neg(u64 *work, u64 unit) {
  u64 sp = work[2ULL];
  if (sp < 1ULL) { return 0ULL; }
  u64 abase = work[64ULL + sp - 1ULL];
  u64 alen = work[128ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (alen > unit - ttop) { return 0ULL; }
  u64 *tmon = work + 2048ULL + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 i = 0ULL;
  while (i < alen) {
    u64 nc = crp_int_neg(work, unit, tcoef[abase + i]);
    if (nc == 0ULL) { return 0ULL; }
    tmon[ttop + i] = tmon[abase + i];
    tcoef[ttop + i] = nc;
    i = i + 1ULL;
  }
  work[1ULL] = ttop + alen;
  work[64ULL + sp - 1ULL] = ttop;
  work[128ULL + sp - 1ULL] = alen;
  return 1ULL;
}

u64 crp_int_op_addsub(u64 *work, u64 unit, u64 neg_b) {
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
  u64 *tmon = work + 2048ULL + 3ULL * unit;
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
      u64 nc = crp_int_neg(work, unit, c);
      if (nc == 0ULL) { return 0ULL; }
      tcoef[ttop + alen + j] = nc;
      j = j + 1ULL;
      continue;
    }
    tcoef[ttop + alen + j] = c;
    j = j + 1ULL;
  }
  u64 kp1 = crp_int_combine(work, unit, ttop, alen + blen);
  if (kp1 == 0ULL) { return 0ULL; }
  u64 k = kp1 - 1ULL;
  work[1ULL] = ttop + k;
  work[2ULL] = sp - 1ULL;
  work[64ULL + sp - 2ULL] = ttop;
  work[128ULL + sp - 2ULL] = k;
  work[192ULL + sp - 2ULL] = aid & bid;
  return 1ULL;
}

u64 crp_int_mul_row(u64 *work, u64 unit, u64 ma, u64 ca, u64 bbase, u64 blen) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 mcap = 3ULL * unit;
  u64 mtop = work[0ULL];
  u64 ttop = work[1ULL];
  u64 cnt = work[14ULL];
  u64 rem = unit - ttop;
  u64 j = 0ULL;
  while (j < blen) {
    u64 c = crp_int_mul(work, unit, ca, tcoef[bbase + j]);
    if (c == 0ULL) { return 0ULL; }
    if (c == 1ULL) {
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

u64 crp_int_mul_slices(u64 *work, u64 unit, u64 abase, u64 alen, u64 bbase, u64 blen) {
  u64 ttop = work[1ULL];
  if (alen == 0ULL || blen == 0ULL) {
    work[5ULL] = ttop;
    work[6ULL] = 0ULL;
    return 1ULL;
  }
  u64 *tmon = work + 2048ULL + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  work[14ULL] = 0ULL;
  u64 i = 0ULL;
  while (i < alen) {
    u64 ma = tmon[abase + i];
    u64 ca = tcoef[abase + i];
    if (crp_int_mul_row(work, unit, ma, ca, bbase, blen) == 0ULL) { return 0ULL; }
    i = i + 1ULL;
  }
  u64 cnt = work[14ULL];
  u64 kp1 = crp_int_combine(work, unit, ttop, cnt);
  if (kp1 == 0ULL) { return 0ULL; }
  u64 k = kp1 - 1ULL;
  work[1ULL] = ttop + k;
  work[5ULL] = ttop;
  work[6ULL] = k;
  return 1ULL;
}

u64 crp_int_pow_step(u64 *work, u64 unit, u64 e) {
  if ((e & 1ULL) != 0ULL) {
    u64 rb = work[10ULL];
    u64 rl = work[11ULL];
    u64 cb = work[12ULL];
    u64 cl = work[13ULL];
    if (crp_int_mul_slices(work, unit, rb, rl, cb, cl) == 0ULL) { return 0ULL; }
    work[10ULL] = work[5ULL];
    work[11ULL] = work[6ULL];
  }
  if (e > 1ULL) {
    u64 cb = work[12ULL];
    u64 cl = work[13ULL];
    if (crp_int_mul_slices(work, unit, cb, cl, cb, cl) == 0ULL) { return 0ULL; }
    work[12ULL] = work[5ULL];
    work[13ULL] = work[6ULL];
  }
  return 1ULL;
}

u64 crp_int_op_pow(u64 *work, u64 unit, u64 exp) {
  u64 sp = work[2ULL];
  if (sp < 1ULL) { return 0ULL; }
  u64 cur_base = work[64ULL + sp - 1ULL];
  u64 cur_len = work[128ULL + sp - 1ULL];
  u64 aid = work[192ULL + sp - 1ULL];
  u64 ttop = work[1ULL];
  if (ttop >= unit) { return 0ULL; }
  u64 *tmon = work + 2048ULL + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  tmon[ttop] = 0ULL;
  tcoef[ttop] = 3ULL;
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
    if (crp_int_pow_step(work, unit, e) == 0ULL) { return 0ULL; }
    e = e >> 1ULL;
  }
  work[64ULL + sp - 1ULL] = work[10ULL];
  work[128ULL + sp - 1ULL] = work[11ULL];
  work[192ULL + sp - 1ULL] = aid;
  return 1ULL;
}

u64 crp_int_eval_step(u64 *work, u64 unit, u64 w, u64 allow_cert) {
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 mcap = 3ULL * unit;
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
    tcoef[ttop] = 3ULL;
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
    i64 sv = ((i64)w) >> 8;
    if (sv == 0) {
      work[64ULL + sp] = ttop;
      work[128ULL + sp] = 0ULL;
      work[192ULL + sp] = 0ULL;
      work[2ULL] = sp + 1ULL;
      return 1ULL;
    }
    tmon[ttop] = 0ULL;
    tcoef[ttop] = (((u64)sv) << 1ULL) | 1ULL;
    work[1ULL] = ttop + 1ULL;
    work[64ULL + sp] = ttop;
    work[128ULL + sp] = 1ULL;
    work[192ULL + sp] = 0ULL;
    work[2ULL] = sp + 1ULL;
    return 1ULL;
  }
  if (op == 2ULL) { return crp_int_op_addsub(work, unit, 0ULL); }
  if (op == 3ULL) { return crp_int_op_addsub(work, unit, 1ULL); }
  if (op == 4ULL) { return crp_int_op_neg(work, unit); }
  if (op == 5ULL) {
    u64 sp = work[2ULL];
    if (sp < 2ULL) { return 0ULL; }
    u64 abase = work[64ULL + sp - 2ULL];
    u64 alen = work[128ULL + sp - 2ULL];
    u64 aid = work[192ULL + sp - 2ULL];
    u64 bbase = work[64ULL + sp - 1ULL];
    u64 blen = work[128ULL + sp - 1ULL];
    u64 bid = work[192ULL + sp - 1ULL];
    if (crp_int_mul_slices(work, unit, abase, alen, bbase, blen) == 0ULL) { return 0ULL; }
    work[2ULL] = sp - 1ULL;
    work[64ULL + sp - 2ULL] = work[5ULL];
    work[128ULL + sp - 2ULL] = work[6ULL];
    work[192ULL + sp - 2ULL] = aid | bid;
    return 1ULL;
  }
  if (op == 6ULL) { return crp_int_op_pow(work, unit, arg); }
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

u64 crp_int_eval_rpn(u64 *work, u64 unit, u64 *code, u64 len, u64 allow_cert) {
  u64 pc = 0ULL;
  while (pc < len) {
    if (crp_int_eval_step(work, unit, code[pc], allow_cert) == 0ULL) { return 0ULL; }
    pc = pc + 1ULL;
  }
  return 1ULL;
}

u64 crp_int_load_hyps(u64 *prob, u64 pwords, u64 *work, u64 unit, u64 m) {
  u64 pos = 2ULL;
  u64 hi = 0ULL;
  while (hi < m) {
    if (pos >= pwords) { return 0ULL; }
    u64 li = prob[pos];
    if (li > pwords - pos - 1ULL) { return 0ULL; }
    if (crp_int_eval_rpn(work, unit, prob + pos + 1ULL, li, 0ULL) == 0ULL) { return 0ULL; }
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

u64 crp_int_eval_diff(u64 *prob, u64 pwords, u64 *work, u64 unit, u64 pos) {
  if (pos >= pwords) { return 0ULL; }
  u64 l0 = prob[pos];
  if (l0 > pwords - pos - 1ULL) { return 0ULL; }
  if (crp_int_eval_rpn(work, unit, prob + pos + 1ULL, l0, 0ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  u64 b0 = work[64ULL];
  u64 len0 = work[128ULL];
  work[2ULL] = 0ULL;
  pos = pos + 1ULL + l0;
  if (pos >= pwords) { return 0ULL; }
  u64 l1 = prob[pos];
  if (l1 > pwords - pos - 1ULL) { return 0ULL; }
  if (crp_int_eval_rpn(work, unit, prob + pos + 1ULL, l1, 0ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  work[65ULL] = work[64ULL];
  work[129ULL] = work[128ULL];
  work[193ULL] = 0ULL;
  work[64ULL] = b0;
  work[128ULL] = len0;
  work[192ULL] = 0ULL;
  work[2ULL] = 2ULL;
  return crp_int_op_addsub(work, unit, 1ULL);
}

u64 crp_int_check_cert_eq(u64 *cert, u64 cwords, u64 *work, u64 unit) {
  u64 gbase = work[64ULL];
  u64 glen = work[128ULL];
  work[2ULL] = 0ULL;
  if (crp_int_eval_rpn(work, unit, cert, cwords, 1ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  if (work[192ULL] != 1ULL) { return 0ULL; }
  work[65ULL] = gbase;
  work[129ULL] = glen;
  work[193ULL] = 0ULL;
  work[2ULL] = 2ULL;
  if (crp_int_op_addsub(work, unit, 1ULL) == 0ULL) { return 0ULL; }
  if (work[128ULL] == 0ULL) { return 1ULL; }
  return 0ULL;
}

u64 crp_int_check_cert_unsat(u64 *cert, u64 cwords, u64 *work, u64 unit) {
  if (crp_int_eval_rpn(work, unit, cert, cwords, 1ULL) == 0ULL) { return 0ULL; }
  if (work[2ULL] != 1ULL) { return 0ULL; }
  if (work[192ULL] != 1ULL) { return 0ULL; }
  if (work[128ULL] != 1ULL) { return 0ULL; }
  u64 b0 = work[64ULL];
  u64 *pool = work + 2048ULL;
  u64 *tmon = pool + 3ULL * unit;
  u64 *tcoef = tmon + unit;
  u64 m0 = tmon[b0];
  u64 c0 = tcoef[b0];
  if (pool[m0] != 0ULL) { return 0ULL; }
  if (c0 != 1ULL) { return 1ULL; }
  return 0ULL;
}

u64 crp_int_check_words(u64 *prob, u64 pwords, u64 *cert, u64 cwords, u64 *work, u64 wwords) {
  if (pwords < 2ULL) { return 0ULL; }
  if (wwords < 3072ULL) { return 0ULL; }
  u64 unit = (wwords - 2048ULL) >> 4ULL;
  u64 w0 = prob[0ULL];
  if ((w0 & 0xFFFFFFFFULL) != 0x31505243ULL) { return 0ULL; }
  u64 mode = w0 >> 32ULL;
  u64 n_exprs = prob[1ULL] & 0xFFFFFFFFULL;
  work[0ULL] = 1ULL;
  work[1ULL] = 0ULL;
  work[2ULL] = 0ULL;
  work[3ULL] = 0ULL;
  work[4ULL] = 0ULL;
  work[7ULL] = 1ULL;
  work[2048ULL] = 0ULL;
  work[2048ULL + 9ULL * unit] = 0ULL;
  if (mode == 0ULL) {
    if (n_exprs != 2ULL) { return 0ULL; }
    if (crp_int_eval_diff(prob, pwords, work, unit, 2ULL) == 0ULL) { return 0ULL; }
    if (work[128ULL] == 0ULL) { return 1ULL; }
    return 0ULL;
  }
  if (mode == 1ULL) {
    if (n_exprs < 2ULL) { return 0ULL; }
    u64 m = n_exprs - 2ULL;
    if (m > 256ULL) { return 0ULL; }
    u64 pos = crp_int_load_hyps(prob, pwords, work, unit, m);
    if (pos == 0ULL) { return 0ULL; }
    if (crp_int_eval_diff(prob, pwords, work, unit, pos) == 0ULL) { return 0ULL; }
    return crp_int_check_cert_eq(cert, cwords, work, unit);
  }
  if (mode == 2ULL) {
    if (n_exprs > 256ULL) { return 0ULL; }
    u64 pos = crp_int_load_hyps(prob, pwords, work, unit, n_exprs);
    if (pos == 0ULL) { return 0ULL; }
    return crp_int_check_cert_unsat(cert, cwords, work, unit);
  }
  return 0ULL;
}

u64 crp_int_check(u64 *prob, u64 prob_len, u64 *cert, u64 cert_len, u64 *work, u64 work_len) {
  if ((prob_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((cert_len & 7ULL) != 0ULL) { return 0ULL; }
  if ((work_len & 7ULL) != 0ULL) { return 0ULL; }
  return crp_int_check_words(prob, prob_len >> 3ULL, cert, cert_len >> 3ULL,
    work, work_len >> 3ULL);
}
"

/-- Pure-limb subset of `LcnfC0BigNum` (`0` externs, `0` alloc, `0` panic). -/
def crpBnLimbFns : List Fn :=
  [bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp, bn_add, bn_sub, bn_mul]

/-- Linked Profile B module: pure-limb `LcnfC0BigNum` + shared `crpMon` + `crpIntCore`
(`0` externs!). -/
def crpIntFns : List Fn := crpBnLimbFns ++ crpMon_fns ++ crpIntCore_fns

def crpIntModule : Module := ⟨crpIntFns, [], []⟩

/-! ## Profile B Workspace State Invariant & Contracts -/

/-- Disjoint 12-region decomposition of Profile B's workspace `work` (`2048 + 16 * unit` words). -/
def IntWorkMem (work : BitVec 64) (unit : Nat)
    (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
    (m : Mem 64) : Prop :=
  hdr.length = 2048 ∧
  pool.length = 3 * unit ∧
  tmon.length = unit ∧ tcoef.length = unit ∧
  tmpMon.length = unit ∧ tmpCoef.length = unit ∧
  ix.length = unit ∧ ix2.length = unit ∧
  bnPool.length = 4 * unit ∧
  bnA.length = unit ∧ bnB.length = unit ∧ bnOut.length = unit ∧
  64 ≤ unit ∧ 2048 + 16 * unit < 2 ^ 58 ∧
  (array64 work hdr ⋆
   array64 (work + BitVec.ofNat 64 (8 * 2048)) pool ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 3 * unit))) tmon ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 4 * unit))) tcoef ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 5 * unit))) tmpMon ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 6 * unit))) tmpCoef ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 7 * unit))) ix ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 8 * unit))) ix2 ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 9 * unit))) bnPool ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 13 * unit))) bnA ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 14 * unit))) bnB ⋆
   array64 (work + BitVec.ofNat 64 (8 * (2048 + 15 * unit))) bnOut) m

/-- Semantic invariant of Profile B's workspace. -/
def IntStateWf (unit : Nat) (hdr pool tmon tcoef bnPool : List (BitVec 64)) : Prop :=
  let mtop := (hdr.getD 0 0#64).toNat
  let ttop := (hdr.getD 1 0#64).toNat
  let sp := (hdr.getD 2 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  let btop := (hdr.getD 7 0#64).toNat
  1 ≤ mtop ∧ mtop ≤ 3 * unit ∧ pool.getD 0 0#64 = 0#64 ∧
  1 ≤ btop ∧ btop ≤ 4 * unit ∧
  ttop ≤ unit ∧ sp ≤ 64 ∧ nh ≤ 256 ∧ ns ≤ 512 ∧
  (∀ k < ttop, MonValid pool mtop (tmon.getD k 0#64).toNat ∧
    CoefValid bnPool btop (tcoef.getD k 0#64)) ∧
  (∀ s < sp, (hdr.getD (64 + s) 0#64).toNat + (hdr.getD (128 + s) 0#64).toNat ≤ ttop ∧
    (hdr.getD (192 + s) 0#64 = 0#64 ∨ hdr.getD (192 + s) 0#64 = 1#64)) ∧
  (∀ h < nh, (hdr.getD (256 + h) 0#64).toNat + (hdr.getD (512 + h) 0#64).toNat ≤ ttop) ∧
  (∀ t < ns, (hdr.getD (768 + t) 0#64).toNat + (hdr.getD (1280 + t) 0#64).toNat ≤ ttop)

/-- Denotation of stack slot `s` in Profile B over ANY `[CommRing α]`. -/
noncomputable def intStkDen {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (s : Nat) : α :=
  polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD (64 + s) 0#64).toNat
    (hdr.getD (128 + s) 0#64).toNat)

/-- Denotation of hypothesis `h` in Profile B over ANY `[CommRing α]`. -/
noncomputable def intHypDen {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (h : Nat) : α :=
  polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD (256 + h) 0#64).toNat
    (hdr.getD (512 + h) 0#64).toNat)

/-- Denotation of step `t` in Profile B over ANY `[CommRing α]`. -/
noncomputable def intStepDen {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) (t : Nat) : α :=
  polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD (768 + t) 0#64).toNat
    (hdr.getD (1280 + t) 0#64).toNat)

/-- Ideal soundness invariant across ALL `[CommRing α]`. -/
def IntIdealSound (hdr pool tmon tcoef bnPool : List (BitVec 64)) : Prop :=
  ∀ {α : Type} [CommRing α] (ctx : Context α),
    (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
    (∀ s < (hdr.getD 2 0#64).toNat,
      hdr.getD (192 + s) 0#64 = 1#64 → intStkDen ctx hdr pool tmon tcoef bnPool s = 0) ∧
    (∀ t < (hdr.getD 4 0#64).toNat, intStepDen ctx hdr pool tmon tcoef bnPool t = 0)

/-- Append-only preservation of pool/terms/bnPool/hyps/steps in Profile B. -/
def IntExtends (hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' : List (BitVec 64)) :
    Prop :=
  let mtop := (hdr.getD 0 0#64).toNat
  let ttop := (hdr.getD 1 0#64).toNat
  let nh := (hdr.getD 3 0#64).toNat
  let ns := (hdr.getD 4 0#64).toNat
  let btop := (hdr.getD 7 0#64).toNat
  mtop ≤ (hdr'.getD 0 0#64).toNat ∧
  ttop ≤ (hdr'.getD 1 0#64).toNat ∧
  btop ≤ (hdr'.getD 7 0#64).toNat ∧
  pool'.take mtop = pool.take mtop ∧
  tmon'.take ttop = tmon.take ttop ∧
  tcoef'.take ttop = tcoef.take ttop ∧
  bnPool'.take btop = bnPool.take btop ∧
  hdr'.getD 3 0#64 = hdr.getD 3 0#64 ∧
  ns ≤ (hdr'.getD 4 0#64).toNat ∧
  (∀ h < nh, hdr'.getD (256 + h) 0#64 = hdr.getD (256 + h) 0#64 ∧
    hdr'.getD (512 + h) 0#64 = hdr.getD (512 + h) 0#64) ∧
  (∀ t < ns, hdr'.getD (768 + t) 0#64 = hdr.getD (768 + t) 0#64 ∧
    hdr'.getD (1280 + t) 0#64 = hdr.getD (1280 + t) 0#64)

/-- List of stack denotations from top (`sp - 1`) down to `0` over ANY `[CommRing α]`. -/
noncomputable def intStkList {α : Type} [CommRing α] (ctx : Context α)
    (hdr pool tmon tcoef bnPool : List (BitVec 64)) : Nat → List α
  | 0 => []
  | s + 1 => intStkDen ctx hdr pool tmon tcoef bnPool s ::
      intStkList ctx hdr pool tmon tcoef bnPool s

/-- Soundness property certified when `crp_int_check_words` / `crp_int_check` returns `1#64`
(holds for ANY `[Lean.Grind.CommRing α]`!). -/
def IntProbValid (pwords : List (BitVec 64)) : Prop :=
  2 ≤ pwords.length ∧
  let w0 := pwords.getD 0 0#64
  let mode := (w0 >>> 32).toNat
  let nExprs := (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat
  let n := wordStream pwords
  (mode = 0 ∧ nExprs = 2 ∧
    ∀ {α : Type} [CommRing α] (ctx : Context α), denoteLhsK ctx n = denoteRhsK ctx n) ∨
  (mode = 1 ∧ 2 ≤ nExprs ∧
    ∀ {α : Type} [CommRing α] (ctx : Context α),
      denoteHypsK ctx (nExprs - 2) n →
      denoteGoalLhsK ctx (nExprs - 2) n = denoteGoalRhsK ctx (nExprs - 2) n) ∨
  (mode = 2 ∧
    ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
      denoteHypsK ctx nExprs n → False)

/-- Contract for `crp_bn_pack(work, unit, sign, nlimbs)`. -/
def intBnPackSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, sign, nlimbs, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      (sign = 0#64 ∨ sign = 1#64) ∧
      nlimbs.toNat ≤ unit.toNat ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      ∀ (r : BitVec 64) (hdr' bnPool' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA bnB
          bnOut ⋆ R) mem' →
        (∀ j, j ≠ 7 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat ∧
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r =
            if sign = 1#64 then -(limbsVal (bnOut.take nlimbs.toNat) : Int)
            else (limbsVal (bnOut.take nlimbs.toNat) : Int)) →
        Q (r, ()) mem'

/-- Contract for `crp_bn_unpack(bn_pool, c, dst, cap, sign_out)`. -/
def intBnUnpackSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨bnPoolPtr, c, dst, cap, signOut, ⟨⟩⟩ mem Q _ =>
    ∃ (bnPool dstXs : List (BitVec 64)) (btop : Nat) (sOld : BitVec 64) (R : Mem 64 → Prop),
      (array64 bnPoolPtr bnPool ⋆ array64 dst dstXs ⋆ cell64 signOut sOld ⋆ R) mem ∧
      bnPool.length < 2 ^ 59 ∧ dstXs.length < 2 ^ 59 ∧ cap.toNat ≤ dstXs.length ∧
      CoefValid bnPool btop c ∧
      ∀ (n : BitVec 64) (dstXs' : List (BitVec 64)) (sNew : BitVec 64) (mem' : Mem 64),
        dstXs'.length = dstXs.length →
        (array64 bnPoolPtr bnPool ⋆ array64 dst dstXs' ⋆ cell64 signOut sNew ⋆ R) mem' →
        (n ≠ 0xFFFFFFFFFFFFFFFF#64 →
          n.toNat ≤ cap.toNat ∧ (sNew = 0#64 ∨ sNew = 1#64) ∧
          (if sNew = 1#64 then -(limbsVal (dstXs'.take n.toNat) : Int)
           else (limbsVal (dstXs'.take n.toNat) : Int)) = coefVal bnPool c) →
        Q (n, ()) mem'

/-- Contract for `crp_int_neg(work, unit, a)`. -/
def intNegSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, a, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat a ∧
      ∀ (r : BitVec 64) (hdr' bnPool' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA bnB
          bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r = - coefVal bnPool a) →
        Q (r, ()) mem'

/-- Contract for `crp_int_add(work, unit, a, b)`. -/
def intAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat a ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat b ∧
      ∀ (r : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r = coefVal bnPool a + coefVal bnPool b) →
        Q (r, ()) mem'

/-- Contract for `crp_int_mul(work, unit, a, b)`. -/
def intMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, a, b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat a ∧
      CoefValid bnPool (hdr.getD 7 0#64).toNat b ∧
      ∀ (r : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (r ≠ 0#64 →
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat r ∧
          coefVal bnPool' r = coefVal bnPool a * coefVal bnPool b) →
        Q (r, ()) mem'

/-- Contract for `crp_int_copy_terms(tmon, tcoef, tmp_mon, tmp_coef, base, k)`. -/
def intCopyTermsSpec : Spec [i64, i64, i64, i64, i64, i64] [] :=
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

/-- Contract for `crp_int_scan_group(work, unit, base, n, i)`. -/
def intScanGroupSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, base, n, i, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (mtop : Nat) (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      mtop ≤ pool.length ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      base.toNat + n.toNat ≤ unit.toNat ∧
      i.toNat < n.toNat ∧
      (∀ u < n.toNat, (ix.getD u 0#64).toNat < n.toNat) ∧
      (∀ u < n.toNat, MonValid pool mtop (tmon.getD (base.toNat + u) 0#64).toNat ∧
        CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef.getD (base.toNat + u) 0#64)) ∧
      ∀ (j : BitVec 64) (hdr' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (∀ u, u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 → u ≠ 15 →
          hdr'.getD u 0#64 = hdr.getD u 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        (j ≠ 0#64 →
          i.toNat < j.toNat ∧ j.toNat ≤ n.toNat ∧
          MonValid pool mtop (hdr'.getD 14 0#64).toNat ∧
          CoefValid bnPool' (hdr'.getD 7 0#64).toNat (hdr'.getD 15 0#64) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            coefVal bnPool' (hdr'.getD 15 0#64) •
              monWordsDen ctx (monSlice pool (hdr'.getD 14 0#64).toNat) +
              polyDenB ctx pool bnPool' (((ix.take n.toNat).drop j.toNat).map fun idx =>
                (tmon.getD (base.toNat + idx.toNat) 0#64,
                 tcoef.getD (base.toNat + idx.toNat) 0#64)) =
            polyDenB ctx pool bnPool (((ix.take n.toNat).drop i.toNat).map fun idx =>
              (tmon.getD (base.toNat + idx.toNat) 0#64,
               tcoef.getD (base.toNat + idx.toNat) 0#64)))) →
        Q (j, ()) mem'

/-- Contract for `crp_int_combine(work, unit, base, n)`. Returns `k + 1` on success, `0` on OOM. -/
def intCombineSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, base, n, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (mtop : Nat) (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      mtop ≤ pool.length ∧
      1 ≤ (hdr.getD 7 0#64).toNat ∧ (hdr.getD 7 0#64).toNat ≤ 4 * unit.toNat ∧
      base.toNat + n.toNat ≤ unit.toNat ∧
      (∀ j < n.toNat, MonValid pool mtop (tmon.getD (base.toNat + j) 0#64).toNat ∧
        CoefValid bnPool (hdr.getD 7 0#64).toNat (tcoef.getD (base.toNat + j) 0#64)) ∧
      ∀ (kp1 : BitVec 64) (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (∀ j, j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → hdr'.getD j 0#64 = hdr.getD j 0#64) →
        (hdr.getD 7 0#64).toNat ≤ (hdr'.getD 7 0#64).toNat →
        (hdr'.getD 7 0#64).toNat ≤ 4 * unit.toNat →
        bnPool'.take (hdr.getD 7 0#64).toNat = bnPool.take (hdr.getD 7 0#64).toNat →
        tmon'.take base.toNat = tmon.take base.toNat →
        tcoef'.take base.toNat = tcoef.take base.toNat →
        (kp1 ≠ 0#64 →
          let k := kp1.toNat - 1
          1 ≤ kp1.toNat ∧ k ≤ n.toNat ∧
          (∀ j < k, MonValid pool mtop (tmon'.getD (base.toNat + j) 0#64).toNat ∧
            CoefValid bnPool' (hdr'.getD 7 0#64).toNat (tcoef'.getD (base.toNat + j) 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool bnPool' (polySlice tmon' tcoef' base.toNat k) =
              polyDenB ctx pool bnPool (polySlice tmon tcoef base.toNat n.toNat))) →
        Q (kp1, ()) mem'

/-- Contract for `crp_int_op_neg(work, unit)`. -/
def intOpNegSpec : Spec [i64, i64] [i64] :=
  fun ⟨work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64) (hdr' tmon' tcoef' bnPool' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA bnB
          bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat - 1,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
              - intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_op_addsub(work, unit, neg_b)`. -/
def intOpAddSubSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, neg_b, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' : List (BitVec 64))
        (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          2 ≤ (hdr.getD 2 0#64).toNat ∧
          IntStateWf unit.toNat hdr' pool tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool tmon' tcoef' bnPool' ∧
          (hdr'.getD 2 0#64).toNat = (hdr.getD 2 0#64).toNat - 1 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat - 2,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 2) =
              if neg_b ≠ 0#64 then
                intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) -
                  intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)
              else
                intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 2) +
                  intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_mul_row(work, unit, ma, ca, bbase, blen)`. -/
def intMulRowSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, ma, ca, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      let mtop := (hdr.getD 0 0#64).toNat
      let ttop := (hdr.getD 1 0#64).toNat
      let btop := (hdr.getD 7 0#64).toNat
      let cnt := (hdr.getD 14 0#64).toNat
      1 ≤ mtop ∧ mtop ≤ 3 * unit.toNat ∧ pool.getD 0 0#64 = 0#64 ∧
      1 ≤ btop ∧ btop ≤ 4 * unit.toNat ∧
      ttop + cnt ≤ unit.toNat ∧
      bbase.toNat + blen.toNat ≤ ttop ∧
      MonValid pool mtop ma.toNat ∧ CoefValid bnPool btop ca ∧
      (∀ k < ttop + cnt, MonValid pool mtop (tmon.getD k 0#64).toNat ∧
        CoefValid bnPool btop (tcoef.getD k 0#64)) ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' bnPool' bnA' bnB' bnOut' : List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon tmpCoef ix ix2 bnPool' bnA' bnB'
          bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          let mtop' := (hdr'.getD 0 0#64).toNat
          let btop' := (hdr'.getD 7 0#64).toNat
          let cnt' := (hdr'.getD 14 0#64).toNat
          (∀ u, u ≠ 0 → u ≠ 7 → u ≠ 8 → u ≠ 9 → u ≠ 14 →
            hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          mtop ≤ mtop' ∧ mtop' ≤ 3 * unit.toNat ∧ pool'.take mtop = pool.take mtop ∧
          btop ≤ btop' ∧ btop' ≤ 4 * unit.toNat ∧ bnPool'.take btop = bnPool.take btop ∧
          cnt ≤ cnt' ∧ ttop + cnt' ≤ unit.toNat ∧
          tmon'.take (ttop + cnt) = tmon.take (ttop + cnt) ∧
          tcoef'.take (ttop + cnt) = tcoef.take (ttop + cnt) ∧
          (∀ k < ttop + cnt', MonValid pool' mtop' (tmon'.getD k 0#64).toNat ∧
            CoefValid bnPool' btop' (tcoef'.getD k 0#64)) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' ttop cnt') =
              polyDenB ctx pool bnPool (polySlice tmon tcoef ttop cnt) +
                (coefVal bnPool ca • monWordsDen ctx (monSlice pool ma.toNat)) *
                  polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_mul_slices(work, unit, abase, alen, bbase, blen)`. -/
def intMulSlicesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, abase, alen, bbase, blen, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
          (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 5 0#64).toNat
              (hdr'.getD 6 0#64).toNat) =
            polyDenB ctx pool bnPool (polySlice tmon tcoef abase.toNat alen.toNat) *
              polyDenB ctx pool bnPool (polySlice tmon tcoef bbase.toNat blen.toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_pow_step(work, unit, e)`. -/
def intPowStepSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, e, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      0 < e.toNat ∧
      (hdr.getD 10 0#64).toNat + (hdr.getD 11 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      (hdr.getD 12 0#64).toNat + (hdr.getD 13 0#64).toNat ≤ (hdr.getD 1 0#64).toNat ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (hdr'.getD 10 0#64).toNat + (hdr'.getD 11 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (hdr'.getD 12 0#64).toNat + (hdr'.getD 13 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            let res0 := polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 10 0#64).toNat
              (hdr.getD 11 0#64).toNat)
            let cur0 := polyDenB ctx pool bnPool (polySlice tmon tcoef (hdr.getD 12 0#64).toNat
              (hdr.getD 13 0#64).toNat)
            let res1 := polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 10 0#64).toNat
              (hdr'.getD 11 0#64).toNat)
            let cur1 := polyDenB ctx pool' bnPool' (polySlice tmon' tcoef' (hdr'.getD 12 0#64).toNat
              (hdr'.getD 13 0#64).toNat)
            res1 * cur1 ^ (e.toNat / 2) = res0 * cur0 ^ e.toNat)) →
        Q (r, ()) mem'

/-- Contract for `crp_int_op_pow(work, unit, exp)`. -/
def intOpPowSpec : Spec [i64, i64, i64] [i64] :=
  fun ⟨work, unit, exp, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          1 ≤ (hdr.getD 2 0#64).toNat ∧
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
          hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
          (∀ s < (hdr.getD 2 0#64).toNat - 1,
            hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
            hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
            hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool' tmon' tcoef' bnPool' ((hdr.getD 2 0#64).toNat - 1) =
              (intStkDen ctx hdr pool tmon tcoef bnPool ((hdr.getD 2 0#64).toNat - 1)) ^
                exp.toNat)) →
        Q (r, ()) mem'

/-- Contract for `crp_int_eval_step(work, unit, w, allow_cert)`. -/
def intEvalStepSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, w, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        R) mem ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ {α : Type} [CommRing α] (ctx : Context α),
              intStkList ctx hdr' pool' tmon' tcoef' bnPool' (hdr'.getD 2 0#64).toNat =
                rpnStepK ctx w.toNat
                  (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_eval_rpn(work, unit, code, len, allow_cert)`. -/
def intEvalRpnSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨work, unit, code, len, allow_cert, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut cs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 code cs ⋆ R) mem ∧
      len.toNat ≤ cs.length ∧ cs.length < 2 ^ 59 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 code cs ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          (allow_cert = 0#64 →
            hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
            ∀ {α : Type} [CommRing α] (ctx : Context α),
              intStkList ctx hdr' pool' tmon' tcoef' bnPool' (hdr'.getD 2 0#64).toNat =
                rpnLoopK ctx len.toNat (wordStream cs)
                  (intStkList ctx hdr pool tmon tcoef bnPool (hdr.getD 2 0#64).toNat))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_load_hyps(prob, pwords, work, unit, m)`. -/
def intLoadHypsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, m, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ps : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧ 2 ≤ ps.length ∧
      m.toNat ≤ 256 ∧
      hdr.getD 2 0#64 = 0#64 ∧ hdr.getD 3 0#64 = 0#64 ∧ hdr.getD 4 0#64 = 0#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (pos : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 prob ps ⋆ R) mem' →
        (pos ≠ 0#64 →
          pos.toNat ≤ ps.length ∧
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = 0#64 ∧
          hdr'.getD 3 0#64 = m ∧
          skipExprsK m.toNat (probBody (wordStream ps)) = wordStream (ps.drop pos.toNat) ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            denoteHypsK ctx m.toNat (wordStream ps) →
            ∀ h < m.toNat, intHypDen ctx hdr' pool' tmon' tcoef' bnPool' h = 0)) →
        Q (pos, ()) mem'

/-- Contract for `crp_int_eval_diff(prob, pwords, work, unit, pos)`. -/
def intEvalDiffSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, work, unit, pos, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ps : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 prob ps ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ ps.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 prob ps ⋆ R) mem' →
        (r ≠ 0#64 →
          IntStateWf unit.toNat hdr' pool' tmon' tcoef' bnPool' ∧
          IntIdealSound hdr' pool' tmon' tcoef' bnPool' ∧
          IntExtends hdr pool tmon tcoef bnPool hdr' pool' tmon' tcoef' bnPool' ∧
          hdr'.getD 2 0#64 = 1#64 ∧
          (∀ {α : Type} [CommRing α] (ctx : Context α),
            intStkDen ctx hdr' pool' tmon' tcoef' bnPool' 0 =
              denoteHeadExprK ctx (wordStream (ps.drop pos.toNat)) -
                denoteHeadExprK ctx (skipOneExprK (wordStream (ps.drop pos.toNat))))) →
        Q (r, ()) mem'

/-- Contract for `crp_int_check_cert_eq(cert, cwords, work, unit)`. -/
def intCheckCertEqSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut cs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 1#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ {α : Type} [CommRing α] (ctx : Context α),
            (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
            intStkDen ctx hdr pool tmon tcoef bnPool 0 = 0) →
        Q (r, ()) mem'

/-- Contract for `crp_int_check_cert_unsat(cert, cwords, work, unit)`. -/
def intCheckCertUnsatSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q _ =>
    ∃ (hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut cs : List (BitVec 64))
      (R : Mem 64 → Prop),
      (IntWorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 bnPool bnA bnB bnOut ⋆
        array64 cert cs ⋆ R) mem ∧
      cs.length = cwords.toNat ∧ cs.length < 2 ^ 58 ∧
      hdr.getD 2 0#64 = 0#64 ∧
      IntStateWf unit.toNat hdr pool tmon tcoef bnPool ∧
      IntIdealSound hdr pool tmon tcoef bnPool ∧
      ∀ (r : BitVec 64)
        (hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA' bnB' bnOut' :
          List (BitVec 64)) (mem' : Mem 64),
        (IntWorkMem work unit.toNat hdr' pool' tmon' tcoef' tmpMon' tmpCoef' ix' ix2' bnPool' bnA'
          bnB' bnOut' ⋆ array64 cert cs ⋆ R) mem' →
        (r = 1#64 →
          ∀ {α : Type} [CommRing α] [IsCharP α 0] (ctx : Context α),
            (∀ h < (hdr.getD 3 0#64).toNat, intHypDen ctx hdr pool tmon tcoef bnPool h = 0) →
            False) →
        Q (r, ()) mem'

/-- Contract for `crp_int_check_words`. -/
def intCheckWordsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ mem Q _ =>
    ∃ (ps cs ws : List (BitVec 64)) (R : Mem 64 → Prop),
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws ⋆ R) mem ∧
      ps.length = pwords.toNat ∧ cs.length = cwords.toNat ∧ ws.length = wwords.toNat ∧
      ps.length < 2 ^ 58 ∧ cs.length < 2 ^ 58 ∧ ws.length < 2 ^ 58 ∧
      ∀ (r : BitVec 64) (ws' : List (BitVec 64)) (mem' : Mem 64),
        ws'.length = ws.length →
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) mem' →
        (r = 1#64 → IntProbValid ps) →
        Q (r, ()) mem'

/-- Byte-buffer `canon3BufAbi` contract for `crp_int_check`. -/
def intCheckSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨prob, plen, cert, clen, work, wlen, ⟨⟩⟩ mem Q _ =>
    ∃ (pb cb wb : List UInt8) (R : Mem 64 → Prop),
      (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb ⋆ R) mem ∧
      plen.toNat = pb.length ∧ clen.toNat = cb.length ∧ wlen.toNat = wb.length ∧
      pb.length < 2 ^ 60 ∧ cb.length < 2 ^ 60 ∧ wb.length < 2 ^ 60 ∧
      ∀ (r : BitVec 64) (wb' : List UInt8) (mem' : Mem 64),
        wb'.length = wb.length →
        (bytes prob pb ⋆ bytes cert cb ⋆ bytes work wb' ⋆ R) mem' →
        (r = 1#64 →
          ∃ ps : List (BitVec 64), bytes64 ps = pb ∧ IntProbValid ps) →
        Q (r, ()) mem'

end

end LeanQbe.T.Examples.GrindCheckers.CommRing
