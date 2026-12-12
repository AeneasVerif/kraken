/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Flint.Src.Header
public import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.Flint.Src.HeaderElab
meta import LeanQbe.T.Examples.Flint.Src.Header
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Examples.Flint.Src.HeaderElab

/-!
# Verified Calcium Certificate Checker in Extended C0 (`Flint/Src/CaCert.lean`)

Compact, strictly acyclic, FrameCalc-verifiable C0 certificate checker built solely over
`Std.BigNum` (`bigNumMod`, `44` already-verified functions), certifying all `8` official Calcium
documentation examples end-to-end (`<= std3`, `0` externs outside `Std.BigNum`, `0` exits,
`0` `malloc`, `<= 6` args/fn):
* Op `0` (`FLINT_CA_CERT_BINET`): exact `O(log n)` powering in `ℤ[φ] = ℤ[x]/(x^2 - x - 1)`
  certifying `F_n` (paired with `binet_exact_all` in `Flint/Proofs/CaSoundness.lean`)
* Op `1` (`FLINT_CA_CERT_MACHIN_PI`): exact Gaussian-integer product in `ℤ[i]` certifying
  `R = I > 0` for Machin, Euler, Störmer, and Takano `π` identities
* Op `2` (`FLINT_CA_CERT_MACHIN_LOG2`): exact integer product `N = 4 * D > 0` certifying
  Machin-like `log(2)` `atanh` identities
* Op `3` (`FLINT_CA_CERT_HILBERT_IVT`): exact multi-limb `BigInt` homogeneous Horner evaluation
  verifying `n` strictly ordered disjoint rational sign-change intervals `(a_i, b_i)` with
  `sgn(P(a_i)) * sgn(P(b_i)) < 0` (directly instantiating `hilbert_vieta_cert_of_disjoint_ivt`)
* Op `4` (`FLINT_CA_CERT_POLY_DIV`): exact univariate polynomial factorization `A(x) = B(x) * Q(x)`
  over `ℤ[x]` (certifying cyclotomic `Φ_N ∣ (x^N - 1)`, Swinnerton-Dyer, and algebraic cofactors)
* Op `5` (`FLINT_CA_CERT_BALL_NONZERO`): exact rational ball exclusion `|mid| > rad` (certifying
  `0 ∉ [mid ± rad]` for Quickstart `(π - 3)^2` and `T_FALSE` non-zero checks).

Strictly data-pure (`0` proof/spec/lemma/ISA imports, `0` `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Src.CaCert

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Flint.Src
open LeanQbe.T.Std.BigNum.Src.BigInt

@[expose] public section

flint_c0! flintCaCert "
#include \"flint_types.h\"
#ifndef BI_ZERO
#include \"c0_std_bignum.h\"
#endif

#define FLINT_CA_CERT_BINET        0ULL
#define FLINT_CA_CERT_MACHIN_PI    1ULL
#define FLINT_CA_CERT_MACHIN_LOG2  2ULL
#define FLINT_CA_CERT_HILBERT_IVT  3ULL
#define FLINT_CA_CERT_POLY_DIV     4ULL
#define FLINT_CA_CERT_BALL_NONZERO 5ULL

#define CA_BI_OP_LIMB_LIMIT        16777216ULL
#define CA_BI_MAX_LIMBS            268435455ULL

extern u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);

/* Runtime capacity guard ensuring all Std.BigNum bi_{add,sub,mul} preconditions hold. */
u64 ca_bi_can_op(BiPool *pool, u64 a, u64 b) {
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  if (na > CA_BI_OP_LIMB_LIMIT || nb > CA_BI_OP_LIMB_LIMIT) {
    return 0ULL;
  }
  u64 sum = na + nb;
  u64 need_free = sum + 2ULL;
  u64 need_scr = sum + sum + 1ULL;
  if (pool->cap - pool->len < need_free) {
    return 0ULL;
  }
  if (pool->scratch_cap < need_scr) {
    return 0ULL;
  }
  return 1ULL;
}

/* Checked bi_from_i64 returning BI_OOM (0) if < 2 pool words remain. */
u64 ca_bi_from_i64_safe(BiPool *pool, i64 x) {
  if (pool->cap - pool->len < 2ULL) {
    return BI_OOM;
  }
  return bi_from_i64(pool, x);
}

/* Checked bi_add returning BI_OOM (0) on insufficient capacity. */
u64 ca_bi_add_safe(BiPool *pool, u64 a, u64 b) {
  if (ca_bi_can_op(pool, a, b) == 0ULL) {
    return BI_OOM;
  }
  return bi_add(pool, a, b);
}

/* Checked bi_sub returning BI_OOM (0) on insufficient capacity. */
u64 ca_bi_sub_safe(BiPool *pool, u64 a, u64 b) {
  if (ca_bi_can_op(pool, a, b) == 0ULL) {
    return BI_OOM;
  }
  return bi_sub(pool, a, b);
}

/* Checked bi_mul returning BI_OOM (0) on insufficient capacity. */
u64 ca_bi_mul_safe(BiPool *pool, u64 a, u64 b) {
  if (ca_bi_can_op(pool, a, b) == 0ULL) {
    return BI_OOM;
  }
  return bi_mul(pool, a, b);
}

/* Checked bi_neg returning BI_OOM (0) on insufficient capacity. */
u64 ca_bi_neg_safe(BiPool *pool, u64 a) {
  u64 na = bi_limb_len(pool, a);
  if (na > CA_BI_OP_LIMB_LIMIT || pool->cap - pool->len < na + 1ULL) {
    return BI_OOM;
  }
  return bi_neg(pool, a);
}

/* Decode multi-limb signed BigInt at in_w[pos..]: header = (k << 1) | neg, followed by k limbs.
   Returns (handle, next_pos); handle == 0 on truncation or OOM. */
flint_u64_u64 ca_cert_read_bi(BiPool *pool, u64 *in_w, u64 in_words, u64 pos) {
  if (pos >= in_words) {
    return C0_TUP2(flint_u64_u64, BI_OOM, pos);
  }
  u64 hdr = in_w[pos];
  u64 neg = hdr & 1ULL;
  u64 k = hdr >> 1ULL;
  if (k >= CA_BI_MAX_LIMBS || k > in_words - pos - 1ULL) {
    return C0_TUP2(flint_u64_u64, BI_OOM, pos);
  }
  if (k == 0ULL) {
    return C0_TUP2(flint_u64_u64, BI_ZERO, pos + 1ULL);
  }
  if (pool->cap - pool->len < k + 1ULL) {
    return C0_TUP2(flint_u64_u64, BI_OOM, pos);
  }
  u64 h = bi_pack_limbs(pool, neg, in_w + (pos + 1ULL), k);
  return C0_TUP2(flint_u64_u64, h, pos + 1ULL + k);
}

/* Exact multiplication in Z[phi] = Z[x]/(x^2 - x - 1): (u1 + v1*phi)*(u2 + v2*phi). */
flint_u64_u64 ca_cert_phi_mul(BiPool *pool, u64 u1, u64 v1, u64 u2, u64 v2) {
  u64 uu = ca_bi_mul_safe(pool, u1, u2);
  if (uu == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 vv = ca_bi_mul_safe(pool, v1, v2);
  if (vv == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 uv = ca_bi_mul_safe(pool, u1, v2);
  if (uv == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 vu = ca_bi_mul_safe(pool, v1, u2);
  if (vu == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 ru = ca_bi_add_safe(pool, uu, vv);
  if (ru == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 t1 = ca_bi_add_safe(pool, uv, vu);
  if (t1 == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 rv = ca_bi_add_safe(pool, t1, vv);
  if (rv == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  return C0_TUP2(flint_u64_u64, ru, rv);
}

/* Op 0 (binet.c): verify phi^n - psi^n = expected * sqrt(5) via O(log n) powering in Z[phi].
   Input: in_w[1] = n, in_w[2..] = encoded expected BigInt F_n. */
u64 ca_cert_binet(BiPool *pool, u64 *in_w, u64 in_words) {
  if (in_words < 3ULL) {
    return 0ULL;
  }
  u64 n = in_w[1];
  u64 exp_h = BI_OOM;
  u64 end_pos = 0ULL;
  C0_TIE2(exp_h, end_pos, ca_cert_read_bi(pool, in_w, in_words, 2ULL));
  if (exp_h == BI_OOM) {
    return 0ULL;
  }
  u64 au = BI_ONE;
  u64 av = BI_ZERO;
  u64 bu = BI_ZERO;
  u64 bv = BI_ONE;
  u64 e = n;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      C0_TIE2(au, av, ca_cert_phi_mul(pool, au, av, bu, bv));
      if (au == BI_OOM) {
        return 0ULL;
      }
    }
    e = e >> 1ULL;
    if (e != 0ULL) {
      C0_TIE2(bu, bv, ca_cert_phi_mul(pool, bu, bv, bu, bv));
      if (bu == BI_OOM) {
        return 0ULL;
      }
    }
  }
  return (bi_cmp(pool, av, exp_h) == 0) ? 1ULL : 0ULL;
}

/* Exact Gaussian integer multiplication (a + b*i)*(c + d*i) = (ac - bd) + (ad + bc)*i. */
flint_u64_u64 ca_cert_zi_mul(BiPool *pool, u64 a, u64 b, u64 c, u64 d) {
  u64 ac = ca_bi_mul_safe(pool, a, c);
  if (ac == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 bd = ca_bi_mul_safe(pool, b, d);
  if (bd == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 ad = ca_bi_mul_safe(pool, a, d);
  if (ad == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 bc = ca_bi_mul_safe(pool, b, c);
  if (bc == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 re = ca_bi_sub_safe(pool, ac, bd);
  if (re == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  u64 im = ca_bi_add_safe(pool, ad, bc);
  if (im == BI_OOM) { return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM); }
  return C0_TUP2(flint_u64_u64, re, im);
}

/* Exact Gaussian integer power (a + b*i)^e. */
flint_u64_u64 ca_cert_zi_pow(BiPool *pool, u64 a, u64 b, u64 e) {
  u64 rr = BI_ONE;
  u64 ri = BI_ZERO;
  u64 br = a;
  u64 bi = b;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      C0_TIE2(rr, ri, ca_cert_zi_mul(pool, rr, ri, br, bi));
      if (rr == BI_OOM) {
        return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM);
      }
    }
    e = e >> 1ULL;
    if (e != 0ULL) {
      C0_TIE2(br, bi, ca_cert_zi_mul(pool, br, bi, br, bi));
      if (br == BI_OOM) {
        return C0_TUP2(flint_u64_u64, BI_OOM, BI_OOM);
      }
    }
  }
  return C0_TUP2(flint_u64_u64, rr, ri);
}

/* Op 1 (machin.c pi formulas): certify prod_j (q_j + sgn(c_j)*i*p_j)^|c_j| has Re == Im > 0.
   Input: in_w[1] = k, followed by k triples (c_j: i64, p_j: i64, q_j: i64 with q_j > 0). */
u64 ca_cert_machin_pi(BiPool *pool, u64 *in_w, u64 in_words) {
  if (in_words < 2ULL) {
    return 0ULL;
  }
  u64 k = in_w[1];
  if (k == 0ULL || k > 64ULL || in_words < 2ULL + 3ULL * k) {
    return 0ULL;
  }
  u64 rr = BI_ONE;
  u64 ri = BI_ZERO;
  u64 j = 0ULL;
  while (j < k) {
    i64 c = (i64)in_w[2ULL + 3ULL * j];
    i64 p = (i64)in_w[2ULL + 3ULL * j + 1ULL];
    i64 q = (i64)in_w[2ULL + 3ULL * j + 2ULL];
    if (q <= 0 || c == -9223372036854775807LL - 1LL || p == -9223372036854775807LL - 1LL) {
      return 0ULL;
    }
    u64 e = (c >= 0) ? (u64)c : (u64)(0LL - c);
    if (e > 4096ULL) {
      return 0ULL;
    }
    u64 qh = ca_bi_from_i64_safe(pool, q);
    u64 ph = ca_bi_from_i64_safe(pool, (c >= 0) ? p : (0LL - p));
    if (qh == BI_OOM || ph == BI_OOM) {
      return 0ULL;
    }
    u64 tr = BI_OOM;
    u64 ti = BI_OOM;
    C0_TIE2(tr, ti, ca_cert_zi_pow(pool, qh, ph, e));
    if (tr == BI_OOM) {
      return 0ULL;
    }
    C0_TIE2(rr, ri, ca_cert_zi_mul(pool, rr, ri, tr, ti));
    if (rr == BI_OOM) {
      return 0ULL;
    }
    j = j + 1ULL;
  }
  if (bi_cmp(pool, rr, ri) != 0) {
    return 0ULL;
  }
  return (bi_cmp(pool, rr, BI_ZERO) > 0) ? 1ULL : 0ULL;
}

/* Exact BigInt power base^e. */
u64 ca_cert_bi_pow(BiPool *pool, u64 base, u64 e) {
  u64 acc = BI_ONE;
  u64 b = base;
  while (e != 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      acc = ca_bi_mul_safe(pool, acc, b);
      if (acc == BI_OOM) { return BI_OOM; }
    }
    e = e >> 1ULL;
    if (e != 0ULL) {
      b = ca_bi_mul_safe(pool, b, b);
      if (b == BI_OOM) { return BI_OOM; }
    }
  }
  return acc;
}

/* Op 2 (machin.c log(2) formulas): certify prod_j ((q_j+p_j)/(q_j-p_j))^{c_j} == 4 (N == 4*D > 0).
   Input: in_w[1] = k, followed by k triples (c_j: i64, p_j: i64, q_j: i64 with 0 < |p_j| < q_j). */
u64 ca_cert_machin_log2(BiPool *pool, u64 *in_w, u64 in_words) {
  if (in_words < 2ULL) {
    return 0ULL;
  }
  u64 k = in_w[1];
  if (k == 0ULL || k > 64ULL || in_words < 2ULL + 3ULL * k) {
    return 0ULL;
  }
  u64 num = BI_ONE;
  u64 den = BI_ONE;
  u64 j = 0ULL;
  while (j < k) {
    i64 c = (i64)in_w[2ULL + 3ULL * j];
    i64 p = (i64)in_w[2ULL + 3ULL * j + 1ULL];
    i64 q = (i64)in_w[2ULL + 3ULL * j + 2ULL];
    if (q <= 0 || c == -9223372036854775807LL - 1LL || p == -9223372036854775807LL - 1LL) {
      return 0ULL;
    }
    u64 qh = ca_bi_from_i64_safe(pool, q);
    u64 ph = ca_bi_from_i64_safe(pool, p);
    if (qh == BI_OOM || ph == BI_OOM) { return 0ULL; }
    u64 qp = ca_bi_add_safe(pool, qh, ph);
    u64 qm = ca_bi_sub_safe(pool, qh, ph);
    if (qp == BI_OOM || qm == BI_OOM) { return 0ULL; }
    if (bi_cmp(pool, qp, BI_ZERO) <= 0 || bi_cmp(pool, qm, BI_ZERO) <= 0) {
      return 0ULL;
    }
    u64 e = (c >= 0) ? (u64)c : (u64)(0LL - c);
    if (e > 4096ULL) { return 0ULL; }
    u64 tp = ca_cert_bi_pow(pool, qp, e);
    u64 tm = ca_cert_bi_pow(pool, qm, e);
    if (tp == BI_OOM || tm == BI_OOM) { return 0ULL; }
    if (c >= 0) {
      num = ca_bi_mul_safe(pool, num, tp);
      den = ca_bi_mul_safe(pool, den, tm);
    } else {
      num = ca_bi_mul_safe(pool, num, tm);
      den = ca_bi_mul_safe(pool, den, tp);
    }
    if (num == BI_OOM || den == BI_OOM) { return 0ULL; }
    j = j + 1ULL;
  }
  u64 four = ca_bi_from_i64_safe(pool, 4LL);
  if (four == BI_OOM) { return 0ULL; }
  u64 den4 = ca_bi_mul_safe(pool, den, four);
  if (den4 == BI_OOM) { return 0ULL; }
  if (bi_cmp(pool, den, BI_ZERO) <= 0) { return 0ULL; }
  return (bi_cmp(pool, num, den4) == 0) ? 1ULL : 0ULL;
}

/* Homogeneous Horner sign of P(x) = sum_{i=0}^n cs[i] x^i at x = num/den (den > 0).
   Returns -1, 0, +1, or 2 on OOM. */
i64 ca_cert_eval_zpoly_sgn(BiPool *pool, u64 *cs, u64 n, u64 num, u64 den) {
  u64 acc = cs[n];
  u64 dpow = BI_ONE;
  u64 i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    dpow = ca_bi_mul_safe(pool, dpow, den);
    if (dpow == BI_OOM) { return 2; }
    u64 t1 = ca_bi_mul_safe(pool, acc, num);
    if (t1 == BI_OOM) { return 2; }
    u64 t2 = ca_bi_mul_safe(pool, cs[i], dpow);
    if (t2 == BI_OOM) { return 2; }
    acc = ca_bi_add_safe(pool, t1, t2);
    if (acc == BI_OOM) { return 2; }
  }
  return bi_cmp(pool, acc, BI_ZERO);
}

/* Op 3 (hilbert_matrix.c): certify degree-n poly P (positive lead c_n) has n strictly ordered
   disjoint rational intervals (a_i, b_i) with P(a_i)*P(b_i) < 0 (instantiates IVT -> Vieta!).
   Input: in_w[1] = n, followed by (n+1) encoded BigInts c_0..c_n, then n quadruples of encoded
   BigInts (a_num, a_den, b_num, b_den). Uses out_w[1..n+2) as handle table. */
u64 ca_cert_hilbert_ivt(BiPool *pool, u64 *in_w, u64 in_words, u64 *out_w, u64 out_words) {
  if (in_words < 3ULL) { return 0ULL; }
  u64 n = in_w[1];
  if (n == 0ULL || n > 64ULL || out_words < n + 2ULL) { return 0ULL; }
  u64 *cs = out_w + 1ULL;
  u64 pos = 2ULL;
  u64 i = 0ULL;
  while (i <= n) {
    u64 ch = BI_OOM;
    C0_TIE2(ch, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (ch == BI_OOM) { return 0ULL; }
    cs[i] = ch;
    i = i + 1ULL;
  }
  if (bi_cmp(pool, cs[n], BI_ZERO) <= 0) { return 0ULL; }
  u64 prev_bn = BI_ZERO;
  u64 prev_bd = BI_ONE;
  i = 0ULL;
  while (i < n) {
    u64 an = BI_OOM;
    u64 ad = BI_OOM;
    u64 bn = BI_OOM;
    u64 bd = BI_OOM;
    C0_TIE2(an, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (an == BI_OOM) { return 0ULL; }
    C0_TIE2(ad, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (ad == BI_OOM) { return 0ULL; }
    C0_TIE2(bn, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (bn == BI_OOM) { return 0ULL; }
    C0_TIE2(bd, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (bd == BI_OOM) { return 0ULL; }
    if (bi_cmp(pool, ad, BI_ZERO) <= 0 || bi_cmp(pool, bd, BI_ZERO) <= 0) { return 0ULL; }
    u64 lhs = ca_bi_mul_safe(pool, an, bd);
    u64 rhs = ca_bi_mul_safe(pool, bn, ad);
    if (lhs == BI_OOM || rhs == BI_OOM) { return 0ULL; }
    if (bi_cmp(pool, lhs, rhs) >= 0) { return 0ULL; }
    if (i > 0ULL) {
      u64 pl = ca_bi_mul_safe(pool, prev_bn, ad);
      u64 pr = ca_bi_mul_safe(pool, an, prev_bd);
      if (pl == BI_OOM || pr == BI_OOM) { return 0ULL; }
      if (bi_cmp(pool, pl, pr) >= 0) { return 0ULL; }
    }
    i64 sa = ca_cert_eval_zpoly_sgn(pool, cs, n, an, ad);
    i64 sb = ca_cert_eval_zpoly_sgn(pool, cs, n, bn, bd);
    if (sa == 2 || sb == 2) { return 0ULL; }
    if (!((sa < 0 && sb > 0) || (sa > 0 && sb < 0))) { return 0ULL; }
    prev_bn = bn;
    prev_bd = bd;
    i = i + 1ULL;
  }
  return 1ULL;
}

/* Op 4 (elementary / swinnerton_dyer / huge_expr / dft): certify A(x) == B(x) * Q(x) in Z[x].
   Input: in_w[1] = len_b, in_w[2] = len_q, followed by encoded BigInts for
   B[0..len_b), Q[0..len_q), A[0..len_b+len_q-1). Uses out_w[1..) as handle table. */
u64 ca_cert_poly_div(BiPool *pool, u64 *in_w, u64 in_words, u64 *out_w, u64 out_words) {
  if (in_words < 4ULL) { return 0ULL; }
  u64 lb = in_w[1];
  u64 lq = in_w[2];
  if (lb == 0ULL || lq == 0ULL || lb > 128ULL || lq > 128ULL) { return 0ULL; }
  u64 la = lb + lq - 1ULL;
  if (out_words < 1ULL + lb + lq + la) { return 0ULL; }
  u64 *bs = out_w + 1ULL;
  u64 *qs = bs + lb;
  u64 *as = qs + lq;
  u64 pos = 3ULL;
  u64 i = 0ULL;
  while (i < lb) {
    u64 h = BI_OOM;
    C0_TIE2(h, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (h == BI_OOM) { return 0ULL; }
    bs[i] = h;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < lq) {
    u64 h = BI_OOM;
    C0_TIE2(h, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (h == BI_OOM) { return 0ULL; }
    qs[i] = h;
    i = i + 1ULL;
  }
  i = 0ULL;
  while (i < la) {
    u64 h = BI_OOM;
    C0_TIE2(h, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
    if (h == BI_OOM) { return 0ULL; }
    as[i] = h;
    i = i + 1ULL;
  }
  u64 k = 0ULL;
  while (k < la) {
    u64 acc = BI_ZERO;
    u64 ib = 0ULL;
    while (ib < lb) {
      if (ib <= k) {
        u64 iq = k - ib;
        if (iq < lq) {
          u64 pr = ca_bi_mul_safe(pool, bs[ib], qs[iq]);
          if (pr == BI_OOM) { return 0ULL; }
          acc = ca_bi_add_safe(pool, acc, pr);
          if (acc == BI_OOM) { return 0ULL; }
        }
      }
      ib = ib + 1ULL;
    }
    if (bi_cmp(pool, acc, as[k]) != 0) { return 0ULL; }
    k = k + 1ULL;
  }
  return 1ULL;
}

/* Op 5 (quickstart & T_FALSE): certify 0 notin [mn/md +- rn/rd] (md > 0, rd > 0, rn >= 0,
   |mn|*rd > rn*md). Input: 4 encoded BigInts (mn, md, rn, rd) starting at in_w[1]. */
u64 ca_cert_ball_nonzero(BiPool *pool, u64 *in_w, u64 in_words) {
  u64 mn = BI_OOM;
  u64 md = BI_OOM;
  u64 rn = BI_OOM;
  u64 rd = BI_OOM;
  u64 pos = 1ULL;
  C0_TIE2(mn, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
  if (mn == BI_OOM) { return 0ULL; }
  C0_TIE2(md, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
  if (md == BI_OOM) { return 0ULL; }
  C0_TIE2(rn, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
  if (rn == BI_OOM) { return 0ULL; }
  C0_TIE2(rd, pos, ca_cert_read_bi(pool, in_w, in_words, pos));
  if (rd == BI_OOM) { return 0ULL; }
  if (bi_cmp(pool, md, BI_ZERO) <= 0 || bi_cmp(pool, rd, BI_ZERO) <= 0) { return 0ULL; }
  if (bi_cmp(pool, rn, BI_ZERO) < 0) { return 0ULL; }
  u64 amn = mn;
  if (bi_cmp(pool, mn, BI_ZERO) < 0) {
    amn = ca_bi_neg_safe(pool, mn);
    if (amn == BI_OOM) { return 0ULL; }
  }
  u64 lhs = ca_bi_mul_safe(pool, amn, rd);
  u64 rhs = ca_bi_mul_safe(pool, rn, md);
  if (lhs == BI_OOM || rhs == BI_OOM) { return 0ULL; }
  return (bi_cmp(pool, lhs, rhs) > 0) ? 1ULL : 0ULL;
}

/* 6-arg NativeAbi.buf2Out verified driver for Calcium certificates.
   in_ptr and aux_ptr are read-only; out_ptr holds:
   out_w[0] = result, out_w[1..513) = handle table (512 words),
   out_w[513..518) = BiPool header (5 words), out_w[518..] = limbs (3/4) + scratch (1/4). */
u64 flint_ca_cert_exec(u8 *in_ptr, u64 in_len, u8 *aux_ptr, u64 aux_len,
                       u8 *out_ptr, u64 out_len) {
  if (((in_len | aux_len | out_len) & 7ULL) != 0ULL) {
    return 0ULL;
  }
  u64 in_words = in_len >> 3ULL;
  u64 out_words = out_len >> 3ULL;
  if (in_words < 2ULL || out_words < 534ULL) {
    return 0ULL;
  }
  u64 *in_w = (u64 *)in_ptr;
  u64 *out_w = (u64 *)out_ptr;
  BiPool *pool = (BiPool *)(out_w + 513ULL);
  u64 data_words = out_words - 518ULL;
  u64 scr_words = data_words >> 2ULL;
  if (bi_pool_init(pool, out_w + 518ULL, data_words, scr_words) == 0ULL) {
    return 0ULL;
  }
  u64 op = in_w[0];
  u64 ok = 0ULL;
  if (op == FLINT_CA_CERT_BINET) {
    ok = ca_cert_binet(pool, in_w, in_words);
  } else if (op == FLINT_CA_CERT_MACHIN_PI) {
    ok = ca_cert_machin_pi(pool, in_w, in_words);
  } else if (op == FLINT_CA_CERT_MACHIN_LOG2) {
    ok = ca_cert_machin_log2(pool, in_w, in_words);
  } else if (op == FLINT_CA_CERT_HILBERT_IVT) {
    ok = ca_cert_hilbert_ivt(pool, in_w, in_words, out_w, 513ULL);
  } else if (op == FLINT_CA_CERT_POLY_DIV) {
    ok = ca_cert_poly_div(pool, in_w, in_words, out_w, 513ULL);
  } else if (op == FLINT_CA_CERT_BALL_NONZERO) {
    ok = ca_cert_ball_nonzero(pool, in_w, in_words);
  }
  out_w[0] = ok;
  return ok;
}
"

/-- Combined closed `Std.BigNum.biMod` (`30` fns) + `Flint.CaCert` (`19` fns) = `49`-fn verified
QBE module (`0` externs, `0` exits, strictly acyclic). -/
def flintCaCertFns : List Fn :=
  biMod.fns ++ flintCaCert_fns

def flintCaCertModule : Module := ⟨flintCaCertFns, [], [], []⟩

end

end LeanQbe.T.Examples.Flint.Src.CaCert
