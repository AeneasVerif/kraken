/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0
meta import LeanQbe.T.Examples.GrindCheckers.Field.Elab

/-!
# `GrindCheckers.Field.Program`: Verified C0 Direct Rational & PolyQ Equality Solver

Pure C0 implementation (`0` `malloc`, `0` stack arrays, `0` `__uint128_t`, `<= 6` args per fn,
acyclic call graph) reusing the 9 verified pure-limb `LcnfC0BigNum` primitives (`bn_trim`,
`bn_copy`, `bn_zero`, `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_sub`, `bn_mul`, `bn_divmod`).

Entry point `field_rat_eq_bytes(prob_ptr, prob_len, cert_ptr, cert_len, work_ptr, work_len)`:
* Mode 0 (`magic = 0x0000000154415246`): Direct RPN rational evaluator (`add`, `sub`, `mul`, `div`,
  `inv`, `neg`, `npow`, `zpow`, `nat_imm`, `nat_bn`, `int_imm`, `rat_bn`) checking `den != 0`,
  trying 64-bit fast path `frat_eval_i64` first and falling back automatically on overflow or
  multi-limb constants to arbitrary-precision `frat_eval_bn` (`48` limbs = `3,072` bits).
* Mode 1 (`magic = 0x0001000154415246`): `PolyQ` multivariate common-denominator checker
  `frat_polyq_check` verifying `den_L > 0`, `den_R > 0`, and `den_R * P_L - den_L * P_R = 0`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Field

open LeanQbe.T
open LeanQbe.T.LeanLCNF

@[expose] public section

field_c0! fieldLocal "
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern void bn_zero(u64 dst, u64 n);
extern i64 bn_cmp_fixed(u64 a, u64 b, u64 n);
extern i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern void bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q, u64 r);

u64 frat_u64_gcd(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 t = a % b;
    a = b;
    b = t;
  }
  return a;
}

u64 frat_i64_add(u64 stk_ptr, u64 sp) {
  u64 pA = stk_ptr + 24ULL * (sp - 2ULL);
  u64 pB = stk_ptr + 24ULL * (sp - 1ULL);
  u64 s1 = ((u64 *)pA)[0ULL];
  u64 n1 = ((u64 *)pA)[1ULL];
  u64 d1 = ((u64 *)pA)[2ULL];
  u64 s2 = ((u64 *)pB)[0ULL];
  u64 n2 = ((u64 *)pB)[1ULL];
  u64 d2 = ((u64 *)pB)[2ULL];
  u64 g = frat_u64_gcd(d1, d2);
  u64 d1p = d1 / g;
  u64 d2p = d2 / g;
  u64 p1 = 0ULL;
  u64 h1 = 0ULL;
  C0_TIE2(p1, h1, c0_umul128(n1, d2p));
  if (h1 != 0ULL) { return 2ULL; }
  u64 p2 = 0ULL;
  u64 h2 = 0ULL;
  C0_TIE2(p2, h2, c0_umul128(n2, d1p));
  if (h2 != 0ULL) { return 2ULL; }
  u64 rd = 0ULL;
  u64 hd = 0ULL;
  C0_TIE2(rd, hd, c0_umul128(d1p, d2));
  if (hd != 0ULL) { return 2ULL; }
  u64 rn = 0ULL;
  u64 rs = 0ULL;
  if (s1 == s2) {
    if (p1 > 0xffffffffffffffffULL - p2) { return 2ULL; }
    rn = p1 + p2;
    rs = s1;
  } else if (p1 >= p2) {
    rn = p1 - p2;
    rs = s1;
  } else {
    rn = p2 - p1;
    rs = s2;
  }
  if (rn == 0ULL) {
    ((u64 *)pA)[0ULL] = 0ULL;
    ((u64 *)pA)[1ULL] = 0ULL;
    ((u64 *)pA)[2ULL] = 1ULL;
    return 1ULL;
  }
  u64 gr = frat_u64_gcd(rn, rd);
  ((u64 *)pA)[0ULL] = rs;
  ((u64 *)pA)[1ULL] = rn / gr;
  ((u64 *)pA)[2ULL] = rd / gr;
  return 1ULL;
}

u64 frat_i64_mul(u64 stk_ptr, u64 sp) {
  u64 pA = stk_ptr + 24ULL * (sp - 2ULL);
  u64 pB = stk_ptr + 24ULL * (sp - 1ULL);
  u64 s1 = ((u64 *)pA)[0ULL];
  u64 n1 = ((u64 *)pA)[1ULL];
  u64 d1 = ((u64 *)pA)[2ULL];
  u64 s2 = ((u64 *)pB)[0ULL];
  u64 n2 = ((u64 *)pB)[1ULL];
  u64 d2 = ((u64 *)pB)[2ULL];
  if (n1 == 0ULL || n2 == 0ULL) {
    ((u64 *)pA)[0ULL] = 0ULL;
    ((u64 *)pA)[1ULL] = 0ULL;
    ((u64 *)pA)[2ULL] = 1ULL;
    return 1ULL;
  }
  u64 g1 = frat_u64_gcd(n1, d2);
  u64 g2 = frat_u64_gcd(n2, d1);
  u64 n1p = n1 / g1;
  u64 d2p = d2 / g1;
  u64 n2p = n2 / g2;
  u64 d1p = d1 / g2;
  u64 rn = 0ULL;
  u64 hn = 0ULL;
  C0_TIE2(rn, hn, c0_umul128(n1p, n2p));
  if (hn != 0ULL) { return 2ULL; }
  u64 rd = 0ULL;
  u64 hd = 0ULL;
  C0_TIE2(rd, hd, c0_umul128(d1p, d2p));
  if (hd != 0ULL) { return 2ULL; }
  ((u64 *)pA)[0ULL] = s1 ^ s2;
  ((u64 *)pA)[1ULL] = rn;
  ((u64 *)pA)[2ULL] = rd;
  return 1ULL;
}

u64 frat_i64_pow(u64 slot_ptr, u64 exp) {
  if (exp == 0ULL) {
    ((u64 *)slot_ptr)[0ULL] = 0ULL;
    ((u64 *)slot_ptr)[1ULL] = 1ULL;
    ((u64 *)slot_ptr)[2ULL] = 1ULL;
    return 1ULL;
  }
  u64 s = ((u64 *)slot_ptr)[0ULL];
  u64 bn = ((u64 *)slot_ptr)[1ULL];
  u64 bd = ((u64 *)slot_ptr)[2ULL];
  if (bn == 0ULL) {
    ((u64 *)slot_ptr)[0ULL] = 0ULL;
    ((u64 *)slot_ptr)[1ULL] = 0ULL;
    ((u64 *)slot_ptr)[2ULL] = 1ULL;
    return 1ULL;
  }
  u64 rs = ((exp & 1ULL) != 0ULL) ? s : 0ULL;
  u64 an = 1ULL;
  u64 ad = 1ULL;
  while (exp > 0ULL) {
    if ((exp & 1ULL) != 0ULL) {
      u64 tn = 0ULL;
      u64 h1 = 0ULL;
      C0_TIE2(tn, h1, c0_umul128(an, bn));
      if (h1 != 0ULL) { return 2ULL; }
      u64 td = 0ULL;
      u64 h2 = 0ULL;
      C0_TIE2(td, h2, c0_umul128(ad, bd));
      if (h2 != 0ULL) { return 2ULL; }
      an = tn;
      ad = td;
    }
    exp = exp >> 1;
    if (exp > 0ULL) {
      u64 sqn = 0ULL;
      u64 h3 = 0ULL;
      C0_TIE2(sqn, h3, c0_umul128(bn, bn));
      if (h3 != 0ULL) { return 2ULL; }
      u64 sqd = 0ULL;
      u64 h4 = 0ULL;
      C0_TIE2(sqd, h4, c0_umul128(bd, bd));
      if (h4 != 0ULL) { return 2ULL; }
      bn = sqn;
      bd = sqd;
    }
  }
  u64 g = frat_u64_gcd(an, ad);
  ((u64 *)slot_ptr)[0ULL] = rs;
  ((u64 *)slot_ptr)[1ULL] = an / g;
  ((u64 *)slot_ptr)[2ULL] = ad / g;
  return 1ULL;
}

u64 frat_i64_eval_expr(u64 words_ptr, u64 n_words, u64 n_ops, u64 stk_ptr, u64 max_stk) {
  u64 idx = 0ULL;
  u64 step = 0ULL;
  u64 sp = 0ULL;
  while (step < n_ops) {
    if (idx >= n_words) { return 0ULL; }
    u64 opw = ((u64 *)words_ptr)[idx];
    idx = idx + 1ULL;
    step = step + 1ULL;
    u64 tag = opw & 255ULL;
    if (tag == 8ULL) {
      if (sp >= max_stk) { return 2ULL; }
      u64 v = opw >> 8;
      u64 dst = stk_ptr + 24ULL * sp;
      ((u64 *)dst)[0ULL] = 0ULL;
      ((u64 *)dst)[1ULL] = v;
      ((u64 *)dst)[2ULL] = 1ULL;
      sp = sp + 1ULL;
    } else if (tag == 10ULL) {
      if (sp >= max_stk) { return 2ULL; }
      u64 is_neg = (opw >> 8) & 1ULL;
      u64 mag = opw >> 9;
      u64 dst = stk_ptr + 24ULL * sp;
      ((u64 *)dst)[0ULL] = (mag == 0ULL) ? 0ULL : is_neg;
      ((u64 *)dst)[1ULL] = mag;
      ((u64 *)dst)[2ULL] = 1ULL;
      sp = sp + 1ULL;
    } else if (tag == 9ULL) {
      if ((opw >> 24) != 0ULL) { return 0ULL; }
      u64 nl = (opw >> 8) & 65535ULL;
      if (nl > n_words - idx) { return 0ULL; }
      if (nl >= 2ULL) { return 2ULL; }
      if (sp >= max_stk) { return 2ULL; }
      u64 v = (nl == 0ULL) ? 0ULL : ((u64 *)words_ptr)[idx];
      idx = idx + nl;
      u64 dst = stk_ptr + 24ULL * sp;
      ((u64 *)dst)[0ULL] = 0ULL;
      ((u64 *)dst)[1ULL] = v;
      ((u64 *)dst)[2ULL] = 1ULL;
      sp = sp + 1ULL;
    } else if (tag == 11ULL) {
      if ((opw >> 48) != 0ULL) { return 0ULL; }
      u64 is_neg = (opw >> 8) & 1ULL;
      u64 nl = (opw >> 16) & 65535ULL;
      u64 dl = (opw >> 32) & 65535ULL;
      if (dl == 0ULL || nl + dl > n_words - idx) { return 0ULL; }
      if (nl >= 2ULL || dl >= 2ULL) { return 2ULL; }
      u64 d = ((u64 *)words_ptr)[idx + nl];
      if (d == 0ULL) { return 0ULL; }
      if (sp >= max_stk) { return 2ULL; }
      u64 v = (nl == 0ULL) ? 0ULL : ((u64 *)words_ptr)[idx];
      idx = idx + nl + dl;
      u64 dst = stk_ptr + 24ULL * sp;
      if (v == 0ULL) {
        ((u64 *)dst)[0ULL] = 0ULL;
        ((u64 *)dst)[1ULL] = 0ULL;
        ((u64 *)dst)[2ULL] = 1ULL;
      } else {
        u64 g = frat_u64_gcd(v, d);
        ((u64 *)dst)[0ULL] = is_neg;
        ((u64 *)dst)[1ULL] = v / g;
        ((u64 *)dst)[2ULL] = d / g;
      }
      sp = sp + 1ULL;
    } else if (tag == 5ULL) {
      if (sp == 0ULL) { return 0ULL; }
      u64 top = stk_ptr + 24ULL * (sp - 1ULL);
      if (((u64 *)top)[1ULL] != 0ULL) {
        ((u64 *)top)[0ULL] = 1ULL - ((u64 *)top)[0ULL];
      }
    } else if (tag == 4ULL) {
      if (sp == 0ULL) { return 0ULL; }
      u64 top = stk_ptr + 24ULL * (sp - 1ULL);
      u64 tn = ((u64 *)top)[1ULL];
      if (tn == 0ULL) { return 0ULL; }
      u64 td = ((u64 *)top)[2ULL];
      ((u64 *)top)[1ULL] = td;
      ((u64 *)top)[2ULL] = tn;
    } else if (tag == 0ULL || tag == 1ULL) {
      if (sp < 2ULL) { return 0ULL; }
      if (tag == 1ULL) {
        u64 top = stk_ptr + 24ULL * (sp - 1ULL);
        if (((u64 *)top)[1ULL] != 0ULL) {
          ((u64 *)top)[0ULL] = 1ULL - ((u64 *)top)[0ULL];
        }
      }
      u64 rc = frat_i64_add(stk_ptr, sp);
      if (rc != 1ULL) { return rc; }
      sp = sp - 1ULL;
    } else if (tag == 2ULL || tag == 3ULL) {
      if (sp < 2ULL) { return 0ULL; }
      if (tag == 3ULL) {
        u64 top = stk_ptr + 24ULL * (sp - 1ULL);
        u64 tn = ((u64 *)top)[1ULL];
        if (tn == 0ULL) { return 0ULL; }
        u64 td = ((u64 *)top)[2ULL];
        ((u64 *)top)[1ULL] = td;
        ((u64 *)top)[2ULL] = tn;
      }
      u64 rc = frat_i64_mul(stk_ptr, sp);
      if (rc != 1ULL) { return rc; }
      sp = sp - 1ULL;
    } else if (tag == 6ULL || tag == 7ULL) {
      if (sp == 0ULL || idx >= n_words) { return 0ULL; }
      u64 ew = ((u64 *)words_ptr)[idx];
      idx = idx + 1ULL;
      u64 top = stk_ptr + 24ULL * (sp - 1ULL);
      if (tag == 7ULL && ((ew >> 63) != 0ULL)) {
        u64 tn = ((u64 *)top)[1ULL];
        if (tn == 0ULL) { return 0ULL; }
        u64 td = ((u64 *)top)[2ULL];
        ((u64 *)top)[1ULL] = td;
        ((u64 *)top)[2ULL] = tn;
        ew = 0ULL - ew;
      }
      u64 rc = frat_i64_pow(top, ew);
      if (rc != 1ULL) { return rc; }
    } else {
      return 0ULL;
    }
  }
  if (idx != n_words || sp != 1ULL) { return 0ULL; }
  return 1ULL;
}

u64 frat_eval_i64(u64 prob_ptr, u64 total_words, u64 work_ptr, u64 work_words) {
  if (work_words < 387ULL) { return 2ULL; }
  u64 max_stk = (work_words - 3ULL) / 3ULL;
  if (max_stk > 256ULL) { max_stk = 256ULL; }
  u64 lhs_ops = ((u64 *)prob_ptr)[1ULL];
  u64 lhs_words = ((u64 *)prob_ptr)[2ULL];
  u64 rhs_ops = ((u64 *)prob_ptr)[3ULL];
  u64 lhs_ptr = prob_ptr + 32ULL;
  u64 rhs_words = total_words - 4ULL - lhs_words;
  u64 rhs_ptr = prob_ptr + 8ULL * (4ULL + lhs_words);
  u64 stk_ptr = work_ptr + 24ULL;
  u64 r1 = frat_i64_eval_expr(lhs_ptr, lhs_words, lhs_ops, stk_ptr, max_stk);
  if (r1 != 1ULL) { return r1; }
  u64 ls = ((u64 *)stk_ptr)[0ULL];
  u64 ln = ((u64 *)stk_ptr)[1ULL];
  u64 ld = ((u64 *)stk_ptr)[2ULL];
  ((u64 *)work_ptr)[0ULL] = ls;
  ((u64 *)work_ptr)[1ULL] = ln;
  ((u64 *)work_ptr)[2ULL] = ld;
  u64 r2 = frat_i64_eval_expr(rhs_ptr, rhs_words, rhs_ops, stk_ptr, max_stk);
  if (r2 != 1ULL) { return r2; }
  u64 rs = ((u64 *)stk_ptr)[0ULL];
  u64 rn = ((u64 *)stk_ptr)[1ULL];
  u64 rd = ((u64 *)stk_ptr)[2ULL];
  u64 ls0 = ((u64 *)work_ptr)[0ULL];
  u64 ln0 = ((u64 *)work_ptr)[1ULL];
  u64 ld0 = ((u64 *)work_ptr)[2ULL];
  if (ln0 == 0ULL && rn == 0ULL) { return 1ULL; }
  if (ln0 == 0ULL || rn == 0ULL || ls0 != rs) { return 0ULL; }
  u64 lo1 = 0ULL;
  u64 hi1 = 0ULL;
  C0_TIE2(lo1, hi1, c0_umul128(ln0, rd));
  u64 lo2 = 0ULL;
  u64 hi2 = 0ULL;
  C0_TIE2(lo2, hi2, c0_umul128(rn, ld0));
  return (lo1 == lo2 && hi1 == hi2) ? 1ULL : 0ULL;
}

u64 frat_bn_gcd(u64 a, u64 na, u64 b, u64 nb, u64 scr_base) {
  u64 tmpA = scr_base + 8ULL * 400ULL;
  u64 tmpB = scr_base + 8ULL * 500ULL;
  u64 tmpQ = scr_base + 8ULL * 600ULL;
  u64 tmpR = scr_base + 8ULL * 700ULL;
  u64 out = scr_base + 8ULL * 800ULL;
  na = bn_trim(a, na);
  nb = bn_trim(b, nb);
  if (na == 0ULL) {
    bn_copy(out, b, nb);
    return nb;
  }
  if (nb == 0ULL) {
    bn_copy(out, a, na);
    return na;
  }
  if (na == 1ULL && nb == 1ULL) {
    u64 g = frat_u64_gcd(((u64 *)a)[0ULL], ((u64 *)b)[0ULL]);
    ((u64 *)out)[0ULL] = g;
    return 1ULL;
  }
  bn_copy(tmpA, a, na);
  bn_copy(tmpB, b, nb);
  while (nb > 0ULL) {
    if (na == 1ULL && nb == 1ULL) {
      u64 g = frat_u64_gcd(((u64 *)tmpA)[0ULL], ((u64 *)tmpB)[0ULL]);
      ((u64 *)out)[0ULL] = g;
      return 1ULL;
    }
    bn_divmod(tmpA, na, tmpB, nb, tmpQ, tmpR);
    u64 nr = bn_trim(tmpR, nb);
    bn_copy(tmpA, tmpB, nb);
    na = nb;
    if (nr == 0ULL) {
      break;
    }
    bn_copy(tmpB, tmpR, nr);
    nb = nr;
  }
  bn_copy(out, tmpA, na);
  return na;
}

u64 frat_bn_reduce_and_store(u64 rs, u64 ln, u64 ld, u64 dst_slot, u64 work_ptr) {
  u64 scr_base = work_ptr + 8ULL * 99ULL;
  u64 scr_p1 = scr_base;
  u64 scr_p2 = scr_base + 8ULL * 100ULL;
  u64 scr_t1 = scr_base + 8ULL * 200ULL;
  u64 scr_t2 = scr_base + 8ULL * 300ULL;
  u64 scr_r = scr_base + 8ULL * 700ULL;
  u64 scr_g = scr_base + 8ULL * 800ULL;
  ln = bn_trim(scr_t2, ln);
  ld = bn_trim(scr_t1, ld);
  if (ld == 0ULL) { return 0ULL; }
  if (ln == 0ULL) {
    ((u64 *)dst_slot)[0ULL] = 0ULL;
    ((u64 *)dst_slot)[1ULL] = 0ULL;
    ((u64 *)dst_slot)[2ULL] = 1ULL;
    ((u64 *)dst_slot)[51ULL] = 1ULL;
    return 1ULL;
  }
  u64 lg = frat_bn_gcd(scr_t2, ln, scr_t1, ld, scr_base);
  if (lg == 1ULL && ((u64 *)scr_g)[0ULL] == 1ULL) {
    if (ln > 48ULL || ld > 48ULL) { return 0ULL; }
    ((u64 *)dst_slot)[0ULL] = rs;
    ((u64 *)dst_slot)[1ULL] = ln;
    ((u64 *)dst_slot)[2ULL] = ld;
    bn_copy(dst_slot + 24ULL, scr_t2, ln);
    bn_copy(dst_slot + 408ULL, scr_t1, ld);
    return 1ULL;
  }
  bn_divmod(scr_t2, ln, scr_g, lg, scr_p1, scr_r);
  u64 rn = bn_trim(scr_p1, ln);
  bn_divmod(scr_t1, ld, scr_g, lg, scr_p2, scr_r);
  u64 rd = bn_trim(scr_p2, ld);
  if (rn > 48ULL || rd > 48ULL || rd == 0ULL) { return 0ULL; }
  ((u64 *)dst_slot)[0ULL] = (rn == 0ULL) ? 0ULL : rs;
  ((u64 *)dst_slot)[1ULL] = rn;
  ((u64 *)dst_slot)[2ULL] = rd;
  if (rn > 0ULL) { bn_copy(dst_slot + 24ULL, scr_p1, rn); }
  bn_copy(dst_slot + 408ULL, scr_p2, rd);
  return 1ULL;
}

u64 frat_bn_add(u64 stk_ptr, u64 sp, u64 work_ptr) {
  u64 slotA = stk_ptr + 8ULL * (99ULL * (sp - 2ULL));
  u64 slotB = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
  u64 s1 = ((u64 *)slotA)[0ULL];
  u64 n1 = ((u64 *)slotA)[1ULL];
  u64 d1 = ((u64 *)slotA)[2ULL];
  u64 s2 = ((u64 *)slotB)[0ULL];
  u64 n2 = ((u64 *)slotB)[1ULL];
  u64 d2 = ((u64 *)slotB)[2ULL];
  u64 scr_base = work_ptr + 8ULL * 99ULL;
  u64 scr_p1 = scr_base;
  u64 scr_p2 = scr_base + 8ULL * 100ULL;
  u64 scr_t1 = scr_base + 8ULL * 200ULL;
  u64 scr_t2 = scr_base + 8ULL * 300ULL;
  u64 l1 = bn_mul(slotA + 24ULL, n1, slotB + 408ULL, d2, scr_p1);
  u64 l2 = bn_mul(slotB + 24ULL, n2, slotA + 408ULL, d1, scr_p2);
  u64 ld = bn_mul(slotA + 408ULL, d1, slotB + 408ULL, d2, scr_t1);
  u64 ln = 0ULL;
  u64 rs = 0ULL;
  if (s1 == s2) {
    ln = bn_add(scr_p1, l1, scr_p2, l2, scr_t2);
    rs = s1;
  } else if (bn_cmp(scr_p1, l1, scr_p2, l2) >= 0) {
    ln = bn_sub(scr_p1, l1, scr_p2, l2, scr_t2);
    rs = s1;
  } else {
    ln = bn_sub(scr_p2, l2, scr_p1, l1, scr_t2);
    rs = s2;
  }
  return frat_bn_reduce_and_store(rs, ln, ld, slotA, work_ptr);
}

u64 frat_bn_mul(u64 stk_ptr, u64 sp, u64 work_ptr) {
  u64 slotA = stk_ptr + 8ULL * (99ULL * (sp - 2ULL));
  u64 slotB = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
  u64 s1 = ((u64 *)slotA)[0ULL];
  u64 n1 = ((u64 *)slotA)[1ULL];
  u64 d1 = ((u64 *)slotA)[2ULL];
  u64 s2 = ((u64 *)slotB)[0ULL];
  u64 n2 = ((u64 *)slotB)[1ULL];
  u64 d2 = ((u64 *)slotB)[2ULL];
  u64 scr_base = work_ptr + 8ULL * 99ULL;
  u64 scr_t1 = scr_base + 8ULL * 200ULL;
  u64 scr_t2 = scr_base + 8ULL * 300ULL;
  if (n1 == 0ULL || n2 == 0ULL) {
    ((u64 *)slotA)[0ULL] = 0ULL;
    ((u64 *)slotA)[1ULL] = 0ULL;
    ((u64 *)slotA)[2ULL] = 1ULL;
    ((u64 *)slotA)[51ULL] = 1ULL;
    return 1ULL;
  }
  u64 ln = bn_mul(slotA + 24ULL, n1, slotB + 24ULL, n2, scr_t2);
  u64 ld = bn_mul(slotA + 408ULL, d1, slotB + 408ULL, d2, scr_t1);
  return frat_bn_reduce_and_store(s1 ^ s2, ln, ld, slotA, work_ptr);
}

u64 frat_bn_pow(u64 slot_ptr, u64 exp, u64 work_ptr) {
  if (exp == 0ULL) {
    ((u64 *)slot_ptr)[0ULL] = 0ULL;
    ((u64 *)slot_ptr)[1ULL] = 1ULL;
    ((u64 *)slot_ptr)[2ULL] = 1ULL;
    ((u64 *)slot_ptr)[3ULL] = 1ULL;
    ((u64 *)slot_ptr)[51ULL] = 1ULL;
    return 1ULL;
  }
  u64 s = ((u64 *)slot_ptr)[0ULL];
  u64 bn = ((u64 *)slot_ptr)[1ULL];
  u64 bd = ((u64 *)slot_ptr)[2ULL];
  if (bn == 0ULL) {
    ((u64 *)slot_ptr)[0ULL] = 0ULL;
    ((u64 *)slot_ptr)[1ULL] = 0ULL;
    ((u64 *)slot_ptr)[2ULL] = 1ULL;
    ((u64 *)slot_ptr)[51ULL] = 1ULL;
    return 1ULL;
  }
  u64 scr_base = work_ptr + 8ULL * 99ULL;
  u64 scr_p1 = scr_base;
  u64 scr_p2 = scr_base + 8ULL * 100ULL;
  u64 scr_t1 = scr_base + 8ULL * 200ULL;
  u64 scr_t2 = scr_base + 8ULL * 300ULL;
  u64 scr_q = scr_base + 8ULL * 600ULL;
  u64 scr_r = scr_base + 8ULL * 700ULL;
  u64 rs = ((exp & 1ULL) != 0ULL) ? s : 0ULL;
  bn_copy(scr_p1, slot_ptr + 24ULL, bn);
  bn_copy(scr_p2, slot_ptr + 408ULL, bd);
  ((u64 *)scr_t2)[0ULL] = 1ULL;
  u64 an = 1ULL;
  ((u64 *)scr_t1)[0ULL] = 1ULL;
  u64 ad = 1ULL;
  while (exp > 0ULL) {
    if ((exp & 1ULL) != 0ULL) {
      bn_copy(scr_r, scr_t2, an);
      u64 pn = bn_mul(scr_r, an, scr_p1, bn, scr_q);
      if (pn > 48ULL) { return 0ULL; }
      bn_copy(scr_t2, scr_q, pn);
      an = pn;
      bn_copy(scr_r, scr_t1, ad);
      u64 pd = bn_mul(scr_r, ad, scr_p2, bd, scr_q);
      if (pd > 48ULL) { return 0ULL; }
      bn_copy(scr_t1, scr_q, pd);
      ad = pd;
    }
    exp = exp >> 1;
    if (exp > 0ULL) {
      bn_copy(scr_r, scr_p1, bn);
      u64 sqn = bn_mul(scr_p1, bn, scr_r, bn, scr_q);
      if (sqn > 48ULL) { return 0ULL; }
      bn_copy(scr_p1, scr_q, sqn);
      bn = sqn;
      bn_copy(scr_r, scr_p2, bd);
      u64 sqd = bn_mul(scr_p2, bd, scr_r, bd, scr_q);
      if (sqd > 48ULL) { return 0ULL; }
      bn_copy(scr_p2, scr_q, sqd);
      bd = sqd;
    }
  }
  return frat_bn_reduce_and_store(rs, an, ad, slot_ptr, work_ptr);
}

void frat_bn_swap_num_den(u64 slot_ptr, u64 tmp_ptr) {
  u64 nlen = ((u64 *)slot_ptr)[1ULL];
  u64 dlen = ((u64 *)slot_ptr)[2ULL];
  bn_copy(tmp_ptr, slot_ptr + 24ULL, nlen);
  bn_copy(slot_ptr + 24ULL, slot_ptr + 408ULL, dlen);
  bn_copy(slot_ptr + 408ULL, tmp_ptr, nlen);
  ((u64 *)slot_ptr)[1ULL] = dlen;
  ((u64 *)slot_ptr)[2ULL] = nlen;
}

u64 frat_bn_eval_expr(u64 words_ptr, u64 n_words, u64 n_ops, u64 stk_ptr, u64 work_ptr) {
  u64 scr_base = work_ptr + 8ULL * 99ULL;
  u64 scr_t1 = scr_base + 8ULL * 200ULL;
  u64 scr_t2 = scr_base + 8ULL * 300ULL;
  u64 idx = 0ULL;
  u64 step = 0ULL;
  u64 sp = 0ULL;
  while (step < n_ops) {
    if (idx >= n_words) { return 0ULL; }
    u64 opw = ((u64 *)words_ptr)[idx];
    idx = idx + 1ULL;
    step = step + 1ULL;
    u64 tag = opw & 255ULL;
    if (tag == 8ULL) {
      if (sp >= 64ULL) { return 0ULL; }
      u64 v = opw >> 8;
      u64 dst = stk_ptr + 8ULL * (99ULL * sp);
      ((u64 *)dst)[0ULL] = 0ULL;
      ((u64 *)dst)[1ULL] = (v == 0ULL) ? 0ULL : 1ULL;
      ((u64 *)dst)[2ULL] = 1ULL;
      if (v != 0ULL) { ((u64 *)dst)[3ULL] = v; }
      ((u64 *)dst)[51ULL] = 1ULL;
      sp = sp + 1ULL;
    } else if (tag == 10ULL) {
      if (sp >= 64ULL) { return 0ULL; }
      u64 is_neg = (opw >> 8) & 1ULL;
      u64 mag = opw >> 9;
      u64 dst = stk_ptr + 8ULL * (99ULL * sp);
      ((u64 *)dst)[0ULL] = (mag == 0ULL) ? 0ULL : is_neg;
      ((u64 *)dst)[1ULL] = (mag == 0ULL) ? 0ULL : 1ULL;
      ((u64 *)dst)[2ULL] = 1ULL;
      if (mag != 0ULL) { ((u64 *)dst)[3ULL] = mag; }
      ((u64 *)dst)[51ULL] = 1ULL;
      sp = sp + 1ULL;
    } else if (tag == 9ULL) {
      if ((opw >> 24) != 0ULL || sp >= 64ULL) { return 0ULL; }
      u64 nl = (opw >> 8) & 65535ULL;
      if (nl > n_words - idx || nl > 48ULL) { return 0ULL; }
      u64 dst = stk_ptr + 8ULL * (99ULL * sp);
      if (nl > 0ULL) { bn_copy(dst + 24ULL, words_ptr + 8ULL * idx, nl); }
      u64 tn = bn_trim(dst + 24ULL, nl);
      ((u64 *)dst)[0ULL] = 0ULL;
      ((u64 *)dst)[1ULL] = tn;
      ((u64 *)dst)[2ULL] = 1ULL;
      ((u64 *)dst)[51ULL] = 1ULL;
      idx = idx + nl;
      sp = sp + 1ULL;
    } else if (tag == 11ULL) {
      if ((opw >> 48) != 0ULL || sp >= 64ULL) { return 0ULL; }
      u64 is_neg = (opw >> 8) & 1ULL;
      u64 nl = (opw >> 16) & 65535ULL;
      u64 dl = (opw >> 32) & 65535ULL;
      if (dl == 0ULL || nl + dl > n_words - idx || nl > 48ULL || dl > 48ULL) { return 0ULL; }
      if (nl > 0ULL) { bn_copy(scr_t2, words_ptr + 8ULL * idx, nl); }
      bn_copy(scr_t1, words_ptr + 8ULL * (idx + nl), dl);
      idx = idx + nl + dl;
      u64 dst = stk_ptr + 8ULL * (99ULL * sp);
      if (frat_bn_reduce_and_store(is_neg, nl, dl, dst, work_ptr) == 0ULL) { return 0ULL; }
      sp = sp + 1ULL;
    } else if (tag == 5ULL) {
      if (sp == 0ULL) { return 0ULL; }
      u64 top = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
      if (((u64 *)top)[1ULL] != 0ULL) {
        ((u64 *)top)[0ULL] = 1ULL - ((u64 *)top)[0ULL];
      }
    } else if (tag == 4ULL) {
      if (sp == 0ULL) { return 0ULL; }
      u64 top = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
      if (((u64 *)top)[1ULL] == 0ULL) { return 0ULL; }
      frat_bn_swap_num_den(top, scr_t2);
    } else if (tag == 0ULL || tag == 1ULL) {
      if (sp < 2ULL) { return 0ULL; }
      if (tag == 1ULL) {
        u64 top = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
        if (((u64 *)top)[1ULL] != 0ULL) {
          ((u64 *)top)[0ULL] = 1ULL - ((u64 *)top)[0ULL];
        }
      }
      if (frat_bn_add(stk_ptr, sp, work_ptr) == 0ULL) { return 0ULL; }
      sp = sp - 1ULL;
    } else if (tag == 2ULL || tag == 3ULL) {
      if (sp < 2ULL) { return 0ULL; }
      if (tag == 3ULL) {
        u64 top = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
        if (((u64 *)top)[1ULL] == 0ULL) { return 0ULL; }
        frat_bn_swap_num_den(top, scr_t2);
      }
      if (frat_bn_mul(stk_ptr, sp, work_ptr) == 0ULL) { return 0ULL; }
      sp = sp - 1ULL;
    } else if (tag == 6ULL || tag == 7ULL) {
      if (sp == 0ULL || idx >= n_words) { return 0ULL; }
      u64 ew = ((u64 *)words_ptr)[idx];
      idx = idx + 1ULL;
      u64 top = stk_ptr + 8ULL * (99ULL * (sp - 1ULL));
      if (tag == 7ULL && ((ew >> 63) != 0ULL)) {
        if (((u64 *)top)[1ULL] == 0ULL) { return 0ULL; }
        frat_bn_swap_num_den(top, scr_t2);
        ew = 0ULL - ew;
      }
      if (frat_bn_pow(top, ew, work_ptr) == 0ULL) { return 0ULL; }
    } else {
      return 0ULL;
    }
  }
  if (idx != n_words || sp != 1ULL) { return 0ULL; }
  return 1ULL;
}

u64 frat_eval_bn(u64 prob_ptr, u64 total_words, u64 work_ptr, u64 work_words) {
  if (work_words < 7335ULL) { return 0ULL; }
  u64 lhs_ops = ((u64 *)prob_ptr)[1ULL];
  u64 lhs_words = ((u64 *)prob_ptr)[2ULL];
  u64 rhs_ops = ((u64 *)prob_ptr)[3ULL];
  u64 lhs_ptr = prob_ptr + 32ULL;
  u64 rhs_words = total_words - 4ULL - lhs_words;
  u64 rhs_ptr = prob_ptr + 8ULL * (4ULL + lhs_words);
  u64 stk_ptr = work_ptr + 8ULL * 999ULL;
  if (frat_bn_eval_expr(lhs_ptr, lhs_words, lhs_ops, stk_ptr, work_ptr) == 0ULL) {
    return 0ULL;
  }
  bn_copy(work_ptr, stk_ptr, 99ULL);
  if (frat_bn_eval_expr(rhs_ptr, rhs_words, rhs_ops, stk_ptr, work_ptr) == 0ULL) {
    return 0ULL;
  }
  u64 ln = ((u64 *)work_ptr)[1ULL];
  u64 rn = ((u64 *)stk_ptr)[1ULL];
  if (ln == 0ULL && rn == 0ULL) { return 1ULL; }
  u64 ls = ((u64 *)work_ptr)[0ULL];
  u64 rs = ((u64 *)stk_ptr)[0ULL];
  if (ln == 0ULL || rn == 0ULL || ls != rs) { return 0ULL; }
  u64 ld = ((u64 *)work_ptr)[2ULL];
  u64 rd = ((u64 *)stk_ptr)[2ULL];
  u64 scr_p1 = work_ptr + 8ULL * 99ULL;
  u64 scr_p2 = work_ptr + 8ULL * 199ULL;
  u64 lp1 = bn_mul(work_ptr + 24ULL, ln, stk_ptr + 408ULL, rd, scr_p1);
  u64 lp2 = bn_mul(stk_ptr + 24ULL, rn, work_ptr + 408ULL, ld, scr_p2);
  return (bn_cmp(scr_p1, lp1, scr_p2, lp2) == 0) ? 1ULL : 0ULL;
}

void frat_pq_swap4(u64 base_ptr, u64 i, u64 j) {
  u64 p = base_ptr + 32ULL * i;
  u64 q = base_ptr + 32ULL * j;
  u64 k = 0ULL;
  while (k < 4ULL) {
    u64 tmp = ((u64 *)p)[k];
    ((u64 *)p)[k] = ((u64 *)q)[k];
    ((u64 *)q)[k] = tmp;
    k = k + 1ULL;
  }
}

u64 frat_pq_add_slot(u64 acc_ptr, u64 term_ptr) {
  u64 s1 = ((u64 *)acc_ptr)[1ULL];
  u64 lo1 = ((u64 *)acc_ptr)[2ULL];
  u64 hi1 = ((u64 *)acc_ptr)[3ULL];
  u64 s2 = ((u64 *)term_ptr)[1ULL];
  u64 lo2 = ((u64 *)term_ptr)[2ULL];
  u64 hi2 = ((u64 *)term_ptr)[3ULL];
  if (s1 == s2) {
    u64 lo = 0ULL;
    bool c1 = false;
    C0_TIE2(lo, c1, c0_addc64(lo1, lo2, false));
    u64 hi = 0ULL;
    bool c2 = false;
    C0_TIE2(hi, c2, c0_addc64(hi1, hi2, c1));
    if (c2) { return 0ULL; }
    ((u64 *)acc_ptr)[1ULL] = (lo == 0ULL && hi == 0ULL) ? 0ULL : s1;
    ((u64 *)acc_ptr)[2ULL] = lo;
    ((u64 *)acc_ptr)[3ULL] = hi;
    return 1ULL;
  }
  bool ge12 = (hi1 > hi2) || (hi1 == hi2 && lo1 >= lo2);
  u64 vlo = 0ULL;
  u64 vhi = 0ULL;
  bool br = false;
  if (ge12) {
    C0_TIE2(vlo, br, c0_subb64(lo1, lo2, false));
    C0_TIE2(vhi, br, c0_subb64(hi1, hi2, br));
    ((u64 *)acc_ptr)[1ULL] = (vlo == 0ULL && vhi == 0ULL) ? 0ULL : s1;
  } else {
    C0_TIE2(vlo, br, c0_subb64(lo2, lo1, false));
    C0_TIE2(vhi, br, c0_subb64(hi2, hi1, br));
    ((u64 *)acc_ptr)[1ULL] = (vlo == 0ULL && vhi == 0ULL) ? 0ULL : s2;
  }
  ((u64 *)acc_ptr)[2ULL] = vlo;
  ((u64 *)acc_ptr)[3ULL] = vhi;
  return 1ULL;
}

u64 frat_polyq_check(u64 prob_ptr, u64 total_words, u64 work_ptr, u64 work_words) {
  u64 nL = ((u64 *)prob_ptr)[1ULL];
  u64 dL = ((u64 *)prob_ptr)[2ULL];
  u64 dR = ((u64 *)prob_ptr)[3ULL];
  if (dL == 0ULL || dR == 0ULL) { return 0ULL; }
  u64 rem_w = total_words - 4ULL;
  if ((rem_w & 1ULL) != 0ULL) { return 0ULL; }
  u64 tot_recs = rem_w / 2ULL;
  if (nL > tot_recs) { return 0ULL; }
  if (tot_recs == 0ULL) { return 1ULL; }
  if (tot_recs > work_words / 4ULL) { return 0ULL; }
  u64 recs_ptr = prob_ptr + 32ULL;
  u64 i = 0ULL;
  while (i < nL) {
    u64 r = recs_ptr + 16ULL * i;
    u64 mon = ((u64 *)r)[0ULL];
    i64 cw = ((i64 *)r)[1ULL];
    u64 mag = (cw < 0) ? (0ULL - (u64)cw) : (u64)cw;
    u64 s = (mag == 0ULL) ? 0ULL : ((cw < 0) ? 1ULL : 0ULL);
    u64 lo = 0ULL;
    u64 hi = 0ULL;
    C0_TIE2(lo, hi, c0_umul128(mag, dR));
    u64 w = work_ptr + 32ULL * i;
    ((u64 *)w)[0ULL] = mon;
    ((u64 *)w)[1ULL] = (lo == 0ULL && hi == 0ULL) ? 0ULL : s;
    ((u64 *)w)[2ULL] = lo;
    ((u64 *)w)[3ULL] = hi;
    i = i + 1ULL;
  }
  while (i < tot_recs) {
    u64 r = recs_ptr + 16ULL * i;
    u64 mon = ((u64 *)r)[0ULL];
    i64 cw = ((i64 *)r)[1ULL];
    u64 mag = (cw < 0) ? (0ULL - (u64)cw) : (u64)cw;
    u64 s = (mag == 0ULL) ? 0ULL : ((cw < 0) ? 0ULL : 1ULL);
    u64 lo = 0ULL;
    u64 hi = 0ULL;
    C0_TIE2(lo, hi, c0_umul128(mag, dL));
    u64 w = work_ptr + 32ULL * i;
    ((u64 *)w)[0ULL] = mon;
    ((u64 *)w)[1ULL] = (lo == 0ULL && hi == 0ULL) ? 0ULL : s;
    ((u64 *)w)[2ULL] = lo;
    ((u64 *)w)[3ULL] = hi;
    i = i + 1ULL;
  }
  u64 gap = tot_recs >> 1;
  while (gap > 0ULL) {
    u64 k = gap;
    while (k < tot_recs) {
      u64 j = k;
      while (j >= gap) {
        u64 p1 = j - gap;
        u64 m1 = ((u64 *)work_ptr)[4ULL * p1];
        u64 m2 = ((u64 *)work_ptr)[4ULL * j];
        if (m1 <= m2) { break; }
        frat_pq_swap4(work_ptr, p1, j);
        j = p1;
      }
      k = k + 1ULL;
    }
    gap = gap >> 1;
  }
  u64 idx = 1ULL;
  while (idx < tot_recs) {
    u64 cur_mon = ((u64 *)work_ptr)[0ULL];
    u64 cur = work_ptr + 32ULL * idx;
    u64 m = ((u64 *)cur)[0ULL];
    if (m == cur_mon) {
      if (frat_pq_add_slot(work_ptr, cur) == 0ULL) { return 0ULL; }
    } else {
      if (((u64 *)work_ptr)[2ULL] != 0ULL || ((u64 *)work_ptr)[3ULL] != 0ULL) {
        return 0ULL;
      }
      ((u64 *)work_ptr)[0ULL] = m;
      ((u64 *)work_ptr)[1ULL] = ((u64 *)cur)[1ULL];
      ((u64 *)work_ptr)[2ULL] = ((u64 *)cur)[2ULL];
      ((u64 *)work_ptr)[3ULL] = ((u64 *)cur)[3ULL];
    }
    idx = idx + 1ULL;
  }
  if (((u64 *)work_ptr)[2ULL] != 0ULL || ((u64 *)work_ptr)[3ULL] != 0ULL) {
    return 0ULL;
  }
  return 1ULL;
}

u64 field_rat_eq_bytes(
    u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len, u64 work_ptr, u64 work_len) {
  (void)cert_ptr;
  (void)cert_len;
  if (prob_len < 32ULL || (prob_len & 7ULL) != 0ULL) { return 0ULL; }
  u64 total_words = prob_len >> 3;
  u64 work_words = work_len >> 3;
  u64 magic = ((u64 *)prob_ptr)[0ULL];
  if (magic == 0x0001000154415246ULL) {
    return frat_polyq_check(prob_ptr, total_words, work_ptr, work_words);
  }
  if (magic != 0x0000000154415246ULL) { return 0ULL; }
  u64 lhs_ops = ((u64 *)prob_ptr)[1ULL];
  u64 lhs_words = ((u64 *)prob_ptr)[2ULL];
  u64 rhs_ops = ((u64 *)prob_ptr)[3ULL];
  if (lhs_ops == 0ULL || rhs_ops == 0ULL || lhs_words == 0ULL) { return 0ULL; }
  if (total_words < 6ULL || lhs_words > total_words - 5ULL) { return 0ULL; }
  u64 rc = frat_eval_i64(prob_ptr, total_words, work_ptr, work_words);
  if (rc != 2ULL) { return rc; }
  return frat_eval_bn(prob_ptr, total_words, work_ptr, work_words);
}
"

/-- Pure-limb `BigNum` dependencies reused directly from `LeanQbe.T.LeanLCNF`. -/
def fieldBnFns : List Fn :=
  [ ⟨"bn_trim", [i64, i64], [i64], bn_trim_body⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bn_copy_body⟩
  , ⟨"bn_zero", [i64, i64], [], bn_zero_body⟩
  , ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bn_cmp_fixed_body⟩
  , ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bn_cmp_body⟩
  , ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bn_add_body⟩
  , ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bn_sub_body⟩
  , ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bn_mul_body⟩
  , ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bn_divmod_body⟩ ]

/-- Full linked QBE IR module (`9` pure BigNum fns + `18` field fns = `27` fns, `0` externs). -/
def fieldFns : List Fn := fieldBnFns ++ fieldLocal_fns

def fieldModule : LeanQbe.T.Module :=
  { fns := fieldFns, externs := [], exits := [] }

theorem fieldModule_fns_wf : ∀ f ∈ fieldModule.fns, f.Wf := by
  intro f hf
  simp only [fieldModule, fieldFns, fieldBnFns, fieldLocal_fns, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact bn_trim_wf
  · exact bn_copy_wf
  · exact bn_zero_wf
  · exact bn_cmp_fixed_wf
  · exact bn_cmp_wf
  · exact bn_add_wf
  · exact bn_sub_wf
  · exact bn_mul_wf
  · exact bn_divmod_wf
  · exact frat_u64_gcd_wf
  · exact frat_i64_add_wf
  · exact frat_i64_mul_wf
  · exact frat_i64_pow_wf
  · exact frat_i64_eval_expr_wf
  · exact frat_eval_i64_wf
  · exact frat_bn_gcd_wf
  · exact frat_bn_reduce_and_store_wf
  · exact frat_bn_add_wf
  · exact frat_bn_mul_wf
  · exact frat_bn_pow_wf
  · exact frat_bn_swap_num_den_wf
  · exact frat_bn_eval_expr_wf
  · exact frat_eval_bn_wf
  · exact frat_pq_swap4_wf
  · exact frat_pq_add_slot_wf
  · exact frat_polyq_check_wf
  · exact field_rat_eq_bytes_wf

theorem fieldModule_checkAcyclic : fieldModule.checkAcyclic = true := by
  t_kernel_rfl

end

end LeanQbe.T.Examples.GrindCheckers.Field
