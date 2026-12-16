/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0

/-!
# Canonical Verified `BigRat` & `QDelta` C0 Implementation (`Std/BigNum/Src/BigRat.lean`)

Exact rational (`BigRat`: canonical `(num, den)` with `den > 0` and `gcd(|num|, den) = 1`) and
infinitesimal simplex (`QDelta`: `a + b * δ` with lexicographic order) arithmetic in Extended C0
over `Std.BigNum.Src.BigInt` (`<= 4` args per function, acyclic, `0` syscalls, UBSan-clean C99):
- `BigRat` operations: `br_normalize`, `br_from_i64`, `br_from_i64_pair`, `br_add`, `br_sub`,
  `br_mul`, `br_div`, `br_cmp`, `br_floor`
- `QDelta` operations: `qd_add`, `qd_sub`, `qd_cmp`, `qd_mul_rat`, `qd_floor`
- Closed linked module `bigNumMod` (`10` `LcnfC0BigNum` primitives + `16` `bi_*` + `14` `br_*`/
  `qd_*` = `40` functions, `0` externs, `0` exits, acyclic).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.Src.BigRat

open LeanQbe.T
open LeanQbe.T.Std.BigNum.Src.BigInt

local syntax (name := brC0Cmd) "br_c0! " ident str : command

private meta def elabBrC0 : Lean.Elab.Command.CommandElab := fun stx => do
  let pfx : Lean.Ident := ⟨stx[1]⟩
  let src : Lean.TSyntax `str := ⟨stx[2]⟩
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

attribute [local command_elab brC0Cmd] elabBrC0

@[expose] public section

br_c0! brCore "
#include \"c0_std_bignum.h\"

extern u64 bi_is_neg(BiPool *pool, u64 a);
extern u64 bi_from_i64(BiPool *pool, i64 x);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_neg(BiPool *pool, u64 a);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);

u64 br_normalize(BiPool *pool, BigRat *out, u64 num, u64 den) {
  if (den == BI_ZERO) {
    return 0ULL;
  }
  if (num == BI_ZERO) {
    out->num = BI_ZERO;
    out->den = BI_ONE;
    return 1ULL;
  }
  if (bi_is_neg(pool, den) != 0ULL) {
    num = bi_neg(pool, num);
    if (num == BI_OOM) {
      return 0ULL;
    }
    den = bi_neg(pool, den);
    if (den == BI_OOM) {
      return 0ULL;
    }
  }
  if (den == BI_ONE) {
    out->num = num;
    out->den = BI_ONE;
    return 1ULL;
  }
  u64 g = bi_gcd(pool, num, den);
  if (g == BI_OOM) {
    return 0ULL;
  }
  if (g == BI_ONE) {
    out->num = num;
    out->den = den;
    return 1ULL;
  }
  u64 nq = bi_divmod(pool, num, g, (u64 *)0ULL);
  if (nq == BI_OOM) {
    return 0ULL;
  }
  u64 dq = bi_divmod(pool, den, g, (u64 *)0ULL);
  if (dq == BI_OOM) {
    return 0ULL;
  }
  out->num = nq;
  out->den = dq;
  return 1ULL;
}

u64 br_from_i64(BiPool *pool, BigRat *out, i64 x) {
  u64 h = bi_from_i64(pool, x);
  if (h == BI_OOM) {
    return 0ULL;
  }
  out->num = h;
  out->den = BI_ONE;
  return 1ULL;
}

u64 br_from_i64_pair(BiPool *pool, BigRat *out, i64 num, i64 den) {
  u64 hn = bi_from_i64(pool, num);
  if (hn == BI_OOM) {
    return 0ULL;
  }
  u64 hd = bi_from_i64(pool, den);
  if (hd == BI_OOM) {
    return 0ULL;
  }
  return br_normalize(pool, out, hn, hd);
}

u64 br_add(BiPool *pool, BigRat *out, BigRat *a, BigRat *b) {
  u64 an = a->num;
  u64 ad = a->den;
  u64 bn = b->num;
  u64 bd = b->den;
  if (ad == BI_ONE && bd == BI_ONE) {
    u64 s = bi_add(pool, an, bn);
    if (s == BI_OOM) {
      return 0ULL;
    }
    out->num = s;
    out->den = BI_ONE;
    return 1ULL;
  }
  u64 n1 = bi_mul(pool, an, bd);
  if (n1 == BI_OOM) {
    return 0ULL;
  }
  u64 n2 = bi_mul(pool, bn, ad);
  if (n2 == BI_OOM) {
    return 0ULL;
  }
  u64 rn = bi_add(pool, n1, n2);
  if (rn == BI_OOM) {
    return 0ULL;
  }
  u64 rd = bi_mul(pool, ad, bd);
  if (rd == BI_OOM) {
    return 0ULL;
  }
  return br_normalize(pool, out, rn, rd);
}

u64 br_sub(BiPool *pool, BigRat *out, BigRat *a, BigRat *b) {
  u64 an = a->num;
  u64 ad = a->den;
  u64 bn = b->num;
  u64 bd = b->den;
  if (ad == BI_ONE && bd == BI_ONE) {
    u64 d = bi_sub(pool, an, bn);
    if (d == BI_OOM) {
      return 0ULL;
    }
    out->num = d;
    out->den = BI_ONE;
    return 1ULL;
  }
  u64 n1 = bi_mul(pool, an, bd);
  if (n1 == BI_OOM) {
    return 0ULL;
  }
  u64 n2 = bi_mul(pool, bn, ad);
  if (n2 == BI_OOM) {
    return 0ULL;
  }
  u64 rn = bi_sub(pool, n1, n2);
  if (rn == BI_OOM) {
    return 0ULL;
  }
  u64 rd = bi_mul(pool, ad, bd);
  if (rd == BI_OOM) {
    return 0ULL;
  }
  return br_normalize(pool, out, rn, rd);
}

u64 br_mul(BiPool *pool, BigRat *out, BigRat *a, BigRat *b) {
  u64 an = a->num;
  u64 ad = a->den;
  u64 bn = b->num;
  u64 bd = b->den;
  if (an == BI_ZERO || bn == BI_ZERO) {
    out->num = BI_ZERO;
    out->den = BI_ONE;
    return 1ULL;
  }
  if (ad == BI_ONE && bd == BI_ONE) {
    u64 p = bi_mul(pool, an, bn);
    if (p == BI_OOM) {
      return 0ULL;
    }
    out->num = p;
    out->den = BI_ONE;
    return 1ULL;
  }
  u64 rn = bi_mul(pool, an, bn);
  if (rn == BI_OOM) {
    return 0ULL;
  }
  u64 rd = bi_mul(pool, ad, bd);
  if (rd == BI_OOM) {
    return 0ULL;
  }
  return br_normalize(pool, out, rn, rd);
}

u64 br_div(BiPool *pool, BigRat *out, BigRat *a, BigRat *b) {
  u64 an = a->num;
  u64 ad = a->den;
  u64 bn = b->num;
  u64 bd = b->den;
  if (bn == BI_ZERO) {
    return 0ULL;
  }
  if (an == BI_ZERO) {
    out->num = BI_ZERO;
    out->den = BI_ONE;
    return 1ULL;
  }
  u64 rn = bi_mul(pool, an, bd);
  if (rn == BI_OOM) {
    return 0ULL;
  }
  u64 rd = bi_mul(pool, ad, bn);
  if (rd == BI_OOM) {
    return 0ULL;
  }
  return br_normalize(pool, out, rn, rd);
}

i64 br_cmp(BiPool *pool, BigRat *a, BigRat *b) {
  u64 an = a->num;
  u64 ad = a->den;
  u64 bn = b->num;
  u64 bd = b->den;
  if (ad == bd) {
    return bi_cmp(pool, an, bn);
  }
  u64 lhs = bi_mul(pool, an, bd);
  if (lhs == BI_OOM) {
    return -2;
  }
  u64 rhs = bi_mul(pool, bn, ad);
  if (rhs == BI_OOM) {
    return -2;
  }
  return bi_cmp(pool, lhs, rhs);
}

u64 br_floor(BiPool *pool, BigRat *a) {
  u64 an = a->num;
  u64 ad = a->den;
  if (ad == BI_ONE) {
    return an;
  }
  return bi_divmod(pool, an, ad, (u64 *)0ULL);
}

u64 qd_add(BiPool *pool, QDelta *out, QDelta *a, QDelta *b) {
  if (br_add(pool, &out->rat, &a->rat, &b->rat) == 0ULL) {
    return 0ULL;
  }
  return br_add(pool, &out->inf, &a->inf, &b->inf);
}

u64 qd_sub(BiPool *pool, QDelta *out, QDelta *a, QDelta *b) {
  if (br_sub(pool, &out->rat, &a->rat, &b->rat) == 0ULL) {
    return 0ULL;
  }
  return br_sub(pool, &out->inf, &a->inf, &b->inf);
}

i64 qd_cmp(BiPool *pool, QDelta *a, QDelta *b) {
  i64 c = br_cmp(pool, &a->rat, &b->rat);
  if (c != 0) {
    return c;
  }
  return br_cmp(pool, &a->inf, &b->inf);
}

u64 qd_mul_rat(BiPool *pool, QDelta *out, QDelta *a, BigRat *k) {
  if (br_mul(pool, &out->rat, &a->rat, k) == 0ULL) {
    return 0ULL;
  }
  return br_mul(pool, &out->inf, &a->inf, k);
}

u64 qd_floor(BiPool *pool, QDelta *a) {
  u64 ad = a->rat.den;
  if (ad == BI_ONE) {
    if (bi_is_neg(pool, a->inf.num) != 0ULL) {
      return bi_sub(pool, a->rat.num, BI_ONE);
    }
    return a->rat.num;
  }
  return br_floor(pool, &a->rat);
}
"

/-! ## Closed Self-Contained `BigNum` Module (`bigNumMod`, `0` externs, `0` exits) -/

/-- Complete self-contained `BigInt` + `BigRat` + `QDelta` QBE module (`40` functions, `0` externs,
`0` exits, acyclic). -/
def bigNumMod : Module :=
  { fns := biLimbPrims ++ biCore_fns ++ brCore_fns, externs := [], exits := [] }

end

public theorem bigNumMod_checkAcyclic : bigNumMod.checkAcyclic = true := by decide

end LeanQbe.T.Std.BigNum.Src.BigRat
