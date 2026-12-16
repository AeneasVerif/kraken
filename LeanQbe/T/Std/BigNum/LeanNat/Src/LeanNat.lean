/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Std.BigNum.Src.BigInt
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0

/-!
# Canonical Verified Unsigned `LeanNat` C0 Implementation (`Std/BigNum/LeanNat/Src/LeanNat.lean`)

Extended C0 arbitrary-precision unsigned `LeanNat` layered over `Std.BigNum.Src.BigInt`'s
`BiPool` (`<= 4` args per function, acyclic, `0` exits, `0` syscalls, UBSan-clean C99,
no `stackalloc`):
- Non-negative `BigInt` handles (`n < 2^62` inline `(n << 1) | 1`, `n >= 2^62` promoted in
  `BiPool` with header `nlimbs << 1`).
- Exact Lean `Nat` arithmetic, comparisons, exponentiation, bitwise ops, shifts, contiguous
  LE limb import/export (`LeanMPZ` zero-copy interop), and length-sentineled `NatBytes`
  (`encodeBytes` / `byteLen` / `decodeBytes`) wire codecs:
  `ln_from_u64`, `ln_to_u64_sat`, `ln_beq`, `ln_ble`, `ln_add`, `ln_sub`, `ln_mul`, `ln_div`,
  `ln_mod`, `ln_gcd`, `ln_pow_u64`, `ln_pow`, `ln_bitwise`, `ln_land`, `ln_lor`, `ln_lxor`,
  `ln_shift_left`, `ln_shift_right`, `ln_from_le_limbs`, `ln_to_le_limbs`,
  `ln_encode_sized_bytes`, `ln_sized_bytes_len`, `ln_decode_sized_bytes`.
- Closed linked module `leanNatMod` (`13` limb primitives + `16` `bi_*` + `23` `ln_*` = `52`
  functions, `0` externs, `0` exits, acyclic).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.LeanNat.Src

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Std.BigNum.Src.BigInt

local syntax (name := lnC0Cmd) "ln_c0! " ident str : command

private meta def elabLnC0 : Lean.Elab.Command.CommandElab := fun stx => do
  let pfx : Lean.Ident := ⟨stx[1]⟩
  let src : Lean.TSyntax `str := ⟨stx[2]⟩
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

attribute [local command_elab lnC0Cmd] elabLnC0

@[expose] public section

ln_c0! lnCore "
#include \"c0_std_bignum.h\"

#define LN_SIZED_MAX_LEN 134217728ULL
#define LN_SIZED_INVALID 0xFFFFFFFFFFFFFFFFULL

extern u64 bn_bitwise(u64 op, u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_shl(u64 a, u64 na, u64 ws, u64 bs, u64 out);
extern u64 bn_shr(u64 a, u64 na, u64 ws, u64 bs, u64 out);
extern void bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q, u64 r);

extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst);
extern u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag);
extern u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n);
extern i64 bi_cmp(BiPool *pool, u64 a, u64 b);
extern u64 bi_add(BiPool *pool, u64 a, u64 b);
extern u64 bi_sub(BiPool *pool, u64 a, u64 b);
extern u64 bi_mul(BiPool *pool, u64 a, u64 b);
extern u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out);
extern u64 bi_gcd(BiPool *pool, u64 a, u64 b);

u64 ln_from_u64(BiPool *pool, u64 x) {
  return bi_from_mag1(pool, 0ULL, x);
}

u64 ln_to_u64_sat(BiPool *pool, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    return a >> 1ULL;
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  u64 *limbs = (u64 *)pool->limbs;
  u64 n = limbs[idx] >> 1ULL;
  if (n == 1ULL) {
    return limbs[idx + 1ULL];
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

u64 ln_beq(BiPool *pool, u64 a, u64 b) {
  return (bi_cmp(pool, a, b) == 0) ? 1ULL : 0ULL;
}

u64 ln_ble(BiPool *pool, u64 a, u64 b) {
  return (bi_cmp(pool, a, b) <= 0) ? 1ULL : 0ULL;
}

u64 ln_add(BiPool *pool, u64 a, u64 b) {
  return bi_add(pool, a, b);
}

u64 ln_sub(BiPool *pool, u64 a, u64 b) {
  if (bi_cmp(pool, a, b) <= 0) {
    return BI_ZERO;
  }
  return bi_sub(pool, a, b);
}

u64 ln_mul(BiPool *pool, u64 a, u64 b) {
  return bi_mul(pool, a, b);
}

u64 ln_div(BiPool *pool, u64 a, u64 b) {
  if (b == BI_ZERO) {
    return BI_ZERO;
  }
  return bi_divmod(pool, a, b, (u64 *)0ULL);
}

u64 ln_mod(BiPool *pool, u64 a, u64 b) {
  if (b == BI_ZERO) {
    return a;
  }
  if (a == BI_ZERO) {
    return BI_ZERO;
  }
  if (((a & b) & 1ULL) != 0ULL) {
    return bi_from_mag1(pool, 0ULL, (a >> 1ULL) % (b >> 1ULL));
  }
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  if (na > BI_MAX_LIMBS || nb > BI_MAX_LIMBS) {
    return BI_OOM;
  }
  u64 need = 2ULL * na + 2ULL * nb;
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *b_buf = scr + na;
  u64 *q_buf = b_buf + nb;
  u64 *r_buf = q_buf + na;
  (void)bi_unpack_mag(pool, a, scr);
  (void)bi_unpack_mag(pool, b, b_buf);
  bn_divmod((u64)scr, na, (u64)b_buf, nb, (u64)q_buf, (u64)r_buf);
  return bi_pack_limbs(pool, 0ULL, r_buf, nb);
}

u64 ln_gcd(BiPool *pool, u64 a, u64 b) {
  return bi_gcd(pool, a, b);
}

u64 ln_pow_u64(BiPool *pool, u64 a, u64 e) {
  if (e == 0ULL) {
    return BI_ONE;
  }
  if (a == BI_ZERO) {
    return BI_ZERO;
  }
  if (a == BI_ONE) {
    return BI_ONE;
  }
  u64 acc = BI_ONE;
  u64 base = a;
  while (e > 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      acc = bi_mul(pool, acc, base);
      if (acc == BI_OOM) {
        return BI_OOM;
      }
    }
    e = e >> 1ULL;
    if (e == 0ULL) {
      return acc;
    }
    base = bi_mul(pool, base, base);
    if (base == BI_OOM) {
      return BI_OOM;
    }
  }
  return acc;
}

u64 ln_pow(BiPool *pool, u64 a, u64 b) {
  if (b == BI_ZERO) {
    return BI_ONE;
  }
  if (a == BI_ZERO) {
    return BI_ZERO;
  }
  if (a == BI_ONE) {
    return BI_ONE;
  }
  if (bi_limb_len(pool, b) > 1ULL) {
    return BI_OOM;
  }
  u64 e = ln_to_u64_sat(pool, b);
  return ln_pow_u64(pool, a, e);
}

u64 ln_bitwise(BiPool *pool, u64 op, u64 a, u64 b) {
  if (((a & b) & 1ULL) != 0ULL) {
    u64 ua = a >> 1ULL;
    u64 ub = b >> 1ULL;
    if (op == 0ULL) {
      return ((ua & ub) << 1ULL) | 1ULL;
    }
    if (op == 1ULL) {
      return ((ua | ub) << 1ULL) | 1ULL;
    }
    return ((ua ^ ub) << 1ULL) | 1ULL;
  }
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  if (na > BI_MAX_LIMBS || nb > BI_MAX_LIMBS) {
    return BI_OOM;
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 need = na + nb + maxn;
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *b_buf = scr + na;
  u64 *out_buf = b_buf + nb;
  (void)bi_unpack_mag(pool, a, scr);
  (void)bi_unpack_mag(pool, b, b_buf);
  u64 nl = bn_bitwise(op, (u64)scr, na, (u64)b_buf, nb, (u64)out_buf);
  return bi_pack_limbs(pool, 0ULL, out_buf, nl);
}

u64 ln_land(BiPool *pool, u64 a, u64 b) {
  return ln_bitwise(pool, 0ULL, a, b);
}

u64 ln_lor(BiPool *pool, u64 a, u64 b) {
  return ln_bitwise(pool, 1ULL, a, b);
}

u64 ln_lxor(BiPool *pool, u64 a, u64 b) {
  return ln_bitwise(pool, 2ULL, a, b);
}

u64 ln_shift_left(BiPool *pool, u64 a, u64 s) {
  if (a == BI_ZERO) {
    return BI_ZERO;
  }
  if (s == BI_ZERO) {
    return a;
  }
  if (bi_limb_len(pool, s) > 1ULL) {
    return BI_OOM;
  }
  u64 sh = ln_to_u64_sat(pool, s);
  u64 ws = sh >> 6ULL;
  u64 bs = sh & 63ULL;
  u64 na = bi_limb_len(pool, a);
  if (ws > BI_MAX_LIMBS || na > BI_MAX_LIMBS || ws + na + 1ULL >= BI_MAX_LIMBS) {
    return BI_OOM;
  }
  u64 need = na + ws + na + 1ULL;
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *out_buf = scr + na;
  (void)bi_unpack_mag(pool, a, scr);
  u64 nl = bn_shl((u64)scr, na, ws, bs, (u64)out_buf);
  return bi_pack_limbs(pool, 0ULL, out_buf, nl);
}

u64 ln_shift_right(BiPool *pool, u64 a, u64 s) {
  if (a == BI_ZERO) {
    return BI_ZERO;
  }
  if (s == BI_ZERO) {
    return a;
  }
  if (bi_limb_len(pool, s) > 1ULL) {
    return BI_ZERO;
  }
  u64 sh = ln_to_u64_sat(pool, s);
  u64 ws = sh >> 6ULL;
  u64 bs = sh & 63ULL;
  u64 na = bi_limb_len(pool, a);
  if (ws >= na) {
    return BI_ZERO;
  }
  u64 out_n = na - ws;
  u64 need = na + out_n;
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *out_buf = scr + na;
  (void)bi_unpack_mag(pool, a, scr);
  u64 nl = bn_shr((u64)scr, na, ws, bs, (u64)out_buf);
  return bi_pack_limbs(pool, 0ULL, out_buf, nl);
}

u64 ln_from_le_limbs(BiPool *pool, u64 *src, u64 nlimbs) {
  if (nlimbs > BI_MAX_LIMBS) {
    return BI_OOM;
  }
  return bi_pack_limbs(pool, 0ULL, src, nlimbs);
}

u64 ln_to_le_limbs(BiPool *pool, u64 a, u64 *dst, u64 dst_cap) {
  u64 n = bi_limb_len(pool, a);
  if (n > dst_cap) {
    return LN_SIZED_INVALID;
  }
  if (n == 0ULL) {
    return 0ULL;
  }
  (void)bi_unpack_mag(pool, a, dst);
  return n;
}

u64 ln_encode_sized_bytes(BiPool *pool, u8 *src, u64 len) {
  if (len > LN_SIZED_MAX_LEN) {
    return BI_OOM;
  }
  u64 nw = len >> 3ULL;
  u64 rem = len & 7ULL;
  u64 nlimbs = nw + 1ULL;
  if (nlimbs > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *out = (u64 *)pool->scratch;
  u64 i = 0ULL;
  while (i < nw) {
    u64 off = i << 3ULL;
    u64 b0 = (u64)src[off];
    u64 b1 = (u64)src[off + 1ULL];
    u64 b2 = (u64)src[off + 2ULL];
    u64 b3 = (u64)src[off + 3ULL];
    u64 b4 = (u64)src[off + 4ULL];
    u64 b5 = (u64)src[off + 5ULL];
    u64 b6 = (u64)src[off + 6ULL];
    u64 b7 = (u64)src[off + 7ULL];
    out[i] = b0 | (b1 << 8ULL) | (b2 << 16ULL) | (b3 << 24ULL) |
             (b4 << 32ULL) | (b5 << 40ULL) | (b6 << 48ULL) | (b7 << 56ULL);
    i = i + 1ULL;
  }
  u64 base = nw << 3ULL;
  u64 top = 0ULL;
  u64 j = 0ULL;
  while (j < rem) {
    top = top | (((u64)src[base + j]) << (j << 3ULL));
    j = j + 1ULL;
  }
  top = top | (1ULL << (rem << 3ULL));
  out[nw] = top;
  return bi_pack_limbs(pool, 0ULL, out, nlimbs);
}

u64 ln_sized_bytes_len(BiPool *pool, u64 a) {
  if (a == BI_ZERO) {
    return LN_SIZED_INVALID;
  }
  u64 nl = 0ULL;
  u64 top = 0ULL;
  if ((a & 1ULL) != 0ULL) {
    nl = 1ULL;
    top = a >> 1ULL;
  } else {
    u64 idx = (a >> 1ULL) - 1ULL;
    u64 *limbs = (u64 *)pool->limbs;
    nl = limbs[idx] >> 1ULL;
    if (nl == 0ULL) {
      return LN_SIZED_INVALID;
    }
    top = limbs[idx + nl];
  }
  if (top == 0ULL) {
    return LN_SIZED_INVALID;
  }
  u64 bit = 63ULL - c0_clz64(top);
  if ((bit & 7ULL) != 0ULL) {
    return LN_SIZED_INVALID;
  }
  u64 blen = ((nl - 1ULL) << 3ULL) + (bit >> 3ULL);
  if (blen > LN_SIZED_MAX_LEN) {
    return LN_SIZED_INVALID;
  }
  return blen;
}

u64 ln_decode_sized_bytes(BiPool *pool, u64 a, u8 *dst, u64 dst_cap) {
  u64 len = ln_sized_bytes_len(pool, a);
  if (len == LN_SIZED_INVALID || len > dst_cap) {
    return LN_SIZED_INVALID;
  }
  if (len == 0ULL) {
    return 0ULL;
  }
  if ((a & 1ULL) != 0ULL) {
    u64 w = a >> 1ULL;
    u64 j = 0ULL;
    while (j < len) {
      dst[j] = (u8)((w >> (j << 3ULL)) & 255ULL);
      j = j + 1ULL;
    }
    return len;
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  u64 *base_limbs = (u64 *)pool->limbs;
  u64 *limbs = base_limbs + idx + 1ULL;
  u64 nw = len >> 3ULL;
  u64 rem = len & 7ULL;
  u64 i = 0ULL;
  while (i < nw) {
    u64 w = limbs[i];
    u64 off = i << 3ULL;
    dst[off] = (u8)(w & 255ULL);
    dst[off + 1ULL] = (u8)((w >> 8ULL) & 255ULL);
    dst[off + 2ULL] = (u8)((w >> 16ULL) & 255ULL);
    dst[off + 3ULL] = (u8)((w >> 24ULL) & 255ULL);
    dst[off + 4ULL] = (u8)((w >> 32ULL) & 255ULL);
    dst[off + 5ULL] = (u8)((w >> 40ULL) & 255ULL);
    dst[off + 6ULL] = (u8)((w >> 48ULL) & 255ULL);
    dst[off + 7ULL] = (u8)((w >> 56ULL) & 255ULL);
    i = i + 1ULL;
  }
  if (rem == 0ULL) {
    return len;
  }
  u64 w = limbs[nw];
  u64 base = nw << 3ULL;
  u64 j = 0ULL;
  while (j < rem) {
    dst[base + j] = (u8)((w >> (j << 3ULL)) & 255ULL);
    j = j + 1ULL;
  }
  return len;
}
"

/-! ## Closed Self-Contained `LeanNat` Module (`leanNatMod`, `0` externs, `0` exits) -/

/-- Unsigned limb primitives (`13` reused `LcnfC0BigNum` primitives). -/
def lnLimbPrims : List Fn :=
  biLimbPrims ++ [bn_bitwise, bn_shl, bn_shr]

/-- Complete self-contained `LeanNat` QBE module (`13` limb primitives + `16` `bi_*` + `23` `ln_*`
= `52` functions, `0` externs, `0` exits, acyclic). -/
def leanNatMod : Module :=
  { fns := lnLimbPrims ++ biCore_fns ++ lnCore_fns, externs := [], exits := [] }

end

public theorem leanNatMod_checkAcyclic : leanNatMod.checkAcyclic = true := by decide

end LeanQbe.T.Std.BigNum.LeanNat.Src
