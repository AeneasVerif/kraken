/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Frontend.C0
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0

/-!
# Pure-C0 IEEE-754 Binary64 SoftFloat Runtime (`Runtime/SoftFloat/Program.lean`)

Self-contained, acyclic, zero-extern, zero-exit, memory-free Extended C0 implementation of
IEEE-754 binary64 arithmetic, comparisons, rounding, saturating integer conversions, and decimal
scientific notation (`lcnf_float_bin`, `lcnf_float_un`, `lcnf_float_of_sci`), closing
`rtC0CoreMod` from `35/38` to `38/38` `Lower.rtCalls`.

Design invariants:
- `<= 4` SysV/AAPCS64 arguments per function, `0` externs, `0` exits, `0` memory operations.
- Zero C99 UB (all shift amounts `< 64`, unsigned arithmetic for bit packing, bounded `i64`
  exponents), `PrintC` UBSan-clean, `FastInterp` (`fiSupported = true`) compatible, and legal
  across all `LegalTarget`s.
- Exact IEEE-754 round-to-nearest-ties-to-even (RNE) including `±0.0`, `±Inf`, canonical quiet
  `NaN` (`0x7FF8000000000000`), subnormals, subnormal-to-normal carries, and underflow/overflow.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.SoftFloat

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

local elab "sf_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

sf_c0! sfCore "
u64 sf_shr_sticky(u64 x, u64 sh) {
  if (sh == 0ULL) {
    return x;
  }
  if (sh >= 64ULL) {
    return (x != 0ULL) ? 1ULL : 0ULL;
  }
  u64 mask = (1ULL << sh) - 1ULL;
  u64 lost = x & mask;
  return (x >> sh) | ((lost != 0ULL) ? 1ULL : 0ULL);
}

u64 sf_round_pack(u64 sign, i64 exp, u64 sig56) {
  u64 sbit = (sign & 1ULL) << 63ULL;
  if (sig56 == 0ULL) {
    return sbit;
  }
  if (exp <= 0) {
    u64 sh = (u64)(1 - exp);
    if (sh > 56ULL) {
      return sbit;
    }
    sig56 = sf_shr_sticky(sig56, sh);
    exp = 1;
  }
  u64 grs = sig56 & 7ULL;
  u64 mant = sig56 >> 3ULL;
  if (grs > 4ULL || (grs == 4ULL && (mant & 1ULL) != 0ULL)) {
    mant = mant + 1ULL;
  }
  if (mant >= (1ULL << 53ULL)) {
    mant = mant >> 1ULL;
    exp = exp + 1;
  }
  if (exp >= 2047) {
    return sbit | 0x7FF0000000000000ULL;
  }
  if (exp == 1 && mant < (1ULL << 52ULL)) {
    return sbit | mant;
  }
  return sbit | (((u64)exp) << 52ULL) | (mant & 0x000FFFFFFFFFFFFFULL);
}

u64 sf_add(u64 a, u64 b) {
  u64 qnan = 0x7FF8000000000000ULL;
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL || abs_b > 0x7FF0000000000000ULL) {
    return qnan;
  }
  u64 sa = a >> 63ULL;
  u64 sb = b >> 63ULL;
  if (abs_a == 0x7FF0000000000000ULL) {
    if (abs_b == 0x7FF0000000000000ULL && sa != sb) {
      return qnan;
    }
    return a;
  }
  if (abs_b == 0x7FF0000000000000ULL) {
    return b;
  }
  if (abs_a == 0ULL && abs_b == 0ULL) {
    return (sa & sb) << 63ULL;
  }
  if (abs_a == 0ULL) {
    return b;
  }
  if (abs_b == 0ULL) {
    return a;
  }
  if (abs_a < abs_b) {
    u64 t = a;
    a = b;
    b = t;
    u64 ts = sa;
    sa = sb;
    sb = ts;
  }
  u64 ea = (a >> 52ULL) & 0x7FFULL;
  u64 eb = (b >> 52ULL) & 0x7FFULL;
  u64 fa = a & 0x000FFFFFFFFFFFFFULL;
  u64 fb = b & 0x000FFFFFFFFFFFFFULL;
  u64 ma = (ea == 0ULL) ? (fa << 3ULL) : (((1ULL << 52ULL) | fa) << 3ULL);
  u64 mb = (eb == 0ULL) ? (fb << 3ULL) : (((1ULL << 52ULL) | fb) << 3ULL);
  u64 eff_ea = (ea == 0ULL) ? 1ULL : ea;
  u64 eff_eb = (eb == 0ULL) ? 1ULL : eb;
  mb = sf_shr_sticky(mb, eff_ea - eff_eb);
  if (sa == sb) {
    u64 sum = ma + mb;
    i64 exp = (i64)eff_ea;
    if (sum >= (1ULL << 56ULL)) {
      sum = (sum >> 1ULL) | (sum & 1ULL);
      exp = exp + 1;
    }
    return sf_round_pack(sa, exp, sum);
  }
  u64 d = ma - mb;
  if (d == 0ULL) {
    return 0ULL;
  }
  u64 lz = c0_clz64(d);
  if (lz <= 8ULL) {
    return sf_round_pack(sa, (i64)eff_ea, d);
  }
  u64 sh = lz - 8ULL;
  if (eff_ea > sh) {
    return sf_round_pack(sa, (i64)(eff_ea - sh), d << sh);
  }
  return sf_round_pack(sa, 1, d << (eff_ea - 1ULL));
}

u64 sf_sub(u64 a, u64 b) {
  return sf_add(a, b ^ 0x8000000000000000ULL);
}

u64 sf_mul(u64 a, u64 b) {
  u64 qnan = 0x7FF8000000000000ULL;
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL || abs_b > 0x7FF0000000000000ULL) {
    return qnan;
  }
  u64 s = (a ^ b) >> 63ULL;
  if (abs_a == 0x7FF0000000000000ULL) {
    if (abs_b == 0ULL) {
      return qnan;
    }
    return (s << 63ULL) | 0x7FF0000000000000ULL;
  }
  if (abs_b == 0x7FF0000000000000ULL) {
    if (abs_a == 0ULL) {
      return qnan;
    }
    return (s << 63ULL) | 0x7FF0000000000000ULL;
  }
  if (abs_a == 0ULL || abs_b == 0ULL) {
    return s << 63ULL;
  }
  u64 ea_raw = (a >> 52ULL) & 0x7FFULL;
  u64 eb_raw = (b >> 52ULL) & 0x7FFULL;
  u64 fa = a & 0x000FFFFFFFFFFFFFULL;
  u64 fb = b & 0x000FFFFFFFFFFFFFULL;
  i64 ea = 0;
  u64 ma = 0ULL;
  if (ea_raw == 0ULL) {
    u64 lz = c0_clz64(fa);
    ma = fa << lz;
    ea = -1022 - (i64)(lz - 11ULL);
  } else {
    ma = ((1ULL << 52ULL) | fa) << 11ULL;
    ea = (i64)ea_raw - 1023;
  }
  i64 eb = 0;
  u64 mb = 0ULL;
  if (eb_raw == 0ULL) {
    u64 lz = c0_clz64(fb);
    mb = fb << lz;
    eb = -1022 - (i64)(lz - 11ULL);
  } else {
    mb = ((1ULL << 52ULL) | fb) << 11ULL;
    eb = (i64)eb_raw - 1023;
  }
  u64 lo = 0ULL;
  u64 hi = 0ULL;
  C0_TIE2(lo, hi, c0_umul128(ma, mb));
  i64 exp = ea + eb + 1023;
  u64 sig56 = 0ULL;
  if (hi >= (1ULL << 63ULL)) {
    exp = exp + 1;
    sig56 = (hi >> 8ULL) | (((hi & 0xFFULL) != 0ULL || lo != 0ULL) ? 1ULL : 0ULL);
  } else {
    sig56 = (hi >> 7ULL) | (((hi & 0x7FULL) != 0ULL || lo != 0ULL) ? 1ULL : 0ULL);
  }
  return sf_round_pack(s, exp, sig56);
}

u64 sf_div_u64_exact(u64 sign, u64 num, u64 den, i64 extra_exp) {
  u64 lzn = c0_clz64(num);
  u64 lzd = c0_clz64(den);
  u64 n = num << lzn;
  u64 d = den << lzd;
  i64 exp = 1023 + extra_exp + (i64)lzd - (i64)lzn;
  u64 rem = 0ULL;
  if (n >= d) {
    rem = n - d;
  } else {
    exp = exp - 1;
    rem = (n << 1ULL) - d;
  }
  u64 q = 1ULL;
  u64 i = 0ULL;
  while (i < 54ULL) {
    u64 ovf = rem >> 63ULL;
    u64 r2 = rem << 1ULL;
    q = q << 1ULL;
    if (ovf != 0ULL || r2 >= d) {
      rem = r2 - d;
      q = q | 1ULL;
    } else {
      rem = r2;
    }
    i = i + 1ULL;
  }
  u64 sig56 = (q << 1ULL) | ((rem != 0ULL) ? 1ULL : 0ULL);
  return sf_round_pack(sign, exp, sig56);
}

u64 sf_div(u64 a, u64 b) {
  u64 qnan = 0x7FF8000000000000ULL;
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL || abs_b > 0x7FF0000000000000ULL) {
    return qnan;
  }
  u64 s = (a ^ b) >> 63ULL;
  if (abs_a == 0x7FF0000000000000ULL) {
    if (abs_b == 0x7FF0000000000000ULL) {
      return qnan;
    }
    return (s << 63ULL) | 0x7FF0000000000000ULL;
  }
  if (abs_b == 0x7FF0000000000000ULL) {
    return s << 63ULL;
  }
  if (abs_b == 0ULL) {
    if (abs_a == 0ULL) {
      return qnan;
    }
    return (s << 63ULL) | 0x7FF0000000000000ULL;
  }
  if (abs_a == 0ULL) {
    return s << 63ULL;
  }
  u64 ea_raw = (a >> 52ULL) & 0x7FFULL;
  u64 eb_raw = (b >> 52ULL) & 0x7FFULL;
  u64 fa = a & 0x000FFFFFFFFFFFFFULL;
  u64 fb = b & 0x000FFFFFFFFFFFFFULL;
  u64 num = (ea_raw == 0ULL) ? fa : ((1ULL << 52ULL) | fa);
  i64 ea = (ea_raw == 0ULL) ? -1074 : ((i64)ea_raw - 1075);
  u64 den = (eb_raw == 0ULL) ? fb : ((1ULL << 52ULL) | fb);
  i64 eb = (eb_raw == 0ULL) ? -1074 : ((i64)eb_raw - 1075);
  return sf_div_u64_exact(s, num, den, ea - eb);
}

u64 sf_sqrt(u64 a) {
  u64 qnan = 0x7FF8000000000000ULL;
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return qnan;
  }
  if (abs_a == 0ULL) {
    return a;
  }
  if ((a >> 63ULL) != 0ULL) {
    return qnan;
  }
  if (abs_a == 0x7FF0000000000000ULL) {
    return a;
  }
  u64 ea_raw = (a >> 52ULL) & 0x7FFULL;
  u64 fa = a & 0x000FFFFFFFFFFFFFULL;
  i64 ea = 0;
  u64 ma = 0ULL;
  if (ea_raw == 0ULL) {
    u64 lz = c0_clz64(fa);
    u64 sh = lz - 11ULL;
    ma = fa << sh;
    ea = -1022 - (i64)sh;
  } else {
    ma = (1ULL << 52ULL) | fa;
    ea = (i64)ea_raw - 1023;
  }
  u64 e_adj = (u64)(ea + 1074);
  if ((e_adj & 1ULL) != 0ULL) {
    ma = ma << 1ULL;
    e_adj = e_adj - 1ULL;
  }
  i64 exp = (i64)(e_adj >> 1ULL) + 486;
  u64 q = 0ULL;
  u64 rem = 0ULL;
  u64 i = 0ULL;
  while (i < 55ULL) {
    u64 b2 = 0ULL;
    if (i < 27ULL) {
      b2 = (ma >> (52ULL - 2ULL * i)) & 3ULL;
    }
    rem = (rem << 2ULL) | b2;
    u64 trial = (q << 2ULL) | 1ULL;
    q = q << 1ULL;
    if (rem >= trial) {
      rem = rem - trial;
      q = q | 1ULL;
    }
    i = i + 1ULL;
  }
  u64 sig56 = (q << 1ULL) | ((rem != 0ULL) ? 1ULL : 0ULL);
  return sf_round_pack(0ULL, exp, sig56);
}

u64 sf_beq(u64 a, u64 b) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL || abs_b > 0x7FF0000000000000ULL) {
    return 0ULL;
  }
  if (a == b) {
    return 1ULL;
  }
  if (abs_a == 0ULL && abs_b == 0ULL) {
    return 1ULL;
  }
  return 0ULL;
}

u64 sf_lt(u64 a, u64 b) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL || abs_b > 0x7FF0000000000000ULL) {
    return 0ULL;
  }
  if (abs_a == 0ULL && abs_b == 0ULL) {
    return 0ULL;
  }
  u64 sa = a >> 63ULL;
  u64 sb = b >> 63ULL;
  if (sa != sb) {
    return sa;
  }
  if (sa == 0ULL) {
    return (a < b) ? 1ULL : 0ULL;
  }
  return (a > b) ? 1ULL : 0ULL;
}

u64 sf_le(u64 a, u64 b) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL || abs_b > 0x7FF0000000000000ULL) {
    return 0ULL;
  }
  if (a == b || (abs_a == 0ULL && abs_b == 0ULL)) {
    return 1ULL;
  }
  return sf_lt(a, b);
}

u64 sf_fmin(u64 a, u64 b) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return (abs_b > 0x7FF0000000000000ULL) ? 0x7FF8000000000000ULL : b;
  }
  if (abs_b > 0x7FF0000000000000ULL) {
    return a;
  }
  if (abs_a == 0ULL && abs_b == 0ULL) {
    return a | b;
  }
  return (sf_lt(a, b) != 0ULL) ? a : b;
}

u64 sf_fmax(u64 a, u64 b) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  u64 abs_b = b & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return (abs_b > 0x7FF0000000000000ULL) ? 0x7FF8000000000000ULL : b;
  }
  if (abs_b > 0x7FF0000000000000ULL) {
    return a;
  }
  if (abs_a == 0ULL && abs_b == 0ULL) {
    return a & b;
  }
  return (sf_lt(a, b) != 0ULL) ? b : a;
}

u64 sf_floor(u64 a) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return 0x7FF8000000000000ULL;
  }
  if (abs_a == 0ULL || abs_a == 0x7FF0000000000000ULL) {
    return a;
  }
  u64 s = a >> 63ULL;
  u64 e = (a >> 52ULL) & 0x7FFULL;
  if (e >= 1075ULL) {
    return a;
  }
  if (e < 1023ULL) {
    return (s == 0ULL) ? 0ULL : 0xBFF0000000000000ULL;
  }
  u64 frac_bits = 1075ULL - e;
  u64 mask = (1ULL << frac_bits) - 1ULL;
  if ((a & mask) == 0ULL) {
    return a;
  }
  u64 trunc = a & (~mask);
  if (s == 0ULL) {
    return trunc;
  }
  return trunc + (1ULL << frac_bits);
}

u64 sf_ceil(u64 a) {
  if ((a & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) {
    return 0x7FF8000000000000ULL;
  }
  return sf_floor(a ^ 0x8000000000000000ULL) ^ 0x8000000000000000ULL;
}

u64 sf_round(u64 a) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return 0x7FF8000000000000ULL;
  }
  if (abs_a == 0ULL || abs_a == 0x7FF0000000000000ULL) {
    return a;
  }
  u64 sbit = a & 0x8000000000000000ULL;
  u64 e = (a >> 52ULL) & 0x7FFULL;
  if (e >= 1075ULL) {
    return a;
  }
  if (e < 1022ULL) {
    return sbit;
  }
  if (e == 1022ULL) {
    return sbit | 0x3FF0000000000000ULL;
  }
  u64 frac_bits = 1075ULL - e;
  u64 half = 1ULL << (frac_bits - 1ULL);
  u64 mask = (1ULL << frac_bits) - 1ULL;
  return (a + half) & (~mask);
}

u64 sf_to_u64(u64 a) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return 0ULL;
  }
  if ((a >> 63ULL) != 0ULL) {
    return 0ULL;
  }
  u64 e = (a >> 52ULL) & 0x7FFULL;
  if (e < 1023ULL) {
    return 0ULL;
  }
  if (e >= 1087ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 mant = (1ULL << 52ULL) | (a & 0x000FFFFFFFFFFFFFULL);
  u64 ub = e - 1023ULL;
  if (ub >= 52ULL) {
    return mant << (ub - 52ULL);
  }
  return mant >> (52ULL - ub);
}

u64 sf_to_i64(u64 a) {
  u64 abs_a = a & 0x7FFFFFFFFFFFFFFFULL;
  if (abs_a > 0x7FF0000000000000ULL) {
    return 0ULL;
  }
  u64 s = a >> 63ULL;
  u64 e = (a >> 52ULL) & 0x7FFULL;
  if (e < 1023ULL) {
    return 0ULL;
  }
  if (e >= 1086ULL) {
    return (s == 0ULL) ? 0x7FFFFFFFFFFFFFFFULL : 0x8000000000000000ULL;
  }
  u64 mant = (1ULL << 52ULL) | (a & 0x000FFFFFFFFFFFFFULL);
  u64 ub = e - 1023ULL;
  u64 mag = (ub >= 52ULL) ? (mant << (ub - 52ULL)) : (mant >> (52ULL - ub));
  return (s == 0ULL) ? mag : (0ULL - mag);
}

u64 sf_of_u64(u64 a) {
  if (a == 0ULL) {
    return 0ULL;
  }
  u64 lz = c0_clz64(a);
  u64 msb = 63ULL - lz;
  i64 exp = 1023 + (i64)msb;
  u64 sig56 = 0ULL;
  if (msb <= 55ULL) {
    sig56 = a << (55ULL - msb);
  } else {
    sig56 = sf_shr_sticky(a, msb - 55ULL);
  }
  return sf_round_pack(0ULL, exp, sig56);
}

u64 sf_mul128_lo(u64 ahi, u64 alo, u64 bhi, u64 blo) {
  u64 p0_lo = 0ULL;
  u64 p0_hi = 0ULL;
  C0_TIE2(p0_lo, p0_hi, c0_umul128(ahi, bhi));
  u64 p1_lo = 0ULL;
  u64 p1_hi = 0ULL;
  C0_TIE2(p1_lo, p1_hi, c0_umul128(ahi, blo));
  u64 p2_lo = 0ULL;
  u64 p2_hi = 0ULL;
  C0_TIE2(p2_lo, p2_hi, c0_umul128(alo, bhi));
  return p0_lo + p1_hi + p2_hi;
}

u64 sf_mul128_hi(u64 ahi, u64 alo, u64 bhi, u64 blo) {
  u64 p0_lo = 0ULL;
  u64 p0_hi = 0ULL;
  C0_TIE2(p0_lo, p0_hi, c0_umul128(ahi, bhi));
  u64 p1_lo = 0ULL;
  u64 p1_hi = 0ULL;
  C0_TIE2(p1_lo, p1_hi, c0_umul128(ahi, blo));
  u64 p2_lo = 0ULL;
  u64 p2_hi = 0ULL;
  C0_TIE2(p2_lo, p2_hi, c0_umul128(alo, bhi));
  u64 s1 = 0ULL;
  bool c1 = false;
  C0_TIE2(s1, c1, c0_addc64(p0_lo, p1_hi, false));
  u64 s2 = 0ULL;
  bool c2 = false;
  C0_TIE2(s2, c2, c0_addc64(s1, p2_hi, false));
  u64 h1 = 0ULL;
  bool d1 = false;
  C0_TIE2(h1, d1, c0_addc64(p0_hi, 0ULL, c1));
  u64 h2 = 0ULL;
  bool d2 = false;
  C0_TIE2(h2, d2, c0_addc64(h1, 0ULL, c2));
  return h2;
}

u64 sf_of_sci_small(u64 m, u64 neg, u64 e) {
  u64 p5 = 1ULL;
  u64 i = 0ULL;
  while (i < e) {
    p5 = p5 * 5ULL;
    i = i + 1ULL;
  }
  if (neg != 0ULL) {
    return sf_div_u64_exact(0ULL, m, p5, 0 - (i64)e);
  }
  u64 lo = 0ULL;
  u64 hi = 0ULL;
  C0_TIE2(lo, hi, c0_umul128(m, p5));
  i64 exp = 0;
  if (hi != 0ULL) {
    u64 lz = c0_clz64(hi);
    if (lz != 0ULL) {
      hi = (hi << lz) | (lo >> (64ULL - lz));
      lo = lo << lz;
    }
    exp = 1023 + (i64)e + 127 - (i64)lz;
  } else {
    u64 lz = c0_clz64(lo);
    hi = lo << lz;
    lo = 0ULL;
    exp = 1023 + (i64)e + 63 - (i64)lz;
  }
  u64 sig56 = (hi >> 8ULL) | (((hi & 0xFFULL) != 0ULL || lo != 0ULL) ? 1ULL : 0ULL);
  return sf_round_pack(0ULL, exp, sig56);
}

u64 sf_of_sci_large(u64 m, u64 neg, u64 e) {
  u64 lz = c0_clz64(m);
  u64 ahi = m << lz;
  u64 alo = 0ULL;
  i64 ea = 63 - (i64)lz;
  u64 bhi = (neg == 0ULL) ? 0xA000000000000000ULL : 0xCCCCCCCCCCCCCCCCULL;
  u64 blo = (neg == 0ULL) ? 0ULL : 0xCCCCCCCCCCCCCCCDULL;
  i64 eb = (neg == 0ULL) ? 2 : -3;
  u64 rem_e = e;
  while (rem_e > 0ULL) {
    if ((rem_e & 1ULL) != 0ULL) {
      u64 nhi = sf_mul128_hi(ahi, alo, bhi, blo);
      u64 nlo = sf_mul128_lo(ahi, alo, bhi, blo);
      if (nhi >= (1ULL << 63ULL)) {
        ahi = nhi;
        alo = nlo;
        ea = ea + eb + 1;
      } else {
        ahi = (nhi << 1ULL) | (nlo >> 63ULL);
        alo = nlo << 1ULL;
        ea = ea + eb;
      }
    }
    rem_e = rem_e >> 1ULL;
    if (rem_e > 0ULL) {
      u64 shi = sf_mul128_hi(bhi, blo, bhi, blo);
      u64 slo = sf_mul128_lo(bhi, blo, bhi, blo);
      if (shi >= (1ULL << 63ULL)) {
        bhi = shi;
        blo = slo;
        eb = eb + eb + 1;
      } else {
        bhi = (shi << 1ULL) | (slo >> 63ULL);
        blo = slo << 1ULL;
        eb = eb + eb;
      }
    }
  }
  i64 exp = 1023 + ea + ((neg == 0ULL) ? (i64)e : (0 - (i64)e));
  u64 sig56 = (ahi >> 8ULL) | (((ahi & 0xFFULL) != 0ULL || alo != 0ULL) ? 1ULL : 0ULL);
  return sf_round_pack(0ULL, exp, sig56);
}

u64 sf_of_sci_u64(u64 m, u64 neg, u64 e) {
  if (m == 0ULL) {
    return 0ULL;
  }
  if (neg == 0ULL && e > 310ULL) {
    return 0x7FF0000000000000ULL;
  }
  if (neg != 0ULL && e > 345ULL) {
    return 0ULL;
  }
  if (e <= 27ULL) {
    return sf_of_sci_small(m, neg, e);
  }
  return sf_of_sci_large(m, neg, e);
}

u64 lcnf_float_bin(u64 rt, u64 op, u64 a, u64 b) {
  if (op == 0ULL) {
    return sf_add(a, b);
  }
  if (op == 1ULL) {
    return sf_sub(a, b);
  }
  if (op == 2ULL) {
    return sf_mul(a, b);
  }
  if (op == 3ULL) {
    return sf_div(a, b);
  }
  if (op == 4ULL) {
    return sf_beq(a, b);
  }
  if (op == 5ULL) {
    return sf_lt(a, b);
  }
  if (op == 6ULL) {
    return sf_le(a, b);
  }
  if (op == 9ULL) {
    return sf_fmin(a, b);
  }
  if (op == 10ULL) {
    return sf_fmax(a, b);
  }
  return 0ULL;
}

u64 lcnf_float_un(u64 rt, u64 op, u64 a) {
  if (op == 0ULL) {
    return a ^ 0x8000000000000000ULL;
  }
  if (op == 1ULL) {
    return a & 0x7FFFFFFFFFFFFFFFULL;
  }
  if (op == 2ULL) {
    return sf_sqrt(a);
  }
  if (op == 8ULL) {
    return sf_floor(a);
  }
  if (op == 9ULL) {
    return sf_ceil(a);
  }
  if (op == 10ULL) {
    return sf_round(a);
  }
  if (op == 11ULL) {
    return ((a & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) ? 1ULL : 0ULL;
  }
  if (op == 12ULL) {
    return ((a & 0x7FFFFFFFFFFFFFFFULL) == 0x7FF0000000000000ULL) ? 1ULL : 0ULL;
  }
  if (op == 13ULL) {
    return (((a >> 52ULL) & 0x7FFULL) < 0x7FFULL) ? 1ULL : 0ULL;
  }
  if (op == 14ULL) {
    return sf_to_u64(a);
  }
  if (op == 15ULL) {
    return sf_of_u64(a);
  }
  if (op == 16ULL) {
    u64 v = sf_to_u64(a);
    return (v > 0xFFFFFFFFULL) ? 0xFFFFFFFFULL : v;
  }
  if (op == 17ULL) {
    u64 v = sf_to_u64(a);
    return (v > 0xFFFFULL) ? 0xFFFFULL : v;
  }
  if (op == 18ULL) {
    u64 v = sf_to_u64(a);
    return (v > 0xFFULL) ? 0xFFULL : v;
  }
  if (op == 19ULL) {
    return sf_to_i64(a);
  }
  return 0ULL;
}

u64 lcnf_float_of_sci(u64 rt, u64 m, u64 neg, u64 e) {
  if ((m & 1ULL) == 0ULL) {
    return 0ULL;
  }
  u64 mv = m >> 1ULL;
  u64 ev = ((e & 1ULL) != 0ULL) ? (e >> 1ULL) : 1000000ULL;
  return sf_of_sci_u64(mv, neg, ev);
}
"

/-- Self-contained pure-C0 IEEE-754 binary64 SoftFloat module (`27` functions, `0` externs,
`0` exits, strictly acyclic). -/
def softFloatMod : Module := ⟨sfCore_fns, [], []⟩

end

public theorem softFloatMod_checkAcyclic : softFloatMod.checkAcyclic = true := by decide

public theorem softFloatMod_allFns_wf : AllFns Fn.Wf softFloatMod.fns := by
  simp only [AllFns, softFloatMod, sfCore_fns]
  exact ⟨sf_shr_sticky_wf, sf_round_pack_wf, sf_add_wf, sf_sub_wf, sf_mul_wf,
    sf_div_u64_exact_wf, sf_div_wf, sf_sqrt_wf, sf_beq_wf, sf_lt_wf, sf_le_wf,
    sf_fmin_wf, sf_fmax_wf, sf_floor_wf, sf_ceil_wf, sf_round_wf, sf_to_u64_wf,
    sf_to_i64_wf, sf_of_u64_wf, sf_mul128_lo_wf, sf_mul128_hi_wf, sf_of_sci_small_wf,
    sf_of_sci_large_wf, sf_of_sci_u64_wf, lcnf_float_bin_wf, lcnf_float_un_wf,
    lcnf_float_of_sci_wf, trivial⟩

end LeanQbe.T.LeanLCNF.Runtime.SoftFloat
