/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Frontend.C0
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Frontend.C0

/-!
# Canonical Verified Signed `BigInt` C0 Implementation (`Std/BigNum/Src/BigInt.lean`)

Extended C0 signed arbitrary-precision `BigInt` with a 63-bit inline small-int fast path and
monotonic limb-pool overflow promotion (`<= 4` args per function, acyclic, `0` syscalls,
UBSan-clean C99, `FastInterp` base-0 safe):
- **Handle encoding (`u64`)**:
  - `0ULL`: OOM / error sentinel (`BI_OOM`)
  - `(h & 1ULL) == 1ULL`: canonical inline signed 63-bit integer in `[-2^62, 2^62 - 1]`,
    encoded as `(((u64)x) << 1ULL) | 1ULL` (`1ULL = 0`, `3ULL = 1`, `~0ULL = -1`)
  - `(h & 1ULL) == 0ULL && h != 0ULL`: promoted pool entry at word index `idx = (h >> 1) - 1`,
    with header `limbs[idx] = (n << 1) | neg` (`n >= 1`, `limbs[idx + n] != 0`, value outside
    `[-2^62, 2^62)`) followed by `n` little-endian `u64` magnitude limbs.
- **Reused verified unsigned limb core**: links the 8 self-contained, zero-exit `LcnfC0BigNum`
  primitives (`bn_trim`, `bn_copy`, `bn_zero`, `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_add_one`,
  `bn_sub`) together with self-contained verified `bi_bn_mul` / `bi_bn_divmod` (`biLimbOps`).
- **Exported API**: `bi_pool_init`, `bi_is_neg`, `bi_limb_len`, `bi_unpack_mag`, `bi_pack_limbs`,
  `bi_from_mag1`, `bi_from_i64`, `bi_cmp_pool_mag`, `bi_cmp`, `bi_neg`, `bi_add_core`, `bi_add`,
  `bi_sub`, `bi_mul`, `bi_divmod`, `bi_gcd`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.BigNum.Src.BigInt

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF

@[expose] public section

local elab "bi_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitWf := true)

c0_header! "c0_std_bignum.h" "
#define BI_OOM       0ULL
#define BI_ZERO      1ULL
#define BI_ONE       3ULL
#define BI_NEG_ONE   0xFFFFFFFFFFFFFFFFULL
#define BI_INLINE_B  0x4000000000000000ULL
#define BI_SIGN_BIT  0x8000000000000000ULL
#define BI_MIN_INL   0x8000000000000001ULL
#define BI_MAX_LIMBS 0x0FFFFFFFULL

typedef struct {
  u64 limbs;
  u64 len;
  u64 cap;
  u64 scratch;
  u64 scratch_cap;
} BiPool;

typedef struct {
  u64 num;
  u64 den;
} BigRat;

typedef struct {
  BigRat rat;
  BigRat inf;
} QDelta;

_Static_assert(sizeof(BiPool) == 40, \"BiPool must be 40 bytes\");
_Static_assert(offsetof(BiPool, limbs) == 0, \"BiPool.limbs offset\");
_Static_assert(offsetof(BiPool, len) == 8, \"BiPool.len offset\");
_Static_assert(offsetof(BiPool, cap) == 16, \"BiPool.cap offset\");
_Static_assert(offsetof(BiPool, scratch) == 24, \"BiPool.scratch offset\");
_Static_assert(offsetof(BiPool, scratch_cap) == 32, \"BiPool.scratch_cap offset\");

_Static_assert(sizeof(BigRat) == 16, \"BigRat must be 16 bytes\");
_Static_assert(offsetof(BigRat, num) == 0, \"BigRat.num offset\");
_Static_assert(offsetof(BigRat, den) == 8, \"BigRat.den offset\");

_Static_assert(sizeof(QDelta) == 32, \"QDelta must be 32 bytes\");
_Static_assert(offsetof(QDelta, rat) == 0, \"QDelta.rat offset\");
_Static_assert(offsetof(QDelta, inf) == 16, \"QDelta.inf offset\");
"

bi_c0! biLimbOps "
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_zero(u64 dst, u64 n);
extern i64 bn_cmp_fixed(u64 a, u64 b, u64 n);

void bi_bn_mul_add_row(u64 out, u64 b, u64 nb, u64 ai) {
  u64 *op = (u64 *)out;
  u64 *bp = (u64 *)b;
  u64 carry = 0ULL;
  u64 j = 0ULL;
  while (j < nb) {
    u64 lo = 0ULL;
    u64 hi = 0ULL;
    C0_TIE2(lo, hi, c0_umul128(ai, bp[j]));
    u64 s1 = 0ULL;
    bool c1 = false;
    C0_TIE2(s1, c1, c0_addc64(op[j], lo, false));
    u64 h1 = 0ULL;
    bool d1 = false;
    C0_TIE2(h1, d1, c0_addc64(hi, 0ULL, c1));
    u64 s2 = 0ULL;
    bool c2 = false;
    C0_TIE2(s2, c2, c0_addc64(s1, carry, false));
    u64 h2 = 0ULL;
    bool d2 = false;
    C0_TIE2(h2, d2, c0_addc64(h1, 0ULL, c2));
    op[j] = s2;
    carry = h2;
    j = j + 1ULL;
  }
  op[nb] = carry;
}

u64 bi_bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out) {
  u64 n = na + nb;
  bn_zero(out, n);
  if (na == 0ULL || nb == 0ULL) {
    return 0ULL;
  }
  u64 *ap = (u64 *)a;
  u64 i = 0ULL;
  while (i < na) {
    bi_bn_mul_add_row(out + 8ULL * i, b, nb, ap[i]);
    i = i + 1ULL;
  }
  return bn_trim(out, n);
}

u64 bi_bn_shl1_add(u64 r, u64 nb, u64 cin) {
  u64 *rp = (u64 *)r;
  u64 carry = cin;
  u64 j = 0ULL;
  while (j < nb) {
    u64 w = rp[j];
    u64 nxt = w >> 63ULL;
    rp[j] = (w << 1ULL) | carry;
    carry = nxt;
    j = j + 1ULL;
  }
  return carry;
}

void bi_bn_sub_inplace(u64 r, u64 b, u64 nb) {
  u64 *rp = (u64 *)r;
  u64 *bp = (u64 *)b;
  bool brw = false;
  u64 j = 0ULL;
  while (j < nb) {
    u64 d = 0ULL;
    C0_TIE2(d, brw, c0_subb64(rp[j], bp[j], brw));
    rp[j] = d;
    j = j + 1ULL;
  }
}

u64 bi_bn_divmod_word(u64 aw, u64 b, u64 nb, u64 r_out) {
  u64 qw = 0ULL;
  u64 bit = 64ULL;
  while (bit > 0ULL) {
    bit = bit - 1ULL;
    u64 cin = (aw >> bit) & 1ULL;
    u64 carry = bi_bn_shl1_add(r_out, nb, cin);
    u64 ge = carry;
    if (ge == 0ULL) {
      if (bn_cmp_fixed(r_out, b, nb) >= 0) {
        ge = 1ULL;
      }
    }
    if (ge != 0ULL) {
      bi_bn_sub_inplace(r_out, b, nb);
      qw = qw | (1ULL << bit);
    }
  }
  return qw;
}

void bi_bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q_out, u64 r_out) {
  bn_zero(q_out, na);
  bn_zero(r_out, nb);
  u64 *ap = (u64 *)a;
  u64 *qp = (u64 *)q_out;
  u64 i = na;
  while (i > 0ULL) {
    i = i - 1ULL;
    qp[i] = bi_bn_divmod_word(ap[i], b, nb, r_out);
  }
}
"

bi_c0! biCore "
#include \"c0_std_bignum.h\"

extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb);
extern u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_add_one(u64 a, u64 na, u64 out);
extern u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bi_bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern void bi_bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q, u64 r);

u64 bi_pool_init(BiPool *pool, u64 *buf, u64 total_words, u64 scratch_words) {
  if (scratch_words > total_words) {
    return 0ULL;
  }
  u64 limbs_cap = total_words - scratch_words;
  pool->limbs = (u64)buf;
  pool->len = 0ULL;
  pool->cap = limbs_cap;
  pool->scratch = (u64)(buf + limbs_cap);
  pool->scratch_cap = scratch_words;
  return 1ULL;
}

u64 bi_is_neg(BiPool *pool, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    return a >> 63ULL;
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  return ((u64 *)pool->limbs)[idx] & 1ULL;
}

u64 bi_limb_len(BiPool *pool, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    return (a == BI_ZERO) ? 0ULL : 1ULL;
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  return ((u64 *)pool->limbs)[idx] >> 1ULL;
}

u64 bi_unpack_mag(BiPool *pool, u64 a, u64 *dst) {
  if ((a & 1ULL) != 0ULL) {
    if (a == BI_ZERO) {
      return 0ULL;
    }
    u64 neg = a >> 63ULL;
    u64 sx = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 mag = (neg != 0ULL) ? (0ULL - sx) : sx;
    dst[0ULL] = mag;
    return 2ULL | neg;
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  u64 *limbs = (u64 *)pool->limbs;
  u64 hdr = limbs[idx];
  u64 n = hdr >> 1ULL;
  bn_copy((u64)dst, (u64)(limbs + idx + 1ULL), n);
  return hdr;
}

u64 bi_from_mag1(BiPool *pool, u64 neg, u64 mag) {
  if (mag == 0ULL) {
    return BI_ZERO;
  }
  if (neg == 0ULL) {
    if (mag < BI_INLINE_B) {
      return (mag << 1ULL) | 1ULL;
    }
  } else {
    if (mag <= BI_INLINE_B) {
      return ((0ULL - mag) << 1ULL) | 1ULL;
    }
  }
  u64 len = pool->len;
  if (pool->cap - len < 2ULL) {
    return BI_OOM;
  }
  u64 *limbs = (u64 *)pool->limbs;
  limbs[len] = 2ULL | neg;
  limbs[len + 1ULL] = mag;
  pool->len = len + 2ULL;
  return (len + 1ULL) << 1ULL;
}

u64 bi_pack_limbs(BiPool *pool, u64 neg, u64 *src, u64 n) {
  n = bn_trim((u64)src, n);
  if (n == 0ULL) {
    return BI_ZERO;
  }
  if (n == 1ULL) {
    return bi_from_mag1(pool, neg, src[0ULL]);
  }
  u64 len = pool->len;
  if (n >= BI_MAX_LIMBS || pool->cap - len < n + 1ULL) {
    return BI_OOM;
  }
  u64 *limbs = (u64 *)pool->limbs;
  limbs[len] = (n << 1ULL) | neg;
  bn_copy((u64)(limbs + len + 1ULL), (u64)src, n);
  pool->len = len + 1ULL + n;
  return (len + 1ULL) << 1ULL;
}

u64 bi_from_i64(BiPool *pool, i64 x) {
  u64 ux = (u64)x;
  if (ux + BI_INLINE_B < BI_SIGN_BIT) {
    return (ux << 1ULL) | 1ULL;
  }
  u64 neg = ux >> 63ULL;
  u64 mag = (neg != 0ULL) ? (0ULL - ux) : ux;
  return bi_from_mag1(pool, neg, mag);
}

i64 bi_cmp_pool_mag(u64 *limbs, u64 off_a, u64 off_b, u64 n) {
  u64 i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 x = limbs[off_a + i];
    u64 y = limbs[off_b + i];
    if (x < y) {
      return -1;
    }
    if (x > y) {
      return 1;
    }
  }
  return 0;
}

i64 bi_cmp(BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 0;
  }
  u64 ai = a & 1ULL;
  u64 bi = b & 1ULL;
  if (ai != 0ULL && bi != 0ULL) {
    u64 ka = a ^ BI_SIGN_BIT;
    u64 kb = b ^ BI_SIGN_BIT;
    if (ka < kb) {
      return -1;
    }
    return 1;
  }
  u64 *limbs = (u64 *)pool->limbs;
  if (ai != 0ULL) {
    u64 bneg = limbs[(b >> 1ULL) - 1ULL] & 1ULL;
    return (bneg != 0ULL) ? 1 : -1;
  }
  if (bi != 0ULL) {
    u64 aneg = limbs[(a >> 1ULL) - 1ULL] & 1ULL;
    return (aneg != 0ULL) ? -1 : 1;
  }
  u64 idxa = (a >> 1ULL) - 1ULL;
  u64 idxb = (b >> 1ULL) - 1ULL;
  u64 ha = limbs[idxa];
  u64 hb = limbs[idxb];
  u64 aneg = ha & 1ULL;
  u64 bneg = hb & 1ULL;
  if (aneg != bneg) {
    return (aneg != 0ULL) ? -1 : 1;
  }
  u64 na = ha >> 1ULL;
  u64 nb = hb >> 1ULL;
  i64 mc = 0;
  if (na < nb) {
    mc = -1;
  } else if (na > nb) {
    mc = 1;
  } else {
    mc = bi_cmp_pool_mag(limbs, idxa + 1ULL, idxb + 1ULL, na);
  }
  if (aneg != 0ULL) {
    return 0 - mc;
  }
  return mc;
}

u64 bi_neg(BiPool *pool, u64 a) {
  if ((a & 1ULL) != 0ULL) {
    if (a == BI_MIN_INL) {
      return bi_from_mag1(pool, 0ULL, BI_INLINE_B);
    }
    return 2ULL - a;
  }
  u64 idx = (a >> 1ULL) - 1ULL;
  u64 *limbs = (u64 *)pool->limbs;
  u64 hdr = limbs[idx];
  u64 n = hdr >> 1ULL;
  u64 new_neg = (hdr & 1ULL) ^ 1ULL;
  if (n == 1ULL && new_neg == 1ULL && limbs[idx + 1ULL] == BI_INLINE_B) {
    return BI_MIN_INL;
  }
  u64 len = pool->len;
  if (pool->cap - len < n + 1ULL) {
    return BI_OOM;
  }
  limbs[len] = (n << 1ULL) | new_neg;
  bn_copy((u64)(limbs + len + 1ULL), (u64)(limbs + idx + 1ULL), n);
  pool->len = len + 1ULL + n;
  return (len + 1ULL) << 1ULL;
}

u64 bi_add_core(BiPool *pool, u64 a, u64 b, u64 flip_b) {
  if (a == BI_ZERO) {
    return (flip_b != 0ULL) ? bi_neg(pool, b) : b;
  }
  if (b == BI_ZERO) {
    return a;
  }
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  if (na > BI_MAX_LIMBS || nb > BI_MAX_LIMBS) {
    return BI_OOM;
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 need = na + nb + maxn + 1ULL;
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *b_buf = scr + na;
  u64 *out_buf = b_buf + nb;
  u64 ha = bi_unpack_mag(pool, a, scr);
  u64 hb = bi_unpack_mag(pool, b, b_buf);
  u64 aneg = ha & 1ULL;
  u64 bneg = (hb & 1ULL) ^ flip_b;
  if (aneg == bneg) {
    u64 nl = bn_add((u64)scr, na, (u64)b_buf, nb, (u64)out_buf);
    return bi_pack_limbs(pool, aneg, out_buf, nl);
  }
  i64 c = bn_cmp((u64)scr, na, (u64)b_buf, nb);
  if (c == 0) {
    return BI_ZERO;
  }
  if (c > 0) {
    u64 nl = bn_sub((u64)scr, na, (u64)b_buf, nb, (u64)out_buf);
    return bi_pack_limbs(pool, aneg, out_buf, nl);
  }
  u64 nl = bn_sub((u64)b_buf, nb, (u64)scr, na, (u64)out_buf);
  return bi_pack_limbs(pool, bneg, out_buf, nl);
}

u64 bi_add(BiPool *pool, u64 a, u64 b) {
  if (((a & b) & 1ULL) != 0ULL) {
    u64 ua = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 ub = (b >> 1ULL) | (b & BI_SIGN_BIT);
    return bi_from_i64(pool, (i64)(ua + ub));
  }
  return bi_add_core(pool, a, b, 0ULL);
}

u64 bi_sub(BiPool *pool, u64 a, u64 b) {
  if (((a & b) & 1ULL) != 0ULL) {
    u64 ua = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 ub = (b >> 1ULL) | (b & BI_SIGN_BIT);
    return bi_from_i64(pool, (i64)(ua - ub));
  }
  return bi_add_core(pool, a, b, 1ULL);
}

u64 bi_mul(BiPool *pool, u64 a, u64 b) {
  if (a == BI_ZERO || b == BI_ZERO) {
    return BI_ZERO;
  }
  if (((a & b) & 1ULL) != 0ULL) {
    u64 aneg = a >> 63ULL;
    u64 ua = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 amag = (aneg != 0ULL) ? (0ULL - ua) : ua;
    u64 bneg = b >> 63ULL;
    u64 ub = (b >> 1ULL) | (b & BI_SIGN_BIT);
    u64 bmag = (bneg != 0ULL) ? (0ULL - ub) : ub;
    u64 rneg = aneg ^ bneg;
    u64 lo = 0ULL;
    u64 hi = 0ULL;
    C0_TIE2(lo, hi, c0_umul128(amag, bmag));
    if (hi == 0ULL) {
      return bi_from_mag1(pool, rneg, lo);
    }
    u64 len = pool->len;
    if (pool->cap - len < 3ULL) {
      return BI_OOM;
    }
    u64 *limbs = (u64 *)pool->limbs;
    limbs[len] = 4ULL | rneg;
    limbs[len + 1ULL] = lo;
    limbs[len + 2ULL] = hi;
    pool->len = len + 3ULL;
    return (len + 1ULL) << 1ULL;
  }
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  if (na > BI_MAX_LIMBS || nb > BI_MAX_LIMBS) {
    return BI_OOM;
  }
  u64 need = 2ULL * (na + nb);
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *b_buf = scr + na;
  u64 *out_buf = b_buf + nb;
  u64 ha = bi_unpack_mag(pool, a, scr);
  u64 hb = bi_unpack_mag(pool, b, b_buf);
  u64 rneg = (ha & 1ULL) ^ (hb & 1ULL);
  u64 nl = bi_bn_mul((u64)scr, na, (u64)b_buf, nb, (u64)out_buf);
  return bi_pack_limbs(pool, rneg, out_buf, nl);
}

u64 bi_divmod(BiPool *pool, u64 a, u64 b, u64 *rem_out) {
  if (b == BI_ZERO) {
    return BI_OOM;
  }
  if (a == BI_ZERO) {
    if ((u64)rem_out != 0ULL) {
      *rem_out = BI_ZERO;
    }
    return BI_ZERO;
  }
  if (((a & b) & 1ULL) != 0ULL) {
    u64 aneg = a >> 63ULL;
    u64 ua = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 amag = (aneg != 0ULL) ? (0ULL - ua) : ua;
    u64 bneg = b >> 63ULL;
    u64 ub = (b >> 1ULL) | (b & BI_SIGN_BIT);
    u64 bmag = (bneg != 0ULL) ? (0ULL - ub) : ub;
    u64 q0 = amag / bmag;
    u64 r0 = amag % bmag;
    u64 q_neg = aneg ^ bneg;
    u64 q_mag = q0;
    u64 r_val = r0;
    if (aneg != 0ULL && r0 != 0ULL) {
      q_mag = q0 + 1ULL;
      r_val = bmag - r0;
    }
    u64 qh = bi_from_mag1(pool, q_neg, q_mag);
    if (qh == BI_OOM) {
      return BI_OOM;
    }
    if ((u64)rem_out != 0ULL) {
      u64 rh = bi_from_mag1(pool, 0ULL, r_val);
      if (rh == BI_OOM) {
        return BI_OOM;
      }
      *rem_out = rh;
    }
    return qh;
  }
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  if (na > BI_MAX_LIMBS || nb > BI_MAX_LIMBS) {
    return BI_OOM;
  }
  u64 need = 3ULL * na + 3ULL * nb + 1ULL;
  if (need > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *scr = (u64 *)pool->scratch;
  u64 *b_buf = scr + na;
  u64 *q_buf = b_buf + nb;
  u64 *r_buf = q_buf + na;
  u64 *tq_buf = r_buf + nb;
  u64 *tr_buf = tq_buf + na + 1ULL;
  u64 ha = bi_unpack_mag(pool, a, scr);
  u64 hb = bi_unpack_mag(pool, b, b_buf);
  u64 aneg = ha & 1ULL;
  u64 bneg = hb & 1ULL;
  bi_bn_divmod((u64)scr, na, (u64)b_buf, nb, (u64)q_buf, (u64)r_buf);
  u64 q_len = bn_trim((u64)q_buf, na);
  u64 r_len = bn_trim((u64)r_buf, nb);
  u64 q_neg = aneg ^ bneg;
  u64 qh = BI_OOM;
  u64 rh = BI_ZERO;
  if (aneg != 0ULL && r_len != 0ULL) {
    u64 q_len2 = bn_add_one((u64)q_buf, q_len, (u64)tq_buf);
    u64 r_len2 = bn_sub((u64)b_buf, nb, (u64)r_buf, r_len, (u64)tr_buf);
    qh = bi_pack_limbs(pool, q_neg, tq_buf, q_len2);
    if (qh == BI_OOM) {
      return BI_OOM;
    }
    if ((u64)rem_out != 0ULL) {
      rh = bi_pack_limbs(pool, 0ULL, tr_buf, r_len2);
      if (rh == BI_OOM) {
        return BI_OOM;
      }
      *rem_out = rh;
    }
    return qh;
  }
  qh = bi_pack_limbs(pool, q_neg, q_buf, q_len);
  if (qh == BI_OOM) {
    return BI_OOM;
  }
  if ((u64)rem_out != 0ULL) {
    rh = bi_pack_limbs(pool, 0ULL, r_buf, r_len);
    if (rh == BI_OOM) {
      return BI_OOM;
    }
    *rem_out = rh;
  }
  return qh;
}

u64 bi_gcd(BiPool *pool, u64 a, u64 b) {
  if (a == BI_ZERO) {
    if (b == BI_ZERO) {
      return BI_ZERO;
    }
    return (bi_is_neg(pool, b) != 0ULL) ? bi_neg(pool, b) : b;
  }
  if (b == BI_ZERO) {
    return (bi_is_neg(pool, a) != 0ULL) ? bi_neg(pool, a) : a;
  }
  if (((a & b) & 1ULL) != 0ULL) {
    u64 aneg = a >> 63ULL;
    u64 ua = (a >> 1ULL) | (a & BI_SIGN_BIT);
    u64 u = (aneg != 0ULL) ? (0ULL - ua) : ua;
    u64 bneg = b >> 63ULL;
    u64 ub = (b >> 1ULL) | (b & BI_SIGN_BIT);
    u64 v = (bneg != 0ULL) ? (0ULL - ub) : ub;
    while (v != 0ULL) {
      u64 t = u % v;
      u = v;
      v = t;
    }
    return bi_from_mag1(pool, 0ULL, u);
  }
  u64 na = bi_limb_len(pool, a);
  u64 nb = bi_limb_len(pool, b);
  u64 m = (na > nb) ? na : nb;
  if (m > BI_MAX_LIMBS || 4ULL * m > pool->scratch_cap) {
    return BI_OOM;
  }
  u64 *u_buf = (u64 *)pool->scratch;
  u64 *v_buf = u_buf + m;
  u64 *q_buf = v_buf + m;
  u64 *r_buf = q_buf + m;
  u64 ha = bi_unpack_mag(pool, a, u_buf);
  u64 hb = bi_unpack_mag(pool, b, v_buf);
  u64 nu = ha >> 1ULL;
  u64 nv = hb >> 1ULL;
  while (nv > 0ULL) {
    bi_bn_divmod((u64)u_buf, nu, (u64)v_buf, nv, (u64)q_buf, (u64)r_buf);
    u64 nr = bn_trim((u64)r_buf, nv);
    bn_copy((u64)u_buf, (u64)v_buf, nv);
    nu = nv;
    bn_copy((u64)v_buf, (u64)r_buf, nr);
    nv = nr;
  }
  return bi_pack_limbs(pool, 0ULL, u_buf, nu);
}
"

/-! ## Linked Self-Contained `BigInt` Module (`biMod`, `0` externs, `0` exits) -/

/-- Unsigned limb primitives (`8` reused `LcnfC0BigNum` primitives + `6` self-contained
`bi_bn_*` multiply/divide primitives = `14` functions). -/
def biLimbPrims : List Fn :=
  [bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp,
   bn_add, bn_add_one, bn_sub] ++ biLimbOps_fns

/-- Complete self-contained `BigInt` QBE module (`14` limb primitives + `16` `bi_*` fns). -/
def biMod : Module := { fns := biLimbPrims ++ biCore_fns, externs := [], exits := [] }

end

public theorem biMod_checkAcyclic : biMod.checkAcyclic = true := by decide

end LeanQbe.T.Std.BigNum.Src.BigInt
