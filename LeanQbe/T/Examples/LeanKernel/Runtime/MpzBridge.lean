/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.LeanLCNF.LcnfC0BigNum
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

/-!
# Direct Raw-Limb `LkMpz` Arbitrary-Precision `Nat` Runtime (`MpzBridge.lean`)

100% upstream-faithful `lean.h` (v4.38.0 @ `6cb9bf8b09`) `LkMpz` (`m_tag = 250`, 24B LP64 layout:
`{ LkObj m_header; i32 mp_alloc; i32 mp_size; u64 *mp_d; }`) arbitrary-precision `Nat`
operations executing directly over `LkMpz::mp_d` and `rt->mh` (`C0MultiHeap`) with **0**
`BiPool` / `LeanNat` handle round-trips and **0** redundant limb copies, preserving the exact
upstream small-`Nat` threshold `LK_MAX_SMALL_NAT = 0x7FFFFFFFFFFFFFFFULL` (`2^63 - 1`):
- `lkMpzCore` (`7` fns): `lk_finish_mpz_limbs`, `lk_alloc_mpz_limbs`, `lk_alloc_mpz_u64`,
  `lk_nat_from_u64`, `lk_nat_to_u64_sat`, `lk_nat_to_u64_mod`, `lk_nat_size_in_bytes`.
- `lkMpzArith` (`20` fns): `lk_nat_beq`, `lk_nat_ble`, `lk_nat_lt`, `lk_mpz_add_u64`,
  `lk_mpz_add_mpz`, `lk_nat_succ`, `lk_nat_add`, `lk_nat_sub`, `lk_nat_mul`, `lk_nat_divmod`,
  `lk_nat_div`, `lk_nat_mod`, `lk_nat_gcd`, `lk_nat_pow`, `lk_nat_bitwise_slow`, `lk_nat_land`,
  `lk_nat_lor`, `lk_nat_lxor`, `lk_nat_shl`, `lk_nat_shr` (reusing the `9` zero-exit raw-limb
  `bn_*` primitives from `LcnfC0BigNum` directly over `LkMpz::mp_d`).
- All `27` `lkMpz_fns` are acyclic, `<= 4` parameters, `0` stackalloc, `0` externs, `0` exits,
  and UBSan-clean C99 (retaining the unused `void *pool` ABI slot on `lk_nat_*` so downstream
  `LeanKernel/Core` callers link with zero signature churn).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

public section

lk_c0! lkMpzCore "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);

u64 lk_finish_mpz_limbs(LkRuntime *rt, u64 lp, u64 nlimbs) {
  u64 *d = (u64 *)lp;
  while (nlimbs > 0ULL) {
    if (d[nlimbs - 1ULL] != 0ULL) {
      break;
    }
    nlimbs = nlimbs - 1ULL;
  }
  if (nlimbs == 0ULL) {
    c0_mheap_free(&rt->mh, lp);
    return 1ULL;
  }
  if (nlimbs == 1ULL) {
    u64 v = d[0ULL];
    if (v <= LK_MAX_SMALL_NAT) {
      c0_mheap_free(&rt->mh, lp);
      return (v << 1ULL) | 1ULL;
    }
  }
  if (nlimbs > 0x0FFFFFFFULL) {
    c0_mheap_free(&rt->mh, lp);
    return 0ULL;
  }
  u64 zp = c0_mheap_malloc(&rt->mh, 24ULL);
  if (zp == 0ULL) {
    c0_mheap_free(&rt->mh, lp);
    return 0ULL;
  }
  *(u64 *)zp = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_MPZ) << 56ULL);
  LkMpz *z = (LkMpz *)zp;
  z->mp_alloc = (i32)(u32)nlimbs;
  z->mp_size = (i32)(u32)nlimbs;
  z->mp_d = d;
  rt->live_objs = rt->live_objs + 1ULL;
  rt->live_mpz_limbs = rt->live_mpz_limbs + 1ULL;
  return zp;
}

u64 lk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs) {
  if (nlimbs > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  nlimbs = bn_trim((u64)src, nlimbs);
  if (nlimbs == 0ULL) {
    return 1ULL;
  }
  if (nlimbs == 1ULL && src[0ULL] <= LK_MAX_SMALL_NAT) {
    return (src[0ULL] << 1ULL) | 1ULL;
  }
  u64 lp = c0_mheap_malloc(&rt->mh, nlimbs << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 zp = c0_mheap_malloc(&rt->mh, 24ULL);
  if (zp == 0ULL) {
    c0_mheap_free(&rt->mh, lp);
    return 0ULL;
  }
  bn_copy(lp, (u64)src, nlimbs);
  *(u64 *)zp = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_MPZ) << 56ULL);
  LkMpz *z = (LkMpz *)zp;
  z->mp_alloc = (i32)(u32)nlimbs;
  z->mp_size = (i32)(u32)nlimbs;
  z->mp_d = (u64 *)lp;
  rt->live_objs = rt->live_objs + 1ULL;
  rt->live_mpz_limbs = rt->live_mpz_limbs + 1ULL;
  return zp;
}

u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val) {
  u64 lp = c0_mheap_malloc(&rt->mh, 8ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 zp = c0_mheap_malloc(&rt->mh, 24ULL);
  if (zp == 0ULL) {
    c0_mheap_free(&rt->mh, lp);
    return 0ULL;
  }
  *(u64 *)lp = val;
  *(u64 *)zp = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_MPZ) << 56ULL);
  LkMpz *z = (LkMpz *)zp;
  z->mp_alloc = 1;
  z->mp_size = 1;
  z->mp_d = (u64 *)lp;
  rt->live_objs = rt->live_objs + 1ULL;
  rt->live_mpz_limbs = rt->live_mpz_limbs + 1ULL;
  return zp;
}

u64 lk_nat_from_u64(LkRuntime *rt, u64 n) {
  if (n <= LK_MAX_SMALL_NAT) {
    return (n << 1ULL) | 1ULL;
  }
  return lk_alloc_mpz_u64(rt, n);
}

u64 lk_nat_to_u64_sat(u64 o) {
  if ((o & LK_SCALAR_MASK) != 0ULL) {
    return o >> 1ULL;
  }
  LkMpz *z = (LkMpz *)o;
  if (z->mp_size == 0) {
    return 0ULL;
  }
  if (z->mp_size == 1) {
    return z->mp_d[0ULL];
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

/* Matches upstream `lean_uint64_of_nat`: returns `n % 2^64`. */
u64 lk_nat_to_u64_mod(u64 a) {
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    return a >> 1ULL;
  }
  LkMpz *z = (LkMpz *)a;
  if (z->mp_size == 0) {
    return 0ULL;
  }
  return z->mp_d[0ULL];
}

/* Matches upstream `lean_nat_size_in_bytes` (`object.cpp:1741-1745`): `8` bytes for scalars,
   `|mp_size| * 8` bytes for `LkMpz` (needed by `g_nat_max_size = 128 MB` checks). */
u64 lk_nat_size_in_bytes(u64 a) {
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    return 8ULL;
  }
  LkMpz *z = (LkMpz *)a;
  i32 sz = z->mp_size;
  u64 abs_sz = (sz < 0) ? (u64)(0u - (u32)sz) : (u64)(u32)sz;
  return abs_sz << 3ULL;
}
"

lk_c0! lkMpzArith "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 bn_trim(u64 buf, u64 n);
extern void bn_copy(u64 dst, u64 src, u64 n);
extern void bn_zero(u64 dst, u64 n);
extern u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out);
extern void bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q, u64 r);
extern u64 bn_bitwise(u64 op, u64 a, u64 na, u64 b, u64 nb, u64 out);
extern u64 bn_shl(u64 a, u64 na, u64 ws, u64 bs, u64 out);
extern u64 bn_shr(u64 a, u64 na, u64 ws, u64 bs, u64 out);
extern u64 lk_finish_mpz_limbs(LkRuntime *rt, u64 lp, u64 nlimbs);
extern u64 lk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs);
extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u32 lk_dec(LkRuntime *rt, u64 o);

u64 lk_nat_beq(void *pool, u64 a, u64 b) {
  if (a == b) {
    return 1ULL;
  }
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  if (sa != 0ULL || sb != 0ULL) {
    return 0ULL;
  }
  LkMpz *za = (LkMpz *)a;
  LkMpz *zb = (LkMpz *)b;
  u64 na = (u64)(u32)za->mp_size;
  u64 nb = (u64)(u32)zb->mp_size;
  if (na != nb) {
    return 0ULL;
  }
  u64 *da = za->mp_d;
  u64 *db = zb->mp_d;
  u64 i = 0ULL;
  while (i < na) {
    if (da[i] != db[i]) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 lk_nat_ble(void *pool, u64 a, u64 b) {
  if (a == b) {
    return 1ULL;
  }
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  if (sa != 0ULL && sb != 0ULL) {
    return ((a >> 1ULL) <= (b >> 1ULL)) ? 1ULL : 0ULL;
  }
  if (sa != 0ULL) {
    return 1ULL;
  }
  if (sb != 0ULL) {
    return 0ULL;
  }
  LkMpz *za = (LkMpz *)a;
  LkMpz *zb = (LkMpz *)b;
  u64 na = (u64)(u32)za->mp_size;
  u64 nb = (u64)(u32)zb->mp_size;
  if (na != nb) {
    return (na < nb) ? 1ULL : 0ULL;
  }
  u64 *da = za->mp_d;
  u64 *db = zb->mp_d;
  u64 i = na;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 la = da[i];
    u64 lb = db[i];
    if (la != lb) {
      return (la < lb) ? 1ULL : 0ULL;
    }
  }
  return 1ULL;
}

u64 lk_nat_lt(void *pool, u64 a, u64 b) {
  return (lk_nat_ble(pool, b, a) == 0ULL) ? 1ULL : 0ULL;
}

u64 lk_mpz_add_u64(LkRuntime *rt, u64 a, u64 v) {
  LkMpz *za = (LkMpz *)a;
  u64 na = (u64)(u32)za->mp_size;
  if (na == 0ULL) {
    return 0ULL;
  }
  if (na >= 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 lp = c0_mheap_malloc(&rt->mh, (na + 1ULL) << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 *da = za->mp_d;
  u64 *dst = (u64 *)lp;
  bool c = false;
  u64 s0 = 0ULL;
  C0_TIE2(s0, c, c0_addc64(da[0ULL], v, false));
  dst[0ULL] = s0;
  u64 i = 1ULL;
  while (i < na) {
    u64 s = 0ULL;
    C0_TIE2(s, c, c0_addc64(da[i], 0ULL, c));
    dst[i] = s;
    i = i + 1ULL;
  }
  dst[na] = (u64)c;
  return lk_finish_mpz_limbs(rt, lp, na + 1ULL);
}

u64 lk_mpz_add_mpz(LkRuntime *rt, u64 a, u64 b) {
  LkMpz *za = (LkMpz *)a;
  LkMpz *zb = (LkMpz *)b;
  u64 na = (u64)(u32)za->mp_size;
  u64 nb = (u64)(u32)zb->mp_size;
  if (nb == 0ULL) {
    return 0ULL;
  }
  if (nb > na) {
    return 0ULL;
  }
  if (na >= 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 lp = c0_mheap_malloc(&rt->mh, (na + 1ULL) << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 *da = za->mp_d;
  u64 *db = zb->mp_d;
  u64 *dst = (u64 *)lp;
  bool c = false;
  u64 i = 0ULL;
  while (i < nb) {
    u64 s = 0ULL;
    C0_TIE2(s, c, c0_addc64(da[i], db[i], c));
    dst[i] = s;
    i = i + 1ULL;
  }
  while (i < na) {
    u64 s = 0ULL;
    C0_TIE2(s, c, c0_addc64(da[i], 0ULL, c));
    dst[i] = s;
    i = i + 1ULL;
  }
  dst[na] = (u64)c;
  return lk_finish_mpz_limbs(rt, lp, na + 1ULL);
}

u64 lk_nat_succ(LkRuntime *rt, void *pool, u64 a) {
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    u64 ua = a >> 1ULL;
    if (ua < LK_MAX_SMALL_NAT) {
      return ((ua + 1ULL) << 1ULL) | 1ULL;
    }
    return lk_alloc_mpz_u64(rt, 0x8000000000000000ULL);
  }
  return lk_mpz_add_u64(rt, a, 1ULL);
}

u64 lk_nat_add(LkRuntime *rt, void *pool, u64 a, u64 b) {
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  if (sa != 0ULL) {
    if (sb != 0ULL) {
      u64 s = (a >> 1ULL) + (b >> 1ULL);
      if (s <= LK_MAX_SMALL_NAT) {
        return (s << 1ULL) | 1ULL;
      }
      return lk_alloc_mpz_u64(rt, s);
    }
    return lk_mpz_add_u64(rt, b, a >> 1ULL);
  }
  if (sb != 0ULL) {
    return lk_mpz_add_u64(rt, a, b >> 1ULL);
  }
  if ((u32)((LkMpz *)a)->mp_size < (u32)((LkMpz *)b)->mp_size) {
    return lk_mpz_add_mpz(rt, b, a);
  }
  return lk_mpz_add_mpz(rt, a, b);
}

u64 lk_nat_sub(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (lk_nat_ble(pool, a, b) != 0ULL) {
    return 1ULL;
  }
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) - (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  LkMpz *za = (LkMpz *)a;
  u64 na = (u64)(u32)za->mp_size;
  if (na == 0ULL || na >= 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 sb = b & LK_SCALAR_MASK;
  u64 words = (sb != 0ULL) ? (na + 1ULL) : na;
  u64 lp = c0_mheap_malloc(&rt->mh, words << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 b_ptr = 0ULL;
  u64 nb = 0ULL;
  if (sb != 0ULL) {
    u64 ub = b >> 1ULL;
    ((u64 *)lp)[na] = ub;
    b_ptr = lp + (na << 3ULL);
    nb = (ub == 0ULL) ? 0ULL : 1ULL;
  } else {
    LkMpz *zb = (LkMpz *)b;
    b_ptr = (u64)zb->mp_d;
    nb = (u64)(u32)zb->mp_size;
  }
  u64 out_n = bn_sub((u64)za->mp_d, na, b_ptr, nb, lp);
  return lk_finish_mpz_limbs(rt, lp, out_n);
}

u64 lk_nat_mul(LkRuntime *rt, void *pool, u64 a, u64 b) {
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  if (sa != 0ULL && sb != 0ULL) {
    u64 ua = a >> 1ULL;
    u64 ub = b >> 1ULL;
    u64 lo = 0ULL;
    u64 hi = 0ULL;
    C0_TIE2(lo, hi, c0_umul128(ua, ub));
    if (hi == 0ULL) {
      if (lo <= LK_MAX_SMALL_NAT) {
        return (lo << 1ULL) | 1ULL;
      }
      return lk_alloc_mpz_u64(rt, lo);
    }
    u64 lp0 = c0_mheap_malloc(&rt->mh, 16ULL);
    if (lp0 == 0ULL) {
      return 0ULL;
    }
    u64 *dst0 = (u64 *)lp0;
    dst0[0ULL] = lo;
    dst0[1ULL] = hi;
    return lk_finish_mpz_limbs(rt, lp0, 2ULL);
  }
  if ((sa | sb) != 0ULL) {
    u64 mpz_o = (sa != 0ULL) ? b : a;
    u64 v = (sa != 0ULL) ? (a >> 1ULL) : (b >> 1ULL);
    if (v == 0ULL) {
      return 1ULL;
    }
    LkMpz *zm = (LkMpz *)mpz_o;
    u64 nm = (u64)(u32)zm->mp_size;
    if (nm == 0ULL || nm >= 0x0FFFFFFEULL) {
      return 0ULL;
    }
    u64 lp1 = c0_mheap_malloc(&rt->mh, (nm + 2ULL) << 3ULL);
    if (lp1 == 0ULL) {
      return 0ULL;
    }
    ((u64 *)lp1)[nm + 1ULL] = v;
    u64 rn1 = bn_mul((u64)zm->mp_d, nm, lp1 + ((nm + 1ULL) << 3ULL), 1ULL, lp1);
    return lk_finish_mpz_limbs(rt, lp1, rn1);
  }
  LkMpz *za = (LkMpz *)a;
  LkMpz *zb = (LkMpz *)b;
  u64 na = (u64)(u32)za->mp_size;
  u64 nb = (u64)(u32)zb->mp_size;
  if (na == 0ULL || nb == 0ULL || na > 0x0FFFFFFFULL || nb > 0x0FFFFFFFULL ||
      na + nb > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 lp = c0_mheap_malloc(&rt->mh, (na + nb) << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 out_n = bn_mul((u64)za->mp_d, na, (u64)zb->mp_d, nb, lp);
  return lk_finish_mpz_limbs(rt, lp, out_n);
}

u64 lk_nat_divmod(LkRuntime *rt, u64 a, u64 b, u64 want_mod) {
  if (b == 1ULL) {
    if (want_mod == 0ULL) {
      return 1ULL;
    }
    if ((a & LK_SCALAR_MASK) != 0ULL) {
      return a;
    }
    LkMpz *za0 = (LkMpz *)a;
    return lk_alloc_mpz_limbs(rt, za0->mp_d, (u64)(u32)za0->mp_size);
  }
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    u64 ua = a >> 1ULL;
    u64 ub = b >> 1ULL;
    u64 res = (want_mod == 0ULL) ? (ua / ub) : (ua % ub);
    return (res << 1ULL) | 1ULL;
  }
  if (lk_nat_beq((void *)0, a, b) != 0ULL) {
    return (want_mod == 0ULL) ? 3ULL : 1ULL;
  }
  if (lk_nat_ble((void *)0, a, b) != 0ULL) {
    if (want_mod == 0ULL) {
      return 1ULL;
    }
    if ((a & LK_SCALAR_MASK) != 0ULL) {
      return a;
    }
    LkMpz *za1 = (LkMpz *)a;
    return lk_alloc_mpz_limbs(rt, za1->mp_d, (u64)(u32)za1->mp_size);
  }
  LkMpz *za = (LkMpz *)a;
  u64 na = (u64)(u32)za->mp_size;
  u64 sb = b & LK_SCALAR_MASK;
  u64 nb = (sb != 0ULL) ? 1ULL : (u64)(u32)((LkMpz *)b)->mp_size;
  if (na == 0ULL || nb == 0ULL || nb > na || na > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 qp = c0_mheap_malloc(&rt->mh, na << 3ULL);
  if (qp == 0ULL) {
    return 0ULL;
  }
  u64 r_words = (sb != 0ULL) ? 2ULL : nb;
  u64 rp = c0_mheap_malloc(&rt->mh, r_words << 3ULL);
  if (rp == 0ULL) {
    c0_mheap_free(&rt->mh, qp);
    return 0ULL;
  }
  u64 db_ptr = 0ULL;
  if (sb != 0ULL) {
    ((u64 *)rp)[1ULL] = b >> 1ULL;
    db_ptr = rp + 8ULL;
  } else {
    db_ptr = (u64)((LkMpz *)b)->mp_d;
  }
  bn_divmod((u64)za->mp_d, na, db_ptr, nb, qp, rp);
  if (want_mod == 0ULL) {
    c0_mheap_free(&rt->mh, rp);
    return lk_finish_mpz_limbs(rt, qp, na);
  }
  c0_mheap_free(&rt->mh, qp);
  return lk_finish_mpz_limbs(rt, rp, nb);
}

u64 lk_nat_div(LkRuntime *rt, void *pool, u64 a, u64 b) {
  return lk_nat_divmod(rt, a, b, 0ULL);
}

u64 lk_nat_mod(LkRuntime *rt, void *pool, u64 a, u64 b) {
  return lk_nat_divmod(rt, a, b, 1ULL);
}

u64 lk_nat_gcd(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (a == 1ULL) {
    if ((b & LK_SCALAR_MASK) != 0ULL) {
      return b;
    }
    LkMpz *zb0 = (LkMpz *)b;
    return lk_alloc_mpz_limbs(rt, zb0->mp_d, (u64)(u32)zb0->mp_size);
  }
  if (b == 1ULL) {
    if ((a & LK_SCALAR_MASK) != 0ULL) {
      return a;
    }
    LkMpz *za0 = (LkMpz *)a;
    return lk_alloc_mpz_limbs(rt, za0->mp_d, (u64)(u32)za0->mp_size);
  }
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    u64 u = a >> 1ULL;
    u64 v = b >> 1ULL;
    while (v != 0ULL) {
      u64 t = u % v;
      u = v;
      v = t;
    }
    return (u << 1ULL) | 1ULL;
  }
  if (lk_nat_beq(pool, a, b) != 0ULL) {
    LkMpz *za1 = (LkMpz *)a;
    return lk_alloc_mpz_limbs(rt, za1->mp_d, (u64)(u32)za1->mp_size);
  }
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  u64 nu = (sa != 0ULL) ? 1ULL : (u64)(u32)((LkMpz *)a)->mp_size;
  u64 nv = (sb != 0ULL) ? 1ULL : (u64)(u32)((LkMpz *)b)->mp_size;
  u64 m = (nu > nv) ? nu : nv;
  if (nu == 0ULL || nv == 0ULL || m > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 up = c0_mheap_malloc(&rt->mh, m << 3ULL);
  if (up == 0ULL) {
    return 0ULL;
  }
  u64 wp = c0_mheap_malloc(&rt->mh, (3ULL * m) << 3ULL);
  if (wp == 0ULL) {
    c0_mheap_free(&rt->mh, up);
    return 0ULL;
  }
  u64 qp = wp + (m << 3ULL);
  u64 rp = qp + (m << 3ULL);
  if (sa != 0ULL) {
    *(u64 *)up = a >> 1ULL;
  } else {
    bn_copy(up, (u64)((LkMpz *)a)->mp_d, nu);
  }
  if (sb != 0ULL) {
    *(u64 *)wp = b >> 1ULL;
  } else {
    bn_copy(wp, (u64)((LkMpz *)b)->mp_d, nv);
  }
  while (nv > 0ULL) {
    bn_divmod(up, nu, wp, nv, qp, rp);
    u64 nr = bn_trim(rp, nv);
    bn_copy(up, wp, nv);
    nu = nv;
    bn_copy(wp, rp, nr);
    nv = nr;
  }
  c0_mheap_free(&rt->mh, wp);
  return lk_finish_mpz_limbs(rt, up, nu);
}

u64 lk_nat_pow(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (b == 1ULL) {
    return 3ULL;
  }
  if (a == 1ULL) {
    return 1ULL;
  }
  if (a == 3ULL) {
    return 3ULL;
  }
  if ((b & LK_SCALAR_MASK) == 0ULL) {
    return 0ULL;
  }
  u64 e = b >> 1ULL;
  if (e > 0xFFFFFFFFULL) {
    return 0ULL;
  }
  u64 acc = 3ULL;
  u64 base = 0ULL;
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    base = a;
  } else {
    LkMpz *za = (LkMpz *)a;
    base = lk_alloc_mpz_limbs(rt, za->mp_d, (u64)(u32)za->mp_size);
    if (base == 0ULL) {
      return 0ULL;
    }
  }
  while (e > 0ULL) {
    if ((e & 1ULL) != 0ULL) {
      u64 next_acc = lk_nat_mul(rt, pool, acc, base);
      (void)lk_dec(rt, acc);
      if (next_acc == 0ULL) {
        (void)lk_dec(rt, base);
        return 0ULL;
      }
      acc = next_acc;
    }
    e = e >> 1ULL;
    if (e == 0ULL) {
      (void)lk_dec(rt, base);
      return acc;
    }
    u64 next_base = lk_nat_mul(rt, pool, base, base);
    (void)lk_dec(rt, base);
    if (next_base == 0ULL) {
      (void)lk_dec(rt, acc);
      return 0ULL;
    }
    base = next_base;
  }
  (void)lk_dec(rt, base);
  return acc;
}

u64 lk_nat_bitwise_slow(LkRuntime *rt, u64 op, u64 a, u64 b) {
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  u64 ua = a >> 1ULL;
  u64 ub = b >> 1ULL;
  if ((sa & sb) != 0ULL) {
    u64 r = (op == 0ULL) ? (ua & ub) : ((op == 1ULL) ? (ua | ub) : (ua ^ ub));
    return (r << 1ULL) | 1ULL;
  }
  u64 na = (sa != 0ULL) ? ((ua == 0ULL) ? 0ULL : 1ULL) : (u64)(u32)((LkMpz *)a)->mp_size;
  u64 nb = (sb != 0ULL) ? ((ub == 0ULL) ? 0ULL : 1ULL) : (u64)(u32)((LkMpz *)b)->mp_size;
  u64 n = (op == 0ULL) ? ((na < nb) ? na : nb) : ((na > nb) ? na : nb);
  if (n == 0ULL) {
    return 1ULL;
  }
  if (n >= 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 words = ((sa | sb) != 0ULL) ? (n + 1ULL) : n;
  u64 lp = c0_mheap_malloc(&rt->mh, words << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 a_ptr = 0ULL;
  if (sa != 0ULL) {
    ((u64 *)lp)[n] = ua;
    a_ptr = lp + (n << 3ULL);
  } else {
    a_ptr = (u64)((LkMpz *)a)->mp_d;
  }
  u64 b_ptr = 0ULL;
  if (sb != 0ULL) {
    ((u64 *)lp)[n] = ub;
    b_ptr = lp + (n << 3ULL);
  } else {
    b_ptr = (u64)((LkMpz *)b)->mp_d;
  }
  u64 rn = bn_bitwise(op, a_ptr, na, b_ptr, nb, lp);
  return lk_finish_mpz_limbs(rt, lp, rn);
}

u64 lk_nat_land(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) & (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  return lk_nat_bitwise_slow(rt, 0ULL, a, b);
}

u64 lk_nat_lor(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) | (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  return lk_nat_bitwise_slow(rt, 1ULL, a, b);
}

u64 lk_nat_lxor(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) ^ (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  return lk_nat_bitwise_slow(rt, 2ULL, a, b);
}

u64 lk_nat_shl(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (a == 1ULL) {
    return 1ULL;
  }
  if ((b & LK_SCALAR_MASK) == 0ULL) {
    return 0ULL;
  }
  u64 sh = b >> 1ULL;
  if (sh > 0xFFFFFFFFULL) {
    return 0ULL;
  }
  u64 sa = a & LK_SCALAR_MASK;
  u64 ua = a >> 1ULL;
  if (sa != 0ULL && sh < 63ULL) {
    if (ua <= (LK_MAX_SMALL_NAT >> sh)) {
      return ((ua << sh) << 1ULL) | 1ULL;
    }
  }
  u64 ws = sh >> 6ULL;
  u64 bs = sh & 63ULL;
  if (sa != 0ULL) {
    if (ws > 0x0FFFFFFDULL) {
      return 0ULL;
    }
    u64 cap0 = ws + 2ULL;
    u64 lp0 = c0_mheap_malloc(&rt->mh, cap0 << 3ULL);
    if (lp0 == 0ULL) {
      return 0ULL;
    }
    bn_zero(lp0, ws);
    u64 *dst0 = (u64 *)lp0;
    dst0[ws] = ua << bs;
    dst0[ws + 1ULL] = (bs == 0ULL) ? 0ULL : (ua >> (64ULL - bs));
    return lk_finish_mpz_limbs(rt, lp0, cap0);
  }
  LkMpz *za = (LkMpz *)a;
  u64 na = (u64)(u32)za->mp_size;
  if (na == 0ULL || ws > 0x0FFFFFFFULL || na > 0x0FFFFFFFULL ||
      ws + na + 1ULL > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 cap = ws + na + 1ULL;
  u64 lp = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 rn = bn_shl((u64)za->mp_d, na, ws, bs, lp);
  return lk_finish_mpz_limbs(rt, lp, rn);
}

u64 lk_nat_shr(LkRuntime *rt, void *pool, u64 a, u64 b) {
  if (a == 1ULL || (b & LK_SCALAR_MASK) == 0ULL) {
    return 1ULL;
  }
  u64 sh = b >> 1ULL;
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    if (sh >= 64ULL) {
      return 1ULL;
    }
    return (((a >> 1ULL) >> sh) << 1ULL) | 1ULL;
  }
  LkMpz *za = (LkMpz *)a;
  u64 na = (u64)(u32)za->mp_size;
  u64 ws = sh >> 6ULL;
  u64 bs = sh & 63ULL;
  if (ws >= na) {
    return 1ULL;
  }
  u64 out_n = na - ws;
  if (out_n > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 lp = c0_mheap_malloc(&rt->mh, out_n << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 rn = bn_shr((u64)za->mp_d, na, ws, bs, lp);
  return lk_finish_mpz_limbs(rt, lp, rn);
}
"

/-- Zero-exit raw-limb `bn_*` primitives from `LcnfC0BigNum` linked by `lkMpzBridgeMod` (`9` fns).
-/
@[expose] def lkMpzLimbPrims : List Fn :=
  [bn_trim, bn_copy, bn_zero, bn_sub, bn_mul, bn_divmod, bn_bitwise, bn_shl, bn_shr]

/-- All `LkMpz` direct arbitrary-precision `Nat` functions (`7` core + `20` arith = `27` fns). -/
@[expose] def lkMpz_fns : List Fn :=
  lkMpzCore_fns ++ lkMpzArith_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `C0MultiHeap` (`35`) + `lkMpzLimbPrims` (`9`) +
`LeanObj` (`66`) + `MpzBridge` (`27`) = `137` functions (`0` externs, `0` exits, `0` `BiPool`). -/
@[expose] def lkMpzBridgeMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns ++ lkMpz_fns
    externs := []
    exits := [] }

end

#guard lkMpzCore_fns.length == 7
#guard lkMpzArith_fns.length == 20
#guard lkMpz_fns.length == 27
#guard lkMpzBridgeMod.fns.length == 137
#guard (lkMpzBridgeMod.fns.map Fn.name).eraseDups.length == 137
#guard lkMpzBridgeMod.checkAcyclic == true
#guard lkMpz_fns.all (fun f => f.as.length <= 4)
#guard lkMpz_fns.all Fn.noStackAlloc == true

public section

theorem lkMpzBridgeMod_checkAcyclic : lkMpzBridgeMod.checkAcyclic = true := by
  t_kernel_rfl

theorem lkMpzCore_fns_wf : ∀ f ∈ lkMpzCore_fns, f.Wf := by
  intro f hf
  simp only [lkMpzCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_finish_mpz_limbs_wf
  · exact lk_alloc_mpz_limbs_wf
  · exact lk_alloc_mpz_u64_wf
  · exact lk_nat_from_u64_wf
  · exact lk_nat_to_u64_sat_wf
  · exact lk_nat_to_u64_mod_wf
  · exact lk_nat_size_in_bytes_wf

theorem lkMpzArith_fns_wf : ∀ f ∈ lkMpzArith_fns, f.Wf := by
  intro f hf
  simp only [lkMpzArith_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_nat_beq_wf
  · exact lk_nat_ble_wf
  · exact lk_nat_lt_wf
  · exact lk_mpz_add_u64_wf
  · exact lk_mpz_add_mpz_wf
  · exact lk_nat_succ_wf
  · exact lk_nat_add_wf
  · exact lk_nat_sub_wf
  · exact lk_nat_mul_wf
  · exact lk_nat_divmod_wf
  · exact lk_nat_div_wf
  · exact lk_nat_mod_wf
  · exact lk_nat_gcd_wf
  · exact lk_nat_pow_wf
  · exact lk_nat_bitwise_slow_wf
  · exact lk_nat_land_wf
  · exact lk_nat_lor_wf
  · exact lk_nat_lxor_wf
  · exact lk_nat_shl_wf
  · exact lk_nat_shr_wf

theorem lkMpz_fns_wf : ∀ f ∈ lkMpz_fns, f.Wf := by
  intro f hf
  simp only [lkMpz_fns, List.mem_append] at hf
  rcases hf with hc | ha
  · exact lkMpzCore_fns_wf f hc
  · exact lkMpzArith_fns_wf f ha

end

end LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
