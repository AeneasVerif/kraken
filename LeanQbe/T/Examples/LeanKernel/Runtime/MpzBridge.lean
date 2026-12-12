/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.Src.BigInt
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

/-!
# `LkMpz` <-> `LeanNat` (`BiPool`) Arbitrary-Precision Bridge

100% upstream-faithful `lean.h` (v4.37.0) `LkMpz` (`m_tag = 250`, 24B LP64 layout:
`{ LkObj m_header; i32 mp_alloc; i32 mp_size; u64 *mp_d; }`) bridged to `C0PP-M4a`
`LeanNat` (`BiPool`), preserving the exact upstream small-`Nat` threshold
`LK_MAX_SMALL_NAT = 0x7FFFFFFFFFFFFFFFULL` (`2^63 - 1`):
- `lkMpzCore`: `lk_alloc_mpz_limbs`, `lk_alloc_mpz_u64`, `lk_nat_from_u64`,
  `lk_nat_to_u64_sat`, `lk_nat_to_ln`, `lk_ln_to_nat`.
- `lkMpzArith`: `lk_nat_beq`, `lk_nat_ble`, `lk_nat_succ`, `lk_nat_add`, `lk_nat_sub`,
  `lk_nat_mul`, `lk_nat_div`, `lk_nat_mod`, `lk_nat_gcd`, `lk_nat_pow`, `lk_nat_land`,
  `lk_nat_lor`, `lk_nat_lxor`, `lk_nat_shl`, `lk_nat_shr`.
- All `21` bridge functions are acyclic, `<= 4` parameters, `0` stackalloc, `0` externs,
  `0` exits, and UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.BigNum.LeanNat.Src
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj

public section

lk_c0! lkMpzCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 bi_limb_len(BiPool *pool, u64 a);
extern u64 ln_from_u64(BiPool *pool, u64 x);
extern u64 ln_to_u64_sat(BiPool *pool, u64 a);
extern u64 ln_from_le_limbs(BiPool *pool, u64 *src, u64 nlimbs);
extern u64 ln_to_le_limbs(BiPool *pool, u64 a, u64 *dst, u64 dst_cap);

u64 lk_alloc_mpz_limbs(LkRuntime *rt, u64 *src, u64 nlimbs) {
  if (nlimbs > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  while (nlimbs > 0ULL && src[nlimbs - 1ULL] == 0ULL) {
    nlimbs = nlimbs - 1ULL;
  }
  if (nlimbs == 0ULL) {
    return 1ULL;
  }
  if (nlimbs == 1ULL && src[0] <= LK_MAX_SMALL_NAT) {
    return (src[0] << 1ULL) | 1ULL;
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
  u64 *dst = (u64 *)lp;
  u64 i = 0ULL;
  while (i < nlimbs) {
    dst[i] = src[i];
    i = i + 1ULL;
  }
  *(u64 *)zp = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_MPZ) << 56ULL);
  LkMpz *z = (LkMpz *)zp;
  z->mp_alloc = (i32)(u32)nlimbs;
  z->mp_size = (i32)(u32)nlimbs;
  z->mp_d = dst;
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
  if (z->mp_size == 1) {
    return z->mp_d[0];
  }
  return 0xFFFFFFFFFFFFFFFFULL;
}

u64 lk_nat_to_ln(BiPool *pool, u64 o) {
  if ((o & LK_SCALAR_MASK) != 0ULL) {
    return ln_from_u64(pool, o >> 1ULL);
  }
  LkMpz *z = (LkMpz *)o;
  u64 n = (u64)(u32)z->mp_size;
  return ln_from_le_limbs(pool, z->mp_d, n);
}

u64 lk_ln_to_nat(LkRuntime *rt, BiPool *pool, u64 h) {
  if (h == 0ULL) {
    return 0ULL;
  }
  u64 n = bi_limb_len(pool, h);
  if (n == 0ULL) {
    return 1ULL;
  }
  if (n == 1ULL) {
    u64 v = ln_to_u64_sat(pool, h);
    if (v <= LK_MAX_SMALL_NAT) {
      return (v << 1ULL) | 1ULL;
    }
    return lk_alloc_mpz_u64(rt, v);
  }
  if (n > 0x0FFFFFFFULL) {
    return 0ULL;
  }
  u64 lp = c0_mheap_malloc(&rt->mh, n << 3ULL);
  if (lp == 0ULL) {
    return 0ULL;
  }
  u64 zp = c0_mheap_malloc(&rt->mh, 24ULL);
  if (zp == 0ULL) {
    c0_mheap_free(&rt->mh, lp);
    return 0ULL;
  }
  u64 wr = ln_to_le_limbs(pool, h, (u64 *)lp, n);
  if (wr != n) {
    c0_mheap_free(&rt->mh, zp);
    c0_mheap_free(&rt->mh, lp);
    return 0ULL;
  }
  *(u64 *)zp = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_MPZ) << 56ULL);
  LkMpz *z = (LkMpz *)zp;
  z->mp_alloc = (i32)(u32)n;
  z->mp_size = (i32)(u32)n;
  z->mp_d = (u64 *)lp;
  rt->live_objs = rt->live_objs + 1ULL;
  rt->live_mpz_limbs = rt->live_mpz_limbs + 1ULL;
  return zp;
}
"

lk_c0! lkMpzArith "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"

extern u64 lk_alloc_mpz_u64(LkRuntime *rt, u64 val);
extern u64 lk_nat_to_ln(BiPool *pool, u64 o);
extern u64 lk_ln_to_nat(LkRuntime *rt, BiPool *pool, u64 h);
extern u64 ln_add(BiPool *pool, u64 a, u64 b);
extern u64 ln_sub(BiPool *pool, u64 a, u64 b);
extern u64 ln_mul(BiPool *pool, u64 a, u64 b);
extern u64 ln_div(BiPool *pool, u64 a, u64 b);
extern u64 ln_mod(BiPool *pool, u64 a, u64 b);
extern u64 ln_gcd(BiPool *pool, u64 a, u64 b);
extern u64 ln_pow(BiPool *pool, u64 a, u64 b);
extern u64 ln_land(BiPool *pool, u64 a, u64 b);
extern u64 ln_lor(BiPool *pool, u64 a, u64 b);
extern u64 ln_lxor(BiPool *pool, u64 a, u64 b);
extern u64 ln_shift_left(BiPool *pool, u64 a, u64 s);
extern u64 ln_shift_right(BiPool *pool, u64 a, u64 s);

u64 lk_nat_beq(BiPool *pool, u64 a, u64 b) {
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

u64 lk_nat_ble(BiPool *pool, u64 a, u64 b) {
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

u64 lk_nat_succ(LkRuntime *rt, BiPool *pool, u64 a) {
  if ((a & LK_SCALAR_MASK) != 0ULL) {
    u64 ua = a >> 1ULL;
    if (ua < LK_MAX_SMALL_NAT) {
      return ((ua + 1ULL) << 1ULL) | 1ULL;
    }
    return lk_alloc_mpz_u64(rt, 0x8000000000000000ULL);
  }
  u64 ha = lk_nat_to_ln(pool, a);
  if (ha == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_add(pool, ha, BI_ONE));
}

u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    u64 ua = a >> 1ULL;
    u64 ub = b >> 1ULL;
    if (ua <= LK_MAX_SMALL_NAT - ub) {
      return ((ua + ub) << 1ULL) | 1ULL;
    }
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_add(pool, ha, hb));
}

u64 lk_nat_sub(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  if (sa != 0ULL) {
    if (sb != 0ULL) {
      u64 ua = a >> 1ULL;
      u64 ub = b >> 1ULL;
      if (ua <= ub) {
        return 1ULL;
      }
      return ((ua - ub) << 1ULL) | 1ULL;
    }
    return 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_sub(pool, ha, hb));
}

u64 lk_nat_mul(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    u64 ua = a >> 1ULL;
    u64 ub = b >> 1ULL;
    if (ua == 0ULL) {
      return 1ULL;
    }
    if (ub <= LK_MAX_SMALL_NAT / ua) {
      return ((ua * ub) << 1ULL) | 1ULL;
    }
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_mul(pool, ha, hb));
}

u64 lk_nat_div(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (b == 1ULL) {
    return 1ULL;
  }
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) / (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_div(pool, ha, hb));
}

u64 lk_nat_mod(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (b == 1ULL) {
    if ((a & LK_SCALAR_MASK) != 0ULL) {
      return a;
    }
  } else if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) % (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_mod(pool, ha, hb));
}

u64 lk_nat_gcd(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_gcd(pool, ha, hb));
}

u64 lk_nat_pow(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_pow(pool, ha, hb));
}

u64 lk_nat_land(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) & (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_land(pool, ha, hb));
}

u64 lk_nat_lor(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) | (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_lor(pool, ha, hb));
}

u64 lk_nat_lxor(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    return (((a >> 1ULL) ^ (b >> 1ULL)) << 1ULL) | 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_lxor(pool, ha, hb));
}

u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_shift_left(pool, ha, hb));
}

u64 lk_nat_shr(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (((a & b) & LK_SCALAR_MASK) != 0ULL) {
    u64 ub = b >> 1ULL;
    if (ub >= 64ULL) {
      return 1ULL;
    }
    return (((a >> 1ULL) >> ub) << 1ULL) | 1ULL;
  }
  u64 ha = lk_nat_to_ln(pool, a);
  u64 hb = lk_nat_to_ln(pool, b);
  if (ha == 0ULL || hb == 0ULL) {
    return 0ULL;
  }
  return lk_ln_to_nat(rt, pool, ln_shift_right(pool, ha, hb));
}
"

/-- All `LkMpz` bridge functions (`6` core + `15` arithmetic = `21` functions). -/
@[expose] def lkMpz_fns : List Fn :=
  lkMpzCore_fns ++ lkMpzArith_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `C0MultiHeap` (`35`) + `LeanNat` (`52`)
+ `LeanObj` (`66`) + `MpzBridge` (`21`) = `174` functions (`0` externs, `0` exits). -/
@[expose] def lkMpzBridgeMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ leanNatMod.fns ++ lkObj_fns ++ lkMpz_fns
    externs := []
    exits := [] }

end

#guard lkMpzCore_fns.length == 6
#guard lkMpzArith_fns.length == 15
#guard lkMpz_fns.length == 21
#guard lkMpzBridgeMod.fns.length == 174
#guard (lkMpzBridgeMod.fns.map Fn.name).eraseDups.length == 174
#guard lkMpzBridgeMod.checkAcyclic == true
#guard lkMpz_fns.all (fun f => f.as.length <= 4)

public section

theorem lkMpzBridgeMod_checkAcyclic : lkMpzBridgeMod.checkAcyclic = true := by
  t_kernel_rfl

theorem lkMpzCore_fns_wf : ∀ f ∈ lkMpzCore_fns, f.Wf := by
  intro f hf
  simp only [lkMpzCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_alloc_mpz_limbs_wf
  · exact lk_alloc_mpz_u64_wf
  · exact lk_nat_from_u64_wf
  · exact lk_nat_to_u64_sat_wf
  · exact lk_nat_to_ln_wf
  · exact lk_ln_to_nat_wf

theorem lkMpzArith_fns_wf : ∀ f ∈ lkMpzArith_fns, f.Wf := by
  intro f hf
  simp only [lkMpzArith_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact lk_nat_beq_wf
  · exact lk_nat_ble_wf
  · exact lk_nat_succ_wf
  · exact lk_nat_add_wf
  · exact lk_nat_sub_wf
  · exact lk_nat_mul_wf
  · exact lk_nat_div_wf
  · exact lk_nat_mod_wf
  · exact lk_nat_gcd_wf
  · exact lk_nat_pow_wf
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
