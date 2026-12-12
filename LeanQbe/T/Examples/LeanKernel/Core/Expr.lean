/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level

/-!
# Upstream-Faithful Lean `4.37.0` 12-Kind `Expr` & `Expr.Data` (`Examples/LeanKernel/Core/Expr`)

100% LP64 byte-for-byte faithful port of Lean `4.37.0-nightly-2026-11-08` `Expr`, `Literal`,
`BinderInfo`, and 64-bit `Expr.Data` (`Lean/Expr.lean:20-516`, `src/kernel/expr.{h,cpp}`,
`libleancpp.a:expr.cpp.o`):
- All **12** `Expr` constructors (`0..11`): `bvar`, `fvar`, `mvar`, `sort`, `const`, `app`,
  `lam`, `forallE`, `letE`, `lit`, `mdata`, `proj`.
- Exact 64-bit `Expr.Data` stored at scalar byte offset `+0` (`o + 8 + 8 * num_objs`):
  - `hash[0..31]` (`32` bits)
  - `approxDepth[32..39]` (`8` bits, clamped at `255`)
  - `hasFVar[40]`, `hasExprMVar[41]`, `hasLevelMVar[42]`, `hasLevelParam[43]`
  - `looseBVarRange[44..63]` (`20` bits, max `1048575 = 0xFFFFF`)
- Exact `BinderInfo` (`0..3`) at scalar offset `+8` on `lam`/`forallE` (`scalar_sz = 9, cs_sz = 48`)
  and `nondep` (`0`/`1`) at scalar offset `+8` on `letE` (`scalar_sz = 9, cs_sz = 56`).
- Both `Literal` constructors: `natVal` (`tag = 0, num_objs = 1, scalar_sz = 0`) and `strVal`
  (`tag = 1, num_objs = 1, scalar_sz = 0`).
- Upstream-faithful C++0 transparent `.regHandle` hierarchy (`cpp0_header! "lk_core_cpp.hpp"`):
  `lean::name`, `lean::level`, `lean::expr`, and `lean::list_ref<T>` inheriting from
  `lean::object_ref` (`sizeof == 8`, full `const object_ref &` upcasts via `C0PP-M4c`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Expr

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level

public section

c0_header! "lk_expr.h" "
#ifndef LK_EXPR_H
#define LK_EXPR_H

#define LK_EXPR_BVAR              0u
#define LK_EXPR_FVAR              1u
#define LK_EXPR_MVAR              2u
#define LK_EXPR_SORT              3u
#define LK_EXPR_CONST             4u
#define LK_EXPR_APP               5u
#define LK_EXPR_LAM               6u
#define LK_EXPR_FORALLE           7u
#define LK_EXPR_LETE              8u
#define LK_EXPR_LIT               9u
#define LK_EXPR_MDATA             10u
#define LK_EXPR_PROJ              11u

#define LK_BI_DEFAULT             0u
#define LK_BI_IMPLICIT            1u
#define LK_BI_STRICT_IMPLICIT     2u
#define LK_BI_INST_IMPLICIT       3u

#define LK_LIT_NAT                0u
#define LK_LIT_STR                1u

#define LK_EXPR_FLAG_FVAR         1u
#define LK_EXPR_FLAG_EXPR_MVAR    2u
#define LK_EXPR_FLAG_LEVEL_MVAR   4u
#define LK_EXPR_FLAG_LEVEL_PARAM  8u
#define LK_EXPR_FLAGS_MASK        0x00000F0000000000ULL
#define LK_EXPR_MAX_BVR           0xFFFFFULL
#define LK_EXPR_MAX_DEPTH         255u

#define LK_EXPR_BINDER_DATA_OFF   24u
#define LK_EXPR_BINDER_BI_OFF     32u
#define LK_EXPR_LET_DATA_OFF      32u
#define LK_EXPR_LET_NONDEP_OFF    40u

#endif
"

lk_c0! lkExprCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"

extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_expr_data(u64 o);
extern u64 lk_mix_hash(u64 h, u64 k);
extern u32 lk_mix_hash32(u32 h, u32 k);
extern u64 lk_string_hash(u64 s);
extern u32 lk_string_eq(u64 a, u64 b);
extern u64 lk_nat_hash(u64 n);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_name_hash(u64 n);
extern u64 lk_level_data(u64 u);
extern u64 lk_level_hash(u64 u);
extern u32 lk_level_has_mvar(u64 u);
extern u32 lk_level_has_param(u64 u);

u64 lk_expr_mk_data(u32 h, u64 bvr, u32 approx_depth, u32 flags) {
  u32 d = (approx_depth > LK_EXPR_MAX_DEPTH) ? LK_EXPR_MAX_DEPTH : approx_depth;
  u64 b = (bvr > LK_EXPR_MAX_BVR) ? LK_EXPR_MAX_BVR : bvr;
  u64 w = (u64)h;
  w = w | (((u64)d) << 32ULL);
  w = w | (((u64)(flags & 15u)) << 40ULL);
  w = w | (b << 44ULL);
  return w;
}

u64 lk_expr_mk_app_data(u64 f_data, u64 a_data) {
  u64 fd = (f_data >> 32ULL) & 255ULL;
  u64 ad = (a_data >> 32ULL) & 255ULL;
  u64 md = (fd > ad) ? fd : ad;
  u64 d = (md < 254ULL) ? (md + 1ULL) : 255ULL;
  u64 fb = f_data >> 44ULL;
  u64 ab = a_data >> 44ULL;
  u64 bvr = (fb > ab) ? fb : ab;
  u32 h = lk_mix_hash32((u32)f_data, (u32)a_data);
  u64 fl = (f_data | a_data) & LK_EXPR_FLAGS_MASK;
  return ((u64)h) | (d << 32ULL) | fl | (bvr << 44ULL);
}

u32 lk_expr_hash(u64 e) {
  return (u32)lk_expr_data(e);
}

u32 lk_expr_approx_depth(u64 e) {
  return (u32)((lk_expr_data(e) >> 32ULL) & 255ULL);
}

u32 lk_expr_has_fvar(u64 e) {
  return (u32)((lk_expr_data(e) >> 40ULL) & 1ULL);
}

u32 lk_expr_has_expr_mvar(u64 e) {
  return (u32)((lk_expr_data(e) >> 41ULL) & 1ULL);
}

u32 lk_expr_has_level_mvar(u64 e) {
  return (u32)((lk_expr_data(e) >> 42ULL) & 1ULL);
}

u32 lk_expr_has_level_param(u64 e) {
  return (u32)((lk_expr_data(e) >> 43ULL) & 1ULL);
}

u32 lk_expr_has_mvar(u64 e) {
  u64 d = lk_expr_data(e);
  return (((d >> 41ULL) & 3ULL) != 0ULL) ? 1u : 0u;
}

u64 lk_expr_loose_bvar_range(u64 e) {
  return lk_expr_data(e) >> 44ULL;
}

u32 lk_expr_has_loose_bvars(u64 e) {
  return ((lk_expr_data(e) >> 44ULL) != 0ULL) ? 1u : 0u;
}

u32 lk_expr_binder_info(u64 e) {
  u32 t = lk_obj_tag(e);
  if (t == LK_EXPR_LAM || t == LK_EXPR_FORALLE) {
    return lk_ctor_get_uint8(e, LK_EXPR_BINDER_BI_OFF);
  }
  return LK_BI_DEFAULT;
}

u32 lk_expr_let_nondep(u64 e) {
  if (lk_obj_tag(e) == LK_EXPR_LETE) {
    return lk_ctor_get_uint8(e, LK_EXPR_LET_NONDEP_OFF);
  }
  return 0u;
}

u64 lk_lit_mk_nat(LkRuntime *rt, u64 n) {
  u64 o = lk_alloc_ctor(rt, LK_LIT_NAT, 1u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, n);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, n);
  return o;
}

u64 lk_lit_mk_str(LkRuntime *rt, u64 s) {
  u64 o = lk_alloc_ctor(rt, LK_LIT_STR, 1u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, s);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, s);
  return o;
}

u64 lk_lit_hash(u64 l) {
  if (lk_obj_tag(l) == LK_LIT_NAT) {
    return lk_nat_hash(lk_ctor_get(l, 0u));
  }
  return lk_string_hash(lk_ctor_get(l, 0u));
}

u32 lk_lit_eq(BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  u32 ta = lk_obj_tag(a);
  if (ta != lk_obj_tag(b)) {
    return 0u;
  }
  if (ta == LK_LIT_NAT) {
    return (lk_nat_beq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 0ULL) ? 1u : 0u;
  }
  return lk_string_eq(lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
}

u64 lk_list_level_hash(u64 us) {
  u64 h = 7ULL;
  while ((us & LK_SCALAR_MASK) == 0ULL) {
    h = lk_mix_hash(h, lk_level_hash(lk_ctor_get(us, 0u)));
    us = lk_ctor_get(us, 1u);
  }
  return h;
}

u32 lk_list_level_flags(u64 us) {
  u32 fl = 0u;
  while ((us & LK_SCALAR_MASK) == 0ULL) {
    u64 u = lk_ctor_get(us, 0u);
    if (lk_level_has_mvar(u) != 0u) {
      fl = fl | LK_EXPR_FLAG_LEVEL_MVAR;
    }
    if (lk_level_has_param(u) != 0u) {
      fl = fl | LK_EXPR_FLAG_LEVEL_PARAM;
    }
    us = lk_ctor_get(us, 1u);
  }
  return fl;
}
"

lk_c0! lkExprCtors "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"

extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_expr_data(u64 o);
extern u64 lk_mix_hash(u64 h, u64 k);
extern u32 lk_mix_hash32(u32 h, u32 k);
extern u64 lk_nat_hash(u64 n);
extern u64 lk_name_hash(u64 n);
extern u64 lk_level_hash(u64 u);
extern u32 lk_level_has_mvar(u64 u);
extern u32 lk_level_has_param(u64 u);
extern u64 lk_lit_hash(u64 l);
extern u64 lk_list_level_hash(u64 us);
extern u32 lk_list_level_flags(u64 us);
extern u64 lk_expr_mk_data(u32 h, u64 bvr, u32 approx_depth, u32 flags);
extern u64 lk_expr_mk_app_data(u64 f_data, u64 a_data);

u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx) {
  if ((idx & LK_SCALAR_MASK) == 0ULL) {
    (void)lk_dec(rt, idx);
    return 0ULL;
  }
  u64 iv = idx >> 1ULL;
  if (iv >= LK_EXPR_MAX_BVR) {
    return 0ULL;
  }
  u32 h = (u32)lk_mix_hash(7ULL, iv);
  u64 data = lk_expr_mk_data(h, iv + 1ULL, 0u, 0u);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_BVAR, 1u, 8u);
  if (o == 0ULL) {
    return 0ULL;
  }
  lk_ctor_set(o, 0u, idx);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_expr_mk_fvar(LkRuntime *rt, u64 id) {
  u32 h = (u32)lk_mix_hash(13ULL, lk_mix_hash(0ULL, lk_name_hash(id)));
  u64 data = lk_expr_mk_data(h, 0ULL, 0u, LK_EXPR_FLAG_FVAR);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_FVAR, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, id);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, id);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_expr_mk_mvar(LkRuntime *rt, u64 id) {
  u32 h = (u32)lk_mix_hash(17ULL, lk_mix_hash(0ULL, lk_name_hash(id)));
  u64 data = lk_expr_mk_data(h, 0ULL, 0u, LK_EXPR_FLAG_EXPR_MVAR);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_MVAR, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, id);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, id);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_expr_mk_sort(LkRuntime *rt, u64 u) {
  u32 h = (u32)lk_mix_hash(11ULL, lk_level_hash(u));
  u32 fl = 0u;
  if (lk_level_has_mvar(u) != 0u) {
    fl = fl | LK_EXPR_FLAG_LEVEL_MVAR;
  }
  if (lk_level_has_param(u) != 0u) {
    fl = fl | LK_EXPR_FLAG_LEVEL_PARAM;
  }
  u64 data = lk_expr_mk_data(h, 0ULL, 0u, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_SORT, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, u);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, u);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us) {
  u32 h = (u32)lk_mix_hash(5ULL, lk_mix_hash(lk_name_hash(name), lk_list_level_hash(us)));
  u32 fl = lk_list_level_flags(us);
  u64 data = lk_expr_mk_data(h, 0ULL, 0u, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_CONST, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, us);
  lk_ctor_set_uint64(o, 16u, data);
  return o;
}

u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg) {
  u64 data = lk_expr_mk_app_data(lk_expr_data(fn), lk_expr_data(arg));
  u64 o = lk_alloc_ctor(rt, LK_EXPR_APP, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, fn);
    (void)lk_dec(rt, arg);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, fn);
  lk_ctor_set(o, 1u, arg);
  lk_ctor_set_uint64(o, 16u, data);
  return o;
}

u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi) {
  u64 td = lk_expr_data(ty);
  u64 bd = lk_expr_data(body);
  u32 h = lk_mix_hash32(lk_mix_hash32(29u, (u32)td), (u32)bd);
  u64 tb = td >> 44ULL;
  u64 bb_raw = bd >> 44ULL;
  u64 bb = (bb_raw > 0ULL) ? (bb_raw - 1ULL) : 0ULL;
  u64 bvr = (tb > bb) ? tb : bb;
  u32 td_d = (u32)((td >> 32ULL) & 255ULL);
  u32 bd_d = (u32)((bd >> 32ULL) & 255ULL);
  u32 dp = ((td_d > bd_d) ? td_d : bd_d) + 1u;
  u32 fl = (u32)(((td | bd) >> 40ULL) & 15ULL);
  u64 data = lk_expr_mk_data(h, bvr, dp, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_LAM, 3u, 9u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, ty);
    (void)lk_dec(rt, body);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, ty);
  lk_ctor_set(o, 2u, body);
  lk_ctor_set_uint64(o, LK_EXPR_BINDER_DATA_OFF, data);
  lk_ctor_set_uint8(o, LK_EXPR_BINDER_BI_OFF, bi & 3u);
  return o;
}

u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi) {
  u64 td = lk_expr_data(ty);
  u64 bd = lk_expr_data(body);
  u32 h = lk_mix_hash32(lk_mix_hash32(31u, (u32)td), (u32)bd);
  u64 tb = td >> 44ULL;
  u64 bb_raw = bd >> 44ULL;
  u64 bb = (bb_raw > 0ULL) ? (bb_raw - 1ULL) : 0ULL;
  u64 bvr = (tb > bb) ? tb : bb;
  u32 td_d = (u32)((td >> 32ULL) & 255ULL);
  u32 bd_d = (u32)((bd >> 32ULL) & 255ULL);
  u32 dp = ((td_d > bd_d) ? td_d : bd_d) + 1u;
  u32 fl = (u32)(((td | bd) >> 40ULL) & 15ULL);
  u64 data = lk_expr_mk_data(h, bvr, dp, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_FORALLE, 3u, 9u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, ty);
    (void)lk_dec(rt, body);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, ty);
  lk_ctor_set(o, 2u, body);
  lk_ctor_set_uint64(o, LK_EXPR_BINDER_DATA_OFF, data);
  lk_ctor_set_uint8(o, LK_EXPR_BINDER_BI_OFF, bi & 3u);
  return o;
}

u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nondep) {
  u64 td = lk_expr_data(ty);
  u64 vd = lk_expr_data(val);
  u64 bd = lk_expr_data(body);
  u32 nd = (nondep != 0u) ? 1u : 0u;
  u32 seed = (nd != 0u) ? 41u : 37u;
  u32 h = lk_mix_hash32(lk_mix_hash32(lk_mix_hash32(seed, (u32)td), (u32)vd), (u32)bd);
  u64 tb = td >> 44ULL;
  u64 vb = vd >> 44ULL;
  u64 bb_raw = bd >> 44ULL;
  u64 bb = (bb_raw > 0ULL) ? (bb_raw - 1ULL) : 0ULL;
  u64 m1 = (tb > vb) ? tb : vb;
  u64 bvr = (m1 > bb) ? m1 : bb;
  u32 td_d = (u32)((td >> 32ULL) & 255ULL);
  u32 vd_d = (u32)((vd >> 32ULL) & 255ULL);
  u32 bd_d = (u32)((bd >> 32ULL) & 255ULL);
  u32 d1 = (td_d > vd_d) ? td_d : vd_d;
  u32 dp = ((d1 > bd_d) ? d1 : bd_d) + 1u;
  u32 fl = (u32)(((td | vd | bd) >> 40ULL) & 15ULL);
  u64 data = lk_expr_mk_data(h, bvr, dp, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_LETE, 4u, 9u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    (void)lk_dec(rt, ty);
    (void)lk_dec(rt, val);
    (void)lk_dec(rt, body);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set(o, 1u, ty);
  lk_ctor_set(o, 2u, val);
  lk_ctor_set(o, 3u, body);
  lk_ctor_set_uint64(o, LK_EXPR_LET_DATA_OFF, data);
  lk_ctor_set_uint8(o, LK_EXPR_LET_NONDEP_OFF, nd);
  return o;
}

u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit) {
  u32 h = (u32)lk_mix_hash(3ULL, lk_lit_hash(lit));
  u64 data = lk_expr_mk_data(h, 0ULL, 0u, 0u);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_LIT, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, lit);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, lit);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e) {
  u64 ed = lk_expr_data(e);
  u32 h = lk_mix_hash32(19u, (u32)ed);
  u64 bvr = ed >> 44ULL;
  u32 dp = ((u32)((ed >> 32ULL) & 255ULL)) + 1u;
  u32 fl = (u32)((ed >> 40ULL) & 15ULL);
  u64 data = lk_expr_mk_data(h, bvr, dp, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_MDATA, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, md);
    (void)lk_dec(rt, e);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, md);
  lk_ctor_set(o, 1u, e);
  lk_ctor_set_uint64(o, 16u, data);
  return o;
}

u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e) {
  u64 ed = lk_expr_data(e);
  u32 pfx_h = (u32)lk_mix_hash(23ULL, lk_mix_hash(lk_name_hash(sname), lk_nat_hash(idx)));
  u32 h = lk_mix_hash32(pfx_h, (u32)ed);
  u64 bvr = ed >> 44ULL;
  u32 dp = ((u32)((ed >> 32ULL) & 255ULL)) + 1u;
  u32 fl = (u32)((ed >> 40ULL) & 15ULL);
  u64 data = lk_expr_mk_data(h, bvr, dp, fl);
  u64 o = lk_alloc_ctor(rt, LK_EXPR_PROJ, 3u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, sname);
    (void)lk_dec(rt, idx);
    (void)lk_dec(rt, e);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, sname);
  lk_ctor_set(o, 1u, idx);
  lk_ctor_set(o, 2u, e);
  lk_ctor_set_uint64(o, 24u, data);
  return o;
}
"

cpp0_header! "lk_core_cpp.hpp" "
#ifndef LK_CORE_CPP_HPP
#define LK_CORE_CPP_HPP

#include \"lk_object_ref.hpp\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"

extern \"C\" {
  u64 lk_name_hash(u64 n);
  u64 lk_level_data(u64 u);
  u64 lk_level_hash(u64 u);
  u32 lk_level_has_mvar(u64 u);
  u32 lk_level_has_param(u64 u);
  u64 lk_expr_data(u64 e);
  u32 lk_expr_hash(u64 e);
  u32 lk_expr_approx_depth(u64 e);
  u32 lk_expr_has_fvar(u64 e);
  u32 lk_expr_has_expr_mvar(u64 e);
  u32 lk_expr_has_level_mvar(u64 e);
  u32 lk_expr_has_level_param(u64 e);
  u64 lk_expr_loose_bvar_range(u64 e);
  u32 lk_expr_binder_info(u64 e);
  u32 lk_expr_let_nondep(u64 e);
}

namespace lean {

class name : public object_ref {
public:
  using object_ref::object_ref;
  inline bool is_anonymous(void) const { return is_scalar(); }
  inline u64 hash(void) const { return lk_name_hash(raw()); }
};

class level : public object_ref {
public:
  using object_ref::object_ref;
  inline bool is_zero(void) const { return is_scalar(); }
  inline u64 data(void) const { return lk_level_data(raw()); }
  inline u64 hash(void) const { return lk_level_hash(raw()); }
  inline bool has_mvar(void) const { return lk_level_has_mvar(raw()) != 0u; }
  inline bool has_param(void) const { return lk_level_has_param(raw()) != 0u; }
};

class expr : public object_ref {
public:
  using object_ref::object_ref;
  inline u64 data(void) const { return lk_expr_data(raw()); }
  inline u32 hash(void) const { return lk_expr_hash(raw()); }
  inline u32 approx_depth(void) const { return lk_expr_approx_depth(raw()); }
  inline bool has_fvar(void) const { return lk_expr_has_fvar(raw()) != 0u; }
  inline bool has_expr_mvar(void) const { return lk_expr_has_expr_mvar(raw()) != 0u; }
  inline bool has_level_mvar(void) const { return lk_expr_has_level_mvar(raw()) != 0u; }
  inline bool has_level_param(void) const { return lk_expr_has_level_param(raw()) != 0u; }
  inline u64 loose_bvar_range(void) const { return lk_expr_loose_bvar_range(raw()); }
  inline bool has_loose_bvars(void) const { return loose_bvar_range() > 0ULL; }
  inline u32 binder_info(void) const { return lk_expr_binder_info(raw()); }
  inline bool let_nondep(void) const { return lk_expr_let_nondep(raw()) != 0u; }
};

template <typename T>
class list_ref : public object_ref {
public:
  using object_ref::object_ref;
  inline bool is_nil(void) const { return is_scalar(); }
};

static_assert(sizeof(name) == 8ULL, \"name must be 8-byte regHandle\");
static_assert(sizeof(level) == 8ULL, \"level must be 8-byte regHandle\");
static_assert(sizeof(expr) == 8ULL, \"expr must be 8-byte regHandle\");
static_assert(sizeof(list_ref<level>) == 8ULL, \"list_ref must be 8-byte regHandle\");

/* 16-byte copyable + movable owning RAII handles (safe for `m_rc == 1` in `expected`/`TRY`). */
class rt_name : public rt_ref {
public:
  using rt_ref::rt_ref;
  inline bool is_anonymous(void) const { return is_scalar(); }
  inline u64 hash(void) const { return lk_name_hash(raw()); }
};

class rt_level : public rt_ref {
public:
  using rt_ref::rt_ref;
  inline bool is_zero(void) const { return is_scalar(); }
  inline u64 data(void) const { return lk_level_data(raw()); }
  inline u64 hash(void) const { return lk_level_hash(raw()); }
  inline bool has_mvar(void) const { return lk_level_has_mvar(raw()) != 0u; }
  inline bool has_param(void) const { return lk_level_has_param(raw()) != 0u; }
};

class rt_expr : public rt_ref {
public:
  using rt_ref::rt_ref;
  inline u64 data(void) const { return lk_expr_data(raw()); }
  inline u32 hash(void) const { return lk_expr_hash(raw()); }
  inline u32 approx_depth(void) const { return lk_expr_approx_depth(raw()); }
  inline bool has_fvar(void) const { return lk_expr_has_fvar(raw()) != 0u; }
  inline bool has_expr_mvar(void) const { return lk_expr_has_expr_mvar(raw()) != 0u; }
  inline bool has_level_mvar(void) const { return lk_expr_has_level_mvar(raw()) != 0u; }
  inline bool has_level_param(void) const { return lk_expr_has_level_param(raw()) != 0u; }
  inline u64 loose_bvar_range(void) const { return lk_expr_loose_bvar_range(raw()); }
  inline bool has_loose_bvars(void) const { return loose_bvar_range() > 0ULL; }
  inline u32 binder_info(void) const { return lk_expr_binder_info(raw()); }
  inline bool let_nondep(void) const { return lk_expr_let_nondep(raw()) != 0u; }
};

static_assert(sizeof(rt_name) == 16ULL, \"rt_name must be 16B\");
static_assert(sizeof(rt_level) == 16ULL, \"rt_level must be 16B\");
static_assert(sizeof(rt_expr) == 16ULL, \"rt_expr must be 16B\");

inline bool is_eqp(const object_ref & a, const object_ref & b) {
  return a.raw() == b.raw();
}

inline bool is_shared_ref(const object_ref & a) {
  return a.is_shared();
}

} // namespace lean

#endif
"

lk_cpp0! lkCoreCppWrap "
#include \"c0_growable_alloc.h\"
#include \"lk_core_cpp.hpp\"

extern \"C\" u64 lk_cpp_core_upcast_check(u64 raw_e, u64 raw_l, u64 raw_n) {
  lean::expr e(raw_e, true);
  lean::expr e2 = e;
  lean::level l(raw_l, true);
  lean::name n(raw_n, true);
  if (!lean::is_eqp(e, e2)) {
    return 0ULL;
  }
  if (!lean::is_shared_ref(e)) {
    return 0ULL;
  }
  u64 acc = static_cast<u64>(e.hash()) ^ l.hash() ^ n.hash();
  return acc | 1ULL;
}
"

/-- All `Expr` data/accessor/literal/constructor C0 functions (`19 + 12 = 31` functions). -/
@[expose] def lkExpr_fns : List Fn :=
  lkExprCore_fns ++ lkExprCtors_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkLevelMod` + `lkExpr_fns`. -/
@[expose] def lkExprMod : LeanQbe.T.Module :=
  { fns := lkLevelMod.fns ++ lkExpr_fns, externs := [], exits := [] }

end

#guard lkExprCore_fns.length == 19
#guard lkExprCtors_fns.length == 12
#guard lkExpr_fns.length == 31
#guard (lkExprMod.fns.map Fn.name).eraseDups.length == lkExprMod.fns.length
#guard lkExprMod.checkAcyclic == true
#guard lkExpr_fns.all (fun f => f.as.length <= 6)

public section

theorem lkExprMod_checkAcyclic : lkExprMod.checkAcyclic = true := by t_kernel_rfl

theorem lkExprCore_fns_wf : ∀ f ∈ lkExprCore_fns, f.Wf := by
  intro f hf
  simp only [lkExprCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_mk_data_wf
  · exact lk_expr_mk_app_data_wf
  · exact lk_expr_hash_wf
  · exact lk_expr_approx_depth_wf
  · exact lk_expr_has_fvar_wf
  · exact lk_expr_has_expr_mvar_wf
  · exact lk_expr_has_level_mvar_wf
  · exact lk_expr_has_level_param_wf
  · exact lk_expr_has_mvar_wf
  · exact lk_expr_loose_bvar_range_wf
  · exact lk_expr_has_loose_bvars_wf
  · exact lk_expr_binder_info_wf
  · exact lk_expr_let_nondep_wf
  · exact lk_lit_mk_nat_wf
  · exact lk_lit_mk_str_wf
  · exact lk_lit_hash_wf
  · exact lk_lit_eq_wf
  · exact lk_list_level_hash_wf
  · exact lk_list_level_flags_wf

theorem lkExprCtors_fns_wf : ∀ f ∈ lkExprCtors_fns, f.Wf := by
  intro f hf
  simp only [lkExprCtors_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_mk_bvar_wf
  · exact lk_expr_mk_fvar_wf
  · exact lk_expr_mk_mvar_wf
  · exact lk_expr_mk_sort_wf
  · exact lk_expr_mk_const_wf
  · exact lk_expr_mk_app_wf
  · exact lk_expr_mk_lam_wf
  · exact lk_expr_mk_forall_wf
  · exact lk_expr_mk_let_wf
  · exact lk_expr_mk_lit_wf
  · exact lk_expr_mk_mdata_wf
  · exact lk_expr_mk_proj_wf

theorem lkExpr_fns_wf : ∀ f ∈ lkExpr_fns, f.Wf := by
  intro f hf
  simp only [lkExpr_fns, List.mem_append] at hf
  rcases hf with hc | hk
  · exact lkExprCore_fns_wf f hc
  · exact lkExprCtors_fns_wf f hk

end

end LeanQbe.T.Examples.LeanKernel.Core.Expr
