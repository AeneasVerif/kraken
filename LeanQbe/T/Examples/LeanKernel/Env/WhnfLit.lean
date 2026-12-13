/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.WP
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment

/-!
# WHNF Header, Literal Conversion, `Nat.*` Bounds, & Delta Unfolding (`Env/WhnfLit`)

Provides `c0_header! "lk_whnf.h"` (`LkWhnfCacheEntry`, `LkWhnfCache`, `LkWhnfCtx`, error codes,
and `4.37.0` `Nat` size bounds) together with `lkWhnfLitUnfold` (`16` C0 functions):
- UTF-8 validated `lk_str_lit_to_ctor` (overlong, surrogate, continuation, and `<= 0x10FFFF`
  checks matching `utf8.cpp:74-118`) and `lk_nat_lit_to_ctor`.
- Upstream `4.37.0` `lk_nat_size_in_bytes` + `lk_nat_op_size_ok` (`UINT_MAX`, `128 MB`,
  `0 <<< huge = 0`, `0^e` / `1^e` for `e <= UINT_MAX`), `lk_is_str_oflist_app`, and all `15`
  kernel `Nat.*` reductions.
- `lk_unfold_definition` (`defnInfo` and `thmInfo`, matching `declaration.h:447`,
  `type_checker.cpp:548`) and `lk_known_proof_type`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.WhnfLit

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment

public section

c0_header! "lk_whnf.h" "
#ifndef LK_WHNF_H
#define LK_WHNF_H

#include \"lk_env.h\"

#define LK_NON_GROUND_MASK      0xFFFFFF0000000000ULL
#define LK_EXPR_HAS_FVAR_BIT    0x0000010000000000ULL
#define LK_WHNF_DEFAULT_FUEL    100000ULL
#define LK_NAT_MAX_SIZE         134217728ULL
#define LK_NAT_UINT_MAX         0xFFFFFFFFULL

#define LK_WHNF_ERR_OK          0u
#define LK_WHNF_ERR_OOM         1u
#define LK_WHNF_ERR_FUEL        2u
#define LK_WHNF_ERR_NAT_TOO_BIG 3u

#define LK_DEFEQ_FALSE          0u
#define LK_DEFEQ_TRUE           1u
#define LK_DEFEQ_OOM            2u
#define LK_DEFEQ_FUEL           3u
#define LK_DEFEQ_NAT_TOO_BIG    4u

#define LK_NAT_OP_NONE          0u
#define LK_NAT_OP_SUCC          1u
#define LK_NAT_OP_ADD           2u
#define LK_NAT_OP_SUB           3u
#define LK_NAT_OP_MUL           4u
#define LK_NAT_OP_DIV           5u
#define LK_NAT_OP_MOD           6u
#define LK_NAT_OP_GCD           7u
#define LK_NAT_OP_POW           8u
#define LK_NAT_OP_BEQ           9u
#define LK_NAT_OP_BLE           10u
#define LK_NAT_OP_LAND          11u
#define LK_NAT_OP_LOR           12u
#define LK_NAT_OP_XOR           13u
#define LK_NAT_OP_SHL           14u
#define LK_NAT_OP_SHR           15u
#define LK_NAT_OP_ZERO          16u

typedef struct {
  u64 key;
  u64 val;
  u64 state;
} LkWhnfCacheEntry;

typedef struct {
  LkWhnfCacheEntry *entries;
  u64               cap;
  u64               len;
} LkWhnfCache;

typedef struct {
  LkEnv       *env;
  LkWhnfCache  whnf_cache;
  LkPtrPairSet defeq_cache;
  u64          fuel;
  u32          last_err;
  u32          use_cache;
  u32          proof_irrel_ok;
  u32          cached_pi;
  LkEnv       *cached_env;
  u64          cached_ver;
} LkWhnfCtx;

_Static_assert(sizeof(LkWhnfCacheEntry) == 24, \"LkWhnfCacheEntry size\");
_Static_assert(offsetof(LkWhnfCacheEntry, key) == 0, \"LkWhnfCacheEntry.key\");
_Static_assert(offsetof(LkWhnfCacheEntry, val) == 8, \"LkWhnfCacheEntry.val\");
_Static_assert(offsetof(LkWhnfCacheEntry, state) == 16, \"LkWhnfCacheEntry.state\");

_Static_assert(sizeof(LkWhnfCache) == 24, \"LkWhnfCache size\");
_Static_assert(offsetof(LkWhnfCache, entries) == 0, \"LkWhnfCache.entries\");
_Static_assert(offsetof(LkWhnfCache, cap) == 8, \"LkWhnfCache.cap\");
_Static_assert(offsetof(LkWhnfCache, len) == 16, \"LkWhnfCache.len\");

_Static_assert(sizeof(LkWhnfCtx) == 96, \"LkWhnfCtx size\");
_Static_assert(offsetof(LkWhnfCtx, env) == 0, \"LkWhnfCtx.env\");
_Static_assert(offsetof(LkWhnfCtx, whnf_cache) == 8, \"LkWhnfCtx.whnf_cache\");
_Static_assert(offsetof(LkWhnfCtx, defeq_cache) == 32, \"LkWhnfCtx.defeq_cache\");
_Static_assert(offsetof(LkWhnfCtx, fuel) == 56, \"LkWhnfCtx.fuel\");
_Static_assert(offsetof(LkWhnfCtx, last_err) == 64, \"LkWhnfCtx.last_err\");
_Static_assert(offsetof(LkWhnfCtx, use_cache) == 68, \"LkWhnfCtx.use_cache\");
_Static_assert(offsetof(LkWhnfCtx, proof_irrel_ok) == 72, \"LkWhnfCtx.proof_irrel_ok\");
_Static_assert(offsetof(LkWhnfCtx, cached_pi) == 76, \"LkWhnfCtx.cached_pi\");
_Static_assert(offsetof(LkWhnfCtx, cached_env) == 80, \"LkWhnfCtx.cached_env\");
_Static_assert(offsetof(LkWhnfCtx, cached_ver) == 88, \"LkWhnfCtx.cached_ver\");

#endif
"

lk_c0! lkWhnfLitUnfold "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_whnf.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_string_size(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_ble(BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_succ(LkRuntime *rt, BiPool *pool, u64 a);
extern u64 lk_nat_add(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_sub(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_mul(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_div(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_mod(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_gcd(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_pow(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_land(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_lor(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_lxor(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shl(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_nat_shr(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_name_anon(void);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_list_nil(void);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_zero(void);
extern u64 lk_lit_mk_nat(LkRuntime *rt, u64 n);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lit(LkRuntime *rt, u64 lit);
extern u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
extern u32 lk_cinfo_kind(u64 ci);
extern u64 lk_cinfo_val(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_cinfo_type(u64 ci);
extern u64 lk_cinfo_value_or_null(u64 ci, u32 allow_opaque);
extern u64 lk_list_length(u64 xs);
extern u64 lk_cinfo_num_lparams(u64 ci);
extern u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_cinfo_can_unfold(u64 ci, u64 us);

u32 lk_str_eq_u64_le(u64 s, u64 len, u64 w0, u64 w1) {
  if (lk_string_size(s) != len + 1ULL) {
    return 0u;
  }
  u64 i = 0ULL;
  while (i < len) {
    u32 want = (i < 8ULL)
      ? (u32)((w0 >> (i << 3ULL)) & 255ULL)
      : (u32)((w1 >> ((i - 8ULL) << 3ULL)) & 255ULL);
    if (lk_string_byte_at(s, i) != want) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_name_is_str1(u64 nm, u64 len, u64 w0) {
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  if ((lk_ctor_get(nm, 0u) & LK_SCALAR_MASK) == 0ULL) {
    return 0u;
  }
  return lk_str_eq_u64_le(lk_ctor_get(nm, 1u), len, w0, 0ULL);
}

u32 lk_name_is_nat_op(u64 nm) {
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return LK_NAT_OP_NONE;
  }
  if (lk_name_is_str1(lk_ctor_get(nm, 0u), 3ULL, 0x000000000074614EULL) == 0u) {
    return LK_NAT_OP_NONE;
  }
  u64 s = lk_ctor_get(nm, 1u);
  if (lk_str_eq_u64_le(s, 4ULL, 0x0000000063637573ULL, 0ULL) != 0u) { return LK_NAT_OP_SUCC; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646461ULL, 0ULL) != 0u) { return LK_NAT_OP_ADD; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000627573ULL, 0ULL) != 0u) { return LK_NAT_OP_SUB; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x00000000006C756DULL, 0ULL) != 0u) { return LK_NAT_OP_MUL; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000766964ULL, 0ULL) != 0u) { return LK_NAT_OP_DIV; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646F6DULL, 0ULL) != 0u) { return LK_NAT_OP_MOD; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000646367ULL, 0ULL) != 0u) { return LK_NAT_OP_GCD; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000776F70ULL, 0ULL) != 0u) { return LK_NAT_OP_POW; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000716562ULL, 0ULL) != 0u) { return LK_NAT_OP_BEQ; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000656C62ULL, 0ULL) != 0u) { return LK_NAT_OP_BLE; }
  if (lk_str_eq_u64_le(s, 4ULL, 0x00000000646E616CULL, 0ULL) != 0u) { return LK_NAT_OP_LAND; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000726F6CULL, 0ULL) != 0u) { return LK_NAT_OP_LOR; }
  if (lk_str_eq_u64_le(s, 3ULL, 0x0000000000726F78ULL, 0ULL) != 0u) { return LK_NAT_OP_XOR; }
  if (lk_str_eq_u64_le(s, 9ULL, 0x66654C7466696873ULL, 0x74ULL) != 0u) { return LK_NAT_OP_SHL; }
  if (lk_str_eq_u64_le(s, 10ULL, 0x6769527466696873ULL, 0x7468ULL) != 0u) {
    return LK_NAT_OP_SHR;
  }
  if (lk_str_eq_u64_le(s, 4ULL, 0x000000006F72657AULL, 0ULL) != 0u) { return LK_NAT_OP_ZERO; }
  return LK_NAT_OP_NONE;
}

u64 lk_mk_ascii_str_u64(LkRuntime *rt, u64 len, u64 w) {
  u64 p = lk_alloc_string(rt, len + 1ULL, len + 1ULL, len);
  if (p == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(p + 32ULL);
  u64 i = 0ULL;
  while (i < len) {
    dst[i] = (u8)((w >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  dst[len] = (u8)0u;
  return p;
}

u64 lk_mk_const_str1(LkRuntime *rt, u64 len, u64 w, u64 us) {
  u64 s = lk_mk_ascii_str_u64(rt, len, w);
  if (s == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 nm = lk_name_mk_str(rt, lk_name_anon(), s);
  if (nm == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  return lk_expr_mk_const(rt, nm, us);
}

u64 lk_mk_const_str2(LkRuntime *rt, u64 l1, u64 w1, u64 l2, u64 w2, u64 us) {
  u64 s1 = lk_mk_ascii_str_u64(rt, l1, w1);
  if (s1 == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 n1 = lk_name_mk_str(rt, lk_name_anon(), s1);
  if (n1 == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 s2 = lk_mk_ascii_str_u64(rt, l2, w2);
  if (s2 == 0ULL) {
    (void)lk_dec(rt, n1);
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  u64 n2 = lk_name_mk_str(rt, n1, s2);
  if (n2 == 0ULL) {
    (void)lk_dec(rt, us);
    return 0ULL;
  }
  return lk_expr_mk_const(rt, n2, us);
}

u64 lk_expr_to_nat_val(u64 e) {
  u32 t = lk_obj_tag(e);
  if (t == LK_EXPR_LIT) {
    u64 lit = lk_ctor_get(e, 0u);
    if (lk_obj_tag(lit) == LK_LIT_NAT) {
      return lk_ctor_get(lit, 0u);
    }
    return 0ULL;
  }
  if (t == LK_EXPR_CONST) {
    if (lk_name_is_nat_op(lk_ctor_get(e, 0u)) == LK_NAT_OP_ZERO &&
        (lk_ctor_get(e, 1u) & LK_SCALAR_MASK) != 0ULL) {
      return 1ULL;
    }
  }
  return 0ULL;
}

u64 lk_nat_lit_to_ctor(LkRuntime *rt, BiPool *pool, u64 lit_expr) {
  u64 n = lk_expr_to_nat_val(lit_expr);
  if (n == 0ULL) {
    return 0ULL;
  }
  if (n == 1ULL) {
    return lk_mk_const_str2(rt, 3ULL, 0x000000000074614EULL,
      4ULL, 0x000000006F72657AULL, lk_list_nil());
  }
  u64 pred = lk_nat_sub(rt, pool, n, 3ULL);
  if (pred == 0ULL) {
    return 0ULL;
  }
  u64 plit = lk_lit_mk_nat(rt, pred);
  if (plit == 0ULL) {
    return 0ULL;
  }
  u64 pexpr = lk_expr_mk_lit(rt, plit);
  if (pexpr == 0ULL) {
    return 0ULL;
  }
  u64 succ_c = lk_mk_const_str2(rt, 3ULL, 0x000000000074614EULL,
    4ULL, 0x0000000063637573ULL, lk_list_nil());
  if (succ_c == 0ULL) {
    (void)lk_dec(rt, pexpr);
    return 0ULL;
  }
  return lk_expr_mk_app(rt, succ_c, pexpr);
}

u64 lk_str_lit_to_ctor(LkRuntime *rt, u64 lit_expr) {
  if (lk_obj_tag(lit_expr) != LK_EXPR_LIT) {
    return 0ULL;
  }
  u64 lit = lk_ctor_get(lit_expr, 0u);
  if (lk_obj_tag(lit) != LK_LIT_STR) {
    return 0ULL;
  }
  u64 s = lk_ctor_get(lit, 0u);
  u64 sz = lk_string_size(s);
  u64 blen = (sz > 0ULL) ? (sz - 1ULL) : 0ULL;
  u64 *cps = (u64 *)0ULL;
  u64 ncp = 0ULL;
  if (blen > 0ULL) {
    if (blen > 0x01000000ULL) {
      return 0ULL;
    }
    u64 raw = c0_mheap_malloc(&rt->mh, blen << 3ULL);
    if (raw == 0ULL) {
      return 0ULL;
    }
    cps = (u64 *)raw;
    u64 i = 0ULL;
    while (i < blen) {
      u32 b0 = lk_string_byte_at(s, i);
      u64 cp = (u64)b0;
      u64 adv = 1ULL;
      if ((b0 & 0x80u) == 0u) {
        cp = (u64)b0;
      } else if ((b0 & 0xE0u) == 0xC0u && i + 1ULL < blen) {
        u32 b1 = lk_string_byte_at(s, i + 1ULL);
        if ((b1 & 0xC0u) == 0x80u) {
          u64 c = (((u64)(b0 & 0x1Fu)) << 6ULL) | ((u64)(b1 & 0x3Fu));
          if (c >= 0x80ULL) {
            cp = c;
            adv = 2ULL;
          }
        }
      } else if ((b0 & 0xF0u) == 0xE0u && i + 2ULL < blen) {
        u32 b1 = lk_string_byte_at(s, i + 1ULL);
        u32 b2 = lk_string_byte_at(s, i + 2ULL);
        if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u) {
          u64 c = (((u64)(b0 & 0x0Fu)) << 12ULL) | (((u64)(b1 & 0x3Fu)) << 6ULL) |
                  ((u64)(b2 & 0x3Fu));
          if (c >= 0x800ULL && (c < 0xD800ULL || c > 0xDFFFULL)) {
            cp = c;
            adv = 3ULL;
          }
        }
      } else if ((b0 & 0xF8u) == 0xF0u && i + 3ULL < blen) {
        u32 b1 = lk_string_byte_at(s, i + 1ULL);
        u32 b2 = lk_string_byte_at(s, i + 2ULL);
        u32 b3 = lk_string_byte_at(s, i + 3ULL);
        if ((b1 & 0xC0u) == 0x80u && (b2 & 0xC0u) == 0x80u && (b3 & 0xC0u) == 0x80u) {
          u64 c = (((u64)(b0 & 0x07u)) << 18ULL) | (((u64)(b1 & 0x3Fu)) << 12ULL) |
                  (((u64)(b2 & 0x3Fu)) << 6ULL) | ((u64)(b3 & 0x3Fu));
          if (c >= 0x10000ULL && c <= 0x10FFFFULL) {
            cp = c;
            adv = 4ULL;
          }
        }
      }
      i = i + adv;
      cps[ncp] = cp;
      ncp = ncp + 1ULL;
    }
  }
  u64 l0s = lk_list_cons(rt, lk_level_zero(), lk_list_nil());
  if (l0s == 0ULL) {
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  u64 char_c = lk_mk_const_str1(rt, 4ULL, 0x0000000072616843ULL, lk_list_nil());
  if (char_c == 0ULL) {
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  lk_inc(l0s);
  u64 nil_c = lk_mk_const_str2(rt, 4ULL, 0x000000007473694CULL,
    3ULL, 0x00000000006C696EULL, l0s);
  if (nil_c == 0ULL) {
    (void)lk_dec(rt, char_c);
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  lk_inc(char_c);
  u64 acc = lk_expr_mk_app(rt, nil_c, char_c);
  if (acc == 0ULL) {
    (void)lk_dec(rt, char_c);
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
    return 0ULL;
  }
  if (ncp > 0ULL) {
    u64 cons_c = lk_mk_const_str2(rt, 4ULL, 0x000000007473694CULL,
      4ULL, 0x00000000736E6F63ULL, l0s);
    if (cons_c == 0ULL) {
      (void)lk_dec(rt, acc);
      (void)lk_dec(rt, char_c);
      c0_mheap_free(&rt->mh, (u64)cps);
      return 0ULL;
    }
    u64 cons_char = lk_expr_mk_app(rt, cons_c, char_c);
    if (cons_char == 0ULL) {
      (void)lk_dec(rt, acc);
      c0_mheap_free(&rt->mh, (u64)cps);
      return 0ULL;
    }
    u64 ofnat_c = lk_mk_const_str2(rt, 4ULL, 0x0000000072616843ULL,
      5ULL, 0x00000074614E666FULL, lk_list_nil());
    if (ofnat_c == 0ULL) {
      (void)lk_dec(rt, cons_char);
      (void)lk_dec(rt, acc);
      c0_mheap_free(&rt->mh, (u64)cps);
      return 0ULL;
    }
    u64 k = ncp;
    u32 oom = 0u;
    while (k > 0ULL && oom == 0u) {
      k = k - 1ULL;
      u64 nlit = lk_lit_mk_nat(rt, lk_box(cps[k]));
      u64 ne = (nlit != 0ULL) ? lk_expr_mk_lit(rt, nlit) : 0ULL;
      if (ne == 0ULL) {
        oom = 1u;
      } else {
        lk_inc(ofnat_c);
        u64 ch = lk_expr_mk_app(rt, ofnat_c, ne);
        if (ch == 0ULL) {
          oom = 1u;
        } else {
          lk_inc(cons_char);
          u64 cc = lk_expr_mk_app(rt, cons_char, ch);
          if (cc == 0ULL) {
            oom = 1u;
          } else {
            acc = lk_expr_mk_app(rt, cc, acc);
            if (acc == 0ULL) {
              oom = 1u;
            }
          }
        }
      }
    }
    (void)lk_dec(rt, ofnat_c);
    (void)lk_dec(rt, cons_char);
    c0_mheap_free(&rt->mh, (u64)cps);
    if (oom != 0u) {
      if (acc != 0ULL) { (void)lk_dec(rt, acc); }
      return 0ULL;
    }
  } else {
    (void)lk_dec(rt, char_c);
    (void)lk_dec(rt, l0s);
    if ((u64)cps != 0ULL) { c0_mheap_free(&rt->mh, (u64)cps); }
  }
  u64 oflist = lk_mk_const_str2(rt, 6ULL, 0x0000676E69727453ULL,
    6ULL, 0x00007473694C666FULL, lk_list_nil());
  if (oflist == 0ULL) {
    (void)lk_dec(rt, acc);
    return 0ULL;
  }
  return lk_expr_mk_app(rt, oflist, acc);
}

/* Upstream 4.37.0 `nat_size_in_bytes` + `type_checker.cpp:287-306,614-649` pow/shl bounds. */
u64 lk_nat_size_in_bytes(u64 o) {
  if ((o & LK_SCALAR_MASK) != 0ULL) {
    return 8ULL;
  }
  LkMpz *z = (LkMpz *)o;
  return ((u64)(u32)z->mp_size) << 3ULL;
}

u32 lk_nat_op_size_ok(u32 op, u64 na, u64 nb) {
  if (op == LK_NAT_OP_SHL) {
    if (na == 1ULL) { return 1u; }
    if ((nb & LK_SCALAR_MASK) == 0ULL) { return 0u; }
    u64 sh = nb >> 1ULL;
    if (sh > LK_NAT_UINT_MAX) { return 0u; }
    u64 sz = lk_nat_size_in_bytes(na);
    u64 sh_bytes = sh >> 3ULL;
    if (sz >= LK_NAT_MAX_SIZE || sh_bytes >= LK_NAT_MAX_SIZE - sz) { return 0u; }
    return 1u;
  }
  if (op == LK_NAT_OP_POW) {
    if ((nb & LK_SCALAR_MASK) == 0ULL) { return 0u; }
    u64 exp = nb >> 1ULL;
    if (exp > LK_NAT_UINT_MAX) { return 0u; }
    if (exp == 0ULL || na == 1ULL || na == 3ULL) { return 1u; }
    if (lk_nat_size_in_bytes(na) > LK_NAT_MAX_SIZE / exp) { return 0u; }
    return 1u;
  }
  return 1u;
}

/* Matches `Expr.app (Expr.const `String.ofList []) _` (`type_checker.cpp:1115`). */
u32 lk_is_str_oflist_app(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(e) != LK_EXPR_APP) { return 0u; }
  u64 fn = lk_ctor_get(e, 0u);
  if (fn == 0ULL || (fn & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(fn) != LK_EXPR_CONST) {
    return 0u;
  }
  if ((lk_ctor_get(fn, 1u) & LK_SCALAR_MASK) == 0ULL) { return 0u; }
  u64 nm = lk_ctor_get(fn, 0u);
  if ((nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) { return 0u; }
  if (lk_name_is_str1(lk_ctor_get(nm, 0u), 6ULL, 0x0000676E69727453ULL) == 0u) { return 0u; }
  return lk_str_eq_u64_le(lk_ctor_get(nm, 1u), 6ULL, 0x00007473694C666FULL, 0ULL);
}

u64 lk_reduce_nat_binop(LkRuntime *rt, BiPool *pool, u32 op, u64 na, u64 nb) {
  if (op == LK_NAT_OP_BEQ || op == LK_NAT_OP_BLE) {
    u64 b = (op == LK_NAT_OP_BEQ) ? lk_nat_beq(pool, na, nb) : lk_nat_ble(pool, na, nb);
    if (b != 0ULL) {
      return lk_mk_const_str2(rt, 4ULL, 0x000000006C6F6F42ULL,
        4ULL, 0x0000000065757274ULL, lk_list_nil());
    }
    return lk_mk_const_str2(rt, 4ULL, 0x000000006C6F6F42ULL,
      5ULL, 0x00000065736C6166ULL, lk_list_nil());
  }
  u64 r = 0ULL;
  if (op == LK_NAT_OP_ADD) { r = lk_nat_add(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_SUB) { r = lk_nat_sub(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_MUL) { r = lk_nat_mul(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_DIV) { r = lk_nat_div(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_MOD) { r = lk_nat_mod(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_GCD) { r = lk_nat_gcd(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_POW) { r = lk_nat_pow(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_LAND) { r = lk_nat_land(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_LOR) { r = lk_nat_lor(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_XOR) { r = lk_nat_lxor(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_SHL) { r = lk_nat_shl(rt, pool, na, nb); }
  else if (op == LK_NAT_OP_SHR) { r = lk_nat_shr(rt, pool, na, nb); }
  else { return 0ULL; }
  if (r == 0ULL) {
    return 0ULL;
  }
  u64 lit = lk_lit_mk_nat(rt, r);
  if (lit == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_lit(rt, lit);
}

u64 lk_apply_rev_args(LkRuntime *rt, u64 fn_owned, u64 *rev_args, u64 k) {
  u64 cur = fn_owned;
  u64 i = k;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 arg = rev_args[i];
    lk_inc(arg);
    cur = lk_expr_mk_app(rt, cur, arg);
    if (cur == 0ULL) {
      return 0ULL;
    }
  }
  return cur;
}

u64 lk_unfold_definition(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e) {
  if ((u64)ctx->env == 0ULL) {
    return 0ULL;
  }
  u64 head = e;
  u64 k = 0ULL;
  while (lk_obj_tag(head) == LK_EXPR_APP) {
    k = k + 1ULL;
    head = lk_ctor_get(head, 0u);
  }
  if (lk_obj_tag(head) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 ci = lk_env_find(pool, ctx->env, lk_ctor_get(head, 0u));
  u64 us = lk_ctor_get(head, 1u);
  if (lk_cinfo_can_unfold(ci, us) == 0u) {
    return 0ULL;
  }
  u64 body = lk_cinfo_value_or_null(ci, 0u);
  if (body == 0ULL) {
    return 0ULL;
  }
  u64 lps = lk_cinfo_lparams(ci);
  u64 inst = lk_expr_instantiate_lparams(rt, pool, body, lps, us);
  if (inst == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  if (k == 0ULL) {
    return inst;
  }
  if (k > 0x01000000ULL) {
    (void)lk_dec(rt, inst);
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, k << 3ULL);
  if (raw == 0ULL) {
    (void)lk_dec(rt, inst);
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 *rev_args = (u64 *)raw;
  u64 cur = e;
  u64 i = 0ULL;
  while (i < k) {
    rev_args[i] = lk_ctor_get(cur, 1u);
    cur = lk_ctor_get(cur, 0u);
    i = i + 1ULL;
  }
  u64 out = lk_apply_rev_args(rt, inst, rev_args, k);
  c0_mheap_free(&rt->mh, raw);
  if (out == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
  }
  return out;
}

u64 lk_known_proof_type(LkRuntime *rt, BiPool *pool, LkWhnfCtx *ctx, u64 e) {
  if ((u64)ctx->env == 0ULL || lk_obj_tag(e) != LK_EXPR_CONST) {
    return 0ULL;
  }
  u64 ci = lk_env_find(pool, ctx->env, lk_ctor_get(e, 0u));
  if (ci == 0ULL || lk_cinfo_kind(ci) != LK_CINFO_THM) {
    return 0ULL;
  }
  u64 us = lk_ctor_get(e, 1u);
  if (lk_cinfo_num_lparams(ci) != lk_list_length(us)) {
    return 0ULL;
  }
  u64 ty = lk_expr_instantiate_lparams(rt, pool, lk_cinfo_type(ci), lk_cinfo_lparams(ci), us);
  if (ty == 0ULL) {
    ctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  return ty;
}
"

end

#guard lkWhnfLitUnfold_fns.length == 16
#guard lkWhnfLitUnfold_fns.all (fun f => f.as.length <= 6)

public section

theorem lkWhnfLitUnfold_fns_wf : ∀ f ∈ lkWhnfLitUnfold_fns, f.Wf := by
  intro f hf
  simp only [lkWhnfLitUnfold_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_str_eq_u64_le_wf
  · exact lk_name_is_str1_wf
  · exact lk_name_is_nat_op_wf
  · exact lk_mk_ascii_str_u64_wf
  · exact lk_mk_const_str1_wf
  · exact lk_mk_const_str2_wf
  · exact lk_expr_to_nat_val_wf
  · exact lk_nat_lit_to_ctor_wf
  · exact lk_str_lit_to_ctor_wf
  · exact lk_nat_size_in_bytes_wf
  · exact lk_nat_op_size_ok_wf
  · exact lk_is_str_oflist_app_wf
  · exact lk_reduce_nat_binop_wf
  · exact lk_apply_rev_args_wf
  · exact lk_unfold_definition_wf
  · exact lk_known_proof_type_wf

end

end LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
