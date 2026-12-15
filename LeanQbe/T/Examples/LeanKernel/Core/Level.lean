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
public import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Core.Name

/-!
# Upstream-Faithful Lean `4.38.0` `Level` & `List` (`Examples/LeanKernel/Core/Level`)

100% LP64 byte-for-byte faithful port of Lean `4.38.0-nightly-2026-12-07` (`6cb9bf8b09`) `Level`
(`Lean/Level.lean`, `src/kernel/level.{h,cpp}`, `libleancpp.a:level.cpp.o`):
- All 6 constructors:
  - `Level.zero = box(0) = 1ULL` (`data = 2221ULL`)
  - `Level.succ(u)` (`tag = 1, num_objs = 1, scalar_sz = 8, cs_sz = 24`)
  - `Level.max(u, v)` (`tag = 2, num_objs = 2, scalar_sz = 8, cs_sz = 32`)
  - `Level.imax(u, v)` (`tag = 3, num_objs = 2, scalar_sz = 8, cs_sz = 32`)
  - `Level.param(n)` (`tag = 4, num_objs = 1, scalar_sz = 8, cs_sz = 24`)
  - `Level.mvar(n)` (`tag = 5, num_objs = 1, scalar_sz = 8, cs_sz = 24`, hashing `LMVarId`
    via `mixHash(2237, mixHash(0, n.hash))` matching live Lean `4.38.0`)
- Exact 64-bit `Level.Data`: `hash[0..31]`, `hasMVar[32]`, `hasParam[33]`, `depth[40..63]`
  (`max depth = 0xFFFFFF = 16777215`).
- Exact upstream `mk_max`, `mk_imax`, `norm_lt`, `normalize` (iterative frame stack + `normLt`
  sort + `skipExplicit` + `isExplicitSubsumed` + `mkMaxAux` + `mkIMaxAux`), `is_geq_core`
  (iterative AND/OR continuation stack), `is_equivalent`, and `instantiate_lparams` (`!hasParam`
  short-circuit + pointer-sharing `update_*`), all acyclic with `0` externs, `0` exits, `0`
  stackalloc, and UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Level

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name

public section

c0_header! "lk_level.h" "
#ifndef LK_LEVEL_H
#define LK_LEVEL_H

#define LK_LIST_NIL           1ULL
#define LK_LIST_CONS_TAG      1u

#define LK_LEVEL_ZERO         1ULL
#define LK_LEVEL_TAG_SUCC     1u
#define LK_LEVEL_TAG_MAX      2u
#define LK_LEVEL_TAG_IMAX     3u
#define LK_LEVEL_TAG_PARAM    4u
#define LK_LEVEL_TAG_MVAR     5u

#define LK_LEVEL_ZERO_DATA    2221ULL
#define LK_LEVEL_MAX_DEPTH    0xFFFFFFULL

#define LK_LEVEL_HASH_ZERO    2221ULL
#define LK_LEVEL_HASH_MVAR    2237ULL
#define LK_LEVEL_HASH_PARAM   2239ULL
#define LK_LEVEL_HASH_SUCC    2243ULL
#define LK_LEVEL_HASH_MAX     2251ULL
#define LK_LEVEL_HASH_IMAX    2267ULL
#define LK_LEVEL_UNDEF_OOM    2ULL

#endif
"

lk_c0! lkLevelCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
extern u64 lk_expr_data(u64 o);
extern u64 lk_mix_hash(u64 h, u64 k);
extern u64 lk_name_hash(u64 n);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_lt(LkRuntime *rt, BiPool *pool, u64 a, u64 b);

u64 lk_list_nil(void) {
  return LK_LIST_NIL;
}

u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl) {
  u64 o = lk_alloc_ctor(rt, LK_LIST_CONS_TAG, 2u, 0u);
  if (o == 0ULL) {
    (void)lk_dec(rt, hd);
    (void)lk_dec(rt, tl);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, hd);
  lk_ctor_set(o, 1u, tl);
  return o;
}

u64 lk_list_head(u64 l) {
  return lk_ctor_get(l, 0u);
}

u64 lk_list_tail(u64 l) {
  return lk_ctor_get(l, 1u);
}

u64 lk_list_len(u64 l) {
  u64 n = 0ULL;
  while ((l & LK_SCALAR_MASK) == 0ULL) {
    n = n + 1ULL;
    l = lk_ctor_get(l, 1u);
  }
  return n;
}

/* [DIV-EXN] Clamps `depth > LK_LEVEL_MAX_DEPTH` defensively (callers validate depth upfront
   and return `0ULL` rather than calling `lean_internal_panic`). */
u64 lk_level_mk_data(u64 h, u64 depth, u32 has_mvar, u32 has_param) {
  u64 h32 = h & 0xFFFFFFFFULL;
  u64 hm = ((u64)(has_mvar & 1u)) << 32ULL;
  u64 hp = ((u64)(has_param & 1u)) << 33ULL;
  u64 d = (depth > LK_LEVEL_MAX_DEPTH) ? LK_LEVEL_MAX_DEPTH : depth;
  u64 dp = d << 40ULL;
  return h32 | hm | hp | dp;
}

u64 lk_level_zero(void) {
  return LK_LEVEL_ZERO;
}

u64 lk_level_data(u64 u) {
  if ((u & LK_SCALAR_MASK) != 0ULL) {
    return LK_LEVEL_ZERO_DATA;
  }
  return lk_expr_data(u);
}

u64 lk_level_hash(u64 u) {
  return lk_level_data(u) & 0xFFFFFFFFULL;
}

u64 lk_level_depth(u64 u) {
  return lk_level_data(u) >> 40ULL;
}

u32 lk_level_has_mvar(u64 u) {
  return (u32)((lk_level_data(u) >> 32ULL) & 1ULL);
}

u32 lk_level_has_param(u64 u) {
  return (u32)((lk_level_data(u) >> 33ULL) & 1ULL);
}

u64 lk_level_mk_succ(LkRuntime *rt, u64 u) {
  u64 ud = lk_level_data(u);
  u64 dp = (ud >> 40ULL) + 1ULL;
  if (dp > LK_LEVEL_MAX_DEPTH) {
    (void)lk_dec(rt, u);
    return 0ULL;
  }
  u64 h = lk_mix_hash(LK_LEVEL_HASH_SUCC, ud & 0xFFFFFFFFULL);
  u64 data = lk_level_mk_data(h, dp, (u32)((ud >> 32ULL) & 1ULL),
                              (u32)((ud >> 33ULL) & 1ULL));
  u64 o = lk_alloc_ctor(rt, LK_LEVEL_TAG_SUCC, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, u);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, u);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_level_mk_one(LkRuntime *rt) {
  return lk_level_mk_succ(rt, LK_LEVEL_ZERO);
}

u32 lk_level_is_one(u64 u) {
  if ((u & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(u) == LK_LEVEL_TAG_SUCC &&
      lk_ctor_get(u, 0u) == LK_LEVEL_ZERO) {
    return 1u;
  }
  return 0u;
}

u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v) {
  u64 ud = lk_level_data(u);
  u64 vd = lk_level_data(v);
  u64 du = ud >> 40ULL;
  u64 dv = vd >> 40ULL;
  u64 dp = ((du > dv) ? du : dv) + 1ULL;
  if (dp > LK_LEVEL_MAX_DEPTH) {
    (void)lk_dec(rt, u);
    (void)lk_dec(rt, v);
    return 0ULL;
  }
  u64 h = lk_mix_hash(LK_LEVEL_HASH_MAX,
                      lk_mix_hash(ud & 0xFFFFFFFFULL, vd & 0xFFFFFFFFULL));
  u32 hm = (u32)(((ud | vd) >> 32ULL) & 1ULL);
  u32 hp = (u32)(((ud | vd) >> 33ULL) & 1ULL);
  u64 data = lk_level_mk_data(h, dp, hm, hp);
  u64 o = lk_alloc_ctor(rt, LK_LEVEL_TAG_MAX, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, u);
    (void)lk_dec(rt, v);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, u);
  lk_ctor_set(o, 1u, v);
  lk_ctor_set_uint64(o, 16u, data);
  return o;
}

u64 lk_level_mk_imax_raw(LkRuntime *rt, u64 u, u64 v) {
  u64 ud = lk_level_data(u);
  u64 vd = lk_level_data(v);
  u64 du = ud >> 40ULL;
  u64 dv = vd >> 40ULL;
  u64 dp = ((du > dv) ? du : dv) + 1ULL;
  if (dp > LK_LEVEL_MAX_DEPTH) {
    (void)lk_dec(rt, u);
    (void)lk_dec(rt, v);
    return 0ULL;
  }
  u64 h = lk_mix_hash(LK_LEVEL_HASH_IMAX,
                      lk_mix_hash(ud & 0xFFFFFFFFULL, vd & 0xFFFFFFFFULL));
  u32 hm = (u32)(((ud | vd) >> 32ULL) & 1ULL);
  u32 hp = (u32)(((ud | vd) >> 33ULL) & 1ULL);
  u64 data = lk_level_mk_data(h, dp, hm, hp);
  u64 o = lk_alloc_ctor(rt, LK_LEVEL_TAG_IMAX, 2u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, u);
    (void)lk_dec(rt, v);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, u);
  lk_ctor_set(o, 1u, v);
  lk_ctor_set_uint64(o, 16u, data);
  return o;
}

u64 lk_level_mk_param(LkRuntime *rt, u64 name) {
  u64 h = lk_mix_hash(LK_LEVEL_HASH_PARAM, lk_name_hash(name));
  u64 data = lk_level_mk_data(h, 0ULL, 0u, 1u);
  u64 o = lk_alloc_ctor(rt, LK_LEVEL_TAG_PARAM, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_level_mk_mvar(LkRuntime *rt, u64 name) {
  u64 h = lk_mix_hash(LK_LEVEL_HASH_MVAR, lk_mix_hash(0ULL, lk_name_hash(name)));
  u64 data = lk_level_mk_data(h, 0ULL, 1u, 0u);
  u64 o = lk_alloc_ctor(rt, LK_LEVEL_TAG_MVAR, 1u, 8u);
  if (o == 0ULL) {
    (void)lk_dec(rt, name);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, name);
  lk_ctor_set_uint64(o, 8u, data);
  return o;
}

u64 lk_level_get_offset(u64 u) {
  u64 k = 0ULL;
  while ((u & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(u) == LK_LEVEL_TAG_SUCC) {
    k = k + 1ULL;
    u = lk_ctor_get(u, 0u);
  }
  return k;
}

u64 lk_level_get_level_offset(u64 u) {
  while ((u & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(u) == LK_LEVEL_TAG_SUCC) {
    u = lk_ctor_get(u, 0u);
  }
  return u;
}

u64 lk_level_add_offset(LkRuntime *rt, u64 u, u64 k) {
  lk_inc(u);
  u64 acc = u;
  u64 i = 0ULL;
  while (i < k) {
    acc = lk_level_mk_succ(rt, acc);
    if (acc == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return acc;
}

u32 lk_level_is_explicit(u64 u) {
  while ((u & LK_SCALAR_MASK) == 0ULL) {
    if (lk_obj_tag(u) != LK_LEVEL_TAG_SUCC) {
      return 0u;
    }
    u = lk_ctor_get(u, 0u);
    if (lk_level_has_mvar(u) != 0u || lk_level_has_param(u) != 0u) {
      return 0u;
    }
  }
  return 1u;
}

u32 lk_level_is_already_norm_cheap(u64 u) {
  while ((u & LK_SCALAR_MASK) == 0ULL) {
    u32 t = lk_obj_tag(u);
    if (t == LK_LEVEL_TAG_PARAM || t == LK_LEVEL_TAG_MVAR) {
      return 1u;
    }
    if (t != LK_LEVEL_TAG_SUCC) {
      return 0u;
    }
    u = lk_ctor_get(u, 0u);
  }
  return 1u;
}

u32 lk_level_ctor_rank(u64 u) {
  if ((u & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u32 t = lk_obj_tag(u);
  if (t == LK_LEVEL_TAG_PARAM) {
    return 1u;
  }
  if (t == LK_LEVEL_TAG_MVAR) {
    return 2u;
  }
  if (t == LK_LEVEL_TAG_SUCC) {
    return 3u;
  }
  if (t == LK_LEVEL_TAG_MAX) {
    return 4u;
  }
  return 5u;
}
"

lk_c0! lkLevelAlg "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_lt(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u64 lk_level_data(u64 u);
extern u32 lk_level_has_param(u64 u);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_max_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_mk_imax_raw(LkRuntime *rt, u64 u, u64 v);
extern u64 lk_level_get_offset(u64 u);
extern u64 lk_level_get_level_offset(u64 u);
extern u64 lk_level_add_offset(LkRuntime *rt, u64 u, u64 k);
extern u32 lk_level_is_one(u64 u);
extern u32 lk_level_is_explicit(u64 u);
extern u32 lk_level_is_already_norm_cheap(u64 u);
extern u32 lk_level_ctor_rank(u64 u);

u32 lk_level_is_never_zero(LkRuntime *rt, u64 u) {
  u64 cur = u;
  while ((cur & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(cur) == LK_LEVEL_TAG_IMAX) {
    cur = lk_ctor_get(cur, 1u);
  }
  if ((cur & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u32 t0 = lk_obj_tag(cur);
  if (t0 == LK_LEVEL_TAG_SUCC) {
    return 1u;
  }
  if (t0 != LK_LEVEL_TAG_MAX) {
    return 0u;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  while (1) {
    if ((cur & LK_SCALAR_MASK) == 0ULL) {
      u32 t = lk_obj_tag(cur);
      if (t == LK_LEVEL_TAG_SUCC) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 1u;
      }
      if (t == LK_LEVEL_TAG_IMAX) {
        cur = lk_ctor_get(cur, 1u);
        continue;
      }
      if (t == LK_LEVEL_TAG_MAX) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        stk[top] = lk_ctor_get(cur, 1u);
        top = top + 1ULL;
        cur = lk_ctor_get(cur, 0u);
        continue;
      }
    }
    if (top == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 0u;
    }
    top = top - 1ULL;
    cur = stk[top];
  }
  return 0u;
}

u32 lk_level_is_always_zero(LkRuntime *rt, u64 u) {
  u64 cur = u;
  while ((cur & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(cur) == LK_LEVEL_TAG_IMAX) {
    cur = lk_ctor_get(cur, 1u);
  }
  if ((cur & LK_SCALAR_MASK) != 0ULL) {
    return 1u;
  }
  if (lk_obj_tag(cur) != LK_LEVEL_TAG_MAX) {
    return 0u;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  while (1) {
    if ((cur & LK_SCALAR_MASK) == 0ULL) {
      u32 t = lk_obj_tag(cur);
      if (t == LK_LEVEL_TAG_IMAX) {
        cur = lk_ctor_get(cur, 1u);
        continue;
      }
      if (t == LK_LEVEL_TAG_MAX) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        stk[top] = lk_ctor_get(cur, 1u);
        top = top + 1ULL;
        cur = lk_ctor_get(cur, 0u);
        continue;
      }
      c0_mheap_free(&rt->mh, (u64)stk);
      return 0u;
    }
    if (top == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 1u;
    }
    top = top - 1ULL;
    cur = stk[top];
  }
  return 0u;
}

/* Upstream `normalizes_to_zero` (`level.cpp:165-178`): alias of `lk_level_is_always_zero`. */
u32 lk_level_normalizes_to_zero(LkRuntime *rt, u64 u) {
  return lk_level_is_always_zero(rt, u);
}

u32 lk_level_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u64 ca = a;
  u64 cb = b;
  while (1) {
    if (ca == cb) {
      return 1u;
    }
    if (lk_level_data(ca) != lk_level_data(cb)) {
      return 0u;
    }
    u32 ta = lk_obj_tag(ca);
    if (ta != lk_obj_tag(cb)) {
      return 0u;
    }
    if (ta == LK_LEVEL_TAG_SUCC) {
      ca = lk_ctor_get(ca, 0u);
      cb = lk_ctor_get(cb, 0u);
      continue;
    }
    if (ta == LK_LEVEL_TAG_PARAM || ta == LK_LEVEL_TAG_MVAR) {
      return lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u));
    }
    if (ta == 0u) {
      return 1u;
    }
    break;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 16ULL);
  if (raw == 0ULL) {
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  while (1) {
    if (ca != cb) {
      if (lk_level_data(ca) != lk_level_data(cb)) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0u;
      }
      u32 ta = lk_obj_tag(ca);
      u32 tb = lk_obj_tag(cb);
      if (ta != tb) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0u;
      }
      if (ta == LK_LEVEL_TAG_SUCC) {
        ca = lk_ctor_get(ca, 0u);
        cb = lk_ctor_get(cb, 0u);
        continue;
      }
      if (ta == LK_LEVEL_TAG_PARAM || ta == LK_LEVEL_TAG_MVAR) {
        if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else if (ta == LK_LEVEL_TAG_MAX || ta == LK_LEVEL_TAG_IMAX) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 16ULL);
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        stk[top << 1ULL] = lk_ctor_get(ca, 1u);
        stk[(top << 1ULL) + 1ULL] = lk_ctor_get(cb, 1u);
        top = top + 1ULL;
        ca = lk_ctor_get(ca, 0u);
        cb = lk_ctor_get(cb, 0u);
        continue;
      }
    }
    if (top == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 1u;
    }
    top = top - 1ULL;
    ca = stk[top << 1ULL];
    cb = stk[(top << 1ULL) + 1ULL];
  }
  return 0u;
}

u32 lk_level_subsumes(LkRuntime *rt, BiPool *pool, u64 u, u64 v) {
  if (lk_level_is_explicit(v) != 0u &&
      lk_level_get_offset(u) >= lk_level_get_offset(v)) {
    return 1u;
  }
  if ((u & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(u) == LK_LEVEL_TAG_MAX) {
    u32 e0 = lk_level_eq(rt, pool, v, lk_ctor_get(u, 0u));
    if (e0 != 0u) {
      return e0;
    }
    return lk_level_eq(rt, pool, v, lk_ctor_get(u, 1u));
  }
  return 0u;
}

/* Adapted from `Lean/Level.lean:mkLevelMax'` (`subsumes` check; level-equivalent to
   `level.cpp:76-99`). */
u64 lk_level_mk_max(LkRuntime *rt, BiPool *pool, u64 u, u64 v) {
  u32 eq = lk_level_eq(rt, pool, u, v);
  if (eq == LK_RES_OOM) {
    return 0ULL;
  }
  if (eq != 0u) {
    lk_inc(u);
    return u;
  }
  if (u == LK_LEVEL_ZERO) {
    lk_inc(v);
    return v;
  }
  if (v == LK_LEVEL_ZERO) {
    lk_inc(u);
    return u;
  }
  u32 s1 = lk_level_subsumes(rt, pool, u, v);
  if (s1 == LK_RES_OOM) {
    return 0ULL;
  }
  if (s1 != 0u) {
    lk_inc(u);
    return u;
  }
  u32 s2 = lk_level_subsumes(rt, pool, v, u);
  if (s2 == LK_RES_OOM) {
    return 0ULL;
  }
  if (s2 != 0u) {
    lk_inc(v);
    return v;
  }
  u64 bu = lk_level_get_level_offset(u);
  u64 bv = lk_level_get_level_offset(v);
  u32 beq = lk_level_eq(rt, pool, bu, bv);
  if (beq == LK_RES_OOM) {
    return 0ULL;
  }
  if (beq != 0u) {
    if (lk_level_get_offset(u) >= lk_level_get_offset(v)) {
      lk_inc(u);
      return u;
    }
    lk_inc(v);
    return v;
  }
  lk_inc(u);
  lk_inc(v);
  return lk_level_mk_max_raw(rt, u, v);
}

u64 lk_level_mk_imax(LkRuntime *rt, BiPool *pool, u64 u, u64 v) {
  u32 nz = lk_level_is_never_zero(rt, v);
  if (nz == LK_RES_OOM) {
    return 0ULL;
  }
  if (nz != 0u) {
    return lk_level_mk_max(rt, pool, u, v);
  }
  if (v == LK_LEVEL_ZERO) {
    return LK_LEVEL_ZERO;
  }
  if (u == LK_LEVEL_ZERO || lk_level_is_one(u) != 0u) {
    lk_inc(v);
    return v;
  }
  u32 eq = lk_level_eq(rt, pool, u, v);
  if (eq == LK_RES_OOM) {
    return 0ULL;
  }
  if (eq != 0u) {
    lk_inc(u);
    return u;
  }
  lk_inc(u);
  lk_inc(v);
  return lk_level_mk_imax_raw(rt, u, v);
}

u32 lk_level_norm_lt(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  u64 ka = 0ULL;
  u64 kb = 0ULL;
  while (1) {
    while ((a & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(a) == LK_LEVEL_TAG_SUCC) {
      a = lk_ctor_get(a, 0u);
      ka = ka + 1ULL;
    }
    while ((b & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(b) == LK_LEVEL_TAG_SUCC) {
      b = lk_ctor_get(b, 0u);
      kb = kb + 1ULL;
    }
    u32 eq = lk_level_eq(rt, pool, a, b);
    if (eq == LK_RES_OOM) {
      return LK_RES_OOM;
    }
    if (eq != 0u) {
      return (ka < kb) ? 1u : 0u;
    }
    u32 ra = lk_level_ctor_rank(a);
    u32 rb = lk_level_ctor_rank(b);
    if (ra != rb) {
      return (ra < rb) ? 1u : 0u;
    }
    if (ra == 1u || ra == 2u) {
      return lk_name_lt(rt, pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
    }
    if (ra == 4u || ra == 5u) {
      u64 a0 = lk_ctor_get(a, 0u);
      u64 b0 = lk_ctor_get(b, 0u);
      u32 eq0 = lk_level_eq(rt, pool, a0, b0);
      if (eq0 == LK_RES_OOM) {
        return LK_RES_OOM;
      }
      if (eq0 == 0u) {
        a = a0;
        b = b0;
        ka = 0ULL;
        kb = 0ULL;
        continue;
      }
      a = lk_ctor_get(a, 1u);
      b = lk_ctor_get(b, 1u);
      ka = 0ULL;
      kb = 0ULL;
      continue;
    }
    return 0u;
  }
  return 0u;
}

u64 lk_level_mk_imax_aux(LkRuntime *rt, BiPool *pool, u64 u1, u64 u2) {
  if (u2 == LK_LEVEL_ZERO) {
    return LK_LEVEL_ZERO;
  }
  if (u1 == LK_LEVEL_ZERO) {
    lk_inc(u2);
    return u2;
  }
  if ((u1 & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(u1) == LK_LEVEL_TAG_SUCC &&
      lk_ctor_get(u1, 0u) == LK_LEVEL_ZERO) {
    lk_inc(u2);
    return u2;
  }
  u32 eq = lk_level_eq(rt, pool, u1, u2);
  if (eq == LK_RES_OOM) {
    return 0ULL;
  }
  if (eq != 0u) {
    lk_inc(u1);
    return u1;
  }
  lk_inc(u1);
  lk_inc(u2);
  return lk_level_mk_imax_raw(rt, u1, u2);
}

u64 lk_level_finish_max(LkRuntime *rt, BiPool *pool, u64 *lvls, u64 n, u64 extra_k) {
  u64 i = 1ULL;
  while (i < n) {
    u64 key = lvls[i];
    u64 j = i;
    while (j > 0ULL) {
      u32 lt = lk_level_norm_lt(rt, pool, key, lvls[j - 1ULL]);
      if (lt == LK_RES_OOM) {
        lvls[j] = key;
        return 0ULL;
      }
      if (lt == 0u) {
        break;
      }
      lvls[j] = lvls[j - 1ULL];
      j = j - 1ULL;
    }
    lvls[j] = key;
    i = i + 1ULL;
  }
  u64 first_non = 0ULL;
  while (first_non < n &&
         lk_level_get_level_offset(lvls[first_non]) == LK_LEVEL_ZERO) {
    first_non = first_non + 1ULL;
  }
  u32 subsumed = 0u;
  if (first_non > 0ULL) {
    u64 max_exp = lk_level_get_offset(lvls[first_non - 1ULL]);
    u64 s = first_non;
    while (s < n && subsumed == 0u) {
      if (lk_level_get_offset(lvls[s]) >= max_exp) {
        subsumed = 1u;
      }
      s = s + 1ULL;
    }
  }
  u64 start = (subsumed != 0u) ? first_non : (first_non > 0ULL ? (first_non - 1ULL) : 0ULL);
  if (start >= n) {
    return lk_level_add_offset(rt, LK_LEVEL_ZERO, extra_k);
  }
  u64 prev = lk_level_get_level_offset(lvls[start]);
  u64 prev_k = lk_level_get_offset(lvls[start]);
  u64 res = LK_LEVEL_ZERO;
  u64 idx = start + 1ULL;
  while (idx < n) {
    u64 cur_lvl = lvls[idx];
    u64 curr = lk_level_get_level_offset(cur_lvl);
    u64 curr_k = lk_level_get_offset(cur_lvl);
    u32 eq = lk_level_eq(rt, pool, curr, prev);
    if (eq == LK_RES_OOM) {
      (void)lk_dec(rt, res);
      return 0ULL;
    }
    if (eq != 0u) {
      prev = curr;
      prev_k = curr_k;
    } else {
      u64 term = lk_level_add_offset(rt, prev, extra_k + prev_k);
      if (term == 0ULL) {
        (void)lk_dec(rt, res);
        return 0ULL;
      }
      if (res == LK_LEVEL_ZERO) {
        res = term;
      } else {
        res = lk_level_mk_max_raw(rt, res, term);
        if (res == 0ULL) {
          return 0ULL;
        }
      }
      prev = curr;
      prev_k = curr_k;
    }
    idx = idx + 1ULL;
  }
  u64 last_term = lk_level_add_offset(rt, prev, extra_k + prev_k);
  if (last_term == 0ULL) {
    (void)lk_dec(rt, res);
    return 0ULL;
  }
  if (res == LK_LEVEL_ZERO) {
    return last_term;
  }
  return lk_level_mk_max_raw(rt, res, last_term);
}
"

lk_c0! lkLevelNormGeq "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
extern u32 lk_level_has_param(u64 u);
extern u64 lk_level_mk_succ(LkRuntime *rt, u64 u);
extern u64 lk_level_mk_param(LkRuntime *rt, u64 name);
extern u64 lk_level_mk_max(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u64 lk_level_mk_imax(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
extern u64 lk_level_mk_imax_aux(LkRuntime *rt, BiPool *pool, u64 u1, u64 u2);
extern u64 lk_level_get_offset(u64 u);
extern u64 lk_level_get_level_offset(u64 u);
extern u64 lk_level_add_offset(LkRuntime *rt, u64 u, u64 k);
extern u32 lk_level_is_already_norm_cheap(u64 u);
extern u32 lk_level_is_never_zero(LkRuntime *rt, u64 u);
extern u32 lk_level_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_level_finish_max(LkRuntime *rt, BiPool *pool, u64 *lvls, u64 n, u64 extra_k);

u64 lk_level_normalize(LkRuntime *rt, BiPool *pool, u64 u) {
  if (lk_level_is_already_norm_cheap(u) != 0u) {
    lk_inc(u);
    return u;
  }
  u64 fcap = 16ULL;
  u64 fraw = c0_mheap_malloc(&rt->mh, fcap * 32ULL);
  if (fraw == 0ULL) {
    return 0ULL;
  }
  u64 *frames = (u64 *)fraw;
  u64 ftop = 0ULL;

  u64 acap = 16ULL;
  u64 araw = c0_mheap_malloc(&rt->mh, acap << 3ULL);
  if (araw == 0ULL) {
    c0_mheap_free(&rt->mh, fraw);
    return 0ULL;
  }
  u64 *args = (u64 *)araw;
  u64 atop = 0ULL;

  u64 pcap = 16ULL;
  u64 praw = c0_mheap_malloc(&rt->mh, pcap << 3ULL);
  if (praw == 0ULL) {
    c0_mheap_free(&rt->mh, araw);
    c0_mheap_free(&rt->mh, fraw);
    return 0ULL;
  }
  u64 *pend = (u64 *)praw;
  u64 ptop = 0ULL;

  u64 cur = u;
  u32 has_res = 0u;
  u64 res = 0ULL;
  u32 oom = 0u;

  while (oom == 0u) {
    if (has_res == 0u) {
      if (lk_level_is_already_norm_cheap(cur) != 0u) {
        lk_inc(cur);
        res = cur;
        has_res = 1u;
      } else {
        u64 k = lk_level_get_offset(cur);
        u64 base = lk_level_get_level_offset(cur);
        u32 bt = lk_obj_tag(base);
        u32 is_imax_nz = 0u;
        if (bt == LK_LEVEL_TAG_IMAX) {
          u32 nz = lk_level_is_never_zero(rt, lk_ctor_get(base, 1u));
          if (nz == LK_RES_OOM) {
            oom = 1u;
            continue;
          }
          is_imax_nz = nz;
        }
        if (bt == LK_LEVEL_TAG_MAX || is_imax_nz != 0u) {
          if (ftop + 2ULL > fcap) {
            u64 nfcap = (fcap << 1ULL) + 2ULL;
            if (nfcap <= fcap || nfcap > 0x01000000ULL) {
              oom = 1u;
              continue;
            }
            u64 np = c0_mheap_realloc(&rt->mh, (u64)frames, nfcap * 32ULL);
            if (np == 0ULL) {
              oom = 1u;
              continue;
            }
            frames = (u64 *)np;
            fcap = nfcap;
          }
          u64 pbase = ptop;
          u64 abase = atop;
          u64 s0 = lk_ctor_get(base, 0u);
          u64 s1 = lk_ctor_get(base, 1u);
          if (ptop + 2ULL > pcap) {
            u64 npcap = (pcap << 1ULL) + 2ULL;
            if (npcap <= pcap || npcap > 0x01000000ULL) {
              oom = 1u;
              continue;
            }
            u64 np = c0_mheap_realloc(&rt->mh, (u64)pend, npcap << 3ULL);
            if (np == 0ULL) {
              oom = 1u;
              continue;
            }
            pend = (u64 *)np;
            pcap = npcap;
          }
          pend[ptop] = s1;
          ptop = ptop + 1ULL;
          pend[ptop] = s0;
          ptop = ptop + 1ULL;
          u64 max_k = k;
          if (is_imax_nz != 0u) {
            if (k > 0ULL) {
              u64 fi_out = ftop << 2ULL;
              frames[fi_out] = 3ULL;
              frames[fi_out + 1ULL] = k;
              frames[fi_out + 2ULL] = 0ULL;
              frames[fi_out + 3ULL] = 0ULL;
              ftop = ftop + 1ULL;
            }
            max_k = 0ULL;
          }
          u64 fi = ftop << 2ULL;
          frames[fi] = 0ULL;
          frames[fi + 1ULL] = max_k;
          frames[fi + 2ULL] = abase;
          frames[fi + 3ULL] = pbase;
          ftop = ftop + 1ULL;
          while (ptop > pbase) {
            ptop = ptop - 1ULL;
            u64 item = pend[ptop];
            if ((item & LK_SCALAR_MASK) == 0ULL &&
                lk_obj_tag(item) == LK_LEVEL_TAG_MAX) {
              if (ptop + 2ULL > pcap) {
                u64 npcap = (pcap << 1ULL) + 2ULL;
                if (npcap <= pcap || npcap > 0x01000000ULL) {
                  oom = 1u;
                  break;
                }
                u64 np = c0_mheap_realloc(&rt->mh, (u64)pend, npcap << 3ULL);
                if (np == 0ULL) {
                  oom = 1u;
                  break;
                }
                pend = (u64 *)np;
                pcap = npcap;
              }
              pend[ptop] = lk_ctor_get(item, 1u);
              ptop = ptop + 1ULL;
              pend[ptop] = lk_ctor_get(item, 0u);
              ptop = ptop + 1ULL;
            } else {
              cur = item;
              break;
            }
          }
        } else {
          if (ftop == fcap) {
            u64 nfcap = fcap << 1ULL;
            if (nfcap <= fcap || nfcap > 0x01000000ULL) {
              oom = 1u;
              continue;
            }
            u64 np = c0_mheap_realloc(&rt->mh, (u64)frames, nfcap * 32ULL);
            if (np == 0ULL) {
              oom = 1u;
              continue;
            }
            frames = (u64 *)np;
            fcap = nfcap;
          }
          u64 fi = ftop << 2ULL;
          frames[fi] = 1ULL;
          frames[fi + 1ULL] = k;
          frames[fi + 2ULL] = lk_ctor_get(base, 1u);
          frames[fi + 3ULL] = 0ULL;
          ftop = ftop + 1ULL;
          cur = lk_ctor_get(base, 0u);
        }
      }
    } else {
      if (ftop == 0ULL) {
        break;
      }
      u64 fi = (ftop - 1ULL) << 2ULL;
      u64 kind = frames[fi];
      if (kind == 1ULL) {
        frames[fi] = 2ULL;
        frames[fi + 3ULL] = res;
        cur = frames[fi + 2ULL];
        res = 0ULL;
        has_res = 0u;
      } else if (kind == 2ULL) {
        u64 k = frames[fi + 1ULL];
        u64 n1 = frames[fi + 3ULL];
        u64 n2 = res;
        ftop = ftop - 1ULL;
        u64 im = lk_level_mk_imax_aux(rt, pool, n1, n2);
        (void)lk_dec(rt, n1);
        (void)lk_dec(rt, n2);
        if (im == 0ULL) {
          oom = 1u;
          continue;
        }
        u64 out = lk_level_add_offset(rt, im, k);
        (void)lk_dec(rt, im);
        if (out == 0ULL) {
          oom = 1u;
          continue;
        }
        res = out;
      } else if (kind == 3ULL) {
        u64 k = frames[fi + 1ULL];
        ftop = ftop - 1ULL;
        u64 out = lk_level_add_offset(rt, res, k);
        (void)lk_dec(rt, res);
        if (out == 0ULL) {
          oom = 1u;
          continue;
        }
        res = out;
      } else {
        u64 k = frames[fi + 1ULL];
        u64 abase = frames[fi + 2ULL];
        u64 pbase = frames[fi + 3ULL];
        u64 fcap_flat = 8ULL;
        u64 fraw_flat = c0_mheap_malloc(&rt->mh, fcap_flat << 3ULL);
        if (fraw_flat == 0ULL) {
          (void)lk_dec(rt, res);
          oom = 1u;
          continue;
        }
        u64 *fstk = (u64 *)fraw_flat;
        fstk[0ULL] = res;
        u64 fslen = 1ULL;
        res = 0ULL;
        while (fslen > 0ULL && oom == 0u) {
          fslen = fslen - 1ULL;
          u64 it = fstk[fslen];
          if ((it & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(it) == LK_LEVEL_TAG_MAX) {
            u64 c0 = lk_ctor_get(it, 0u);
            u64 c1 = lk_ctor_get(it, 1u);
            lk_inc(c0);
            lk_inc(c1);
            (void)lk_dec(rt, it);
            if (fslen + 2ULL > fcap_flat) {
              u64 nfc = (fcap_flat << 1ULL) + 2ULL;
              if (nfc <= fcap_flat || nfc > 0x01000000ULL) {
                (void)lk_dec(rt, c0);
                (void)lk_dec(rt, c1);
                oom = 1u;
                break;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)fstk, nfc << 3ULL);
              if (np == 0ULL) {
                (void)lk_dec(rt, c0);
                (void)lk_dec(rt, c1);
                oom = 1u;
                break;
              }
              fstk = (u64 *)np;
              fcap_flat = nfc;
            }
            fstk[fslen] = c1;
            fslen = fslen + 1ULL;
            fstk[fslen] = c0;
            fslen = fslen + 1ULL;
          } else {
            if (atop == acap) {
              u64 nac = acap << 1ULL;
              if (nac <= acap || nac > 0x01000000ULL) {
                (void)lk_dec(rt, it);
                oom = 1u;
                break;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)args, nac << 3ULL);
              if (np == 0ULL) {
                (void)lk_dec(rt, it);
                oom = 1u;
                break;
              }
              args = (u64 *)np;
              acap = nac;
            }
            args[atop] = it;
            atop = atop + 1ULL;
          }
        }
        while (fslen > 0ULL) {
          fslen = fslen - 1ULL;
          (void)lk_dec(rt, fstk[fslen]);
        }
        c0_mheap_free(&rt->mh, (u64)fstk);
        if (oom != 0u) {
          continue;
        }
        u32 found_next = 0u;
        while (ptop > pbase && found_next == 0u && oom == 0u) {
          ptop = ptop - 1ULL;
          u64 item = pend[ptop];
          if ((item & LK_SCALAR_MASK) == 0ULL &&
              lk_obj_tag(item) == LK_LEVEL_TAG_MAX) {
            if (ptop + 2ULL > pcap) {
              u64 npcap = (pcap << 1ULL) + 2ULL;
              if (npcap <= pcap || npcap > 0x01000000ULL) {
                oom = 1u;
                break;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)pend, npcap << 3ULL);
              if (np == 0ULL) {
                oom = 1u;
                break;
              }
              pend = (u64 *)np;
              pcap = npcap;
            }
            pend[ptop] = lk_ctor_get(item, 1u);
            ptop = ptop + 1ULL;
            pend[ptop] = lk_ctor_get(item, 0u);
            ptop = ptop + 1ULL;
          } else {
            cur = item;
            has_res = 0u;
            found_next = 1u;
          }
        }
        if (found_next == 0u && oom == 0u) {
          u64 count = atop - abase;
          u64 out = lk_level_finish_max(rt, pool, args + abase, count, k);
          u64 di = abase;
          while (di < atop) {
            (void)lk_dec(rt, args[di]);
            di = di + 1ULL;
          }
          atop = abase;
          ftop = ftop - 1ULL;
          if (out == 0ULL) {
            oom = 1u;
            continue;
          }
          res = out;
        }
      }
    }
  }
  if (oom != 0u) {
    while (atop > 0ULL) {
      atop = atop - 1ULL;
      (void)lk_dec(rt, args[atop]);
    }
    while (ftop > 0ULL) {
      ftop = ftop - 1ULL;
      u64 fi = ftop << 2ULL;
      if (frames[fi] == 2ULL) {
        (void)lk_dec(rt, frames[fi + 3ULL]);
      }
    }
    res = 0ULL;
  }
  c0_mheap_free(&rt->mh, (u64)pend);
  c0_mheap_free(&rt->mh, (u64)args);
  c0_mheap_free(&rt->mh, (u64)frames);
  return res;
}

u32 lk_level_is_geq_core(LkRuntime *rt, BiPool *pool, u64 u, u64 v) {
  if (u == v || v == LK_LEVEL_ZERO) {
    return 1u;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 24ULL);
  if (raw == 0ULL) {
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 cu = u;
  u64 cv = v;
  u32 mode = 0u;
  u32 val = 0u;

  while (1) {
    if (mode == 0u) {
      if (cv == LK_LEVEL_ZERO) {
        val = 1u;
        mode = 2u;
        continue;
      }
      u32 eq = lk_level_eq(rt, pool, cu, cv);
      if (eq == LK_RES_OOM) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return LK_RES_OOM;
      }
      if (eq != 0u) {
        val = 1u;
        mode = 2u;
      } else if ((cv & LK_SCALAR_MASK) == 0ULL &&
                 lk_obj_tag(cv) == LK_LEVEL_TAG_MAX) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        u64 b = top * 3ULL;
        stk[b] = 0ULL;
        stk[b + 1ULL] = cu;
        stk[b + 2ULL] = lk_ctor_get(cv, 1u);
        top = top + 1ULL;
        cv = lk_ctor_get(cv, 0u);
      } else if ((cu & LK_SCALAR_MASK) == 0ULL &&
                 lk_obj_tag(cu) == LK_LEVEL_TAG_MAX) {
        if (top + 2ULL > cap) {
          u64 ncap = (cap << 1ULL) + 2ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        u64 b0 = top * 3ULL;
        stk[b0] = 2ULL;
        stk[b0 + 1ULL] = cu;
        stk[b0 + 2ULL] = cv;
        top = top + 1ULL;
        u64 b1 = top * 3ULL;
        stk[b1] = 1ULL;
        stk[b1 + 1ULL] = lk_ctor_get(cu, 1u);
        stk[b1 + 2ULL] = cv;
        top = top + 1ULL;
        cu = lk_ctor_get(cu, 0u);
      } else if ((cu & LK_SCALAR_MASK) == 0ULL &&
                 lk_obj_tag(cu) == LK_LEVEL_TAG_IMAX) {
        cu = lk_ctor_get(cu, 1u);
      } else if ((cu & LK_SCALAR_MASK) == 0ULL &&
                 (cv & LK_SCALAR_MASK) == 0ULL &&
                 lk_obj_tag(cu) == LK_LEVEL_TAG_SUCC &&
                 lk_obj_tag(cv) == LK_LEVEL_TAG_SUCC) {
        cu = lk_ctor_get(cu, 0u);
        cv = lk_ctor_get(cv, 0u);
      } else {
        mode = 1u;
      }
    } else if (mode == 1u) {
      if ((cv & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(cv) == LK_LEVEL_TAG_IMAX) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
          if (np == 0ULL) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        u64 b = top * 3ULL;
        stk[b] = 0ULL;
        stk[b + 1ULL] = cu;
        stk[b + 2ULL] = lk_ctor_get(cv, 1u);
        top = top + 1ULL;
        cv = lk_ctor_get(cv, 0u);
        mode = 0u;
      } else {
        u64 bu = lk_level_get_level_offset(cu);
        u64 bv = lk_level_get_level_offset(cv);
        u32 base_ok = 0u;
        if (bv == LK_LEVEL_ZERO) {
          base_ok = 1u;
        } else {
          u32 beq = lk_level_eq(rt, pool, bu, bv);
          if (beq == LK_RES_OOM) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          base_ok = beq;
        }
        val = (base_ok != 0u && lk_level_get_offset(cu) >= lk_level_get_offset(cv)) ? 1u : 0u;
        mode = 2u;
      }
    } else {
      if (top == 0ULL) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return val;
      }
      top = top - 1ULL;
      u64 b = top * 3ULL;
      u64 kind = stk[b];
      if (kind == 0ULL) {
        if (val != 0u) {
          cu = stk[b + 1ULL];
          cv = stk[b + 2ULL];
          mode = 0u;
        }
      } else if (kind == 1ULL) {
        if (val == 0u) {
          cu = stk[b + 1ULL];
          cv = stk[b + 2ULL];
          mode = 0u;
        }
      } else {
        if (val == 0u) {
          cu = stk[b + 1ULL];
          cv = stk[b + 2ULL];
          mode = 1u;
        }
      }
    }
  }
  return 0u;
}

/* Upstream `lean_level_geq` (`src/kernel/level.cpp:392-394`, `Lean/Level.lean:405-562,797-817`):
   fast-path `u == v`, normalized `lk_level_is_geq_core`, then Lean `4.38.0` `Level.Canonical`
   flat-atom fallback checking `(Canonical.normalize v).le (Canonical.normalize u)`. */
u32 lk_level_is_geq(LkRuntime *rt, BiPool *pool, u64 u, u64 v) {
  u32 eq0 = lk_level_eq(rt, pool, u, v);
  if (eq0 != 0u) {
    return eq0;
  }
  u64 nu = lk_level_normalize(rt, pool, u);
  if (nu == 0ULL) {
    return LK_RES_OOM;
  }
  u64 nv = lk_level_normalize(rt, pool, v);
  if (nv == 0ULL) {
    (void)lk_dec(rt, nu);
    return LK_RES_OOM;
  }
  u32 r = lk_level_is_geq_core(rt, pool, nu, nv);
  if (r != 0u) {
    (void)lk_dec(rt, nu);
    (void)lk_dec(rt, nv);
    return r;
  }
  u64 stk_cap = 16ULL;
  u64 stk_raw = c0_mheap_malloc(&rt->mh, stk_cap << 5ULL);
  if (stk_raw == 0ULL) {
    (void)lk_dec(rt, nu);
    (void)lk_dec(rt, nv);
    return LK_RES_OOM;
  }
  u64 path_cap = 16ULL;
  u64 path_raw = c0_mheap_malloc(&rt->mh, path_cap << 3ULL);
  if (path_raw == 0ULL) {
    c0_mheap_free(&rt->mh, stk_raw);
    (void)lk_dec(rt, nu);
    (void)lk_dec(rt, nv);
    return LK_RES_OOM;
  }
  u64 atom_cap = 16ULL;
  u64 atom_raw = c0_mheap_malloc(&rt->mh, atom_cap << 5ULL);
  if (atom_raw == 0ULL) {
    c0_mheap_free(&rt->mh, path_raw);
    c0_mheap_free(&rt->mh, stk_raw);
    (void)lk_dec(rt, nu);
    (void)lk_dec(rt, nv);
    return LK_RES_OOM;
  }
  u64 name_cap = 32ULL;
  u64 name_raw = c0_mheap_malloc(&rt->mh, name_cap << 3ULL);
  if (name_raw == 0ULL) {
    c0_mheap_free(&rt->mh, atom_raw);
    c0_mheap_free(&rt->mh, path_raw);
    c0_mheap_free(&rt->mh, stk_raw);
    (void)lk_dec(rt, nu);
    (void)lk_dec(rt, nv);
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)stk_raw;
  u64 *path = (u64 *)path_raw;
  u64 *atoms = (u64 *)atom_raw;
  u64 *names = (u64 *)name_raw;
  u64 atom_len = 0ULL;
  u64 name_len = 0ULL;
  u64 mid_atoms = 0ULL;
  u32 oom = 0u;
  u32 pass = 0u;
  while (pass < 2u) {
    if (oom != 0u) {
      break;
    }
    u64 path_len = 0ULL;
    u64 root = (pass == 0u) ? nv : nu;
    stk[0ULL] = 0ULL;
    stk[1ULL] = root;
    stk[2ULL] = 0ULL;
    stk[3ULL] = 0ULL;
    u64 stk_top = 1ULL;
    while (oom == 0u) {
      if (stk_top == 0ULL) {
        break;
      }
      stk_top = stk_top - 1ULL;
      u64 sb = stk_top << 2ULL;
      u64 fkind = stk[sb];
      u64 fu = stk[sb + 1ULL];
      u64 fv = stk[sb + 2ULL];
      u64 fk = stk[sb + 3ULL];
      if (fkind == 2ULL) {
        if (path_len > 0ULL) {
          path_len = path_len - 1ULL;
        }
        continue;
      }
      if (stk_top + 2ULL > stk_cap) {
        u64 ncap = (stk_cap << 1ULL) + 2ULL;
        if (ncap <= stk_cap || ncap > 0x01000000ULL) {
          oom = 1u;
          continue;
        }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 5ULL);
        if (np == 0ULL) {
          oom = 1u;
          continue;
        }
        stk = (u64 *)np;
        stk_cap = ncap;
      }
      u32 emit_c = 0u;
      u64 emit_v = 0ULL;
      u32 is_imax_v = 0u;
      if (fkind == 0ULL) {
        if ((fu & LK_SCALAR_MASK) != 0ULL) {
          emit_c = 1u;
        } else {
          u32 tu = lk_obj_tag(fu);
          if (tu == LK_LEVEL_TAG_SUCC) {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 0ULL;
            stk[pb + 1ULL] = lk_ctor_get(fu, 0u);
            stk[pb + 2ULL] = 0ULL;
            stk[pb + 3ULL] = fk + 1ULL;
            stk_top = stk_top + 1ULL;
            continue;
          } else if (tu == LK_LEVEL_TAG_MAX) {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 0ULL;
            stk[pb + 1ULL] = lk_ctor_get(fu, 1u);
            stk[pb + 2ULL] = 0ULL;
            stk[pb + 3ULL] = fk;
            stk[pb + 4ULL] = 0ULL;
            stk[pb + 5ULL] = lk_ctor_get(fu, 0u);
            stk[pb + 6ULL] = 0ULL;
            stk[pb + 7ULL] = fk;
            stk_top = stk_top + 2ULL;
            continue;
          } else if (tu == LK_LEVEL_TAG_IMAX) {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 1ULL;
            stk[pb + 1ULL] = lk_ctor_get(fu, 0u);
            stk[pb + 2ULL] = lk_ctor_get(fu, 1u);
            stk[pb + 3ULL] = fk;
            stk_top = stk_top + 1ULL;
            continue;
          } else {
            emit_v = lk_ctor_get(fu, 0u);
          }
        }
      } else {
        if ((fv & LK_SCALAR_MASK) != 0ULL) {
          emit_c = 1u;
        } else {
          u32 tv = lk_obj_tag(fv);
          if (tv == LK_LEVEL_TAG_SUCC) {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 0ULL;
            stk[pb + 1ULL] = lk_ctor_get(fv, 0u);
            stk[pb + 2ULL] = 0ULL;
            stk[pb + 3ULL] = fk + 1ULL;
            stk[pb + 4ULL] = 0ULL;
            stk[pb + 5ULL] = fu;
            stk[pb + 6ULL] = 0ULL;
            stk[pb + 7ULL] = fk;
            stk_top = stk_top + 2ULL;
            continue;
          } else if (tv == LK_LEVEL_TAG_MAX) {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 1ULL;
            stk[pb + 1ULL] = fu;
            stk[pb + 2ULL] = lk_ctor_get(fv, 1u);
            stk[pb + 3ULL] = fk;
            stk[pb + 4ULL] = 1ULL;
            stk[pb + 5ULL] = fu;
            stk[pb + 6ULL] = lk_ctor_get(fv, 0u);
            stk[pb + 7ULL] = fk;
            stk_top = stk_top + 2ULL;
            continue;
          } else if (tv == LK_LEVEL_TAG_IMAX) {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 1ULL;
            stk[pb + 1ULL] = lk_ctor_get(fv, 0u);
            stk[pb + 2ULL] = lk_ctor_get(fv, 1u);
            stk[pb + 3ULL] = fk;
            stk[pb + 4ULL] = 1ULL;
            stk[pb + 5ULL] = fu;
            stk[pb + 6ULL] = lk_ctor_get(fv, 1u);
            stk[pb + 7ULL] = fk;
            stk_top = stk_top + 2ULL;
            continue;
          } else {
            emit_v = lk_ctor_get(fv, 0u);
            is_imax_v = 1u;
          }
        }
      }
      u32 in_path = 0u;
      if (emit_v != 0ULL) {
        u64 pi = 0ULL;
        while (pi < path_len) {
          if (lk_name_eq(pool, path[pi], emit_v) != 0u) {
            in_path = 1u;
            break;
          }
          pi = pi + 1ULL;
        }
        if (in_path == 0u) {
          emit_c = 1u;
        }
      }
      if (atom_len + 2ULL > atom_cap) {
        u64 ncap = (atom_cap << 1ULL) + 2ULL;
        if (ncap <= atom_cap || ncap > 0x01000000ULL) {
          oom = 1u;
          continue;
        }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)atoms, ncap << 5ULL);
        if (np == 0ULL) {
          oom = 1u;
          continue;
        }
        atoms = (u64 *)np;
        atom_cap = ncap;
      }
      u64 extra_n = (path_len << 1ULL) + 1ULL;
      if (name_len > 0x04000000ULL - extra_n) {
        oom = 1u;
        continue;
      }
      u64 need_n = name_len + extra_n;
      if (need_n > name_cap) {
        u64 ncap = name_cap << 1ULL;
        if (ncap < need_n) {
          ncap = need_n;
        }
        if (ncap > 0x04000000ULL) {
          ncap = 0x04000000ULL;
        }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)names, ncap << 3ULL);
        if (np == 0ULL) {
          oom = 1u;
          continue;
        }
        names = (u64 *)np;
        name_cap = ncap;
      }
      if (path_len + 1ULL > path_cap) {
        u64 ncap = path_cap << 1ULL;
        if (ncap <= path_cap || ncap > 0x01000000ULL) {
          oom = 1u;
          continue;
        }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)path, ncap << 3ULL);
        if (np == 0ULL) {
          oom = 1u;
          continue;
        }
        path = (u64 *)np;
        path_cap = ncap;
      }
      if (emit_c != 0u) {
        u32 keep_c = 0u;
        if (fk > 1ULL) {
          keep_c = 1u;
        } else if (fk == 1ULL) {
          if (path_len == 0ULL) {
            keep_c = 1u;
          }
        }
        if (keep_c != 0u) {
          u64 noff = name_len;
          u64 ci = 0ULL;
          while (ci < path_len) {
            names[name_len] = path[ci];
            name_len = name_len + 1ULL;
            ci = ci + 1ULL;
          }
          u64 ab = atom_len << 2ULL;
          atoms[ab] = 0ULL;
          atoms[ab + 1ULL] = fk;
          atoms[ab + 2ULL] = noff;
          atoms[ab + 3ULL] = path_len;
          atom_len = atom_len + 1ULL;
        }
      }
      if (emit_v != 0ULL) {
        u32 keep_v = 0u;
        if (in_path == 0u) {
          keep_v = 1u;
        } else if (fk != 0ULL) {
          keep_v = 1u;
        }
        if (keep_v != 0u) {
          u64 noff = name_len;
          u64 ci = 0ULL;
          while (ci < path_len) {
            names[name_len] = path[ci];
            name_len = name_len + 1ULL;
            ci = ci + 1ULL;
          }
          u64 vplen = path_len;
          if (in_path == 0u) {
            names[name_len] = emit_v;
            name_len = name_len + 1ULL;
            vplen = vplen + 1ULL;
          }
          u64 ab = atom_len << 2ULL;
          atoms[ab] = emit_v;
          atoms[ab + 1ULL] = fk;
          atoms[ab + 2ULL] = noff;
          atoms[ab + 3ULL] = vplen;
          atom_len = atom_len + 1ULL;
        }
        if (is_imax_v != 0u) {
          if (in_path == 0u) {
            path[path_len] = emit_v;
            path_len = path_len + 1ULL;
            u64 pb = stk_top << 2ULL;
            stk[pb] = 2ULL;
            stk[pb + 1ULL] = 0ULL;
            stk[pb + 2ULL] = 0ULL;
            stk[pb + 3ULL] = 0ULL;
            stk[pb + 4ULL] = 0ULL;
            stk[pb + 5ULL] = fu;
            stk[pb + 6ULL] = 0ULL;
            stk[pb + 7ULL] = fk;
            stk_top = stk_top + 2ULL;
          } else {
            u64 pb = stk_top << 2ULL;
            stk[pb] = 0ULL;
            stk[pb + 1ULL] = fu;
            stk[pb + 2ULL] = 0ULL;
            stk[pb + 3ULL] = fk;
            stk_top = stk_top + 1ULL;
          }
        }
      }
    }
    if (pass == 0u) {
      mid_atoms = atom_len;
    }
    pass = pass + 1u;
  }
  u32 res = 1u;
  if (oom != 0u) {
    res = LK_RES_OOM;
  } else {
    u64 ai = 0ULL;
    while (ai < mid_atoms) {
      u64 ab1 = ai << 2ULL;
      u64 v1 = atoms[ab1];
      u64 k1 = atoms[ab1 + 1ULL];
      u64 off1 = atoms[ab1 + 2ULL];
      u64 len1 = atoms[ab1 + 3ULL];
      u32 dom = 0u;
      u64 aj = mid_atoms;
      while (aj < atom_len) {
        u64 ab2 = aj << 2ULL;
        u64 v2 = atoms[ab2];
        u64 k2 = atoms[ab2 + 1ULL];
        u32 ok = 0u;
        if (v1 == 0ULL) {
          if (v2 == 0ULL) {
            if (k1 <= k2) {
              ok = 1u;
            }
          } else {
            if (k1 <= k2 + 1ULL) {
              ok = 1u;
            }
          }
        } else {
          if (v2 != 0ULL) {
            if (k1 <= k2) {
              if (lk_name_eq(pool, v1, v2) != 0u) {
                ok = 1u;
              }
            }
          }
        }
        if (ok != 0u) {
          u64 off2 = atoms[ab2 + 2ULL];
          u64 len2 = atoms[ab2 + 3ULL];
          u32 sub = 1u;
          u64 p2 = 0ULL;
          while (p2 < len2) {
            u64 target = names[off2 + p2];
            u32 found = 0u;
            u64 p1 = 0ULL;
            while (p1 < len1) {
              if (lk_name_eq(pool, names[off1 + p1], target) != 0u) {
                found = 1u;
                break;
              }
              p1 = p1 + 1ULL;
            }
            if (found == 0u) {
              sub = 0u;
              break;
            }
            p2 = p2 + 1ULL;
          }
          if (sub != 0u) {
            dom = 1u;
            break;
          }
        }
        aj = aj + 1ULL;
      }
      if (dom == 0u) {
        res = 0u;
        break;
      }
      ai = ai + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)names);
  c0_mheap_free(&rt->mh, (u64)atoms);
  c0_mheap_free(&rt->mh, (u64)path);
  c0_mheap_free(&rt->mh, (u64)stk);
  (void)lk_dec(rt, nu);
  (void)lk_dec(rt, nv);
  return res;
}

/* Upstream `lean_level_is_equiv` (`src/kernel/level.cpp:387-390`, `Lean/Level.lean:568-581`):
   fast-path `u == v`, normalized `nu == nv`, then `Canonical` antisymmetry `geq u v && geq v u`. */
u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v) {
  u32 eq0 = lk_level_eq(rt, pool, u, v);
  if (eq0 != 0u) {
    return eq0;
  }
  u64 nu = lk_level_normalize(rt, pool, u);
  if (nu == 0ULL) {
    return LK_RES_OOM;
  }
  u64 nv = lk_level_normalize(rt, pool, v);
  if (nv == 0ULL) {
    (void)lk_dec(rt, nu);
    return LK_RES_OOM;
  }
  u32 r = lk_level_eq(rt, pool, nu, nv);
  (void)lk_dec(rt, nu);
  (void)lk_dec(rt, nv);
  if (r != 0u) {
    return r;
  }
  u32 g1 = lk_level_is_geq(rt, pool, u, v);
  if (g1 != 1u) {
    return g1;
  }
  return lk_level_is_geq(rt, pool, v, u);
}

u64 lk_level_lookup_param(BiPool *pool, u64 ps, u64 vs, u64 target) {
  while ((ps & LK_SCALAR_MASK) == 0ULL && (vs & LK_SCALAR_MASK) == 0ULL) {
    if (lk_name_eq(pool, lk_ctor_get(ps, 0u), target) != 0u) {
      return lk_ctor_get(vs, 0u);
    }
    ps = lk_ctor_get(ps, 1u);
    vs = lk_ctor_get(vs, 1u);
  }
  return 0ULL;
}

u64 lk_level_instantiate(LkRuntime *rt, BiPool *pool, u64 u, u64 ps, u64 vs) {
  if (lk_level_has_param(u) == 0u ||
      (ps & LK_SCALAR_MASK) != 0ULL || (vs & LK_SCALAR_MASK) != 0ULL) {
    lk_inc(u);
    return u;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 cur = u;
  u32 has_res = 0u;
  u64 res = 0ULL;
  u32 oom = 0u;

  while (oom == 0u) {
    if (has_res == 0u) {
      if (lk_level_has_param(cur) == 0u) {
        lk_inc(cur);
        res = cur;
        has_res = 1u;
      } else {
        u32 t = lk_obj_tag(cur);
        if (t == LK_LEVEL_TAG_PARAM) {
          u64 found = lk_level_lookup_param(pool, ps, vs, lk_ctor_get(cur, 0u));
          if (found != 0ULL) {
            lk_inc(found);
            res = found;
          } else {
            lk_inc(cur);
            res = cur;
          }
          has_res = 1u;
        } else {
          if (top == cap) {
            u64 ncap = cap << 1ULL;
            if (ncap <= cap || ncap > 0x01000000ULL) {
              oom = 1u;
              continue;
            }
            u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
            if (np == 0ULL) {
              oom = 1u;
              continue;
            }
            stk = (u64 *)np;
            cap = ncap;
          }
          u64 b = top * 3ULL;
          stk[b] = cur;
          stk[b + 1ULL] = (t == LK_LEVEL_TAG_SUCC) ? 0ULL : 1ULL;
          stk[b + 2ULL] = 0ULL;
          top = top + 1ULL;
          cur = lk_ctor_get(cur, 0u);
        }
      }
    } else {
      if (top == 0ULL) {
        break;
      }
      u64 b = (top - 1ULL) * 3ULL;
      u64 orig = stk[b];
      u64 st = stk[b + 1ULL];
      if (st == 0ULL) {
        top = top - 1ULL;
        if (res == lk_ctor_get(orig, 0u)) {
          (void)lk_dec(rt, res);
          lk_inc(orig);
          res = orig;
        } else {
          res = lk_level_mk_succ(rt, res);
          if (res == 0ULL) {
            oom = 1u;
          }
        }
      } else if (st == 1ULL) {
        stk[b + 1ULL] = 2ULL;
        stk[b + 2ULL] = res;
        cur = lk_ctor_get(orig, 1u);
        res = 0ULL;
        has_res = 0u;
      } else {
        u64 lhs = stk[b + 2ULL];
        u64 rhs = res;
        top = top - 1ULL;
        u32 unchanged = 0u;
        if (lhs == lk_ctor_get(orig, 0u)) {
          if (rhs == lk_ctor_get(orig, 1u)) {
            unchanged = 1u;
          }
        }
        u64 out = 0ULL;
        if (unchanged != 0u) {
          lk_inc(orig);
          out = orig;
        } else {
          u32 t = lk_obj_tag(orig);
          out = (t == LK_LEVEL_TAG_MAX)
            ? lk_level_mk_max(rt, pool, lhs, rhs)
            : lk_level_mk_imax(rt, pool, lhs, rhs);
        }
        (void)lk_dec(rt, lhs);
        (void)lk_dec(rt, rhs);
        if (out == 0ULL) {
          oom = 1u;
        } else {
          res = out;
        }
      }
    }
  }
  if (oom != 0u) {
    while (top > 0ULL) {
      top = top - 1ULL;
      u64 b = top * 3ULL;
      if (stk[b + 1ULL] == 2ULL) {
        (void)lk_dec(rt, stk[b + 2ULL]);
      }
    }
    res = 0ULL;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return res;
}

u32 lk_level_list_eq(LkRuntime *rt, BiPool *pool, u64 us, u64 vs) {
  while (1) {
    if (us == vs) {
      return 1u;
    }
    u32 su = ((us & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sv = ((vs & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (su != 0u && sv != 0u) {
      return 1u;
    }
    if (su != sv) {
      return 0u;
    }
    u32 eq = lk_level_eq(rt, pool, lk_ctor_get(us, 0u), lk_ctor_get(vs, 0u));
    if (eq != 1u) {
      return eq;
    }
    us = lk_ctor_get(us, 1u);
    vs = lk_ctor_get(vs, 1u);
  }
  return 0u;
}

u64 lk_level_list_instantiate(LkRuntime *rt, BiPool *pool, u64 us, u64 ps, u64 vs) {
  if ((us & LK_SCALAR_MASK) != 0ULL ||
      (ps & LK_SCALAR_MASK) != 0ULL || (vs & LK_SCALAR_MASK) != 0ULL) {
    lk_inc(us);
    return us;
  }
  u64 len = 0ULL;
  u64 cur = us;
  while ((cur & LK_SCALAR_MASK) == 0ULL) {
    if (len >= 0x0FFFFFFFULL) {
      return 0ULL;
    }
    len = len + 1ULL;
    cur = lk_ctor_get(cur, 1u);
  }
  u64 raw = c0_mheap_malloc(&rt->mh, len << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *arr = (u64 *)raw;
  u64 i = 0ULL;
  u32 changed = 0u;
  cur = us;
  while (i < len) {
    u64 orig = lk_ctor_get(cur, 0u);
    u64 nu = lk_level_instantiate(rt, pool, orig, ps, vs);
    if (nu == 0ULL) {
      u64 j = 0ULL;
      while (j < i) {
        (void)lk_dec(rt, arr[j]);
        j = j + 1ULL;
      }
      c0_mheap_free(&rt->mh, raw);
      return 0ULL;
    }
    if (nu != orig) {
      changed = 1u;
    }
    arr[i] = nu;
    cur = lk_ctor_get(cur, 1u);
    i = i + 1ULL;
  }
  if (changed == 0u) {
    u64 j = 0ULL;
    while (j < len) {
      (void)lk_dec(rt, arr[j]);
      j = j + 1ULL;
    }
    c0_mheap_free(&rt->mh, raw);
    lk_inc(us);
    return us;
  }
  u64 acc = LK_LIST_NIL;
  while (len > 0ULL) {
    len = len - 1ULL;
    u64 node = lk_list_cons(rt, arr[len], acc);
    if (node == 0ULL) {
      while (len > 0ULL) {
        len = len - 1ULL;
        (void)lk_dec(rt, arr[len]);
      }
      c0_mheap_free(&rt->mh, raw);
      return 0ULL;
    }
    acc = node;
  }
  c0_mheap_free(&rt->mh, raw);
  return acc;
}

/* Upstream `get_undef_param` (`level.cpp:251-261`): returns `0ULL` if all universe params in `l`
   occur in `lparams`, `LK_LEVEL_UNDEF_OOM (2ULL)` on worklist OOM, or the borrowed `Name` of
   the first undefined universe parameter in preorder DFS. */
u64 lk_level_get_undef_param(LkRuntime *rt, BiPool *pool, u64 l, u64 lparams) {
  if (lk_level_has_param(l) == 0u) {
    return 0ULL;
  }
  if ((l & LK_SCALAR_MASK) == 0ULL && lk_obj_tag(l) == LK_LEVEL_TAG_PARAM) {
    u64 nm = lk_ctor_get(l, 0u);
    u64 ps = lparams;
    while ((ps & LK_SCALAR_MASK) == 0ULL) {
      if (lk_name_eq(pool, nm, lk_ctor_get(ps, 0u)) != 0u) {
        return 0ULL;
      }
      ps = lk_ctor_get(ps, 1u);
    }
    return nm;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return LK_LEVEL_UNDEF_OOM;
  }
  u64 *stk = (u64 *)raw;
  stk[0ULL] = l;
  u64 top = 1ULL;
  u64 found = 0ULL;
  u32 oom = 0u;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top];
    if (lk_level_has_param(cur) == 0u) {
      continue;
    }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_LEVEL_TAG_PARAM) {
      u64 nm = lk_ctor_get(cur, 0u);
      u64 ps = lparams;
      u32 ok = 0u;
      while ((ps & LK_SCALAR_MASK) == 0ULL) {
        if (lk_name_eq(pool, nm, lk_ctor_get(ps, 0u)) != 0u) {
          ok = 1u;
          break;
        }
        ps = lk_ctor_get(ps, 1u);
      }
      if (ok == 0u) {
        found = nm;
        break;
      }
    } else if (tag == LK_LEVEL_TAG_SUCC) {
      if (top == cap) {
        u64 ncap = cap << 1ULL;
        if (ncap <= cap || ncap > 0x01000000ULL) {
          oom = 1u;
          break;
        }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
        if (np == 0ULL) {
          oom = 1u;
          break;
        }
        stk = (u64 *)np;
        cap = ncap;
      }
      stk[top] = lk_ctor_get(cur, 0u);
      top = top + 1ULL;
    } else if (tag == LK_LEVEL_TAG_MAX || tag == LK_LEVEL_TAG_IMAX) {
      if (top + 2ULL > cap) {
        u64 ncap = (cap << 1ULL) + 2ULL;
        if (ncap <= cap || ncap > 0x01000000ULL) {
          oom = 1u;
          break;
        }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
        if (np == 0ULL) {
          oom = 1u;
          break;
        }
        stk = (u64 *)np;
        cap = ncap;
      }
      stk[top] = lk_ctor_get(cur, 1u);
      top = top + 1ULL;
      stk[top] = lk_ctor_get(cur, 0u);
      top = top + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return (oom != 0u) ? LK_LEVEL_UNDEF_OOM : found;
}

/* Upstream `lparams_to_levels` (`level.cpp:395-400`): maps `List Name` `[u1, ..., un]` to owned
   `List Level` `[param u1, ..., param un]` (`0ULL` on OOM). */
u64 lk_level_lparams_to_levels(LkRuntime *rt, u64 lparams) {
  if ((lparams & LK_SCALAR_MASK) != 0ULL) {
    return LK_LIST_NIL;
  }
  u64 len = 0ULL;
  u64 cur = lparams;
  while ((cur & LK_SCALAR_MASK) == 0ULL) {
    if (len >= 0x0FFFFFFFULL) {
      return 0ULL;
    }
    len = len + 1ULL;
    cur = lk_ctor_get(cur, 1u);
  }
  u64 raw = c0_mheap_malloc(&rt->mh, len << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *arr = (u64 *)raw;
  u64 i = 0ULL;
  cur = lparams;
  while (i < len) {
    arr[i] = lk_ctor_get(cur, 0u);
    cur = lk_ctor_get(cur, 1u);
    i = i + 1ULL;
  }
  u64 acc = LK_LIST_NIL;
  while (len > 0ULL) {
    len = len - 1ULL;
    u64 nm = arr[len];
    lk_inc(nm);
    u64 p = lk_level_mk_param(rt, nm);
    if (p == 0ULL) {
      (void)lk_dec(rt, acc);
      c0_mheap_free(&rt->mh, raw);
      return 0ULL;
    }
    u64 node = lk_list_cons(rt, p, acc);
    if (node == 0ULL) {
      c0_mheap_free(&rt->mh, raw);
      return 0ULL;
    }
    acc = node;
  }
  c0_mheap_free(&rt->mh, raw);
  return acc;
}
"

/-- All `Level` & `List` C0 functions (`25 + 10 + 10 = 45` functions). -/
@[expose] def lkLevel_fns : List Fn :=
  lkLevelCore_fns ++ lkLevelAlg_fns ++ lkLevelNormGeq_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkNameMod` + `lkLevel_fns`. -/
@[expose] def lkLevelMod : LeanQbe.T.Module :=
  { fns := lkNameMod.fns ++ lkLevel_fns, externs := [], exits := [] }

end

#guard lkLevelCore_fns.length == 25
#guard lkLevelAlg_fns.length == 10
#guard lkLevelNormGeq_fns.length == 10
#guard lkLevel_fns.length == 45
#guard (lkLevelMod.fns.map Fn.name).eraseDups.length == lkLevelMod.fns.length
#guard lkLevelMod.checkAcyclic == true
#guard lkLevel_fns.all (fun f => f.as.length <= 5)

public section

theorem lkLevelMod_checkAcyclic : lkLevelMod.checkAcyclic = true := by t_kernel_rfl

theorem lkLevelCore_fns_wf : ∀ f ∈ lkLevelCore_fns, f.Wf := by
  intro f hf
  simp only [lkLevelCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_list_nil_wf
  · exact lk_list_cons_wf
  · exact lk_list_head_wf
  · exact lk_list_tail_wf
  · exact lk_list_len_wf
  · exact lk_level_mk_data_wf
  · exact lk_level_zero_wf
  · exact lk_level_data_wf
  · exact lk_level_hash_wf
  · exact lk_level_depth_wf
  · exact lk_level_has_mvar_wf
  · exact lk_level_has_param_wf
  · exact lk_level_mk_succ_wf
  · exact lk_level_mk_one_wf
  · exact lk_level_is_one_wf
  · exact lk_level_mk_max_raw_wf
  · exact lk_level_mk_imax_raw_wf
  · exact lk_level_mk_param_wf
  · exact lk_level_mk_mvar_wf
  · exact lk_level_get_offset_wf
  · exact lk_level_get_level_offset_wf
  · exact lk_level_add_offset_wf
  · exact lk_level_is_explicit_wf
  · exact lk_level_is_already_norm_cheap_wf
  · exact lk_level_ctor_rank_wf

theorem lkLevelAlg_fns_wf : ∀ f ∈ lkLevelAlg_fns, f.Wf := by
  intro f hf
  simp only [lkLevelAlg_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_level_is_never_zero_wf
  · exact lk_level_is_always_zero_wf
  · exact lk_level_normalizes_to_zero_wf
  · exact lk_level_eq_wf
  · exact lk_level_subsumes_wf
  · exact lk_level_mk_max_wf
  · exact lk_level_mk_imax_wf
  · exact lk_level_norm_lt_wf
  · exact lk_level_mk_imax_aux_wf
  · exact lk_level_finish_max_wf

theorem lkLevelNormGeq_fns_wf : ∀ f ∈ lkLevelNormGeq_fns, f.Wf := by
  intro f hf
  simp only [lkLevelNormGeq_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_level_normalize_wf
  · exact lk_level_is_geq_core_wf
  · exact lk_level_is_geq_wf
  · exact lk_level_is_equivalent_wf
  · exact lk_level_lookup_param_wf
  · exact lk_level_instantiate_wf
  · exact lk_level_list_eq_wf
  · exact lk_level_list_instantiate_wf
  · exact lk_level_get_undef_param_wf
  · exact lk_level_lparams_to_levels_wf

theorem lkLevel_fns_wf : ∀ f ∈ lkLevel_fns, f.Wf := by
  intro f hf
  simp only [lkLevel_fns, List.mem_append] at hf
  rcases hf with (hc | ha) | hn
  · exact lkLevelCore_fns_wf f hc
  · exact lkLevelAlg_fns_wf f ha
  · exact lkLevelNormGeq_fns_wf f hn

end

end LeanQbe.T.Examples.LeanKernel.Core.Level
