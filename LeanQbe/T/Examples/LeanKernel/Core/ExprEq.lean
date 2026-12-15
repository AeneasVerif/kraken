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
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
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
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr

/-!
# Upstream-Faithful `expr_eq_fn<CompareBinderInfo>` (`Examples/LeanKernel/Core/ExprEq`)

100% faithful acyclic port of Lean `4.38.0` (`6cb9bf8b09`) `src/kernel/expr_eq_fn.cpp`:
- Pointer-equality fast path (`a == b`), 32-bit `Expr.Data.hash` fast-fail, and `m_tag` fast-fail.
- Exact `App` left-spine unrolling loop.
- DAG pointer-pair memoization using `LK-2a`'s `LkPtrPairSet` (`lk_pset_contains`/`lk_pset_insert`)
  for shared/persistent (`!lk_is_exclusive`) non-leaf pairs.
- Full structural comparison across all 12 `Expr` kinds, including `letE` `nondep` comparison in
  both `eqv` (`compare_bi = 0`) and `equal` (`compare_bi = 1`), `binderName`/`binderInfo` gated on
  `compare_bi`, `KVMap` `mdata` comparison (`DataValue` tags `0..5`), `Literal`, and `Proj`.
- `0` externs, `0` exits, `0` stackalloc, acyclic, `<= 6` args, UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ExprEq

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr

public section

c0_header! "lk_expr_eq.h" "
#ifndef LK_EXPR_EQ_H
#define LK_EXPR_EQ_H

#define LK_DV_STRING       0u
#define LK_DV_BOOL         1u
#define LK_DV_NAME         2u
#define LK_DV_NAT          3u
#define LK_DV_INT          4u
#define LK_DV_SYNTAX       5u

#define LK_SYNTAX_MISSING  0u
#define LK_SYNTAX_NODE     1u
#define LK_SYNTAX_ATOM     2u
#define LK_SYNTAX_IDENT    3u

#define LK_PRERES_NS       0u
#define LK_PRERES_DECL     1u

#endif
"

lk_c0! lkSyntaxEqCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_expr_eq.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern u64 lk_string_size(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u32 lk_string_eq(u64 a, u64 b);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);

u32 lk_int_eq(u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  u64 sa = a & LK_SCALAR_MASK;
  u64 sb = b & LK_SCALAR_MASK;
  if (sa != 0ULL || sb != 0ULL) {
    return 0u;
  }
  LkMpz *za = (LkMpz *)a;
  LkMpz *zb = (LkMpz *)b;
  if (za->mp_size != zb->mp_size) {
    return 0u;
  }
  i32 sz = za->mp_size;
  u64 n = (sz < 0) ? (u64)(-(i64)sz) : (u64)(u32)sz;
  u64 i = 0ULL;
  while (i < n) {
    if (za->mp_d[i] != zb->mp_d[i]) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u64 lk_substring_repair_pos(u64 s, u64 pos_nat) {
  u64 sz = lk_string_size(s);
  u64 blen = (sz > 0ULL) ? (sz - 1ULL) : 0ULL;
  if ((pos_nat & LK_SCALAR_MASK) == 0ULL) {
    return blen;
  }
  u64 p = pos_nat >> 1ULL;
  if (p < blen) {
    u32 b = lk_string_byte_at(s, p);
    if ((b & 0xC0u) != 0x80u) {
      return p;
    }
    return blen;
  }
  return blen;
}

u32 lk_substring_raw_eq(u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  u64 sa = lk_ctor_get(a, 0u);
  u64 ba = lk_substring_repair_pos(sa, lk_ctor_get(a, 1u));
  u64 ea = lk_substring_repair_pos(sa, lk_ctor_get(a, 2u));
  u64 sb = lk_ctor_get(b, 0u);
  u64 bb = lk_substring_repair_pos(sb, lk_ctor_get(b, 1u));
  u64 eb = lk_substring_repair_pos(sb, lk_ctor_get(b, 2u));
  u64 la = (ea > ba) ? (ea - ba) : 0ULL;
  u64 lb = (eb > bb) ? (eb - bb) : 0ULL;
  if (la != lb) {
    return 0u;
  }
  u64 i = 0ULL;
  while (i < la) {
    if (lk_string_byte_at(sa, ba + i) != lk_string_byte_at(sb, bb + i)) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_string_list_eq(u64 a, u64 b) {
  while (1) {
    if (a == b) {
      return 1u;
    }
    u32 sa = ((a & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sb = ((b & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (sa != 0u && sb != 0u) {
      return 1u;
    }
    if (sa != sb) {
      return 0u;
    }
    if (lk_string_eq(lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) == 0u) {
      return 0u;
    }
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return 0u;
}

u32 lk_preresolved_list_eq(BiPool *pool, u64 a, u64 b) {
  while (1) {
    if (a == b) {
      return 1u;
    }
    u32 sa = ((a & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sb = ((b & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (sa != 0u && sb != 0u) {
      return 1u;
    }
    if (sa != sb) {
      return 0u;
    }
    u64 pa = lk_ctor_get(a, 0u);
    u64 pb = lk_ctor_get(b, 0u);
    if (pa != pb) {
      u32 ta = lk_obj_tag(pa);
      if (ta != lk_obj_tag(pb)) {
        return 0u;
      }
      if (lk_name_eq(pool, lk_ctor_get(pa, 0u), lk_ctor_get(pb, 0u)) == 0u) {
        return 0u;
      }
      if (ta == LK_PRERES_DECL) {
        if (lk_string_list_eq(lk_ctor_get(pa, 1u), lk_ctor_get(pb, 1u)) == 0u) {
          return 0u;
        }
      }
    }
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return 0u;
}

u32 lk_syntax_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  u32 ta0 = lk_obj_tag(a);
  if (ta0 != lk_obj_tag(b)) {
    return 0u;
  }
  if (ta0 == LK_SYNTAX_MISSING) {
    return 1u;
  }
  if (ta0 == LK_SYNTAX_ATOM) {
    return lk_string_eq(lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
  }
  if (ta0 == LK_SYNTAX_IDENT) {
    if (lk_substring_raw_eq(lk_ctor_get(a, 1u), lk_ctor_get(b, 1u)) == 0u) {
      return 0u;
    }
    if (lk_name_eq(pool, lk_ctor_get(a, 2u), lk_ctor_get(b, 2u)) == 0u) {
      return 0u;
    }
    return lk_preresolved_list_eq(pool, lk_ctor_get(a, 3u), lk_ctor_get(b, 3u));
  }
  if (ta0 != LK_SYNTAX_NODE) {
    return 0u;
  }
  if (lk_name_eq(pool, lk_ctor_get(a, 1u), lk_ctor_get(b, 1u)) == 0u) {
    return 0u;
  }
  LkArray *aa0 = (LkArray *)lk_ctor_get(a, 2u);
  LkArray *ab0 = (LkArray *)lk_ctor_get(b, 2u);
  u64 sz0 = aa0->m_size;
  if (sz0 != ab0->m_size) {
    return 0u;
  }
  if (sz0 == 0ULL) {
    return 1u;
  }
  if (sz0 > 0x01000000ULL) {
    return LK_RES_OOM;
  }
  u64 cap = (sz0 > 32ULL) ? sz0 : 32ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 16ULL);
  if (raw == 0ULL) {
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 k0 = sz0;
  while (k0 > 1ULL) {
    k0 = k0 - 1ULL;
    stk[top << 1ULL] = aa0->m_data[k0];
    stk[(top << 1ULL) + 1ULL] = ab0->m_data[k0];
    top = top + 1ULL;
  }
  u64 ca = aa0->m_data[0ULL];
  u64 cb = ab0->m_data[0ULL];
  while (1) {
    if (ca != cb) {
      u32 ta = lk_obj_tag(ca);
      if (ta != lk_obj_tag(cb)) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0u;
      }
      if (ta == LK_SYNTAX_ATOM) {
        if (lk_string_eq(lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else if (ta == LK_SYNTAX_IDENT) {
        if (lk_substring_raw_eq(lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u)) == 0u ||
            lk_name_eq(pool, lk_ctor_get(ca, 2u), lk_ctor_get(cb, 2u)) == 0u ||
            lk_preresolved_list_eq(pool, lk_ctor_get(ca, 3u), lk_ctor_get(cb, 3u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else if (ta == LK_SYNTAX_NODE) {
        if (lk_name_eq(pool, lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
        LkArray *aa = (LkArray *)lk_ctor_get(ca, 2u);
        LkArray *ab = (LkArray *)lk_ctor_get(cb, 2u);
        u64 sz = aa->m_size;
        if (sz != ab->m_size) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
        if (sz > 0ULL) {
          u64 need = sz - 1ULL;
          if (need > 0x01000000ULL || top > 0x01000000ULL - need) {
            c0_mheap_free(&rt->mh, (u64)stk);
            return LK_RES_OOM;
          }
          if (top + need > cap) {
            u64 ncap = cap;
            while (ncap < top + need) {
              u64 nxt = ncap << 1ULL;
              if (nxt <= ncap || nxt > 0x01000000ULL) {
                ncap = top + need;
                break;
              }
              ncap = nxt;
            }
            u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 16ULL);
            if (np == 0ULL) {
              c0_mheap_free(&rt->mh, (u64)stk);
              return LK_RES_OOM;
            }
            stk = (u64 *)np;
            cap = ncap;
          }
          u64 k = sz;
          while (k > 1ULL) {
            k = k - 1ULL;
            stk[top << 1ULL] = aa->m_data[k];
            stk[(top << 1ULL) + 1ULL] = ab->m_data[k];
            top = top + 1ULL;
          }
          ca = aa->m_data[0ULL];
          cb = ab->m_data[0ULL];
          continue;
        }
      } else if (ta != LK_SYNTAX_MISSING) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0u;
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

u32 lk_data_value_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  u32 ta = lk_obj_tag(a);
  if (ta != lk_obj_tag(b)) {
    return 0u;
  }
  if (ta == LK_DV_STRING) {
    return lk_string_eq(lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  if (ta == LK_DV_BOOL) {
    return (lk_ctor_get_uint8(a, 0u) == lk_ctor_get_uint8(b, 0u)) ? 1u : 0u;
  }
  if (ta == LK_DV_NAME) {
    return lk_name_eq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  if (ta == LK_DV_NAT) {
    return (lk_nat_beq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 0ULL) ? 1u : 0u;
  }
  if (ta == LK_DV_INT) {
    return lk_int_eq(lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  if (ta == LK_DV_SYNTAX) {
    return lk_syntax_eq(rt, pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  return 0u;
}

u32 lk_mdata_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  while (1) {
    if (a == b) {
      return 1u;
    }
    u32 sa = ((a & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    u32 sb = ((b & LK_SCALAR_MASK) != 0ULL) ? 1u : 0u;
    if (sa != 0u && sb != 0u) {
      return 1u;
    }
    if (sa != sb) {
      return 0u;
    }
    u64 pa = lk_ctor_get(a, 0u);
    u64 pb = lk_ctor_get(b, 0u);
    if (pa != pb) {
      if (lk_name_eq(pool, lk_ctor_get(pa, 0u), lk_ctor_get(pb, 0u)) == 0u) {
        return 0u;
      }
      u32 dv = lk_data_value_eq(rt, pool, lk_ctor_get(pa, 1u), lk_ctor_get(pb, 1u));
      if (dv != 1u) {
        return dv;
      }
    }
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return 0u;
}
"

lk_c0! lkExprEqCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_expr_eq.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_exclusive(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_level_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_level_list_eq(LkRuntime *rt, BiPool *pool, u64 us, u64 vs);
extern u32 lk_expr_hash(u64 e);
extern u32 lk_expr_binder_info(u64 e);
extern u32 lk_expr_let_nondep(u64 e);
extern u32 lk_lit_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_mdata_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern void lk_pset_init(LkPtrPairSet *s);
extern void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
extern u32 lk_pset_contains(LkPtrPairSet *s, u64 a, u64 b);
extern u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);

u32 lk_expr_eq_core(LkRuntime *rt, BiPool *pool, u64 a, u64 b, u32 compare_bi) {
  if (a == b) {
    return 1u;
  }
  if (lk_expr_hash(a) != lk_expr_hash(b)) {
    return 0u;
  }
  u32 ta0 = lk_obj_tag(a);
  if (ta0 != lk_obj_tag(b)) {
    return 0u;
  }
  if (ta0 == LK_EXPR_BVAR) {
    return (lk_nat_beq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) != 0ULL) ? 1u : 0u;
  }
  if (ta0 == LK_EXPR_FVAR || ta0 == LK_EXPR_MVAR) {
    return lk_name_eq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  if (ta0 == LK_EXPR_SORT) {
    return lk_level_eq(rt, pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  if (ta0 == LK_EXPR_LIT) {
    return lk_lit_eq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u));
  }
  if (ta0 == LK_EXPR_CONST) {
    if (lk_name_eq(pool, lk_ctor_get(a, 0u), lk_ctor_get(b, 0u)) == 0u) {
      return 0u;
    }
    return lk_level_list_eq(rt, pool, lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
  }
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return LK_RES_OOM;
  }
  LkPtrPairSet *ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u64 cap = 32ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 24ULL);
  if (raw == 0ULL) {
    lk_pset_destroy(&rt->mh, ps);
    c0_mheap_free(&rt->mh, ps_raw);
    return LK_RES_OOM;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 ca = a;
  u64 cb = b;
  u32 res = 1u;
  u32 done = 0u;

  while (done == 0u) {
    if (ca != cb) {
      if (lk_expr_hash(ca) != lk_expr_hash(cb)) {
        res = 0u;
        done = 1u;
        break;
      }
      u32 ta = lk_obj_tag(ca);
      if (ta != lk_obj_tag(cb)) {
        res = 0u;
        done = 1u;
        break;
      }
      if (ta == LK_EXPR_BVAR) {
        if (lk_nat_beq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0ULL) {
          res = 0u;
          done = 1u;
          break;
        }
      } else if (ta == LK_EXPR_FVAR || ta == LK_EXPR_MVAR) {
        if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
          res = 0u;
          done = 1u;
          break;
        }
      } else if (ta == LK_EXPR_SORT) {
        u32 leq = lk_level_eq(rt, pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u));
        if (leq != 1u) {
          res = leq;
          done = 1u;
          break;
        }
      } else if (ta == LK_EXPR_LIT) {
        if (lk_lit_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
          res = 0u;
          done = 1u;
          break;
        }
      } else {
        u32 memo = (lk_is_exclusive(ca) == 0u && lk_is_exclusive(cb) == 0u) ? 1u : 0u;
        u32 cached = (memo != 0u && lk_pset_contains(ps, ca, cb) != 0u) ? 1u : 0u;
        if (cached == 0u) {
          if (ta == LK_EXPR_CONST) {
            if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
              res = 0u;
              done = 1u;
              break;
            }
            u32 lleq = lk_level_list_eq(rt, pool, lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u));
            if (lleq != 1u) {
              res = lleq;
              done = 1u;
              break;
            }
            if (memo != 0u) {
              if (lk_pset_insert(&rt->mh, ps, ca, cb) == 2u) {
                res = LK_RES_OOM;
                done = 1u;
                break;
              }
            }
          } else if (ta == LK_EXPR_APP) {
            u32 spine_done = 0u;
            u32 cur_memo = memo;
            while (spine_done == 0u) {
              if (top + 2ULL > cap) {
                u64 ncap = (cap << 1ULL) + 2ULL;
                if (ncap <= cap || ncap > 0x01000000ULL) {
                  res = LK_RES_OOM;
                  done = 1u;
                  break;
                }
                u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
                if (np == 0ULL) {
                  res = LK_RES_OOM;
                  done = 1u;
                  break;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              if (cur_memo != 0u) {
                u64 bm = top * 3ULL;
                stk[bm] = ca;
                stk[bm + 1ULL] = cb;
                stk[bm + 2ULL] = 1ULL;
                top = top + 1ULL;
              }
              u64 ba = top * 3ULL;
              stk[ba] = lk_ctor_get(ca, 1u);
              stk[ba + 1ULL] = lk_ctor_get(cb, 1u);
              stk[ba + 2ULL] = 0ULL;
              top = top + 1ULL;
              ca = lk_ctor_get(ca, 0u);
              cb = lk_ctor_get(cb, 0u);
              if (ca == cb) {
                spine_done = 1u;
              } else if (lk_expr_hash(ca) != lk_expr_hash(cb)) {
                res = 0u;
                done = 1u;
                break;
              } else {
                u32 tfa = lk_obj_tag(ca);
                if (tfa != lk_obj_tag(cb)) {
                  res = 0u;
                  done = 1u;
                  break;
                }
                if (tfa != LK_EXPR_APP) {
                  spine_done = 2u;
                } else {
                  cur_memo = (lk_is_exclusive(ca) == 0u && lk_is_exclusive(cb) == 0u) ? 1u : 0u;
                  if (cur_memo != 0u && lk_pset_contains(ps, ca, cb) != 0u) {
                    spine_done = 1u;
                  }
                }
              }
            }
            if (done != 0u) {
              break;
            }
            if (spine_done == 2u) {
              continue;
            }
          } else if (ta == LK_EXPR_LAM || ta == LK_EXPR_FORALLE) {
            if (compare_bi != 0u) {
              if (lk_expr_binder_info(ca) != lk_expr_binder_info(cb) ||
                  lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
                res = 0u;
                done = 1u;
                break;
              }
            }
            if (top + 2ULL > cap) {
              u64 ncap = (cap << 1ULL) + 2ULL;
              if (ncap <= cap || ncap > 0x01000000ULL) {
                res = LK_RES_OOM;
                done = 1u;
                break;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
              if (np == 0ULL) {
                res = LK_RES_OOM;
                done = 1u;
                break;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            if (memo != 0u) {
              u64 bm = top * 3ULL;
              stk[bm] = ca;
              stk[bm + 1ULL] = cb;
              stk[bm + 2ULL] = 1ULL;
              top = top + 1ULL;
            }
            u64 bb = top * 3ULL;
            stk[bb] = lk_ctor_get(ca, 2u);
            stk[bb + 1ULL] = lk_ctor_get(cb, 2u);
            stk[bb + 2ULL] = 0ULL;
            top = top + 1ULL;
            ca = lk_ctor_get(ca, 1u);
            cb = lk_ctor_get(cb, 1u);
            continue;
          } else if (ta == LK_EXPR_LETE) {
            if (lk_expr_let_nondep(ca) != lk_expr_let_nondep(cb)) {
              res = 0u;
              done = 1u;
              break;
            }
            if (compare_bi != 0u) {
              if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
                res = 0u;
                done = 1u;
                break;
              }
            }
            if (top + 3ULL > cap) {
              u64 ncap = (cap << 1ULL) + 3ULL;
              if (ncap <= cap || ncap > 0x01000000ULL) {
                res = LK_RES_OOM;
                done = 1u;
                break;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
              if (np == 0ULL) {
                res = LK_RES_OOM;
                done = 1u;
                break;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            if (memo != 0u) {
              u64 bm = top * 3ULL;
              stk[bm] = ca;
              stk[bm + 1ULL] = cb;
              stk[bm + 2ULL] = 1ULL;
              top = top + 1ULL;
            }
            u64 b1 = top * 3ULL;
            stk[b1] = lk_ctor_get(ca, 3u);
            stk[b1 + 1ULL] = lk_ctor_get(cb, 3u);
            stk[b1 + 2ULL] = 0ULL;
            top = top + 1ULL;
            u64 b2 = top * 3ULL;
            stk[b2] = lk_ctor_get(ca, 2u);
            stk[b2 + 1ULL] = lk_ctor_get(cb, 2u);
            stk[b2 + 2ULL] = 0ULL;
            top = top + 1ULL;
            ca = lk_ctor_get(ca, 1u);
            cb = lk_ctor_get(cb, 1u);
            continue;
          } else if (ta == LK_EXPR_MDATA) {
            u32 mdeq = lk_mdata_eq(rt, pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u));
            if (mdeq != 1u) {
              res = mdeq;
              done = 1u;
              break;
            }
            if (memo != 0u) {
              if (top == cap) {
                u64 ncap = cap << 1ULL;
                if (ncap <= cap || ncap > 0x01000000ULL) {
                  res = LK_RES_OOM;
                  done = 1u;
                  break;
                }
                u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
                if (np == 0ULL) {
                  res = LK_RES_OOM;
                  done = 1u;
                  break;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              u64 bm = top * 3ULL;
              stk[bm] = ca;
              stk[bm + 1ULL] = cb;
              stk[bm + 2ULL] = 1ULL;
              top = top + 1ULL;
            }
            ca = lk_ctor_get(ca, 1u);
            cb = lk_ctor_get(cb, 1u);
            continue;
          } else if (ta == LK_EXPR_PROJ) {
            if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u ||
                lk_nat_beq(pool, lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u)) == 0ULL) {
              res = 0u;
              done = 1u;
              break;
            }
            if (memo != 0u) {
              if (top == cap) {
                u64 ncap = cap << 1ULL;
                if (ncap <= cap || ncap > 0x01000000ULL) {
                  res = LK_RES_OOM;
                  done = 1u;
                  break;
                }
                u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 24ULL);
                if (np == 0ULL) {
                  res = LK_RES_OOM;
                  done = 1u;
                  break;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              u64 bm = top * 3ULL;
              stk[bm] = ca;
              stk[bm + 1ULL] = cb;
              stk[bm + 2ULL] = 1ULL;
              top = top + 1ULL;
            }
            ca = lk_ctor_get(ca, 2u);
            cb = lk_ctor_get(cb, 2u);
            continue;
          } else {
            res = 0u;
            done = 1u;
            break;
          }
        }
      }
    }
    while (1) {
      if (top == 0ULL) {
        res = 1u;
        done = 1u;
        break;
      }
      top = top - 1ULL;
      u64 b = top * 3ULL;
      u64 pa = stk[b];
      u64 pb = stk[b + 1ULL];
      u64 kind = stk[b + 2ULL];
      if (kind == 1ULL) {
        if (lk_pset_insert(&rt->mh, ps, pa, pb) == 2u) {
          res = LK_RES_OOM;
          done = 1u;
          break;
        }
      } else {
        ca = pa;
        cb = pb;
        break;
      }
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return res;
}

u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  return lk_expr_eq_core(rt, pool, a, b, 0u);
}

u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  return lk_expr_eq_core(rt, pool, a, b, 1u);
}
"

/-- All `expr_eq_fn` & structural `Syntax.structEq` C0 functions (`8 + 3 = 11` functions). -/
@[expose] def lkExprEq_fns : List Fn :=
  lkSyntaxEqCore_fns ++ lkExprEqCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod`, `lkHashMap_fns`, and `lkExprEq_fns`. -/
@[expose] def lkExprEqMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkHashMap_fns ++ lkExprEq_fns, externs := [], exits := [] }

end

#guard lkSyntaxEqCore_fns.length == 8
#guard lkExprEqCore_fns.length == 3
#guard lkExprEq_fns.length == 11
#guard (lkExprEqMod.fns.map Fn.name).eraseDups.length == lkExprEqMod.fns.length
#guard lkExprEqMod.checkAcyclic == true
#guard lkExprEq_fns.all (fun f => f.as.length <= 5)

public section

theorem lkExprEqMod_checkAcyclic : lkExprEqMod.checkAcyclic = true := by t_kernel_rfl

theorem lkSyntaxEqCore_fns_wf : ∀ f ∈ lkSyntaxEqCore_fns, f.Wf := by
  intro f hf
  simp only [lkSyntaxEqCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_int_eq_wf
  · exact lk_substring_repair_pos_wf
  · exact lk_substring_raw_eq_wf
  · exact lk_string_list_eq_wf
  · exact lk_preresolved_list_eq_wf
  · exact lk_syntax_eq_wf
  · exact lk_data_value_eq_wf
  · exact lk_mdata_eq_wf

theorem lkExprEqCore_fns_wf : ∀ f ∈ lkExprEqCore_fns, f.Wf := by
  intro f hf
  simp only [lkExprEqCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact lk_expr_eq_core_wf
  · exact lk_expr_eqv_wf
  · exact lk_expr_equal_wf

theorem lkExprEq_fns_wf : ∀ f ∈ lkExprEq_fns, f.Wf := by
  intro f hf
  simp only [lkExprEq_fns, List.mem_append] at hf
  rcases hf with hs | he
  · exact lkSyntaxEqCore_fns_wf f hs
  · exact lkExprEqCore_fns_wf f he

end

end LeanQbe.T.Examples.LeanKernel.Core.ExprEq
