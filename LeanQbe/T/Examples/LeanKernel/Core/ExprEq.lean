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

100% faithful acyclic port of Lean `4.37.0` `src/kernel/expr_eq_fn.cpp`:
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

#define LK_DV_STRING  0u
#define LK_DV_BOOL    1u
#define LK_DV_NAME    2u
#define LK_DV_NAT     3u
#define LK_DV_INT     4u
#define LK_DV_SYNTAX  5u

#endif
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
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u32 lk_string_eq(u64 a, u64 b);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_level_eq(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u32 lk_level_list_eq(LkRuntime *rt, BiPool *pool, u64 us, u64 vs);
extern u32 lk_expr_hash(u64 e);
extern u32 lk_expr_binder_info(u64 e);
extern u32 lk_expr_let_nondep(u64 e);
extern u32 lk_lit_eq(BiPool *pool, u64 a, u64 b);
extern void lk_pset_init(LkPtrPairSet *s);
extern void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
extern u32 lk_pset_contains(LkPtrPairSet *s, u64 a, u64 b);
extern u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);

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

u32 lk_data_value_eq(BiPool *pool, u64 a, u64 b) {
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
  return (lk_ctor_get(a, 0u) == lk_ctor_get(b, 0u)) ? 1u : 0u;
}

u32 lk_mdata_eq(BiPool *pool, u64 a, u64 b) {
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
      if (lk_data_value_eq(pool, lk_ctor_get(pa, 1u), lk_ctor_get(pb, 1u)) == 0u) {
        return 0u;
      }
    }
    a = lk_ctor_get(a, 1u);
    b = lk_ctor_get(b, 1u);
  }
  return 0u;
}

u32 lk_expr_eq_core(LkRuntime *rt, BiPool *pool, LkPtrPairSet *pset,
                    u64 a, u64 b, u32 compare_bi) {
  if (a == b) {
    return 1u;
  }
  if (lk_expr_hash(a) != lk_expr_hash(b)) {
    return 0u;
  }
  u64 cap = 32ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap * 16ULL);
  if (raw == 0ULL) {
    return 0u;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 ca = a;
  u64 cb = b;

  while (1) {
    if (ca != cb) {
      if (lk_expr_hash(ca) != lk_expr_hash(cb)) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0u;
      }
      u32 ta = lk_obj_tag(ca);
      if (ta != lk_obj_tag(cb)) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0u;
      }
      if (ta == LK_EXPR_BVAR) {
        if (lk_nat_beq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0ULL) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else if (ta == LK_EXPR_FVAR || ta == LK_EXPR_MVAR) {
        if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else if (ta == LK_EXPR_SORT) {
        if (lk_level_eq(rt, pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else if (ta == LK_EXPR_LIT) {
        if (lk_lit_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
          c0_mheap_free(&rt->mh, (u64)stk);
          return 0u;
        }
      } else {
        u32 cached = 0u;
        if (lk_is_exclusive(ca) == 0u && lk_is_exclusive(cb) == 0u) {
          if (lk_pset_contains(pset, ca, cb) != 0u) {
            cached = 1u;
          } else {
            (void)lk_pset_insert(&rt->mh, pset, ca, cb);
          }
        }
        if (cached == 0u) {
          if (ta == LK_EXPR_CONST) {
            if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u ||
                lk_level_list_eq(rt, pool, lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u)) == 0u) {
              c0_mheap_free(&rt->mh, (u64)stk);
              return 0u;
            }
          } else if (ta == LK_EXPR_APP) {
            u32 spine_done = 0u;
            while (spine_done == 0u) {
              if (top == cap) {
                u64 ncap = cap << 1ULL;
                u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 16ULL);
                if (np == 0ULL) {
                  c0_mheap_free(&rt->mh, (u64)stk);
                  return 0u;
                }
                stk = (u64 *)np;
                cap = ncap;
              }
              stk[top << 1ULL] = lk_ctor_get(ca, 1u);
              stk[(top << 1ULL) + 1ULL] = lk_ctor_get(cb, 1u);
              top = top + 1ULL;
              ca = lk_ctor_get(ca, 0u);
              cb = lk_ctor_get(cb, 0u);
              if (ca == cb) {
                spine_done = 1u;
              } else if (lk_expr_hash(ca) != lk_expr_hash(cb)) {
                c0_mheap_free(&rt->mh, (u64)stk);
                return 0u;
              } else {
                u32 tfa = lk_obj_tag(ca);
                if (tfa != lk_obj_tag(cb)) {
                  c0_mheap_free(&rt->mh, (u64)stk);
                  return 0u;
                }
                if (tfa != LK_EXPR_APP) {
                  spine_done = 2u;
                } else if (lk_is_exclusive(ca) == 0u && lk_is_exclusive(cb) == 0u) {
                  if (lk_pset_contains(pset, ca, cb) != 0u) {
                    spine_done = 1u;
                  } else {
                    (void)lk_pset_insert(&rt->mh, pset, ca, cb);
                  }
                }
              }
            }
            if (spine_done == 2u) {
              continue;
            }
          } else if (ta == LK_EXPR_LAM || ta == LK_EXPR_FORALLE) {
            if (compare_bi != 0u) {
              if (lk_expr_binder_info(ca) != lk_expr_binder_info(cb) ||
                  lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
                c0_mheap_free(&rt->mh, (u64)stk);
                return 0u;
              }
            }
            if (top == cap) {
              u64 ncap = cap << 1ULL;
              u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 16ULL);
              if (np == 0ULL) {
                c0_mheap_free(&rt->mh, (u64)stk);
                return 0u;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            stk[top << 1ULL] = lk_ctor_get(ca, 2u);
            stk[(top << 1ULL) + 1ULL] = lk_ctor_get(cb, 2u);
            top = top + 1ULL;
            ca = lk_ctor_get(ca, 1u);
            cb = lk_ctor_get(cb, 1u);
            continue;
          } else if (ta == LK_EXPR_LETE) {
            if (lk_expr_let_nondep(ca) != lk_expr_let_nondep(cb)) {
              c0_mheap_free(&rt->mh, (u64)stk);
              return 0u;
            }
            if (compare_bi != 0u) {
              if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
                c0_mheap_free(&rt->mh, (u64)stk);
                return 0u;
              }
            }
            if (top + 2ULL > cap) {
              u64 ncap = (cap << 1ULL) + 2ULL;
              u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 16ULL);
              if (np == 0ULL) {
                c0_mheap_free(&rt->mh, (u64)stk);
                return 0u;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            stk[top << 1ULL] = lk_ctor_get(ca, 3u);
            stk[(top << 1ULL) + 1ULL] = lk_ctor_get(cb, 3u);
            top = top + 1ULL;
            stk[top << 1ULL] = lk_ctor_get(ca, 2u);
            stk[(top << 1ULL) + 1ULL] = lk_ctor_get(cb, 2u);
            top = top + 1ULL;
            ca = lk_ctor_get(ca, 1u);
            cb = lk_ctor_get(cb, 1u);
            continue;
          } else if (ta == LK_EXPR_MDATA) {
            if (lk_mdata_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u) {
              c0_mheap_free(&rt->mh, (u64)stk);
              return 0u;
            }
            ca = lk_ctor_get(ca, 1u);
            cb = lk_ctor_get(cb, 1u);
            continue;
          } else if (ta == LK_EXPR_PROJ) {
            if (lk_name_eq(pool, lk_ctor_get(ca, 0u), lk_ctor_get(cb, 0u)) == 0u ||
                lk_nat_beq(pool, lk_ctor_get(ca, 1u), lk_ctor_get(cb, 1u)) == 0ULL) {
              c0_mheap_free(&rt->mh, (u64)stk);
              return 0u;
            }
            ca = lk_ctor_get(ca, 2u);
            cb = lk_ctor_get(cb, 2u);
            continue;
          } else {
            c0_mheap_free(&rt->mh, (u64)stk);
            return 0u;
          }
        }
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

u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  if (lk_expr_hash(a) != lk_expr_hash(b)) {
    return 0u;
  }
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return 0u;
  }
  LkPtrPairSet *ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u32 r = lk_expr_eq_core(rt, pool, ps, a, b, 0u);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return r;
}

u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  if (lk_expr_hash(a) != lk_expr_hash(b)) {
    return 0u;
  }
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return 0u;
  }
  LkPtrPairSet *ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u32 r = lk_expr_eq_core(rt, pool, ps, a, b, 1u);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return r;
}
"

/-- All `expr_eq_fn` C0 functions (`6` functions). -/
@[expose] def lkExprEq_fns : List Fn :=
  lkExprEqCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod`, `lkHashMap_fns`, and `lkExprEq_fns`. -/
@[expose] def lkExprEqMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkHashMap_fns ++ lkExprEq_fns, externs := [], exits := [] }

end

#guard lkExprEq_fns.length == 6
#guard (lkExprEqMod.fns.map Fn.name).eraseDups.length == lkExprEqMod.fns.length
#guard lkExprEqMod.checkAcyclic == true
#guard lkExprEq_fns.all (fun f => f.as.length <= 6)

public section

theorem lkExprEqMod_checkAcyclic : lkExprEqMod.checkAcyclic = true := by t_kernel_rfl

theorem lkExprEq_fns_wf : ∀ f ∈ lkExprEq_fns, f.Wf := by
  intro f hf
  simp only [lkExprEq_fns, lkExprEqCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_int_eq_wf
  · exact lk_data_value_eq_wf
  · exact lk_mdata_eq_wf
  · exact lk_expr_eq_core_wf
  · exact lk_expr_eqv_wf
  · exact lk_expr_equal_wf

end

end LeanQbe.T.Examples.LeanKernel.Core.ExprEq
