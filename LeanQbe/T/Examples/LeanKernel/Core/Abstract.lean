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
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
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
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate

/-!
# Upstream-Faithful `abstract` (`Examples/LeanKernel/Core/Abstract`)

100% faithful acyclic port of Lean `4.37.0` `src/kernel/abstract.cpp`:
- Short-circuits when `n == 0` OR `!hasFVar(e) && !hasExprMVar(e)` BEFORE consulting the 16-slot
  open-addressed `LkReplaceCache` (`!lk_is_likely_unshared(e)`).
- Scans `subst[0..n-1]` from innermost (`n - 1`) to outermost (`0`), replacing matching `fvar`
  or `mvar` with `bvar(offset + n - i - 1)` (matching live Lean `4.37.0` `Expr.abstract`, leaving
  existing `bvar`s untouched).
- Pointer-sharing `update_*` rebuild, zero-leak OOM cleanup, `0` externs, `0` exits, `0`
  stackalloc, acyclic, `<= 5` args, UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Abstract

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

public section

lk_c0! lkAbstractCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u64 lk_box(u64 n);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u64 lk_array_size(u64 o);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_expr_has_fvar(u64 e);
extern u32 lk_expr_has_expr_mvar(u64 e);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u32 lk_is_likely_unshared(u64 e);
extern void lk_rep_cache_init(LkReplaceCache *c);
extern u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off);
extern u64 lk_rep_cache_insert(LkRuntime *rt, LkReplaceCache *c, u64 key, u32 off, u64 val);
extern void lk_rep_cache_destroy(LkRuntime *rt, LkReplaceCache *c);
extern u64 lk_expr_update_app(LkRuntime *rt, u64 orig, u64 nfn, u64 narg);
extern u64 lk_expr_update_lam(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
extern u64 lk_expr_update_forall(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
extern u64 lk_expr_update_let(LkRuntime *rt, u64 orig, u64 nty, u64 nval, u64 nbody);
extern u64 lk_expr_update_mdata(LkRuntime *rt, u64 orig, u64 ne);
extern u64 lk_expr_update_proj(LkRuntime *rt, u64 orig, u64 ne);

u64 lk_expr_abstract(LkRuntime *rt, BiPool *pool, u64 e, u64 n, u64 *subst) {
  if (n == 0ULL || (lk_expr_has_fvar(e) == 0u && lk_expr_has_expr_mvar(e) == 0u)) {
    lk_inc(e);
    return e;
  }
  u64 craw = c0_mheap_malloc(&rt->mh, 408ULL);
  if (craw == 0ULL) {
    return 0ULL;
  }
  LkReplaceCache *cache = (LkReplaceCache *)craw;
  lk_rep_cache_init(cache);

  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap * 40ULL);
  if (sraw == 0ULL) {
    lk_rep_cache_destroy(rt, cache);
    c0_mheap_free(&rt->mh, craw);
    return 0ULL;
  }
  u64 *stk = (u64 *)sraw;
  u64 top = 0ULL;

  u64 cur = e;
  u64 off = 0ULL;
  u32 has_res = 0u;
  u64 res = 0ULL;
  u32 oom = 0u;

  while (oom == 0u) {
    if (has_res == 0u) {
      if (lk_expr_has_fvar(cur) == 0u && lk_expr_has_expr_mvar(cur) == 0u) {
        lk_inc(cur);
        res = cur;
        has_res = 1u;
      } else {
        u64 hit = 0ULL;
        if (lk_is_likely_unshared(cur) == 0u) {
          hit = lk_rep_cache_lookup(cache, cur, (u32)off);
        }
        if (hit != 0ULL) {
          lk_inc(hit);
          res = hit;
          has_res = 1u;
        } else {
          u32 tag = lk_obj_tag(cur);
          if (tag == LK_EXPR_FVAR || tag == LK_EXPR_MVAR) {
            u64 cur_nm = lk_ctor_get(cur, 0u);
            u64 j = n;
            u32 found = 0u;
            while (j > 0ULL && found == 0u) {
              j = j - 1ULL;
              u64 s = subst[j];
              if (lk_obj_tag(s) == tag &&
                  lk_name_eq(pool, lk_ctor_get(s, 0u), cur_nm) != 0u) {
                u64 delta = n - j - 1ULL;
                if (off >= LK_EXPR_MAX_BVR || delta >= LK_EXPR_MAX_BVR - off) {
                  res = 0ULL;
                } else {
                  res = lk_expr_mk_bvar(rt, lk_box(off + delta));
                }
                found = 1u;
              }
            }
            if (found == 0u) {
              lk_inc(cur);
              res = cur;
              has_res = 1u;
            } else if (res == 0ULL) {
              oom = 1u;
            } else {
              has_res = 1u;
            }
          } else {
            if (top == cap) {
              u64 ncap = cap << 1ULL;
              if (ncap <= cap || ncap > 0x01000000ULL) {
                oom = 1u;
                continue;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 40ULL);
              if (np == 0ULL) {
                oom = 1u;
                continue;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            u64 f = top * 5ULL;
            stk[f] = cur;
            stk[f + 1ULL] = off;
            stk[f + 2ULL] = 0ULL;
            stk[f + 3ULL] = 0ULL;
            stk[f + 4ULL] = 0ULL;
            top = top + 1ULL;
            if (tag == LK_EXPR_APP) {
              cur = lk_ctor_get(cur, 0u);
            } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE || tag == LK_EXPR_LETE) {
              cur = lk_ctor_get(cur, 1u);
            } else if (tag == LK_EXPR_MDATA) {
              cur = lk_ctor_get(cur, 1u);
            } else {
              cur = lk_ctor_get(cur, 2u);
            }
          }
        }
      }
    } else {
      if (top == 0ULL) {
        break;
      }
      u64 f = (top - 1ULL) * 5ULL;
      u64 orig = stk[f];
      u64 foff = stk[f + 1ULL];
      u64 st = stk[f + 2ULL];
      u32 tag = lk_obj_tag(orig);
      if (tag == LK_EXPR_APP) {
        if (st == 0ULL) {
          stk[f + 2ULL] = 1ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 1u);
          off = foff;
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nfn = stk[f + 3ULL];
          top = top - 1ULL;
          u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_app(rt, orig, nfn, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              (void)lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
            }
            res = out;
          }
        }
      } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
        if (st == 0ULL) {
          stk[f + 2ULL] = 1ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 2u);
          off = foff + 1ULL;
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nty = stk[f + 3ULL];
          top = top - 1ULL;
          u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = (tag == LK_EXPR_LAM)
            ? lk_expr_update_lam(rt, orig, nty, res)
            : lk_expr_update_forall(rt, orig, nty, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              (void)lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
            }
            res = out;
          }
        }
      } else if (tag == LK_EXPR_LETE) {
        if (st == 0ULL) {
          stk[f + 2ULL] = 1ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 2u);
          off = foff;
          res = 0ULL;
          has_res = 0u;
        } else if (st == 1ULL) {
          stk[f + 2ULL] = 2ULL;
          stk[f + 4ULL] = res;
          cur = lk_ctor_get(orig, 3u);
          off = foff + 1ULL;
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nty = stk[f + 3ULL];
          u64 nval = stk[f + 4ULL];
          top = top - 1ULL;
          u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_let(rt, orig, nty, nval, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              (void)lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
            }
            res = out;
          }
        }
      } else {
        top = top - 1ULL;
        u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
        u64 out = (tag == LK_EXPR_MDATA)
          ? lk_expr_update_mdata(rt, orig, res)
          : lk_expr_update_proj(rt, orig, res);
        if (out == 0ULL) {
          oom = 1u;
        } else {
          if (was_shared != 0u) {
            (void)lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
          }
          res = out;
        }
      }
    }
  }
  if (oom != 0u) {
    while (top > 0ULL) {
      top = top - 1ULL;
      u64 f = top * 5ULL;
      u64 st = stk[f + 2ULL];
      if (st >= 1ULL) {
        (void)lk_dec(rt, stk[f + 3ULL]);
      }
      if (st >= 2ULL) {
        (void)lk_dec(rt, stk[f + 4ULL]);
      }
    }
    res = 0ULL;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_rep_cache_destroy(rt, cache);
  c0_mheap_free(&rt->mh, craw);
  return res;
}

u64 lk_expr_abstract1(LkRuntime *rt, BiPool *pool, u64 e, u64 fv) {
  if (lk_expr_has_fvar(e) == 0u && lk_expr_has_expr_mvar(e) == 0u) {
    lk_inc(e);
    return e;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, 8ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *arr = (u64 *)raw;
  arr[0ULL] = fv;
  u64 r = lk_expr_abstract(rt, pool, e, 1ULL, arr);
  c0_mheap_free(&rt->mh, raw);
  return r;
}

/* Upstream `lean_expr_abstract_range` (`abstract.cpp:59-64`): `subst_arr` is a Lean `Array Expr`
   (`LkArray`, elements at `subst_arr + 24ULL`), `n_nat` is a Lean `Nat` clamped to array size. */
u64 lk_expr_abstract_range(LkRuntime *rt, BiPool *pool, u64 e, u64 n_nat, u64 subst_arr) {
  u64 sz = lk_array_size(subst_arr);
  u64 cnt = sz;
  if ((n_nat & LK_SCALAR_MASK) != 0ULL) {
    u64 nv = n_nat >> 1ULL;
    if (nv < sz) {
      cnt = nv;
    }
  }
  return lk_expr_abstract(rt, pool, e, cnt, (u64 *)(subst_arr + 24ULL));
}

/* Upstream `lean_expr_abstract` (`abstract.cpp:66-68`): `Array Expr` ABI wrapper. */
u64 lk_expr_abstract_array(LkRuntime *rt, BiPool *pool, u64 e, u64 subst_arr) {
  return lk_expr_abstract(rt, pool, e, lk_array_size(subst_arr), (u64 *)(subst_arr + 24ULL));
}
"

/-- All `Abstract` C0 functions (`4` functions). -/
@[expose] def lkAbstract_fns : List Fn :=
  lkAbstractCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining the full `LK-2b` Core C0 suite (`Name`, `Level`,
`Expr`, `HashMap`, `ExprEq`, `Replace`, `Instantiate`, `Abstract`). -/
@[expose] def lkCoreFullMod : LeanQbe.T.Module :=
  { fns := lkExprEqMod.fns ++ lkReplace_fns ++ lkInstantiate_fns ++ lkAbstract_fns
    externs := []
    exits := [] }

end

#guard lkAbstract_fns.length == 4
#guard (lkCoreFullMod.fns.map Fn.name).eraseDups.length == lkCoreFullMod.fns.length
#guard lkCoreFullMod.checkAcyclic == true
#guard lkAbstract_fns.all (fun f => f.as.length <= 5)

public section

theorem lkCoreFullMod_checkAcyclic : lkCoreFullMod.checkAcyclic = true := by t_kernel_rfl

theorem lkAbstract_fns_wf : ∀ f ∈ lkAbstract_fns, f.Wf := by
  intro f hf
  simp only [lkAbstract_fns, lkAbstractCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact lk_expr_abstract_wf
  · exact lk_expr_abstract1_wf
  · exact lk_expr_abstract_range_wf
  · exact lk_expr_abstract_array_wf

end

end LeanQbe.T.Examples.LeanKernel.Core.Abstract
