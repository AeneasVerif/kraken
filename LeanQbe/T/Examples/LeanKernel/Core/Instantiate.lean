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
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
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
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace

/-!
# Upstream-Faithful `instantiate`, `instantiate_rev`, `lift`/`lower`, & `instantiate_lparams`

100% faithful acyclic port of Lean `4.37.0` `src/kernel/instantiate.cpp`:
- `lk_expr_lift_loose_bvars` (short-circuit `d == 0 || looseBVarRange <= s`)
- `lk_expr_lower_loose_bvars` (short-circuit `d == 0 || s < d || looseBVarRange <= s`)
- `lk_expr_instantiate_core`, `lk_expr_instantiate`, `lk_expr_instantiate1`,
  `lk_expr_instantiate_rev` (short-circuit `looseBVarRange <= off`, lifting substituted
  expressions by `off`, decrementing loose bvars `>= off + n` by `n`)
- `lk_expr_instantiate_lparams` (short-circuit `!hasLevelParam`)
- Every traversal checks `Expr.Data` short-circuits BEFORE consulting the 16-slot open-addressed
  `LkReplaceCache` (gated on `!lk_is_likely_unshared(e)`), uses pointer-sharing `update_*`, and
  reclaims all intermediate refs cleanly on OOM (`0` externs, `0` exits, `0` stackalloc, acyclic,
  `<= 5` args, UBSan-clean C99).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Instantiate

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace

public section

lk_c0! lkLiftLowerCore "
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
extern u64 lk_expr_loose_bvar_range(u64 e);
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

u64 lk_expr_shift_loose_bvars_core(LkRuntime *rt, u64 e, u64 s, u64 d, u32 is_lower) {
  if (d == 0ULL) {
    lk_inc(e);
    return e;
  }
  if (is_lower != 0u && s < d) {
    lk_inc(e);
    return e;
  }
  if (lk_expr_loose_bvar_range(e) <= s) {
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
      u64 cur_s = (off > 0xFFFFFFFFFFFFFFFFULL - s) ? 0xFFFFFFFFFFFFFFFFULL : (s + off);
      if (lk_expr_loose_bvar_range(cur) <= cur_s) {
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
          if (tag == LK_EXPR_BVAR) {
            u64 iv = lk_ctor_get(cur, 0u) >> 1ULL;
            if (is_lower != 0u) {
              if (iv < d || (iv - d) >= LK_EXPR_MAX_BVR) {
                res = 0ULL;
              } else {
                res = lk_expr_mk_bvar(rt, lk_box(iv - d));
              }
            } else {
              if (d >= LK_EXPR_MAX_BVR || iv >= LK_EXPR_MAX_BVR - d) {
                res = 0ULL;
              } else {
                res = lk_expr_mk_bvar(rt, lk_box(iv + d));
              }
            }
            if (res == 0ULL) {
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

u64 lk_expr_lift_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d) {
  return lk_expr_shift_loose_bvars_core(rt, e, s, d, 0u);
}

u64 lk_expr_lower_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d) {
  return lk_expr_shift_loose_bvars_core(rt, e, s, d, 1u);
}

/* Upstream `Expr.hasLooseBVar`: returns `1` if `bvar idx` occurs loose in `e`, `0` if not,
   `LK_RES_OOM (2)` on worklist allocation failure. */
u32 lk_expr_has_loose_bvar(LkRuntime *rt, u64 e, u64 idx) {
  if (lk_expr_loose_bvar_range(e) <= idx) {
    return 0u;
  }
  u64 cap = 32ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (raw == 0ULL) {
    return 2u;
  }
  u64 *stk = (u64 *)raw;
  stk[0ULL] = e;
  stk[1ULL] = idx;
  u64 top = 1ULL;
  u32 found = 0u;
  u32 oom = 0u;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 want = stk[(top << 1ULL) + 1ULL];
    if (lk_expr_loose_bvar_range(cur) <= want) {
      continue;
    }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_BVAR) {
      u64 bi = lk_ctor_get(cur, 0u);
      if ((bi & LK_SCALAR_MASK) != 0ULL && (bi >> 1ULL) == want) {
        found = 1u;
        break;
      }
      continue;
    }
    if (top + 3ULL > cap) {
      u64 ncap = (cap << 1ULL) + 3ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) {
        oom = 1u;
        break;
      }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 4ULL);
      if (np == 0ULL) {
        oom = 1u;
        break;
      }
      stk = (u64 *)np;
      cap = ncap;
    }
    if (tag == LK_EXPR_APP) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = want + 1ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LETE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 3u);
      stk[(top << 1ULL) + 1ULL] = want + 1ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_MDATA) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = want;
      top = top + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return (oom != 0u) ? 2u : found;
}
"

lk_c0! lkInstantiateCore "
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
extern u64 lk_expr_loose_bvar_range(u64 e);
extern u32 lk_expr_has_level_param(u64 e);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_level_instantiate(LkRuntime *rt, BiPool *pool, u64 u, u64 ps, u64 vs);
extern u64 lk_level_list_instantiate(LkRuntime *rt, BiPool *pool, u64 us, u64 ps, u64 vs);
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
extern u64 lk_expr_lift_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d);

u64 lk_expr_instantiate_core(LkRuntime *rt, u64 e, u64 n, u64 *subst, u32 rev) {
  if (n == 0ULL || lk_expr_loose_bvar_range(e) == 0ULL) {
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
      if (lk_expr_loose_bvar_range(cur) <= off) {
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
          if (tag == LK_EXPR_BVAR) {
            u64 iv = lk_ctor_get(cur, 0u) >> 1ULL;
            u64 rel = iv - off;
            if (rel < n) {
              u64 idx = (rev != 0u) ? (n - 1ULL - rel) : rel;
              u64 sv = subst[idx];
              if (off > 0ULL) {
                res = lk_expr_lift_loose_bvars(rt, sv, 0ULL, off);
              } else {
                lk_inc(sv);
                res = sv;
              }
            } else {
              if (iv < n || (iv - n) >= LK_EXPR_MAX_BVR) {
                res = 0ULL;
              } else {
                res = lk_expr_mk_bvar(rt, lk_box(iv - n));
              }
            }
            if (res == 0ULL) {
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

u64 lk_expr_instantiate(LkRuntime *rt, u64 e, u64 n, u64 *subst) {
  return lk_expr_instantiate_core(rt, e, n, subst, 0u);
}

u64 lk_expr_instantiate_rev(LkRuntime *rt, u64 e, u64 n, u64 *subst) {
  return lk_expr_instantiate_core(rt, e, n, subst, 1u);
}

u64 lk_expr_instantiate1(LkRuntime *rt, u64 e, u64 v) {
  if (lk_expr_loose_bvar_range(e) == 0ULL) {
    lk_inc(e);
    return e;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, 8ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *arr = (u64 *)raw;
  arr[0ULL] = v;
  u64 r = lk_expr_instantiate_core(rt, e, 1ULL, arr, 0u);
  c0_mheap_free(&rt->mh, raw);
  return r;
}

u64 lk_expr_instantiate_lparams(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs) {
  if ((ps & LK_SCALAR_MASK) != 0ULL || (vs & LK_SCALAR_MASK) != 0ULL ||
      lk_expr_has_level_param(e) == 0u) {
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
  u64 sraw = c0_mheap_malloc(&rt->mh, cap * 32ULL);
  if (sraw == 0ULL) {
    lk_rep_cache_destroy(rt, cache);
    c0_mheap_free(&rt->mh, craw);
    return 0ULL;
  }
  u64 *stk = (u64 *)sraw;
  u64 top = 0ULL;

  u64 cur = e;
  u32 has_res = 0u;
  u64 res = 0ULL;
  u32 oom = 0u;

  while (oom == 0u) {
    if (has_res == 0u) {
      if (lk_expr_has_level_param(cur) == 0u) {
        lk_inc(cur);
        res = cur;
        has_res = 1u;
      } else {
        u64 hit = 0ULL;
        if (lk_is_likely_unshared(cur) == 0u) {
          hit = lk_rep_cache_lookup(cache, cur, 0u);
        }
        if (hit != 0ULL) {
          lk_inc(hit);
          res = hit;
          has_res = 1u;
        } else {
          u32 tag = lk_obj_tag(cur);
          if (tag == LK_EXPR_SORT) {
            u64 u = lk_ctor_get(cur, 0u);
            u64 nu = lk_level_instantiate(rt, pool, u, ps, vs);
            if (nu == 0ULL) {
              oom = 1u;
            } else if (nu == u) {
              (void)lk_dec(rt, nu);
              lk_inc(cur);
              res = cur;
              has_res = 1u;
            } else {
              res = lk_expr_mk_sort(rt, nu);
              if (res == 0ULL) {
                oom = 1u;
              } else {
                if (lk_is_likely_unshared(cur) == 0u) {
                  (void)lk_rep_cache_insert(rt, cache, cur, 0u, res);
                }
                has_res = 1u;
              }
            }
          } else if (tag == LK_EXPR_CONST) {
            u64 us = lk_ctor_get(cur, 1u);
            u64 nus = lk_level_list_instantiate(rt, pool, us, ps, vs);
            if (nus == 0ULL) {
              oom = 1u;
            } else if (nus == us) {
              (void)lk_dec(rt, nus);
              lk_inc(cur);
              res = cur;
              has_res = 1u;
            } else {
              u64 nm = lk_ctor_get(cur, 0u);
              lk_inc(nm);
              res = lk_expr_mk_const(rt, nm, nus);
              if (res == 0ULL) {
                oom = 1u;
              } else {
                if (lk_is_likely_unshared(cur) == 0u) {
                  (void)lk_rep_cache_insert(rt, cache, cur, 0u, res);
                }
                has_res = 1u;
              }
            }
          } else {
            if (top == cap) {
              u64 ncap = cap << 1ULL;
              if (ncap <= cap || ncap > 0x01000000ULL) {
                oom = 1u;
                continue;
              }
              u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap * 32ULL);
              if (np == 0ULL) {
                oom = 1u;
                continue;
              }
              stk = (u64 *)np;
              cap = ncap;
            }
            u64 f = top << 2ULL;
            stk[f] = cur;
            stk[f + 1ULL] = 0ULL;
            stk[f + 2ULL] = 0ULL;
            stk[f + 3ULL] = 0ULL;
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
      u64 f = (top - 1ULL) << 2ULL;
      u64 orig = stk[f];
      u64 st = stk[f + 1ULL];
      u32 tag = lk_obj_tag(orig);
      if (tag == LK_EXPR_APP) {
        if (st == 0ULL) {
          stk[f + 1ULL] = 1ULL;
          stk[f + 2ULL] = res;
          cur = lk_ctor_get(orig, 1u);
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nfn = stk[f + 2ULL];
          top = top - 1ULL;
          u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_app(rt, orig, nfn, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              (void)lk_rep_cache_insert(rt, cache, orig, 0u, out);
            }
            res = out;
          }
        }
      } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
        if (st == 0ULL) {
          stk[f + 1ULL] = 1ULL;
          stk[f + 2ULL] = res;
          cur = lk_ctor_get(orig, 2u);
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nty = stk[f + 2ULL];
          top = top - 1ULL;
          u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = (tag == LK_EXPR_LAM)
            ? lk_expr_update_lam(rt, orig, nty, res)
            : lk_expr_update_forall(rt, orig, nty, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              (void)lk_rep_cache_insert(rt, cache, orig, 0u, out);
            }
            res = out;
          }
        }
      } else if (tag == LK_EXPR_LETE) {
        if (st == 0ULL) {
          stk[f + 1ULL] = 1ULL;
          stk[f + 2ULL] = res;
          cur = lk_ctor_get(orig, 2u);
          res = 0ULL;
          has_res = 0u;
        } else if (st == 1ULL) {
          stk[f + 1ULL] = 2ULL;
          stk[f + 3ULL] = res;
          cur = lk_ctor_get(orig, 3u);
          res = 0ULL;
          has_res = 0u;
        } else {
          u64 nty = stk[f + 2ULL];
          u64 nval = stk[f + 3ULL];
          top = top - 1ULL;
          u32 was_shared = (lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_let(rt, orig, nty, nval, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              (void)lk_rep_cache_insert(rt, cache, orig, 0u, out);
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
            (void)lk_rep_cache_insert(rt, cache, orig, 0u, out);
          }
          res = out;
        }
      }
    }
  }
  if (oom != 0u) {
    while (top > 0ULL) {
      top = top - 1ULL;
      u64 f = top << 2ULL;
      u64 st = stk[f + 1ULL];
      if (st >= 1ULL) {
        (void)lk_dec(rt, stk[f + 2ULL]);
      }
      if (st >= 2ULL) {
        (void)lk_dec(rt, stk[f + 3ULL]);
      }
    }
    res = 0ULL;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_rep_cache_destroy(rt, cache);
  c0_mheap_free(&rt->mh, craw);
  return res;
}
"

/-- All `Instantiate` C0 functions (`4 + 5 = 9` functions). -/
@[expose] def lkInstantiate_fns : List Fn :=
  lkLiftLowerCore_fns ++ lkInstantiateCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkReplaceMod` + `lkInstantiate_fns`. -/
@[expose] def lkInstantiateMod : LeanQbe.T.Module :=
  { fns := lkReplaceMod.fns ++ lkInstantiate_fns, externs := [], exits := [] }

end

#guard lkLiftLowerCore_fns.length == 4
#guard lkInstantiateCore_fns.length == 5
#guard lkInstantiate_fns.length == 9
#guard (lkInstantiateMod.fns.map Fn.name).eraseDups.length == lkInstantiateMod.fns.length
#guard lkInstantiateMod.checkAcyclic == true
#guard lkInstantiate_fns.all (fun f => f.as.length <= 5)

public section

theorem lkInstantiateMod_checkAcyclic : lkInstantiateMod.checkAcyclic = true := by t_kernel_rfl

theorem lkLiftLowerCore_fns_wf : ∀ f ∈ lkLiftLowerCore_fns, f.Wf := by
  intro f hf
  simp only [lkLiftLowerCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact lk_expr_shift_loose_bvars_core_wf
  · exact lk_expr_lift_loose_bvars_wf
  · exact lk_expr_lower_loose_bvars_wf
  · exact lk_expr_has_loose_bvar_wf

theorem lkInstantiateCore_fns_wf : ∀ f ∈ lkInstantiateCore_fns, f.Wf := by
  intro f hf
  simp only [lkInstantiateCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_instantiate_core_wf
  · exact lk_expr_instantiate_wf
  · exact lk_expr_instantiate_rev_wf
  · exact lk_expr_instantiate1_wf
  · exact lk_expr_instantiate_lparams_wf

theorem lkInstantiate_fns_wf : ∀ f ∈ lkInstantiate_fns, f.Wf := by
  intro f hf
  simp only [lkInstantiate_fns, List.mem_append] at hf
  rcases hf with hl | hi
  · exact lkLiftLowerCore_fns_wf f hl
  · exact lkInstantiateCore_fns_wf f hi

end

end LeanQbe.T.Examples.LeanKernel.Core.Instantiate
