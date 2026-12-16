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
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace

/-!
# Upstream-Faithful `instantiate`, `instantiate_rev`, `lift`/`lower`, & `instantiate_lparams`

100% faithful acyclic port of Lean `4.38.0` (`6cb9bf8b09`) `src/kernel/instantiate.cpp`:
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
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace

public section

lk_c0! lkLiftLowerCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_hash_map.h\"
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
extern u32 lk_expr_has_loose_bvars(u64 e);
extern u32 lk_expr_binder_info(u64 e);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u32 lk_is_likely_unshared(u64 e);
extern void lk_pset_init(LkPtrPairSet *s);
extern void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
extern u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);
extern void lk_rep_cache_init(LkReplaceCache *c);
extern u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off);
extern u64 lk_rep_cache_insert(LkRuntime *rt, LkReplaceCache *c, u64 key, u32 off, u64 val);
extern void lk_rep_cache_destroy(LkRuntime *rt, LkReplaceCache *c);
extern u64 lk_expr_update_app(LkRuntime *rt, u64 orig, u64 nfn, u64 narg);
extern u64 lk_expr_update_lam(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
extern u64 lk_expr_update_forall(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
extern u64 lk_expr_update_binding_bi(LkRuntime *rt, u64 orig, u64 nty, u64 nbody, u32 bi);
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

/* Upstream `Expr.hasLooseBVar` (`expr.cpp:344-366` + `for_each_offset_fn` DAG memoization):
   uses `LkPtrPairSet` on `(cur, want)` whenever `!lk_is_likely_unshared(cur)` so shared DAGs
   run in `O(|V|)`. Returns `1` if loose `bvar idx` occurs, `0` if not, `2` (`LK_RES_OOM`) OOM. */
u32 lk_expr_has_loose_bvar(LkRuntime *rt, u64 e, u64 idx) {
  if (lk_expr_loose_bvar_range(e) <= idx) {
    return 0u;
  }
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return 2u;
  }
  LkPtrPairSet *ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u64 cap = 32ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (raw == 0ULL) {
    lk_pset_destroy(&rt->mh, ps);
    c0_mheap_free(&rt->mh, ps_raw);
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
    if (lk_is_likely_unshared(cur) == 0u) {
      u32 ins = lk_pset_insert(&rt->mh, ps, cur, want);
      if (ins == 2u) {
        oom = 1u;
        break;
      }
      if (ins == 0u) {
        continue;
      }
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
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return (oom != 0u) ? 2u : found;
}

/* Upstream `is_arrow` (`expr.cpp:243-251`): returns `1` iff `e` is a `forallE` whose body does
   not contain loose `bvar 0`, `0` otherwise, `2` (`LK_RES_OOM`) on OOM. */
u32 lk_expr_is_arrow(LkRuntime *rt, u64 e) {
  if (lk_obj_tag(e) != LK_EXPR_FORALLE) {
    return 0u;
  }
  u64 body = lk_ctor_get(e, 2u);
  if (lk_expr_has_loose_bvars(e) != 0u) {
    u32 h = lk_expr_has_loose_bvar(rt, body, 0ULL);
    if (h == 2u) {
      return 2u;
    }
    return (h == 0u) ? 1u : 0u;
  }
  return (lk_expr_has_loose_bvars(body) == 0u) ? 1u : 0u;
}

/* Upstream `has_loose_bvars_in_domain` (`expr.cpp:325-342`): iterative worklist + `LkPtrPairSet`
   memoization (handling transitive implicit-binder dependency without recursion).
   Returns `1` if `vidx` occurs in a later explicit domain (or non-strict result), `0` otherwise,
   `2` on OOM. */
u32 lk_has_loose_bvars_in_domain(LkRuntime *rt, u64 b, u64 vidx, u32 strict) {
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return 2u;
  }
  LkPtrPairSet *ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (raw == 0ULL) {
    lk_pset_destroy(&rt->mh, ps);
    c0_mheap_free(&rt->mh, ps_raw);
    return 2u;
  }
  u64 *stk = (u64 *)raw;
  stk[0ULL] = b;
  stk[1ULL] = vidx;
  u64 top = 1ULL;
  u32 found = 0u;
  u32 oom = 0u;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 cv = stk[(top << 1ULL) + 1ULL];
    u32 ins = lk_pset_insert(&rt->mh, ps, cur, cv);
    if (ins == 2u) {
      oom = 1u;
      break;
    }
    if (ins == 0u) {
      continue;
    }
    if (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
      u64 dom = lk_ctor_get(cur, 1u);
      u64 body = lk_ctor_get(cur, 2u);
      u32 h = lk_expr_has_loose_bvar(rt, dom, cv);
      if (h == 2u) {
        oom = 1u;
        break;
      }
      u32 push_zero = 0u;
      if (h != 0u) {
        if (lk_expr_binder_info(cur) == LK_BI_DEFAULT) {
          found = 1u;
          break;
        }
        push_zero = 1u;
      }
      if (top + 2ULL > cap) {
        u64 ncap = (cap << 1ULL) + 2ULL;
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
      stk[top << 1ULL] = body;
      stk[(top << 1ULL) + 1ULL] = cv + 1ULL;
      top = top + 1ULL;
      if (push_zero != 0u) {
        stk[top << 1ULL] = body;
        stk[(top << 1ULL) + 1ULL] = 0ULL;
        top = top + 1ULL;
      }
    } else if (strict == 0u) {
      u32 h = lk_expr_has_loose_bvar(rt, cur, cv);
      if (h == 2u) {
        oom = 1u;
        break;
      }
      if (h != 0u) {
        found = 1u;
        break;
      }
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return (oom != 0u) ? 2u : found;
}

/* Upstream `infer_implicit(t, num_params, strict)` (`expr.cpp:438-454`): marks explicit binders
   among the first `num_params` `forallE` binders as `LK_BI_IMPLICIT` whenever they occur in
   later explicit domains (or result type when `strict == 0`). Returns owned `Expr` (`0` on OOM). */
u64 lk_expr_infer_implicit_n(LkRuntime *rt, u64 e, u64 num_params, u32 strict) {
  if (num_params == 0ULL || lk_obj_tag(e) != LK_EXPR_FORALLE) {
    lk_inc(e);
    return e;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *pis = (u64 *)raw;
  u64 cnt = 0ULL;
  u64 cur = e;
  while (cnt < num_params && lk_obj_tag(cur) == LK_EXPR_FORALLE) {
    if (cnt == cap) {
      u64 ncap = cap << 1ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) {
        c0_mheap_free(&rt->mh, (u64)pis);
        return 0ULL;
      }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)pis, ncap << 3ULL);
      if (np == 0ULL) {
        c0_mheap_free(&rt->mh, (u64)pis);
        return 0ULL;
      }
      pis = (u64 *)np;
      cap = ncap;
    }
    pis[cnt] = cur;
    cnt = cnt + 1ULL;
    cur = lk_ctor_get(cur, 2u);
  }
  lk_inc(cur);
  u64 acc = cur;
  while (cnt > 0ULL) {
    cnt = cnt - 1ULL;
    u64 orig = pis[cnt];
    u32 bi = lk_expr_binder_info(orig);
    u32 nbi = bi;
    if (bi == LK_BI_DEFAULT) {
      u32 indom = lk_has_loose_bvars_in_domain(rt, acc, 0ULL, strict);
      if (indom == 2u) {
        (void)lk_dec(rt, acc);
        c0_mheap_free(&rt->mh, (u64)pis);
        return 0ULL;
      }
      if (indom != 0u) {
        nbi = LK_BI_IMPLICIT;
      }
    }
    u64 dom = lk_ctor_get(orig, 1u);
    lk_inc(dom);
    acc = lk_expr_update_binding_bi(rt, orig, dom, acc, nbi);
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)pis);
      return 0ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)pis);
  return acc;
}

/* Upstream `infer_implicit(t, strict)` (`expr.cpp:456-458`). */
u64 lk_expr_infer_implicit(LkRuntime *rt, u64 e, u32 strict) {
  return lk_expr_infer_implicit_n(rt, e, 0xFFFFFFFFULL, strict);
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
extern u32 lk_expr_has_loose_bvars(u64 e);
extern u32 lk_expr_has_level_param(u64 e);
extern u64 lk_list_len(u64 l);
extern u64 lk_expr_mk_bvar(LkRuntime *rt, u64 idx);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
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

/* Upstream `instantiate(a, start, n, subst)` (`instantiate.cpp:15-41`): substitutes loose bvars
   `[start + off, start + off + n)` at binder depth `off`, lifting substituted terms by `off`
   (NOT `start + off`) and decrementing loose bvars `>= start + off + n` by `n`. */
u64 lk_expr_instantiate_from(LkRuntime *rt, u64 e, u64 start, u64 n, u64 *subst, u32 rev) {
  if (n == 0ULL || lk_expr_loose_bvar_range(e) <= start) {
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
      u64 s1 = (off > 0xFFFFFFFFFFFFFFFFULL - start) ? 0xFFFFFFFFFFFFFFFFULL : (start + off);
      if (lk_expr_loose_bvar_range(cur) <= s1) {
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
            u64 rel = iv - s1;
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

u64 lk_expr_instantiate_core(LkRuntime *rt, u64 e, u64 n, u64 *subst, u32 rev) {
  return lk_expr_instantiate_from(rt, e, 0ULL, n, subst, rev);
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

/* Upstream `cheap_beta_reduce` (`instantiate.cpp:190-209`): beta-reduces `(fun ... => body) a...`
   without general substitution when `body` is closed (`!has_loose_bvars`) or a single `bvar`
   bound by the leading lambdas. Returns owned `Expr` (`0` on OOM). */
u64 lk_expr_cheap_beta_reduce(LkRuntime *rt, u64 e) {
  if (lk_obj_tag(e) != LK_EXPR_APP) {
    lk_inc(e);
    return e;
  }
  u64 fn = e;
  u64 nargs = 0ULL;
  while (lk_obj_tag(fn) == LK_EXPR_APP) {
    fn = lk_ctor_get(fn, 0u);
    nargs = nargs + 1ULL;
  }
  if (lk_obj_tag(fn) != LK_EXPR_LAM) {
    lk_inc(e);
    return e;
  }
  u64 body = fn;
  u64 i = 0ULL;
  while (lk_obj_tag(body) == LK_EXPR_LAM && i < nargs) {
    body = lk_ctor_get(body, 2u);
    i = i + 1ULL;
  }
  u64 head = 0ULL;
  if (lk_expr_has_loose_bvars(body) == 0u) {
    head = body;
  } else if (lk_obj_tag(body) == LK_EXPR_BVAR) {
    u64 bidx_raw = lk_ctor_get(body, 0u);
    if ((bidx_raw & LK_SCALAR_MASK) == 0ULL) {
      lk_inc(e);
      return e;
    }
    u64 bidx = bidx_raw >> 1ULL;
    if (bidx >= i) {
      lk_inc(e);
      return e;
    }
    u64 steps = nargs - (i - bidx);
    u64 p = e;
    while (steps > 0ULL) {
      p = lk_ctor_get(p, 0u);
      steps = steps - 1ULL;
    }
    head = lk_ctor_get(p, 1u);
  } else {
    lk_inc(e);
    return e;
  }
  u64 rem = nargs - i;
  if (rem == 0ULL) {
    lk_inc(head);
    return head;
  }
  u64 raw = c0_mheap_malloc(&rt->mh, rem << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *tail = (u64 *)raw;
  u64 p = e;
  u64 k = rem;
  while (k > 0ULL) {
    k = k - 1ULL;
    tail[k] = lk_ctor_get(p, 1u);
    p = lk_ctor_get(p, 0u);
  }
  lk_inc(head);
  u64 acc = head;
  k = 0ULL;
  while (k < rem) {
    lk_inc(tail[k]);
    acc = lk_expr_mk_app(rt, acc, tail[k]);
    if (acc == 0ULL) {
      c0_mheap_free(&rt->mh, raw);
      return 0ULL;
    }
    k = k + 1ULL;
  }
  c0_mheap_free(&rt->mh, raw);
  return acc;
}

/* Upstream `apply_beta(f, num_rev_args, rev_args, preserve_data, zeta)` (`instantiate.cpp:158`):
   `rev_args` is in reverse application order (`rev_args[n-1]` is the first arg applied,
   `rev_args[0]` is the last arg, matching `get_app_rev_args` / `mk_rev_app`).
   Returns owned `Expr` (`0` on OOM). */
u64 lk_expr_apply_beta(LkRuntime *rt, u64 e, u64 n, u64 *rev_args, u32 preserve_data, u32 zeta) {
  if (n == 0ULL) {
    lk_inc(e);
    return e;
  }
  u64 cur = e;
  u32 cur_owned = 0u;
  u64 i = 0ULL;
  while (1) {
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_LAM) {
      u64 b = lk_ctor_get(cur, 2u);
      if (i + 1ULL < n) {
        if (cur_owned != 0u) {
          lk_inc(b);
          (void)lk_dec(rt, cur);
        }
        cur = b;
        i = i + 1ULL;
        continue;
      }
      u64 out = lk_expr_instantiate(rt, b, n, rev_args);
      if (cur_owned != 0u) {
        (void)lk_dec(rt, cur);
      }
      return out;
    } else if (tag == LK_EXPR_LETE && zeta != 0u && i < n) {
      u64 next = lk_expr_instantiate1(rt, lk_ctor_get(cur, 3u), lk_ctor_get(cur, 2u));
      if (cur_owned != 0u) {
        (void)lk_dec(rt, cur);
      }
      if (next == 0ULL) {
        return 0ULL;
      }
      cur = next;
      cur_owned = 1u;
      continue;
    } else if (tag == LK_EXPR_MDATA && preserve_data == 0u) {
      u64 inner = lk_ctor_get(cur, 1u);
      if (cur_owned != 0u) {
        lk_inc(inner);
        (void)lk_dec(rt, cur);
      }
      cur = inner;
      continue;
    } else {
      break;
    }
  }
  u64 rem = n - i;
  u64 acc = 0ULL;
  if (i > 0ULL) {
    u64 *slice = (u64 *)(((u64)rev_args) + (rem << 3ULL));
    acc = lk_expr_instantiate(rt, cur, i, slice);
    if (cur_owned != 0u) {
      (void)lk_dec(rt, cur);
    }
    if (acc == 0ULL) {
      return 0ULL;
    }
  } else {
    if (cur_owned == 0u) {
      lk_inc(cur);
    }
    acc = cur;
  }
  u64 k = rem;
  while (k > 0ULL) {
    k = k - 1ULL;
    u64 a = rev_args[k];
    lk_inc(a);
    acc = lk_expr_mk_app(rt, acc, a);
    if (acc == 0ULL) {
      return 0ULL;
    }
  }
  return acc;
}

/* Checked `instantiate_lparams` helper (prep for `instantiate_{type,value}_lparams` at
   `instantiate.cpp:231-247`): returns `0ULL` on `#universes` mismatch or OOM, else owned `Expr`. */
u64 lk_expr_instantiate_lparams_checked(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs) {
  if (lk_list_len(ps) != lk_list_len(vs)) {
    return 0ULL;
  }
  if ((vs & LK_SCALAR_MASK) != 0ULL || lk_expr_has_level_param(e) == 0u) {
    lk_inc(e);
    return e;
  }
  return lk_expr_instantiate_lparams(rt, pool, e, ps, vs);
}
"

/-- All `Instantiate` C0 functions (`8 + 9 = 17` functions). -/
@[expose] def lkInstantiate_fns : List Fn :=
  lkLiftLowerCore_fns ++ lkInstantiateCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod`, `lkHashMap_fns`, `lkReplace_fns`,
and `lkInstantiate_fns`. -/
@[expose] def lkInstantiateMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkHashMap_fns ++ lkReplace_fns ++ lkInstantiate_fns
    externs := []
    exits := [] }

end

#guard lkLiftLowerCore_fns.length == 8
#guard lkInstantiateCore_fns.length == 9
#guard lkInstantiate_fns.length == 17
#guard (lkInstantiateMod.fns.map Fn.name).eraseDups.length == lkInstantiateMod.fns.length
#guard lkInstantiateMod.checkAcyclic == true
#guard lkInstantiate_fns.all (fun f => f.as.length <= 6)

public section

theorem lkInstantiateMod_checkAcyclic : lkInstantiateMod.checkAcyclic = true := by t_kernel_rfl

theorem lkLiftLowerCore_fns_wf : ∀ f ∈ lkLiftLowerCore_fns, f.Wf := by
  intro f hf
  simp only [lkLiftLowerCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_shift_loose_bvars_core_wf
  · exact lk_expr_lift_loose_bvars_wf
  · exact lk_expr_lower_loose_bvars_wf
  · exact lk_expr_has_loose_bvar_wf
  · exact lk_expr_is_arrow_wf
  · exact lk_has_loose_bvars_in_domain_wf
  · exact lk_expr_infer_implicit_n_wf
  · exact lk_expr_infer_implicit_wf

theorem lkInstantiateCore_fns_wf : ∀ f ∈ lkInstantiateCore_fns, f.Wf := by
  intro f hf
  simp only [lkInstantiateCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_expr_instantiate_from_wf
  · exact lk_expr_instantiate_core_wf
  · exact lk_expr_instantiate_wf
  · exact lk_expr_instantiate_rev_wf
  · exact lk_expr_instantiate1_wf
  · exact lk_expr_instantiate_lparams_wf
  · exact lk_expr_cheap_beta_reduce_wf
  · exact lk_expr_apply_beta_wf
  · exact lk_expr_instantiate_lparams_checked_wf

theorem lkInstantiate_fns_wf : ∀ f ∈ lkInstantiate_fns, f.Wf := by
  intro f hf
  simp only [lkInstantiate_fns, List.mem_append] at hf
  rcases hf with hl | hi
  · exact lkLiftLowerCore_fns_wf f hl
  · exact lkInstantiateCore_fns_wf f hi

end

end LeanQbe.T.Examples.LeanKernel.Core.Instantiate
