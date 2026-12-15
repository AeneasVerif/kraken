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
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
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
meta import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace

/-!
# Upstream-Faithful `for_each_tpl` & `find_tpl` (`Examples/LeanKernel/Core/ForEach`)

100% faithful iterative, acyclic C++0 header template port of Lean `4.38.0` (`6cb9bf8b09`)
`src/kernel/for_each_fn.{h,cpp}` and `src/kernel/find_fn.h`:
- `lean::for_each_tpl<partial_apps, Fn>(rt, e, fn)`: DAG-memoized traversal backed by
  `LkPtrPairSet` (`!lk_is_likely_unshared`), skipping cache on `Const`/`BVar`/`Sort` leaves,
  pruning subtrees when `fn(cur)` returns `false`, and respecting `partial_apps` on `App` spines
  (`for_each_fn.cpp:22-89`, needed by `declaration.cpp:use_unsafe`).
- `lean::for_each_offset_tpl<Fn>(rt, e, fn)`: binder-depth-tracking traversal memoizing
  `(cur, offset)` in `LkPtrPairSet` and incrementing `offset + 1` under `Lam`/`ForallE`/`LetE`
  bodies (`for_each_fn.cpp:91-146`, needed by `inductive.cpp:check_uniform_ind_occs`).
- `lean::find_tpl<Pred>(rt, e, pred)`: returns the first subexpression matching `pred(cur, off)`
  (`0ULL` if absent, `LK_FIND_OOM = 2ULL` on OOM; `find_fn.h:13-26`, needed at 4 call sites in
  `inductive.cpp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ForEach

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace

public section

cpp0_header! "lk_for_each.hpp" "
#ifndef LK_FOR_EACH_HPP
#define LK_FOR_EACH_HPP

#include \"lk_core_cpp.hpp\"
#include \"lk_hash_map.h\"
#include \"lk_replace.h\"

#define LK_FIND_OOM 2ULL

extern \"C\" {
  u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
  void c0_mheap_free(C0MultiHeap *mh, u64 p);
  u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
  u32 lk_is_likely_unshared(u64 e);
  void lk_pset_init(LkPtrPairSet *s);
  void lk_pset_destroy(C0MultiHeap *mh, LkPtrPairSet *s);
  u32 lk_pset_insert(C0MultiHeap *mh, LkPtrPairSet *s, u64 a, u64 b);
}

namespace lean {

/* Upstream `for_each_fn<partial_apps>` (`src/kernel/for_each_fn.cpp:22-89`):
   returns `0u` on completion, `2u` (`LK_RES_OOM`) on allocation failure. */
template <bool partial_apps, typename Fn>
inline u32 for_each_tpl(LkRuntime * rt, u64 e, Fn fn) {
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return 2u;
  }
  LkPtrPairSet * ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    lk_pset_destroy(&rt->mh, ps);
    c0_mheap_free(&rt->mh, ps_raw);
    return 2u;
  }
  u64 * stk = (u64 *)sraw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 top = 1ULL;
  u32 oom = 0u;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 mode = stk[(top << 1ULL) + 1ULL];
    u32 tag = lk_obj_tag(cur);
    if (mode != 0ULL && tag == LK_EXPR_APP) {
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
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(top << 1ULL) + 1ULL] = 1ULL;
      top = top + 1ULL;
      continue;
    }
    if (tag == LK_EXPR_CONST || tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT) {
      bool _ign = fn(cur);
      if (_ign) {}
      continue;
    }
    if (lk_is_likely_unshared(cur) == 0u) {
      u32 ins = lk_pset_insert(&rt->mh, ps, cur, 0ULL);
      if (ins == 2u) {
        oom = 1u;
        break;
      }
      if (ins == 0u) {
        continue;
      }
    }
    if (!fn(cur)) {
      continue;
    }
    if (tag <= LK_EXPR_CONST || tag == LK_EXPR_LIT) {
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
    if (tag == LK_EXPR_MDATA) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_APP) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(top << 1ULL) + 1ULL] = partial_apps ? 0ULL : 1ULL;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LETE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 3u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = 0ULL;
      top = top + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return (oom != 0u) ? 2u : 0u;
}

/* Upstream `for_each_offset_fn` (`src/kernel/for_each_fn.cpp:91-146`):
   returns `0u` on completion, `2u` (`LK_RES_OOM`) on allocation failure. */
template <typename Fn>
inline u32 for_each_offset_tpl(LkRuntime * rt, u64 e, Fn fn) {
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return 2u;
  }
  LkPtrPairSet * ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    lk_pset_destroy(&rt->mh, ps);
    c0_mheap_free(&rt->mh, ps_raw);
    return 2u;
  }
  u64 * stk = (u64 *)sraw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 top = 1ULL;
  u32 oom = 0u;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 off = stk[(top << 1ULL) + 1ULL];
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_CONST || tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT) {
      bool _ign = fn(cur, off);
      if (_ign) {}
      continue;
    }
    if (lk_is_likely_unshared(cur) == 0u) {
      u32 ins = lk_pset_insert(&rt->mh, ps, cur, off);
      if (ins == 2u) {
        oom = 1u;
        break;
      }
      if (ins == 0u) {
        continue;
      }
    }
    if (!fn(cur, off)) {
      continue;
    }
    if (tag <= LK_EXPR_CONST || tag == LK_EXPR_LIT) {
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
    if (tag == LK_EXPR_MDATA) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_APP) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = off + 1ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LETE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 3u);
      stk[(top << 1ULL) + 1ULL] = off + 1ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return (oom != 0u) ? 2u : 0u;
}

/* Upstream `find(expr const & e, P p)` (`src/kernel/find_fn.h:13-26`):
   returns borrowed matching subexpression, `0ULL` if none, or `LK_FIND_OOM (2ULL)` on OOM. */
template <typename Pred>
inline u64 find_tpl(LkRuntime * rt, u64 e, Pred pred) {
  u64 ps_raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (ps_raw == 0ULL) {
    return LK_FIND_OOM;
  }
  LkPtrPairSet * ps = (LkPtrPairSet *)ps_raw;
  lk_pset_init(ps);
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    lk_pset_destroy(&rt->mh, ps);
    c0_mheap_free(&rt->mh, ps_raw);
    return LK_FIND_OOM;
  }
  u64 * stk = (u64 *)sraw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 top = 1ULL;
  u64 found = 0ULL;
  u32 oom = 0u;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 cur = stk[top << 1ULL];
    u64 off = stk[(top << 1ULL) + 1ULL];
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_CONST || tag == LK_EXPR_BVAR || tag == LK_EXPR_SORT) {
      if (pred(cur, off)) {
        found = cur;
        break;
      }
      continue;
    }
    if (lk_is_likely_unshared(cur) == 0u) {
      u32 ins = lk_pset_insert(&rt->mh, ps, cur, off);
      if (ins == 2u) {
        oom = 1u;
        break;
      }
      if (ins == 0u) {
        continue;
      }
    }
    if (pred(cur, off)) {
      found = cur;
      break;
    }
    if (tag <= LK_EXPR_CONST || tag == LK_EXPR_LIT) {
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
    if (tag == LK_EXPR_MDATA) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_APP) {
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = off + 1ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    } else if (tag == LK_EXPR_LETE) {
      stk[top << 1ULL] = lk_ctor_get(cur, 3u);
      stk[(top << 1ULL) + 1ULL] = off + 1ULL;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
      stk[top << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(top << 1ULL) + 1ULL] = off;
      top = top + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_pset_destroy(&rt->mh, ps);
  c0_mheap_free(&rt->mh, ps_raw);
  return (oom != 0u) ? LK_FIND_OOM : found;
}

} // namespace lean

#endif
"

lk_cpp0! lkForEachHelpers "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_for_each.hpp\"

extern \"C\" u32 lk_name_eq(BiPool *pool, u64 a, u64 b);

/* Count distinct visited subexpressions (with `partial_apps = true`); returns `0xFFFFFFFFFFFFFFFF`
   on OOM. Directly instantiates `lean::for_each_tpl<true>` with a zero-stackalloc lambda. */
extern \"C\" u64 lk_expr_count_nodes(LkRuntime *rt, u64 e) {
  u64 raw = c0_mheap_malloc(&rt->mh, 8ULL);
  if (raw == 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 *cnt_p = (u64 *)raw;
  *cnt_p = 0ULL;
  u32 rc = lean::for_each_tpl<true>(rt, e, [cnt_p](u64) -> bool {
    *cnt_p = *cnt_p + 1ULL;
    return true;
  });
  u64 res = *cnt_p;
  c0_mheap_free(&rt->mh, raw);
  return (rc == 2u) ? 0xFFFFFFFFFFFFFFFFULL : res;
}

/* Count visited subexpressions with `partial_apps = false` (skipping intermediate `App` nodes). */
extern \"C\" u64 lk_expr_count_nodes_no_partial(LkRuntime *rt, u64 e) {
  u64 raw = c0_mheap_malloc(&rt->mh, 8ULL);
  if (raw == 0ULL) {
    return 0xFFFFFFFFFFFFFFFFULL;
  }
  u64 *cnt_p = (u64 *)raw;
  *cnt_p = 0ULL;
  u32 rc = lean::for_each_tpl<false>(rt, e, [cnt_p](u64) -> bool {
    *cnt_p = *cnt_p + 1ULL;
    return true;
  });
  u64 res = *cnt_p;
  c0_mheap_free(&rt->mh, raw);
  return (rc == 2u) ? 0xFFFFFFFFFFFFFFFFULL : res;
}

/* Find first `Const` subexpression matching `target_name` (used by `inductive.cpp` `has_ind_occ`).
   Returns borrowed `Expr`, `0ULL` if absent, `LK_FIND_OOM (2ULL)` on OOM. */
extern \"C\" u64 lk_expr_find_const(LkRuntime *rt, BiPool *pool, u64 e, u64 target_name) {
  return lean::find_tpl(rt, e, [pool, target_name](u64 cur, u64) -> bool {
    if (lk_obj_tag(cur) != LK_EXPR_CONST) {
      return false;
    }
    return lk_name_eq(pool, lk_ctor_get(cur, 0u), target_name) != 0u;
  });
}

/* Find first loose `bvar (target + off)` via `find_tpl`, returning borrowed `Expr` or `0`/`2`.
   Matches upstream `expr.cpp:353-357` with `loose_bvar_range` fast-path and overflow guard. */
extern \"C\" u64 lk_expr_find_loose_bvar(LkRuntime *rt, u64 e, u64 target) {
  if (lk_expr_loose_bvar_range(e) <= target) {
    return 0ULL;
  }
  return lean::find_tpl(rt, e, [target](u64 cur, u64 off) -> bool {
    if (lk_obj_tag(cur) != LK_EXPR_BVAR) {
      return false;
    }
    u64 bi = lk_ctor_get(cur, 0u);
    return (bi & LK_SCALAR_MASK) != 0ULL &&
      off <= 0xFFFFFFFFFFFFFFFFULL - target && (bi >> 1ULL) == target + off;
  });
}
"

/-- Concrete C++0 template instantiations for `ForEach` / `Find` (`4` functions). -/
@[expose] def lkForEach_fns : List Fn :=
  lkForEachHelpers_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod`, `lkHashMap_fns`, `lkReplace_fns`,
and `lkForEach_fns`. -/
@[expose] def lkForEachMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkHashMap_fns ++ lkReplace_fns ++ lkForEach_fns
    externs := []
    exits := [] }

end

#guard (lkForEachMod.fns.map Fn.name).eraseDups.length == lkForEachMod.fns.length
#guard lkForEachMod.checkAcyclic == true

public section

theorem lkForEachMod_checkAcyclic : lkForEachMod.checkAcyclic = true := by t_kernel_rfl

end

end LeanQbe.T.Examples.LeanKernel.Core.ForEach
