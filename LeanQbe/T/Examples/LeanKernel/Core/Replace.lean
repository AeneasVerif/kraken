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
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Level
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr

/-!
# Upstream-Faithful 16-Slot `replace_cache` & Pointer-Sharing Rebuild (`Core/Replace`)

100% faithful acyclic port of Lean `4.37.0` `src/kernel/replace_fn.h` (`replace_cache` verified
against `libleancpp.a:abstract.cpp.o`) plus upstream pointer-sharing `update_*` rebuilders:
- `LkRepEntry` (`24` B: `{ u64 key; u32 offset; u32 _pad; u64 val; }`)
- `LkReplaceCache` (`408` B: `16` inline open-addressed slots `inline_entries[16]` + `entries*`,
  `mask`, `len`), spilling and doubling into `C0MultiHeap` when `(len + 1) * 2 > mask + 1`.
- Exact `replace_cache` hash `((key >> 3) ^ (off * 0x9e3779b97f4a7c15)) * 0xbf58476d1ce4e5b9`
  with `h ^= h >> 31`, and exact `lk_is_likely_unshared(e) = lk_is_exclusive(e)` guard.
- Pointer-sharing `lk_expr_update_{app,lam,forall,let,mdata,proj}` avoiding reallocation whenever
  rebuilt subexpressions are pointer-equal to original children.
- `0` externs, `0` exits, `0` stackalloc, acyclic, `<= 6` args, UBSan-clean C99.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Replace

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr

public section

c0_header! "lk_replace.h" "
#ifndef LK_REPLACE_H
#define LK_REPLACE_H

#define LK_REP_INLINE_CAP 16ULL
#define LK_REP_ERR        2ULL

typedef struct {
  u64 key;
  u32 offset;
  u32 _pad;
  u64 val;
} LkRepEntry;

typedef struct {
  LkRepEntry  inline_entries[16];
  LkRepEntry *entries;
  u64         mask;
  u64         len;
} LkReplaceCache;

_Static_assert(sizeof(LkRepEntry) == 24, \"LkRepEntry size\");
_Static_assert(offsetof(LkRepEntry, key) == 0, \"LkRepEntry.key\");
_Static_assert(offsetof(LkRepEntry, offset) == 8, \"LkRepEntry.offset\");
_Static_assert(offsetof(LkRepEntry, _pad) == 12, \"LkRepEntry._pad\");
_Static_assert(offsetof(LkRepEntry, val) == 16, \"LkRepEntry.val\");

_Static_assert(sizeof(LkReplaceCache) == 408, \"LkReplaceCache size\");
_Static_assert(offsetof(LkReplaceCache, inline_entries) == 0, \"LkReplaceCache.inline\");
_Static_assert(offsetof(LkReplaceCache, entries) == 384, \"LkReplaceCache.entries\");
_Static_assert(offsetof(LkReplaceCache, mask) == 392, \"LkReplaceCache.mask\");
_Static_assert(offsetof(LkReplaceCache, len) == 400, \"LkReplaceCache.len\");

#endif
"

lk_c0! lkReplaceCore "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_replace.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u32 lk_obj_tag(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_expr_binder_info(u64 e);
extern u32 lk_expr_let_nondep(u64 e);
extern u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
extern u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nondep);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);

/* Upstream `is_likely_unshared` (`expr.h:373-375`): `rc == 1` (ST-exclusive) or
   `rc == -1` (`0xFFFFFFFF`, MT-unique); `0` for scalars and shared/persistent objects. */
u32 lk_is_likely_unshared(u64 e) {
  if ((e & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 rc = (*(u64 *)e) & 0xFFFFFFFFULL;
  return (rc == 1ULL || rc == 0xFFFFFFFFULL) ? 1u : 0u;
}

u64 lk_rep_hash(u64 key, u32 off) {
  u64 h = ((key >> 3ULL) ^ (((u64)off) * 0x9e3779b97f4a7c15ULL)) * 0xbf58476d1ce4e5b9ULL;
  return h ^ (h >> 31ULL);
}

void lk_rep_cache_init(LkReplaceCache *c) {
  u64 i = 0ULL;
  while (i < LK_REP_INLINE_CAP) {
    c->inline_entries[i].key = 0ULL;
    c->inline_entries[i].offset = 0u;
    c->inline_entries[i]._pad = 0u;
    c->inline_entries[i].val = 1ULL;
    i = i + 1ULL;
  }
  c->entries = c->inline_entries;
  c->mask = LK_REP_INLINE_CAP - 1ULL;
  c->len = 0ULL;
}

u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off) {
  if (key == 0ULL) {
    return 0ULL;
  }
  u64 mask = c->mask;
  u64 cap = mask + 1ULL;
  LkRepEntry *es = c->entries;
  u64 idx = lk_rep_hash(key, off) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 k = es[idx].key;
    if (k == 0ULL) {
      return 0ULL;
    }
    if (k == key && es[idx].offset == off) {
      return es[idx].val;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

u64 lk_rep_cache_grow(C0MultiHeap *mh, LkReplaceCache *c) {
  u64 old_cap = c->mask + 1ULL;
  u64 new_cap = old_cap << 1ULL;
  if (new_cap <= old_cap || new_cap > 0x04000000ULL) {
    return 0ULL;
  }
  u64 raw = c0_mheap_malloc(mh, new_cap * 24ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  LkRepEntry *ne = (LkRepEntry *)raw;
  u64 i = 0ULL;
  while (i < new_cap) {
    ne[i].key = 0ULL;
    ne[i].offset = 0u;
    ne[i]._pad = 0u;
    ne[i].val = 1ULL;
    i = i + 1ULL;
  }
  u64 nmask = new_cap - 1ULL;
  LkRepEntry *oe = c->entries;
  i = 0ULL;
  while (i < old_cap) {
    u64 k = oe[i].key;
    if (k != 0ULL) {
      u32 o = oe[i].offset;
      u64 v = oe[i].val;
      u64 idx = lk_rep_hash(k, o) & nmask;
      while (ne[idx].key != 0ULL) {
        idx = (idx + 1ULL) & nmask;
      }
      ne[idx].key = k;
      ne[idx].offset = o;
      ne[idx]._pad = 0u;
      ne[idx].val = v;
    }
    i = i + 1ULL;
  }
  if ((u64)oe != (u64)c->inline_entries) {
    c0_mheap_free(mh, (u64)oe);
  }
  c->entries = ne;
  c->mask = nmask;
  return 1ULL;
}

u64 lk_rep_cache_insert(LkRuntime *rt, LkReplaceCache *c, u64 key, u32 off, u64 val) {
  if (key == 0ULL) {
    return 0ULL;
  }
  if ((c->len + 1ULL) * 2ULL > c->mask + 1ULL) {
    if (lk_rep_cache_grow(&rt->mh, c) == 0ULL) {
      return 0ULL;
    }
  }
  u64 mask = c->mask;
  u64 cap = mask + 1ULL;
  LkRepEntry *es = c->entries;
  u64 idx = lk_rep_hash(key, off) & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 k = es[idx].key;
    if (k == 0ULL) {
      lk_inc(val);
      es[idx].key = key;
      es[idx].offset = off;
      es[idx]._pad = 0u;
      es[idx].val = val;
      c->len = c->len + 1ULL;
      return 1ULL;
    }
    if (k == key && es[idx].offset == off) {
      lk_inc(val);
      u64 old_v = es[idx].val;
      es[idx].val = val;
      (void)lk_dec(rt, old_v);
      return 1ULL;
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

void lk_rep_cache_destroy(LkRuntime *rt, LkReplaceCache *c) {
  u64 cap = c->mask + 1ULL;
  LkRepEntry *es = c->entries;
  if ((u64)es != 0ULL) {
    u64 i = 0ULL;
    while (i < cap) {
      if (es[i].key != 0ULL) {
        (void)lk_dec(rt, es[i].val);
        es[i].key = 0ULL;
        es[i].val = 1ULL;
      }
      i = i + 1ULL;
    }
    if ((u64)es != (u64)c->inline_entries) {
      c0_mheap_free(&rt->mh, (u64)es);
    }
  }
  c->entries = c->inline_entries;
  c->mask = LK_REP_INLINE_CAP - 1ULL;
  c->len = 0ULL;
}

u64 lk_expr_update_app(LkRuntime *rt, u64 orig, u64 nfn, u64 narg) {
  if (nfn == lk_ctor_get(orig, 0u) && narg == lk_ctor_get(orig, 1u)) {
    (void)lk_dec(rt, nfn);
    (void)lk_dec(rt, narg);
    lk_inc(orig);
    return orig;
  }
  return lk_expr_mk_app(rt, nfn, narg);
}

u64 lk_expr_update_lam(LkRuntime *rt, u64 orig, u64 nty, u64 nbody) {
  if (nty == lk_ctor_get(orig, 1u) && nbody == lk_ctor_get(orig, 2u)) {
    (void)lk_dec(rt, nty);
    (void)lk_dec(rt, nbody);
    lk_inc(orig);
    return orig;
  }
  u64 nm = lk_ctor_get(orig, 0u);
  lk_inc(nm);
  return lk_expr_mk_lam(rt, nm, nty, nbody, lk_expr_binder_info(orig));
}

u64 lk_expr_update_forall(LkRuntime *rt, u64 orig, u64 nty, u64 nbody) {
  if (nty == lk_ctor_get(orig, 1u) && nbody == lk_ctor_get(orig, 2u)) {
    (void)lk_dec(rt, nty);
    (void)lk_dec(rt, nbody);
    lk_inc(orig);
    return orig;
  }
  u64 nm = lk_ctor_get(orig, 0u);
  lk_inc(nm);
  return lk_expr_mk_forall(rt, nm, nty, nbody, lk_expr_binder_info(orig));
}

u64 lk_expr_update_let(LkRuntime *rt, u64 orig, u64 nty, u64 nval, u64 nbody) {
  if (nty == lk_ctor_get(orig, 1u) && nval == lk_ctor_get(orig, 2u) &&
      nbody == lk_ctor_get(orig, 3u)) {
    (void)lk_dec(rt, nty);
    (void)lk_dec(rt, nval);
    (void)lk_dec(rt, nbody);
    lk_inc(orig);
    return orig;
  }
  u64 nm = lk_ctor_get(orig, 0u);
  lk_inc(nm);
  return lk_expr_mk_let(rt, nm, nty, nval, nbody, lk_expr_let_nondep(orig));
}

u64 lk_expr_update_mdata(LkRuntime *rt, u64 orig, u64 ne) {
  if (ne == lk_ctor_get(orig, 1u)) {
    (void)lk_dec(rt, ne);
    lk_inc(orig);
    return orig;
  }
  u64 md = lk_ctor_get(orig, 0u);
  lk_inc(md);
  return lk_expr_mk_mdata(rt, md, ne);
}

u64 lk_expr_update_proj(LkRuntime *rt, u64 orig, u64 ne) {
  if (ne == lk_ctor_get(orig, 2u)) {
    (void)lk_dec(rt, ne);
    lk_inc(orig);
    return orig;
  }
  u64 sn = lk_ctor_get(orig, 0u);
  u64 ix = lk_ctor_get(orig, 1u);
  lk_inc(sn);
  lk_inc(ix);
  return lk_expr_mk_proj(rt, sn, ix, ne);
}

/* Upstream `update_sort` (`expr.cpp:297-302`): consumes owned `nu`, borrows `orig`. */
u64 lk_expr_update_sort(LkRuntime *rt, u64 orig, u64 nu) {
  if (nu == lk_ctor_get(orig, 0u)) {
    (void)lk_dec(rt, nu);
    lk_inc(orig);
    return orig;
  }
  return lk_expr_mk_sort(rt, nu);
}

/* Upstream `update_const` / `update_constant` (`expr.cpp:304-309`): consumes owned `nus`,
   borrows `orig`. */
u64 lk_expr_update_const(LkRuntime *rt, u64 orig, u64 nus) {
  if (nus == lk_ctor_get(orig, 1u)) {
    (void)lk_dec(rt, nus);
    lk_inc(orig);
    return orig;
  }
  u64 nm = lk_ctor_get(orig, 0u);
  lk_inc(nm);
  return lk_expr_mk_const(rt, nm, nus);
}

/* Upstream 4-arg `update_binding(e, new_domain, new_body, bi)` (`expr.cpp:290-295`):
   consumes owned `nty` and `nbody`, borrows `orig`, checks `bi` change as well as children. */
u64 lk_expr_update_binding_bi(LkRuntime *rt, u64 orig, u64 nty, u64 nbody, u32 bi) {
  u32 nbi = bi & 3u;
  if (nty == lk_ctor_get(orig, 1u) && nbody == lk_ctor_get(orig, 2u) &&
      nbi == lk_expr_binder_info(orig)) {
    (void)lk_dec(rt, nty);
    (void)lk_dec(rt, nbody);
    lk_inc(orig);
    return orig;
  }
  u64 nm = lk_ctor_get(orig, 0u);
  lk_inc(nm);
  if (lk_obj_tag(orig) == LK_EXPR_FORALLE) {
    return lk_expr_mk_forall(rt, nm, nty, nbody, nbi);
  }
  return lk_expr_mk_lam(rt, nm, nty, nbody, nbi);
}
"

cpp0_header! "lk_replace_cpp.hpp" "
#ifndef LK_REPLACE_CPP_HPP
#define LK_REPLACE_CPP_HPP

#include \"lk_core_cpp.hpp\"
#include \"lk_replace.h\"

extern \"C\" {
  u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
  void c0_mheap_free(C0MultiHeap *mh, u64 p);
  u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
  u32 lk_is_likely_unshared(u64 e);
  void lk_rep_cache_init(LkReplaceCache *c);
  u64 lk_rep_cache_lookup(LkReplaceCache *c, u64 key, u32 off);
  u64 lk_rep_cache_insert(LkRuntime *rt, LkReplaceCache *c, u64 key, u32 off, u64 val);
  void lk_rep_cache_destroy(LkRuntime *rt, LkReplaceCache *c);
  u64 lk_expr_update_app(LkRuntime *rt, u64 orig, u64 nfn, u64 narg);
  u64 lk_expr_update_lam(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
  u64 lk_expr_update_forall(LkRuntime *rt, u64 orig, u64 nty, u64 nbody);
  u64 lk_expr_update_let(LkRuntime *rt, u64 orig, u64 nty, u64 nval, u64 nbody);
  u64 lk_expr_update_mdata(LkRuntime *rt, u64 orig, u64 ne);
  u64 lk_expr_update_proj(LkRuntime *rt, u64 orig, u64 ne);
  u64 lk_expr_update_sort(LkRuntime *rt, u64 orig, u64 nu);
  u64 lk_expr_update_const(LkRuntime *rt, u64 orig, u64 nus);
  u64 lk_expr_update_binding_bi(LkRuntime *rt, u64 orig, u64 nty, u64 nbody, u32 bi);
}

namespace lean {

/* Default `skip` predicate for `replace_tpl`: never skips. */
struct replace_skip_none {
  inline bool operator()(u64 _e, u64 _off) const { return false; }
};

/* Upstream-faithful iterative `replace_tpl<Fn, Skip>` (`src/kernel/replace_fn.h:100-170`):
   - `skip(cur, off)`: returns `true` to short-circuit and return `cur` untouched without caching.
   - `fn(cur, off)`: returns `0ULL` to descend into children, `LK_REP_ERR (2ULL)` to abort on OOM,
     or an owned replacement `Expr` (`!= 0ULL && != 2ULL`).
   - Acyclic (heap worklist + `LkReplaceCache`), zero stackalloc, zero-leak OOM rollback.
   Returns owned `Expr` (`0ULL` on OOM). */
template <typename Fn, typename Skip>
inline u64 replace_tpl(LkRuntime * rt, u64 e, Fn fn, Skip skip, bool use_cache) {
  if (skip(e, 0ULL)) {
    lk_inc(e);
    return e;
  }
  u64 craw = 0ULL;
  LkReplaceCache * cache = (LkReplaceCache *)0ULL;
  if (use_cache) {
    craw = c0_mheap_malloc(&rt->mh, 408ULL);
    if (craw == 0ULL) {
      return 0ULL;
    }
    cache = (LkReplaceCache *)craw;
    lk_rep_cache_init(cache);
  }
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap * 40ULL);
  if (sraw == 0ULL) {
    if (use_cache) {
      lk_rep_cache_destroy(rt, cache);
      c0_mheap_free(&rt->mh, craw);
    }
    return 0ULL;
  }
  u64 * stk = (u64 *)sraw;
  u64 top = 0ULL;
  u64 cur = e;
  u64 off = 0ULL;
  u32 has_res = 0u;
  u64 res = 0ULL;
  u32 oom = 0u;

  while (oom == 0u) {
    if (has_res == 0u) {
      if (skip(cur, off)) {
        lk_inc(cur);
        res = cur;
        has_res = 1u;
      } else {
        u32 shared = 0u;
        u64 hit = 0ULL;
        if (use_cache && lk_is_likely_unshared(cur) == 0u) {
          hit = lk_rep_cache_lookup(cache, cur, (u32)off);
          shared = 1u;
        }
        if (hit != 0ULL) {
          lk_inc(hit);
          res = hit;
          has_res = 1u;
        } else {
          u64 rep = fn(cur, off);
          if (rep == LK_REP_ERR) {
            oom = 1u;
          } else if (rep != 0ULL) {
            if (shared != 0u) {
              u64 _ins = lk_rep_cache_insert(rt, cache, cur, (u32)off, rep);
              if (_ins == 0ULL) {}
            }
            res = rep;
            has_res = 1u;
          } else {
            u32 tag = lk_obj_tag(cur);
            if (tag <= LK_EXPR_CONST || tag == LK_EXPR_LIT) {
              lk_inc(cur);
              if (shared != 0u) {
                u64 _ins = lk_rep_cache_insert(rt, cache, cur, (u32)off, cur);
                if (_ins == 0ULL) {}
              }
              res = cur;
              has_res = 1u;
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
              } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE ||
                         tag == LK_EXPR_LETE || tag == LK_EXPR_MDATA) {
                cur = lk_ctor_get(cur, 1u);
              } else {
                cur = lk_ctor_get(cur, 2u);
              }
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
          u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_app(rt, orig, nfn, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              u64 _ins = lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
              if (_ins == 0ULL) {}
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
          u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = (tag == LK_EXPR_LAM)
            ? lk_expr_update_lam(rt, orig, nty, res)
            : lk_expr_update_forall(rt, orig, nty, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              u64 _ins = lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
              if (_ins == 0ULL) {}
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
          u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
          u64 out = lk_expr_update_let(rt, orig, nty, nval, res);
          if (out == 0ULL) {
            oom = 1u;
          } else {
            if (was_shared != 0u) {
              u64 _ins = lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
              if (_ins == 0ULL) {}
            }
            res = out;
          }
        }
      } else {
        top = top - 1ULL;
        u32 was_shared = (use_cache && lk_is_likely_unshared(orig) == 0u) ? 1u : 0u;
        u64 out = (tag == LK_EXPR_MDATA)
          ? lk_expr_update_mdata(rt, orig, res)
          : lk_expr_update_proj(rt, orig, res);
        if (out == 0ULL) {
          oom = 1u;
        } else {
          if (was_shared != 0u) {
            u64 _ins = lk_rep_cache_insert(rt, cache, orig, (u32)foff, out);
            if (_ins == 0ULL) {}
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
        u32 _d1 = lk_dec(rt, stk[f + 3ULL]);
        if (_d1 != 0u) {}
      }
      if (st >= 2ULL) {
        u32 _d2 = lk_dec(rt, stk[f + 4ULL]);
        if (_d2 != 0u) {}
      }
    }
    res = 0ULL;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  if (use_cache) {
    lk_rep_cache_destroy(rt, cache);
    c0_mheap_free(&rt->mh, craw);
  }
  return res;
}

template <typename Fn>
inline u64 replace_tpl_all(LkRuntime * rt, u64 e, Fn fn, bool use_cache) {
  replace_skip_none skip;
  return replace_tpl(rt, e, fn, skip, use_cache);
}

} // namespace lean

#endif
"

/-- All `replace_cache` & pointer-sharing rebuild functions (`16` functions). -/
@[expose] def lkReplace_fns : List Fn :=
  lkReplaceCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod` + `lkReplace_fns`. -/
@[expose] def lkReplaceMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkReplace_fns, externs := [], exits := [] }

end

#guard lkReplace_fns.length == 16
#guard (lkReplaceMod.fns.map Fn.name).eraseDups.length == lkReplaceMod.fns.length
#guard lkReplaceMod.checkAcyclic == true
#guard lkReplace_fns.all (fun f => f.as.length <= 5)

public section

theorem lkReplaceMod_checkAcyclic : lkReplaceMod.checkAcyclic = true := by t_kernel_rfl

theorem lkReplace_fns_wf : ∀ f ∈ lkReplace_fns, f.Wf := by
  intro f hf
  simp only [lkReplace_fns, lkReplaceCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact lk_is_likely_unshared_wf
  · exact lk_rep_hash_wf
  · exact lk_rep_cache_init_wf
  · exact lk_rep_cache_lookup_wf
  · exact lk_rep_cache_grow_wf
  · exact lk_rep_cache_insert_wf
  · exact lk_rep_cache_destroy_wf
  · exact lk_expr_update_app_wf
  · exact lk_expr_update_lam_wf
  · exact lk_expr_update_forall_wf
  · exact lk_expr_update_let_wf
  · exact lk_expr_update_mdata_wf
  · exact lk_expr_update_proj_wf
  · exact lk_expr_update_sort_wf
  · exact lk_expr_update_const_wf
  · exact lk_expr_update_binding_bi_wf

end

end LeanQbe.T.Examples.LeanKernel.Core.Replace
