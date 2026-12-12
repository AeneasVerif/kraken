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
extern u32 lk_is_exclusive(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_expr_binder_info(u64 e);
extern u32 lk_expr_let_nondep(u64 e);
extern u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
extern u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
extern u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nondep);
extern u64 lk_expr_mk_mdata(LkRuntime *rt, u64 md, u64 e);
extern u64 lk_expr_mk_proj(LkRuntime *rt, u64 sname, u64 idx, u64 e);

u32 lk_is_likely_unshared(u64 e) {
  return lk_is_exclusive(e);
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
"

/-- All `replace_cache` & pointer-sharing rebuild functions (`13` functions). -/
@[expose] def lkReplace_fns : List Fn :=
  lkReplaceCore_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkExprMod` + `lkReplace_fns`. -/
@[expose] def lkReplaceMod : LeanQbe.T.Module :=
  { fns := lkExprMod.fns ++ lkReplace_fns, externs := [], exits := [] }

end

#guard lkReplace_fns.length == 13
#guard (lkReplaceMod.fns.map Fn.name).eraseDups.length == lkReplaceMod.fns.length
#guard lkReplaceMod.checkAcyclic == true
#guard lkReplace_fns.all (fun f => f.as.length <= 5)

public section

theorem lkReplaceMod_checkAcyclic : lkReplaceMod.checkAcyclic = true := by t_kernel_rfl

theorem lkReplace_fns_wf : ∀ f ∈ lkReplace_fns, f.Wf := by
  intro f hf
  simp only [lkReplace_fns, lkReplaceCore_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end

end LeanQbe.T.Examples.LeanKernel.Core.Replace
