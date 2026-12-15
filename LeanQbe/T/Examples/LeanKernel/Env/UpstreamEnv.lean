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
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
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
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl

/-!
# Self-Contained Upstream `Lean.Kernel.Environment` Bridge & Ingress Copier (`Env/UpstreamEnv`)

Strictly arch-isolated, `0`-`Accel/`-import C0 bridge (`0` externs, `0` exits, `0` stackalloc,
acyclic, `<= 4` args, UBSan-clean C99) directly over Lean `4.38.0` (`6cb9bf8b09`)
`Kernel.Environment` / `ConstMap` / `PersistentHashMap` / `ImportedTree` / `ConstTrie` layouts:
1. **Read-Only `ConstMap` Traversal (`lkUpEnvLookup`, `12` fns):**
   - `lk_up_phashmap_find`: exact 32-way `PersistentHashMap` lookup (`shift=5`, `mask=31`,
     `entries` / `collision`).
   - `lk_up_trie_elem_key`, `lk_up_trie_find_child`, `lk_up_ctrie_find`, `lk_up_itree_find`:
     exact `ImportedTree` (`mod` / `merged` / `lazy` fail-closed on unforced
     `LkThunk::m_value == 0`) & `ConstTrie` (`leaf` / `inner` / `node`) hash-sorted binary search
   - `lk_up_env_find`: checks local `map₂` (`ctor_get(cmap, 1)`) BEFORE imported `map₁.tree`
     (`ctor_get(ctor_get(cmap, 0), 1)`), using a growable `C0MultiHeap` path buffer (no 64-component
     depth limit!) with an unlimited-depth zero-alloc fallback when `rt == NULL`.
   - `lk_up_env_is_quot_init` (`kenv + 72`, `u8`) & `lk_up_env_trust_level`
     (`ctor_get(kenv, 7) + 72`, `u32`).
2. **Concrete `leanchecker` Ingress Copier (`lkUpEnvImport`, `3` fns, `P0-1`):**
   - `lk_up_import_obj`: iterative worklist DAG deep-copier (`LkHashMap` memoized) that shares
     `m_rc == 0` persistent objects zero-copy (without touching `m_rc`) and deep-copies any
     non-persistent (`ST` or `MT`) `ctor` / `array` / `sarray` / `string` / `mpz` subgraph into
     `C0MultiHeap` (`m_rc = 1`, exact `m_cs_sz`), guaranteeing zero `mimalloc`/`C0MultiHeap`
     heap mixing and leak-free rollback on OOM or unsupported tags.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Env.Decl

public section

c0_header! "lk_upstream_env.h" "
#ifndef LK_UPSTREAM_ENV_H
#define LK_UPSTREAM_ENV_H

/* Lean 4.38.0 (6cb9bf8b09) Kernel.Environment / EnvironmentHeader / ConstMap LP64 layout */
#define LK_UP_ENV_CONSTANTS_IDX    0u
#define LK_UP_ENV_HEADER_IDX       7u
#define LK_UP_ENV_QUOT_INIT_OFF    64u
#define LK_UP_HDR_TRUST_LEVEL_OFF  64u

#define LK_UP_CMAP_IMPORTED_IDX    0u
#define LK_UP_CMAP_LOCAL_IDX       1u
#define LK_UP_ICONSTS_TREE_IDX     1u

/* PersistentHashMap (unboxed single-field Node) */
#define LK_UP_PHM_NODE_ENTRIES     0u
#define LK_UP_PHM_NODE_COLLISION   1u
#define LK_UP_PHM_ENTRY_VAL        0u
#define LK_UP_PHM_ENTRY_REF        1u
#define LK_UP_PHM_ENTRY_NULL       2u
#define LK_UP_PHM_SHIFT            5ULL
#define LK_UP_PHM_MASK             31ULL
#define LK_UP_PHM_MAX_DEPTH        14u

/* Distinct fail-closed sentinels returned by `lk_up_itree_find*` / `lk_up_env_find*`:
 * - `LK_UP_FIND_UNFORCED` (2): unforced `ImportedTree.lazy` thunk (`m_value == 0ULL`) or
 *   non-persistent `map₂` entry on read-only `lk_up_env_find`.
 * - `LK_UP_FIND_NONPERSISTENT` (4): non-persistent `map₂` entry on `lk_up_env_find_rt`
 *   triggering on-demand `lk_up_import_obj` + `LkEnv` caching in `lk_env_find_rt`.
 * Both are invalid as tagged scalars (bit 0 = 0) and invalid as 8B-aligned Lean objects. */
#define LK_UP_FIND_UNFORCED        2ULL
#define LK_UP_FIND_NONPERSISTENT   4ULL

/* ImportedTree / ConstTrie / Option tags */
#define LK_UP_ITREE_MOD            0u
#define LK_UP_ITREE_MERGED         1u
#define LK_UP_ITREE_LAZY           2u
#define LK_UP_CTRIE_LEAF           0u
#define LK_UP_CTRIE_INNER          1u
#define LK_UP_CTRIE_NODE           2u
#define LK_UP_OPT_SOME             1u

#endif
"

lk_c0! lkUpEnvLookup "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_upstream_env.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern u32 lk_ctor_get_uint32(u64 o, u32 off);
extern u64 lk_ctor_get_uint64(u64 o, u32 off);
extern u32 lk_string_eq(u64 a, u64 b);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);

u32 lk_up_is_ptr(u64 o) {
  if (o == 0ULL) {
    return 0u;
  }
  return ((o & LK_SCALAR_MASK) == 0ULL) ? 1u : 0u;
}

u64 lk_up_name_hash(u64 n) {
  if (n == LK_NAME_ANON) {
    return LK_NAME_ANON_HASH;
  }
  if (lk_up_is_ptr(n) == 0u) {
    return 0ULL;
  }
  return lk_ctor_get_uint64(n, LK_NAME_HASH_OFF);
}

u32 lk_up_name_last_part_eq(BiPool *pool, u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  if (a == LK_NAME_ANON || b == LK_NAME_ANON) {
    return 0u;
  }
  if (lk_up_is_ptr(a) == 0u || lk_up_is_ptr(b) == 0u) {
    return 0u;
  }
  u32 ta = lk_obj_tag(a);
  u32 tb = lk_obj_tag(b);
  if (ta != tb) {
    return 0u;
  }
  if (ta == LK_NAME_TAG_STR) {
    return lk_string_eq(lk_ctor_get(a, 1u), lk_ctor_get(b, 1u));
  }
  if (ta == LK_NAME_TAG_NUM) {
    return (lk_nat_beq(pool, lk_ctor_get(a, 1u), lk_ctor_get(b, 1u)) != 0ULL) ? 1u : 0u;
  }
  return 0u;
}

/* Exact read-only Lean 4.38.0 PersistentHashMap.findAux (32-way HAMT, unboxed Node root). */
u64 lk_up_phashmap_find(BiPool *pool, u64 root, u64 name) {
  if (name == 0ULL) {
    return 0ULL;
  }
  u64 node = root;
  u64 h = lk_up_name_hash(name);
  u32 depth = 0u;
  while (depth < LK_UP_PHM_MAX_DEPTH) {
    if (lk_up_is_ptr(node) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_obj_tag(node);
    if (tag == LK_UP_PHM_NODE_ENTRIES) {
      u64 arr_o = lk_ctor_get(node, 0u);
      if (lk_up_is_ptr(arr_o) == 0u || lk_obj_tag(arr_o) != LK_TAG_ARRAY) {
        return 0ULL;
      }
      LkArray *arr = (LkArray *)arr_o;
      u64 j = h & LK_UP_PHM_MASK;
      if (j >= arr->m_size) {
        return 0ULL;
      }
      u64 entry = arr->m_data[j];
      if (lk_up_is_ptr(entry) == 0u) {
        return 0ULL;
      }
      u32 etag = lk_obj_tag(entry);
      if (etag == LK_UP_PHM_ENTRY_VAL) {
        u64 ek = lk_ctor_get(entry, 0u);
        if (ek != 0ULL && lk_name_eq(pool, ek, name) != 0u) {
          return lk_ctor_get(entry, 1u);
        }
        return 0ULL;
      }
      if (etag == LK_UP_PHM_ENTRY_REF) {
        node = lk_ctor_get(entry, 0u);
        h = h >> LK_UP_PHM_SHIFT;
        depth = depth + 1u;
      } else {
        return 0ULL;
      }
    } else if (tag == LK_UP_PHM_NODE_COLLISION) {
      u64 ks_o = lk_ctor_get(node, 0u);
      u64 vs_o = lk_ctor_get(node, 1u);
      if (lk_up_is_ptr(ks_o) == 0u || lk_up_is_ptr(vs_o) == 0u) {
        return 0ULL;
      }
      if (lk_obj_tag(ks_o) != LK_TAG_ARRAY || lk_obj_tag(vs_o) != LK_TAG_ARRAY) {
        return 0ULL;
      }
      LkArray *ks = (LkArray *)ks_o;
      LkArray *vs = (LkArray *)vs_o;
      if (ks->m_size != vs->m_size) {
        return 0ULL;
      }
      u64 i = 0ULL;
      while (i < ks->m_size) {
        u64 ek = ks->m_data[i];
        if (ek != 0ULL && lk_name_eq(pool, ek, name) != 0u) {
          return vs->m_data[i];
        }
        i = i + 1ULL;
      }
      return 0ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 lk_up_trie_elem_key(u64 elem, u32 is_itree) {
  if (lk_up_is_ptr(elem) == 0u) {
    return 0ULL;
  }
  if (is_itree != 0u && lk_obj_tag(elem) == LK_UP_ITREE_MOD) {
    u64 tr = lk_ctor_get(elem, 1u);
    if (lk_up_is_ptr(tr) == 0u) {
      return 0ULL;
    }
    return lk_ctor_get(tr, 0u);
  }
  return lk_ctor_get(elem, 0u);
}

/* Exact lower-bound binary search + hash-run scan matching Lean 4.38.0 ConstTrie.findChildIdx?. */
u64 lk_up_trie_find_child(BiPool *pool, u64 arr_o, u64 target, u32 is_itree) {
  if (lk_up_is_ptr(arr_o) == 0u || lk_obj_tag(arr_o) != LK_TAG_ARRAY) {
    return 0ULL;
  }
  LkArray *arr = (LkArray *)arr_o;
  u64 sz = arr->m_size;
  if (sz == 0ULL) {
    return 0ULL;
  }
  u64 h = lk_up_name_hash(target);
  u64 lo = 0ULL;
  u64 hi = sz;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 ck = lk_up_trie_elem_key(arr->m_data[mid], is_itree);
    if (lk_up_name_hash(ck) < h) {
      lo = mid + 1ULL;
    } else {
      hi = mid;
    }
  }
  u64 j = lo;
  while (j < sz) {
    u64 elem = arr->m_data[j];
    u64 ck = lk_up_trie_elem_key(elem, is_itree);
    if (lk_up_name_hash(ck) != h) {
      return 0ULL;
    }
    if (lk_up_name_last_part_eq(pool, ck, target) != 0u) {
      return elem;
    }
    j = j + 1ULL;
  }
  return 0ULL;
}

u64 lk_up_ctrie_find(BiPool *pool, u64 tr, u64 *path, u64 idx) {
  while (1u) {
    if (lk_up_is_ptr(tr) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_obj_tag(tr);
    if (tag == LK_UP_CTRIE_LEAF) {
      if (idx == 0ULL) {
        return lk_ctor_get(tr, 1u);
      }
      return 0ULL;
    }
    if (tag == LK_UP_CTRIE_INNER) {
      if (idx == 0ULL) {
        return 0ULL;
      }
      u64 next_tr = lk_up_trie_find_child(pool, lk_ctor_get(tr, 1u), path[idx - 1ULL], 0u);
      if (next_tr == 0ULL) {
        return 0ULL;
      }
      tr = next_tr;
      idx = idx - 1ULL;
    } else if (tag == LK_UP_CTRIE_NODE) {
      if (idx == 0ULL) {
        return lk_ctor_get(tr, 1u);
      }
      u64 next_tr = lk_up_trie_find_child(pool, lk_ctor_get(tr, 2u), path[idx - 1ULL], 0u);
      if (next_tr == 0ULL) {
        return 0ULL;
      }
      tr = next_tr;
      idx = idx - 1ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

/* Strictly read-only ImportedTree.findValAux: fails closed on unforced Thunk (m_value == 0). */
u64 lk_up_itree_find(BiPool *pool, u64 tree, u64 *path, u64 idx) {
  while (1u) {
    if (lk_up_is_ptr(tree) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_obj_tag(tree);
    if (tag == LK_UP_ITREE_MOD) {
      return lk_up_ctrie_find(pool, lk_ctor_get(tree, 1u), path, idx);
    }
    if (tag == LK_UP_ITREE_MERGED || tag == LK_UP_ITREE_LAZY) {
      if (idx == 0ULL) {
        u64 opt = lk_ctor_get(tree, 1u);
        if (lk_up_is_ptr(opt) == 0u || lk_obj_tag(opt) != LK_UP_OPT_SOME) {
          return 0ULL;
        }
        u64 pair = lk_ctor_get(opt, 0u);
        if (lk_up_is_ptr(pair) == 0u) {
          return 0ULL;
        }
        return lk_ctor_get(pair, 0u);
      }
      u64 cs = lk_ctor_get(tree, 2u);
      if (tag == LK_UP_ITREE_LAZY) {
        if (lk_up_is_ptr(cs) == 0u || lk_obj_tag(cs) != LK_TAG_THUNK) {
          return LK_UP_FIND_UNFORCED;
        }
        LkThunk *th = (LkThunk *)cs;
        u64 forced = th->m_value;
        if (forced == 0ULL) {
          return LK_UP_FIND_UNFORCED;
        }
        cs = forced;
      }
      u64 next_t = lk_up_trie_find_child(pool, cs, path[idx - 1ULL], 1u);
      if (next_t == 0ULL) {
        return 0ULL;
      }
      tree = next_t;
      idx = idx - 1ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 lk_up_name_ancestor(u64 name, u64 steps) {
  u64 cur = name;
  u64 i = 0ULL;
  while (i < steps) {
    if (lk_up_is_ptr(cur) == 0u) {
      return 0ULL;
    }
    cur = lk_ctor_get(cur, 0u);
    i = i + 1ULL;
  }
  return cur;
}

u64 lk_up_ctrie_find_noalloc(BiPool *pool, u64 tr, u64 name, u64 idx) {
  while (1u) {
    if (lk_up_is_ptr(tr) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_obj_tag(tr);
    if (tag == LK_UP_CTRIE_LEAF) {
      if (idx == 0ULL) {
        return lk_ctor_get(tr, 1u);
      }
      return 0ULL;
    }
    if (tag == LK_UP_CTRIE_INNER) {
      if (idx == 0ULL) {
        return 0ULL;
      }
      u64 comp = lk_up_name_ancestor(name, idx - 1ULL);
      u64 next_tr = lk_up_trie_find_child(pool, lk_ctor_get(tr, 1u), comp, 0u);
      if (next_tr == 0ULL) {
        return 0ULL;
      }
      tr = next_tr;
      idx = idx - 1ULL;
    } else if (tag == LK_UP_CTRIE_NODE) {
      if (idx == 0ULL) {
        return lk_ctor_get(tr, 1u);
      }
      u64 comp = lk_up_name_ancestor(name, idx - 1ULL);
      u64 next_tr = lk_up_trie_find_child(pool, lk_ctor_get(tr, 2u), comp, 0u);
      if (next_tr == 0ULL) {
        return 0ULL;
      }
      tr = next_tr;
      idx = idx - 1ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

u64 lk_up_itree_find_noalloc(BiPool *pool, u64 tree, u64 name, u64 idx) {
  while (1u) {
    if (lk_up_is_ptr(tree) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_obj_tag(tree);
    if (tag == LK_UP_ITREE_MOD) {
      return lk_up_ctrie_find_noalloc(pool, lk_ctor_get(tree, 1u), name, idx);
    }
    if (tag == LK_UP_ITREE_MERGED || tag == LK_UP_ITREE_LAZY) {
      if (idx == 0ULL) {
        u64 opt = lk_ctor_get(tree, 1u);
        if (lk_up_is_ptr(opt) == 0u || lk_obj_tag(opt) != LK_UP_OPT_SOME) {
          return 0ULL;
        }
        u64 pair = lk_ctor_get(opt, 0u);
        if (lk_up_is_ptr(pair) == 0u) {
          return 0ULL;
        }
        return lk_ctor_get(pair, 0u);
      }
      u64 cs = lk_ctor_get(tree, 2u);
      if (tag == LK_UP_ITREE_LAZY) {
        if (lk_up_is_ptr(cs) == 0u || lk_obj_tag(cs) != LK_TAG_THUNK) {
          return LK_UP_FIND_UNFORCED;
        }
        LkThunk *th = (LkThunk *)cs;
        u64 forced = th->m_value;
        if (forced == 0ULL) {
          return LK_UP_FIND_UNFORCED;
        }
        cs = forced;
      }
      u64 comp = lk_up_name_ancestor(name, idx - 1ULL);
      u64 next_t = lk_up_trie_find_child(pool, cs, comp, 1u);
      if (next_t == 0ULL) {
        return 0ULL;
      }
      tree = next_t;
      idx = idx - 1ULL;
    } else {
      return 0ULL;
    }
  }
  return 0ULL;
}

/* Read-only Kernel.Environment lookup: checks local map2 BEFORE imported map1.tree.
 * Enforces `m_rc == 0` persistence guard on `map₂` (failing closed with `LK_UP_FIND_UNFORCED`
 * on non-persistent foreign heap entries so callers never mix mimalloc & C0MultiHeap RC!).
 * Uses a growable C0MultiHeap path buffer when rt != NULL (no 64-component depth limit!),
 * with an unlimited-depth zero-alloc fallback when rt == NULL or malloc fails. */
u64 lk_up_env_find(LkRuntime *rt, u64 kenv, u64 name) {
  if (lk_up_is_ptr(kenv) == 0u || name == 0ULL) {
    return 0ULL;
  }
  u64 cmap = lk_ctor_get(kenv, LK_UP_ENV_CONSTANTS_IDX);
  if (lk_up_is_ptr(cmap) == 0u) {
    return 0ULL;
  }
  u64 local_root = lk_ctor_get(cmap, LK_UP_CMAP_LOCAL_IDX);
  u64 loc = lk_up_phashmap_find((BiPool *)0, local_root, name);
  if (loc != 0ULL) {
    if (lk_up_is_ptr(loc) != 0u && ((*(u64 *)loc) & 0xFFFFFFFFULL) == 0ULL) {
      return loc;
    }
    return LK_UP_FIND_UNFORCED;
  }
  u64 iconsts = lk_ctor_get(cmap, LK_UP_CMAP_IMPORTED_IDX);
  if (lk_up_is_ptr(iconsts) == 0u) {
    return 0ULL;
  }
  u64 tree = lk_ctor_get(iconsts, LK_UP_ICONSTS_TREE_IDX);
  if (lk_up_is_ptr(tree) == 0u) {
    return 0ULL;
  }
  if (name == LK_NAME_ANON) {
    return lk_up_itree_find((BiPool *)0, tree, (u64 *)0ULL, 0ULL);
  }
  if ((u64)rt != 0ULL) {
    u64 cap = 16ULL;
    u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
    if (raw != 0ULL) {
      u64 *buf = (u64 *)raw;
      u64 depth = 0ULL;
      u64 cur = name;
      u32 ok = 1u;
      while (cur != LK_NAME_ANON) {
        if (lk_up_is_ptr(cur) == 0u) {
          ok = 0u;
          break;
        }
        if (depth == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            ok = 2u;
            break;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)buf, ncap << 3ULL);
          if (np == 0ULL) {
            ok = 2u;
            break;
          }
          buf = (u64 *)np;
          cap = ncap;
        }
        buf[depth] = cur;
        depth = depth + 1ULL;
        cur = lk_ctor_get(cur, 0u);
      }
      if (ok == 1u) {
        u64 found = lk_up_itree_find((BiPool *)0, tree, buf, depth);
        c0_mheap_free(&rt->mh, (u64)buf);
        return found;
      }
      c0_mheap_free(&rt->mh, (u64)buf);
      if (ok == 0u) {
        return 0ULL;
      }
    }
  }
  u64 depth2 = 0ULL;
  u64 cur2 = name;
  while (cur2 != LK_NAME_ANON) {
    if (lk_up_is_ptr(cur2) == 0u) {
      return 0ULL;
    }
    depth2 = depth2 + 1ULL;
    cur2 = lk_ctor_get(cur2, 0u);
  }
  return lk_up_itree_find_noalloc((BiPool *)0, tree, name, depth2);
}

u32 lk_up_env_is_quot_init(u64 kenv) {
  if (lk_up_is_ptr(kenv) == 0u) {
    return 0u;
  }
  return (lk_ctor_get_uint8(kenv, LK_UP_ENV_QUOT_INIT_OFF) != 0u) ? 1u : 0u;
}

u32 lk_up_env_trust_level(u64 kenv) {
  if (lk_up_is_ptr(kenv) == 0u) {
    return 0u;
  }
  u64 hdr = lk_ctor_get(kenv, LK_UP_ENV_HEADER_IDX);
  if (lk_up_is_ptr(hdr) == 0u) {
    return 0u;
  }
  return lk_ctor_get_uint32(hdr, LK_UP_HDR_TRUST_LEVEL_OFF);
}
"

lk_c0! lkUpEnvImport "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_hash_map.h\"
#include \"lk_upstream_env.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern u32 lk_is_persistent(u64 o);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_ctor(LkRuntime *rt, u32 tag, u32 num_objs, u32 scalar_sz);
extern u32 lk_ctor_num_objs(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_ctor_set(u64 o, u32 i, u64 v);
extern u64 lk_alloc_array(LkRuntime *rt, u64 sz, u64 cap);
extern u64 lk_array_size(u64 o);
extern u64 lk_array_get(u64 o, u64 i);
extern void lk_array_set(u64 o, u64 i, u64 v);
extern u64 lk_alloc_sarray(LkRuntime *rt, u32 elem_sz, u64 sz, u64 cap);
extern u32 lk_sarray_elem_size(u64 o);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern void lk_hmap_init(LkHashMap *m);
extern void lk_hmap_destroy(C0MultiHeap *mh, LkHashMap *m);
extern u64 lk_hmap_get_or(LkHashMap *m, u64 key, u64 dflt);
extern u64 lk_hmap_insert(C0MultiHeap *mh, LkHashMap *m, u64 key, u64 val);
extern u32 lk_up_is_ptr(u64 o);
extern u64 lk_up_phashmap_find(BiPool *pool, u64 root, u64 name);
extern u64 lk_up_itree_find(BiPool *pool, u64 tree, u64 *path, u64 idx);
extern u64 lk_up_itree_find_noalloc(BiPool *pool, u64 tree, u64 name, u64 idx);

u32 lk_up_node_has_children(u64 o) {
  if (o == 0ULL || (o & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u32 tag = lk_obj_tag(o);
  if (tag <= LK_MAX_CTOR_TAG) {
    return (lk_ctor_num_objs(o) > 0u) ? 1u : 0u;
  }
  if (tag == LK_TAG_ARRAY) {
    return (lk_array_size(o) > 0ULL) ? 1u : 0u;
  }
  return 0u;
}

/* Allocate a C0MultiHeap shell for a single foreign non-persistent object (m_rc = 1). */
u64 lk_up_import_alloc_shell(LkRuntime *rt, u64 src) {
  u32 tag = lk_obj_tag(src);
  if (tag <= LK_MAX_CTOR_TAG) {
    u64 hdr = *(u64 *)src;
    u64 cs_sz = (hdr >> 32ULL) & 0xFFFFULL;
    u32 num_objs = (u32)((hdr >> 48ULL) & 255ULL);
    u64 base_sz = 8ULL + (((u64)num_objs) << 3ULL);
    /* P2-01: upstream `lean_alloc_ctor` (`lean.h:550-567,864-869`) allows `scalar_sz <= 1023`
     * and aligns `m_cs_sz` up to 8B (`scalar_sz` in `1017..1023` -> `raw_sc = 1024`). */
    if (cs_sz < base_sz || cs_sz - base_sz > 1024ULL) {
      return 0ULL;
    }
    u64 raw_sc = cs_sz - base_sz;
    u32 alloc_sc = (raw_sc > (u64)LK_MAX_CTOR_SCALARS_SIZE)
      ? LK_MAX_CTOR_SCALARS_SIZE : (u32)raw_sc;
    u64 dst = lk_alloc_ctor(rt, tag, num_objs, alloc_sc);
    if (dst == 0ULL) {
      return 0ULL;
    }
    u8 *sb = (u8 *)(src + base_sz);
    u8 *db = (u8 *)(dst + base_sz);
    u64 i = 0ULL;
    while (i < raw_sc) {
      db[i] = sb[i];
      i = i + 1ULL;
    }
    return dst;
  }
  if (tag == LK_TAG_ARRAY) {
    LkArray *sa = (LkArray *)src;
    u64 sz = sa->m_size;
    if (sz > sa->m_capacity) {
      return 0ULL;
    }
    return lk_alloc_array(rt, sz, sz);
  }
  if (tag == LK_TAG_SCALAR_ARRAY) {
    LkSArray *ssa = (LkSArray *)src;
    u32 esz = lk_sarray_elem_size(src);
    u64 sz = ssa->m_size;
    if (esz == 0u || sz > ssa->m_capacity || sz > 0x01000000ULL) {
      return 0ULL;
    }
    u64 dst = lk_alloc_sarray(rt, esz, sz, sz);
    if (dst == 0ULL) {
      return 0ULL;
    }
    u64 nbytes = ((u64)esz) * sz;
    u8 *sb = (u8 *)(src + 24ULL);
    u8 *db = (u8 *)(dst + 24ULL);
    u64 i = 0ULL;
    while (i < nbytes) {
      db[i] = sb[i];
      i = i + 1ULL;
    }
    return dst;
  }
  if (tag == LK_TAG_STRING) {
    LkString *ss = (LkString *)src;
    u64 sz = ss->m_size;
    if (sz == 0ULL || sz > ss->m_capacity) {
      return 0ULL;
    }
    u64 dst = lk_alloc_string(rt, sz, sz, ss->m_length);
    if (dst == 0ULL) {
      return 0ULL;
    }
    u8 *sb = (u8 *)(src + 32ULL);
    u8 *db = (u8 *)(dst + 32ULL);
    u64 i = 0ULL;
    while (i < sz) {
      db[i] = sb[i];
      i = i + 1ULL;
    }
    return dst;
  }
  if (tag == LK_TAG_MPZ) {
    /* P1-12: support signed LeanMPZ (both positive and negative `mp_size`, e.g. DataValue.ofInt),
     * preserving exact `mp_size` sign, `mp_alloc = |mp_size|`, and all limbs. */
    LkMpz *sm = (LkMpz *)src;
    i32 ms = sm->mp_size;
    if (ms == 0) {
      return 1ULL;
    }
    i32 abs_ms = ms;
    if (ms < 0) {
      if (ms < -0x0FFFFFFF) {
        return 0ULL;
      }
      abs_ms = 0 - ms;
    }
    if (abs_ms > 0x0FFFFFFF || sm->mp_alloc < abs_ms || (u64)sm->mp_d == 0ULL) {
      return 0ULL;
    }
    u64 nlimbs = (u64)(u32)abs_ms;
    if (sm->mp_d[nlimbs - 1ULL] == 0ULL) {
      return 0ULL;
    }
    u64 lp = c0_mheap_malloc(&rt->mh, nlimbs << 3ULL);
    if (lp == 0ULL) {
      return 0ULL;
    }
    u64 zp = c0_mheap_malloc(&rt->mh, 24ULL);
    if (zp == 0ULL) {
      c0_mheap_free(&rt->mh, lp);
      return 0ULL;
    }
    u64 *dl = (u64 *)lp;
    u64 *sl = sm->mp_d;
    u64 i = 0ULL;
    while (i < nlimbs) {
      dl[i] = sl[i];
      i = i + 1ULL;
    }
    *(u64 *)zp = 1ULL | (24ULL << 32ULL) | (((u64)LK_TAG_MPZ) << 56ULL);
    LkMpz *zm = (LkMpz *)zp;
    zm->mp_alloc = abs_ms;
    zm->mp_size = ms;
    zm->mp_d = dl;
    rt->live_objs = rt->live_objs + 1ULL;
    rt->live_mpz_limbs = rt->live_mpz_limbs + 1ULL;
    return zp;
  }
  return 0ULL;
}

/* Concrete leanchecker ingress copier (P0-1):
 * - Shares tagged scalars & persistent (m_rc == 0) objects ZERO-COPY (never touches m_rc).
 * - Deep-copies any non-persistent (ST or MT) foreign ctor/array/sarray/string/mpz DAG into
 *   C0MultiHeap (m_rc = 1, exact m_cs_sz) using an iterative worklist + LkHashMap DAG memo table.
 * - Fails closed (returns 0ULL, zero leaks) on OOM or unsupported foreign tags. */
u64 lk_up_import_obj(LkRuntime *rt, u64 foreign_o) {
  if (foreign_o == 0ULL || (foreign_o & LK_SCALAR_MASK) != 0ULL) {
    return foreign_o;
  }
  if (lk_is_persistent(foreign_o) != 0u) {
    return foreign_o;
  }
  u64 root_local = lk_up_import_alloc_shell(rt, foreign_o);
  if (root_local == 0ULL) {
    return 0ULL;
  }
  if (lk_up_node_has_children(root_local) == 0u) {
    return root_local;
  }
  u64 mraw = c0_mheap_malloc(&rt->mh, 32ULL);
  if (mraw == 0ULL) {
    (void)lk_dec(rt, root_local);
    return 0ULL;
  }
  LkHashMap *memo = (LkHashMap *)mraw;
  lk_hmap_init(memo);
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    c0_mheap_free(&rt->mh, mraw);
    (void)lk_dec(rt, root_local);
    return 0ULL;
  }
  u64 *stk = (u64 *)sraw;
  if (lk_hmap_insert(&rt->mh, memo, foreign_o, root_local) == 0ULL) {
    lk_hmap_destroy(&rt->mh, memo);
    c0_mheap_free(&rt->mh, mraw);
    c0_mheap_free(&rt->mh, sraw);
    (void)lk_dec(rt, root_local);
    return 0ULL;
  }
  stk[0ULL] = foreign_o;
  stk[1ULL] = root_local;
  u64 top = 1ULL;
  u32 err = 0u;
  while (top > 0ULL && err == 0u) {
    top = top - 1ULL;
    u64 fcur = stk[top << 1ULL];
    u64 lcur = stk[(top << 1ULL) + 1ULL];
    u32 is_arr = (lk_obj_tag(fcur) == LK_TAG_ARRAY) ? 1u : 0u;
    u64 nch = (is_arr != 0u) ? lk_array_size(fcur) : (u64)lk_ctor_num_objs(fcur);
    u64 i = 0ULL;
    while (i < nch) {
      u64 fc = (is_arr != 0u) ? lk_array_get(fcur, i) : lk_ctor_get(fcur, (u32)i);
      if (fc == 0ULL) {
        err = 1u;
        break;
      }
      u64 lc = 0ULL;
      u32 is_new = 0u;
      if ((fc & LK_SCALAR_MASK) != 0ULL || lk_is_persistent(fc) != 0u) {
        lc = fc;
      } else {
        lc = lk_hmap_get_or(memo, fc, 0ULL);
        if (lc != 0ULL) {
          lk_inc(lc);
        } else {
          lc = lk_up_import_alloc_shell(rt, fc);
          if (lc == 0ULL) {
            err = 1u;
            break;
          }
          if (lk_hmap_insert(&rt->mh, memo, fc, lc) == 0ULL) {
            (void)lk_dec(rt, lc);
            err = 1u;
            break;
          }
          is_new = 1u;
        }
      }
      if (is_arr != 0u) {
        lk_array_set(lcur, i, lc);
      } else {
        lk_ctor_set(lcur, (u32)i, lc);
      }
      if (is_new != 0u && lk_up_node_has_children(lc) != 0u) {
        if (top == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            err = 1u;
            break;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 4ULL);
          if (np == 0ULL) {
            err = 1u;
            break;
          }
          stk = (u64 *)np;
          cap = ncap;
        }
        stk[top << 1ULL] = fc;
        stk[(top << 1ULL) + 1ULL] = lc;
        top = top + 1ULL;
      }
      i = i + 1ULL;
    }
  }
  lk_hmap_destroy(&rt->mh, memo);
  c0_mheap_free(&rt->mh, mraw);
  c0_mheap_free(&rt->mh, (u64)stk);
  if (err != 0u) {
    (void)lk_dec(rt, root_local);
    return 0ULL;
  }
  return root_local;
}

/* Raw `map₂` lookup threading `BiPool *` (used by `lk_env_find_rt` for on-demand import). */
u64 lk_up_env_find_map2_raw(BiPool *pool, u64 kenv, u64 name) {
  if (lk_up_is_ptr(kenv) == 0u || name == 0ULL) {
    return 0ULL;
  }
  u64 cmap = lk_ctor_get(kenv, LK_UP_ENV_CONSTANTS_IDX);
  if (lk_up_is_ptr(cmap) == 0u) {
    return 0ULL;
  }
  return lk_up_phashmap_find(pool, lk_ctor_get(cmap, LK_UP_CMAP_LOCAL_IDX), name);
}

/* P1-11: `LkRuntime *` + `BiPool *` threaded `Kernel.Environment` lookup:
 * - Zero `(BiPool *)0` calls on big-`Nat` `Name.num`.
 * - Growable O(d) `C0MultiHeap` path buffer when `rt != NULL`.
 * - Enforces `lk_is_persistent` on `map₂`, returning `LK_UP_FIND_NONPERSISTENT` (4ULL)
 *   for non-persistent foreign heap entries so `lk_env_find_rt` can import & cache on demand. */
u64 lk_up_env_find_rt(LkRuntime *rt, BiPool *pool, u64 kenv, u64 name) {
  if (lk_up_is_ptr(kenv) == 0u || name == 0ULL) {
    return 0ULL;
  }
  u64 cmap = lk_ctor_get(kenv, LK_UP_ENV_CONSTANTS_IDX);
  if (lk_up_is_ptr(cmap) == 0u) {
    return 0ULL;
  }
  u64 local_root = lk_ctor_get(cmap, LK_UP_CMAP_LOCAL_IDX);
  u64 loc = lk_up_phashmap_find(pool, local_root, name);
  if (loc != 0ULL) {
    if (lk_is_persistent(loc) != 0u) {
      return loc;
    }
    return LK_UP_FIND_NONPERSISTENT;
  }
  u64 iconsts = lk_ctor_get(cmap, LK_UP_CMAP_IMPORTED_IDX);
  if (lk_up_is_ptr(iconsts) == 0u) {
    return 0ULL;
  }
  u64 tree = lk_ctor_get(iconsts, LK_UP_ICONSTS_TREE_IDX);
  if (lk_up_is_ptr(tree) == 0u) {
    return 0ULL;
  }
  if (name == LK_NAME_ANON) {
    return lk_up_itree_find(pool, tree, (u64 *)0ULL, 0ULL);
  }
  if ((u64)rt != 0ULL) {
    u64 cap = 16ULL;
    u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
    if (raw != 0ULL) {
      u64 *buf = (u64 *)raw;
      u64 depth = 0ULL;
      u64 cur = name;
      u32 ok = 1u;
      while (cur != LK_NAME_ANON) {
        if (lk_up_is_ptr(cur) == 0u) {
          ok = 0u;
          break;
        }
        if (depth == cap) {
          u64 ncap = cap << 1ULL;
          if (ncap <= cap || ncap > 0x01000000ULL) {
            ok = 2u;
            break;
          }
          u64 np = c0_mheap_realloc(&rt->mh, (u64)buf, ncap << 3ULL);
          if (np == 0ULL) {
            ok = 2u;
            break;
          }
          buf = (u64 *)np;
          cap = ncap;
        }
        buf[depth] = cur;
        depth = depth + 1ULL;
        cur = lk_ctor_get(cur, 0u);
      }
      if (ok == 1u) {
        u64 found = lk_up_itree_find(pool, tree, buf, depth);
        c0_mheap_free(&rt->mh, (u64)buf);
        return found;
      }
      c0_mheap_free(&rt->mh, (u64)buf);
      if (ok == 0u) {
        return 0ULL;
      }
    }
  }
  u64 depth2 = 0ULL;
  u64 cur2 = name;
  while (cur2 != LK_NAME_ANON) {
    if (lk_up_is_ptr(cur2) == 0u) {
      return 0ULL;
    }
    depth2 = depth2 + 1ULL;
    cur2 = lk_ctor_get(cur2, 0u);
  }
  return lk_up_itree_find_noalloc(pool, tree, name, depth2);
}
"

/-- All upstream `Kernel.Environment` bridge & ingress copier C0 functions (`19` fns). -/
@[expose] def lkUpstreamEnv_fns : List Fn :=
  lkUpEnvLookup_fns ++ lkUpEnvImport_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkDeclMod` + `lkHashMap_fns` +
`lkUpstreamEnv_fns`. -/
@[expose] def lkUpstreamEnvMod : LeanQbe.T.Module :=
  { fns := lkDeclMod.fns ++ lkHashMap_fns ++ lkUpstreamEnv_fns
    externs := []
    exits := [] }

end

#guard lkUpEnvLookup_fns.length == 14
#guard lkUpEnvImport_fns.length == 5
#guard lkUpstreamEnv_fns.length == 19
#guard (lkUpstreamEnvMod.fns.map Fn.name).eraseDups.length == lkUpstreamEnvMod.fns.length
#guard lkUpstreamEnvMod.checkAcyclicTrie == true
#guard lkUpstreamEnv_fns.all (fun f => f.as.length <= 4)

public section

theorem lkUpstreamEnvMod_checkAcyclic : lkUpstreamEnvMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkUpEnvLookup_fns_wf : ∀ f ∈ lkUpEnvLookup_fns, f.Wf := by
  intro f hf
  simp only [lkUpEnvLookup_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact lk_up_is_ptr_wf
  · exact lk_up_name_hash_wf
  · exact lk_up_name_last_part_eq_wf
  · exact lk_up_phashmap_find_wf
  · exact lk_up_trie_elem_key_wf
  · exact lk_up_trie_find_child_wf
  · exact lk_up_ctrie_find_wf
  · exact lk_up_itree_find_wf
  · exact lk_up_name_ancestor_wf
  · exact lk_up_ctrie_find_noalloc_wf
  · exact lk_up_itree_find_noalloc_wf
  · exact lk_up_env_find_wf
  · exact lk_up_env_is_quot_init_wf
  · exact lk_up_env_trust_level_wf

theorem lkUpEnvImport_fns_wf : ∀ f ∈ lkUpEnvImport_fns, f.Wf := by
  intro f hf
  simp only [lkUpEnvImport_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact lk_up_node_has_children_wf
  · exact lk_up_import_alloc_shell_wf
  · exact lk_up_import_obj_wf
  · exact lk_up_env_find_map2_raw_wf
  · exact lk_up_env_find_rt_wf

theorem lkUpstreamEnv_fns_wf : ∀ f ∈ lkUpstreamEnv_fns, f.Wf := by
  intro f hf
  simp only [lkUpstreamEnv_fns, List.mem_append] at hf
  rcases hf with hl | hi
  · exact lkUpEnvLookup_fns_wf f hl
  · exact lkUpEnvImport_fns_wf f hi

end

end LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
