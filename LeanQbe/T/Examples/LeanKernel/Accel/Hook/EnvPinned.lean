/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.WP
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.HookElab
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec

/-!
# Read-Only `Environment` Lookup & `EnvPinned` Runtime Checker (`Accel/Hook/EnvPinned`)

Strictly read-only C0 (`0` `lk_inc`, `0` `lk_dec`, `0` heap mutation, `0` externs, `0` exits,
`0` stackalloc, `m_rc == 0` persistent-safe) verifier for `EnvPinned` on live Lean `4.37.0`
`Kernel.Environment` objects:
1. Iterative read-only structural equality for `Name`, `List Name`, `Level`, `List Level`, and
   all `12` `Expr` constructors using a caller-owned bounded `LkHookWorklist` (fail-closed on
   capacity or step-limit exhaustion).
2. Read-only `Kernel.Environment` lookup (`lk_ro_env_find`):
   - Searches local `PersistentHashMap` (`ConstMap.map₂`) FIRST so local shadowing/tampering is
     always detected.
   - Falls through to imported `ImportedConsts` / `ImportedTree` / `ConstTrie` (`ConstMap.map₁`),
     with strict read-only handling of `ImportedTree.lazy` (`LkHookThunk::m_value == 0` fails
     closed without ever forcing a thunk!).
3. `lk_ro_check_pin_entry` & `lk_ro_verify_env_pinned`:
   - `LK_PIN_KIND_THM_OR_STUB` (for `EvalFuelFree.fuelAcc`): accepts BOTH `ConstantInfo.thmInfo`
     (tag `2`) AND pruned `.olean.private` safe axiom-stub constant (tag `0`,
     `isUnsafe == 0`) while pinning exact `ConstantVal.{name, levelParams, type}`!
   - `LK_PIN_KIND_DEFN` / `INDUCT` / `CTOR` / `REC`: pins exact tag, safe status (`safety == 1`
     or `isUnsafe == 0`), exact `ConstantVal`, exact `.value` / rules / metadata!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Accel.Hook
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec

public section

lk_hook_c0! lkHookEnvCore "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u32 lk_ro_is_scalar(u64 o);
extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u32 lk_ro_ctor_num_objs(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_ctor_get_u8(u64 o, u32 off);
extern u64 lk_ro_ctor_get_u64(u64 o, u32 off);
extern u32 lk_ro_nat_eq(u64 a, u64 b);
extern u32 lk_ro_string_eq(u64 a, u64 b);

u64 lk_ro_name_hash(u64 n) {
  if (n == LK_H_NAME_ANON) {
    return LK_H_NAME_ANON_HASH;
  }
  if (lk_ro_is_ptr(n) == 0u) {
    return 0ULL;
  }
  return lk_ro_ctor_get_u64(n, LK_H_NAME_HASH_OFF);
}

u32 lk_ro_name_last_part_eq(u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  if (a == LK_H_NAME_ANON || b == LK_H_NAME_ANON) {
    return 0u;
  }
  if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
    return 0u;
  }
  u32 ta = lk_ro_obj_tag(a);
  u32 tb = lk_ro_obj_tag(b);
  if (ta != tb) {
    return 0u;
  }
  if (ta == LK_H_NAME_STR) {
    return lk_ro_string_eq(lk_ro_ctor_get(a, 1u), lk_ro_ctor_get(b, 1u));
  }
  if (ta == LK_H_NAME_NUM) {
    return lk_ro_nat_eq(lk_ro_ctor_get(a, 1u), lk_ro_ctor_get(b, 1u));
  }
  return 0u;
}

u32 lk_ro_name_eq(u64 a, u64 b) {
  u32 steps = 0u;
  while (steps < LK_H_MAX_NAME_DEPTH) {
    if (a == b) {
      return 1u;
    }
    if (a == LK_H_NAME_ANON || b == LK_H_NAME_ANON) {
      return 0u;
    }
    if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
      return 0u;
    }
    if (lk_ro_name_hash(a) != lk_ro_name_hash(b)) {
      return 0u;
    }
    if (lk_ro_name_last_part_eq(a, b) == 0u) {
      return 0u;
    }
    a = lk_ro_ctor_get(a, 0u);
    b = lk_ro_ctor_get(b, 0u);
    steps = steps + 1u;
  }
  return (a == b) ? 1u : 0u;
}

u32 lk_ro_list_name_eq(u64 a, u64 b) {
  u32 steps = 0u;
  while (steps < 256u) {
    if (a == b) {
      return 1u;
    }
    if (a == LK_H_LIST_NIL || b == LK_H_LIST_NIL) {
      return 0u;
    }
    if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
      return 0u;
    }
    if (lk_ro_obj_tag(a) != LK_H_LIST_CONS || lk_ro_obj_tag(b) != LK_H_LIST_CONS) {
      return 0u;
    }
    if (lk_ro_name_eq(lk_ro_ctor_get(a, 0u), lk_ro_ctor_get(b, 0u)) == 0u) {
      return 0u;
    }
    a = lk_ro_ctor_get(a, 1u);
    b = lk_ro_ctor_get(b, 1u);
    steps = steps + 1u;
  }
  return (a == b) ? 1u : 0u;
}

u64 lk_ro_expr_data(u64 o) {
  u64 n = (u64)lk_ro_ctor_num_objs(o);
  return *(u64 *)(o + 8ULL + (n << 3ULL));
}

u32 lk_ro_expr_is_ground(u64 o) {
  if (lk_ro_is_ptr(o) == 0u) {
    return 0u;
  }
  u32 tag = lk_ro_obj_tag(o);
  if (tag > LK_H_EXPR_PROJ) {
    return 0u;
  }
  u64 d = lk_ro_expr_data(o);
  return ((d & LK_EXPR_NON_GROUND_MASK) == 0ULL) ? 1u : 0u;
}

u32 lk_ro_level_eq_buf(u64 a, u64 b, u64 *stk, u64 cap, u64 max_steps) {
  if (a == b) {
    return 1u;
  }
  if ((u64)stk == 0ULL || cap == 0ULL) {
    return 0u;
  }
  u64 sp = 0ULL;
  u64 steps = 0ULL;
  stk[0ULL] = a;
  stk[1ULL] = b;
  sp = 1ULL;
  while (sp > 0ULL) {
    if (steps >= max_steps) {
      return 0u;
    }
    steps = steps + 1ULL;
    sp = sp - 1ULL;
    u64 x = stk[sp << 1ULL];
    u64 y = stk[(sp << 1ULL) + 1ULL];
    if (x == y) {
      continue;
    }
    if (lk_ro_is_ptr(x) == 0u || lk_ro_is_ptr(y) == 0u) {
      return 0u;
    }
    u32 tx = lk_ro_obj_tag(x);
    u32 ty = lk_ro_obj_tag(y);
    if (tx != ty) {
      return 0u;
    }
    if (tx == LK_H_LVL_ZERO) {
      continue;
    }
    if (tx == LK_H_LVL_SUCC) {
      if (sp >= cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 0u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 0u);
      sp = sp + 1ULL;
    } else if (tx == LK_H_LVL_MAX || tx == LK_H_LVL_IMAX) {
      if (sp + 2ULL > cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 0u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 0u);
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 1u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 1u);
      sp = sp + 1ULL;
    } else if (tx == LK_H_LVL_PARAM || tx == LK_H_LVL_MVAR) {
      if (lk_ro_name_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u)) == 0u) {
        return 0u;
      }
    } else {
      return 0u;
    }
  }
  return 1u;
}

u32 lk_ro_list_level_eq_buf(u64 a, u64 b, u64 *stk, u64 cap, u64 max_steps) {
  u32 steps = 0u;
  while (steps < 256u) {
    if (a == b) {
      return 1u;
    }
    if (a == LK_H_LIST_NIL || b == LK_H_LIST_NIL) {
      return 0u;
    }
    if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
      return 0u;
    }
    if (lk_ro_obj_tag(a) != LK_H_LIST_CONS || lk_ro_obj_tag(b) != LK_H_LIST_CONS) {
      return 0u;
    }
    if (lk_ro_level_eq_buf(lk_ro_ctor_get(a, 0u), lk_ro_ctor_get(b, 0u),
          stk, cap, max_steps) == 0u) {
      return 0u;
    }
    a = lk_ro_ctor_get(a, 1u);
    b = lk_ro_ctor_get(b, 1u);
    steps = steps + 1u;
  }
  return (a == b) ? 1u : 0u;
}

u32 lk_ro_lit_eq(u64 a, u64 b) {
  if (a == b) {
    return 1u;
  }
  if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
    return 0u;
  }
  u32 ta = lk_ro_obj_tag(a);
  u32 tb = lk_ro_obj_tag(b);
  if (ta != tb) {
    return 0u;
  }
  if (ta == LK_H_LIT_NAT) {
    return lk_ro_nat_eq(lk_ro_ctor_get(a, 0u), lk_ro_ctor_get(b, 0u));
  }
  if (ta == LK_H_LIT_STR) {
    return lk_ro_string_eq(lk_ro_ctor_get(a, 0u), lk_ro_ctor_get(b, 0u));
  }
  return 0u;
}

/* Leaf / level-only constructors of Expr (bvar, fvar, mvar, sort, const, lit), 0 stackalloc. */
u32 lk_ro_expr_leaf_eq(u64 x, u64 y, u32 tx, u64 *lvl_stk, u64 lvl_cap, u64 max_steps) {
  if (tx == LK_H_EXPR_BVAR) {
    return lk_ro_nat_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u));
  }
  if (tx == LK_H_EXPR_FVAR || tx == LK_H_EXPR_MVAR) {
    return lk_ro_name_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u));
  }
  if (tx == LK_H_EXPR_SORT) {
    return lk_ro_level_eq_buf(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u),
      lvl_stk, lvl_cap, max_steps);
  }
  if (tx == LK_H_EXPR_CONST) {
    if (lk_ro_name_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u)) == 0u) {
      return 0u;
    }
    return lk_ro_list_level_eq_buf(lk_ro_ctor_get(x, 1u), lk_ro_ctor_get(y, 1u),
      lvl_stk, lvl_cap, max_steps);
  }
  if (tx == LK_H_EXPR_LIT) {
    return lk_ro_lit_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u));
  }
  return 0u;
}

/* Strictly read-only structural Expr equality across all 12 constructors (0..11), 0 stackalloc. */
u32 lk_ro_expr_eq(u64 a, u64 b, LkHookWorklist *wl) {
  if (a == b) {
    return 1u;
  }
  if ((u64)wl == 0ULL || (u64)wl->pairs == 0ULL || wl->cap_pairs < 8ULL) {
    return 0u;
  }
  u64 expr_cap = wl->cap_pairs >> 1ULL;
  u64 *lvl_stk = wl->pairs + (expr_cap << 1ULL);
  u64 lvl_cap = wl->cap_pairs - expr_cap;
  u64 max_steps = wl->max_steps;
  u64 *stk = wl->pairs;
  u64 sp = 0ULL;
  u64 steps = 0ULL;
  stk[0ULL] = a;
  stk[1ULL] = b;
  sp = 1ULL;
  while (sp > 0ULL) {
    if (steps >= max_steps) {
      return 0u;
    }
    steps = steps + 1ULL;
    sp = sp - 1ULL;
    u64 x = stk[sp << 1ULL];
    u64 y = stk[(sp << 1ULL) + 1ULL];
    if (x == y) {
      continue;
    }
    if (lk_ro_is_ptr(x) == 0u || lk_ro_is_ptr(y) == 0u) {
      return 0u;
    }
    u32 tx = lk_ro_obj_tag(x);
    u32 ty = lk_ro_obj_tag(y);
    if (tx != ty || tx > LK_H_EXPR_PROJ) {
      return 0u;
    }
    if (lk_ro_expr_data(x) != lk_ro_expr_data(y)) {
      return 0u;
    }
    if (tx <= LK_H_EXPR_CONST || tx == LK_H_EXPR_LIT) {
      if (lk_ro_expr_leaf_eq(x, y, tx, lvl_stk, lvl_cap, max_steps) == 0u) {
        return 0u;
      }
      continue;
    }
    if (tx == LK_H_EXPR_APP) {
      if (sp + 2ULL > expr_cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 0u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 0u);
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 1u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 1u);
      sp = sp + 1ULL;
      continue;
    }
    if (tx == LK_H_EXPR_LAM || tx == LK_H_EXPR_FORALLE) {
      if (lk_ro_ctor_get_u8(x, 32u) != lk_ro_ctor_get_u8(y, 32u)) {
        return 0u;
      }
      if (lk_ro_name_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u)) == 0u) {
        return 0u;
      }
      if (sp + 2ULL > expr_cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 1u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 1u);
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 2u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 2u);
      sp = sp + 1ULL;
      continue;
    }
    if (tx == LK_H_EXPR_LETE) {
      if (lk_ro_ctor_get_u8(x, 40u) != lk_ro_ctor_get_u8(y, 40u)) {
        return 0u;
      }
      if (lk_ro_name_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u)) == 0u) {
        return 0u;
      }
      if (sp + 3ULL > expr_cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 1u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 1u);
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 2u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 2u);
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 3u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 3u);
      sp = sp + 1ULL;
      continue;
    }
    if (tx == LK_H_EXPR_MDATA) {
      if (sp + 1ULL > expr_cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 1u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 1u);
      sp = sp + 1ULL;
      continue;
    }
    if (tx == LK_H_EXPR_PROJ) {
      if (lk_ro_name_eq(lk_ro_ctor_get(x, 0u), lk_ro_ctor_get(y, 0u)) == 0u) {
        return 0u;
      }
      if (lk_ro_nat_eq(lk_ro_ctor_get(x, 1u), lk_ro_ctor_get(y, 1u)) == 0u) {
        return 0u;
      }
      if (sp + 1ULL > expr_cap) {
        return 0u;
      }
      stk[sp << 1ULL] = lk_ro_ctor_get(x, 2u);
      stk[(sp << 1ULL) + 1ULL] = lk_ro_ctor_get(y, 2u);
      sp = sp + 1ULL;
      continue;
    }
    return 0u;
  }
  return 1u;
}
"

lk_hook_c0! lkHookEnvLookup "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u32 lk_ro_is_scalar(u64 o);
extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_ctor_get_u8(u64 o, u32 off);
extern u32 lk_ro_nat_eq(u64 a, u64 b);
extern u64 lk_ro_name_hash(u64 n);
extern u32 lk_ro_name_last_part_eq(u64 a, u64 b);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_list_name_eq(u64 a, u64 b);
extern u32 lk_ro_expr_eq(u64 a, u64 b, LkHookWorklist *wl);

/* Exact read-only Lean 4.37.0 PersistentHashMap.findAux (unboxed Node root). */
u64 lk_ro_phashmap_find(u64 node, u64 key, u64 h) {
  u32 depth = 0u;
  while (depth < LK_H_PHM_MAX_DEPTH) {
    if (lk_ro_is_ptr(node) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_ro_obj_tag(node);
    if (tag == LK_H_PHM_NODE_ENTRIES) {
      u64 arr_o = lk_ro_ctor_get(node, 0u);
      if (lk_ro_is_ptr(arr_o) == 0u || lk_ro_obj_tag(arr_o) != LK_H_TAG_ARRAY) {
        return 0ULL;
      }
      LkHookArray *arr = (LkHookArray *)arr_o;
      u64 j = h & LK_H_PHM_MASK;
      if (j >= arr->m_size) {
        return 0ULL;
      }
      u64 entry = arr->m_data[j];
      if (lk_ro_is_scalar(entry) != 0u) {
        return 0ULL;
      }
      if (entry == 0ULL) {
        return 0ULL;
      }
      u32 etag = lk_ro_obj_tag(entry);
      if (etag == LK_H_PHM_ENTRY_VAL) {
        if (lk_ro_name_eq(lk_ro_ctor_get(entry, 0u), key) != 0u) {
          return lk_ro_ctor_get(entry, 1u);
        }
        return 0ULL;
      }
      if (etag == LK_H_PHM_ENTRY_REF) {
        node = lk_ro_ctor_get(entry, 0u);
        h = h >> LK_H_PHM_SHIFT;
        depth = depth + 1u;
      } else {
        return 0ULL;
      }
    } else if (tag == LK_H_PHM_NODE_COLLISION) {
      u64 ks_o = lk_ro_ctor_get(node, 0u);
      u64 vs_o = lk_ro_ctor_get(node, 1u);
      if (lk_ro_is_ptr(ks_o) == 0u || lk_ro_is_ptr(vs_o) == 0u) {
        return 0ULL;
      }
      if (lk_ro_obj_tag(ks_o) != LK_H_TAG_ARRAY || lk_ro_obj_tag(vs_o) != LK_H_TAG_ARRAY) {
        return 0ULL;
      }
      LkHookArray *ks = (LkHookArray *)ks_o;
      LkHookArray *vs = (LkHookArray *)vs_o;
      if (ks->m_size != vs->m_size) {
        return 0ULL;
      }
      u64 i = 0ULL;
      while (i < ks->m_size) {
        if (lk_ro_name_eq(ks->m_data[i], key) != 0u) {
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

u64 lk_ro_trie_elem_key(u64 elem, u32 is_itree) {
  if (lk_ro_is_ptr(elem) == 0u) {
    return 0ULL;
  }
  if (is_itree != 0u && lk_ro_obj_tag(elem) == LK_H_ITREE_MOD) {
    u64 tr = lk_ro_ctor_get(elem, 1u);
    if (lk_ro_is_ptr(tr) == 0u) {
      return 0ULL;
    }
    return lk_ro_ctor_get(tr, 0u);
  }
  return lk_ro_ctor_get(elem, 0u);
}

/* Exact binary search + hash-run scan matching Lean 4.37.0 ConstTrie.findChildIdx?. */
u64 lk_ro_trie_find_child(u64 arr_o, u64 target, u32 is_itree) {
  if (lk_ro_is_ptr(arr_o) == 0u || lk_ro_obj_tag(arr_o) != LK_H_TAG_ARRAY) {
    return 0ULL;
  }
  LkHookArray *arr = (LkHookArray *)arr_o;
  u64 sz = arr->m_size;
  if (sz == 0ULL) {
    return 0ULL;
  }
  u64 h = lk_ro_name_hash(target);
  u64 lo = 0ULL;
  u64 hi = sz;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 ck = lk_ro_trie_elem_key(arr->m_data[mid], is_itree);
    if (lk_ro_name_hash(ck) < h) {
      lo = mid + 1ULL;
    } else {
      hi = mid;
    }
  }
  u64 j = lo;
  while (j < sz) {
    u64 elem = arr->m_data[j];
    u64 ck = lk_ro_trie_elem_key(elem, is_itree);
    if (lk_ro_name_hash(ck) != h) {
      return 0ULL;
    }
    if (lk_ro_name_last_part_eq(ck, target) != 0u) {
      return elem;
    }
    j = j + 1ULL;
  }
  return 0ULL;
}

u64 lk_ro_ctrie_find(u64 tr, u64 *path, u64 idx) {
  while (1u) {
    if (lk_ro_is_ptr(tr) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_ro_obj_tag(tr);
    if (tag == LK_H_CTRIE_LEAF) {
      if (idx == 0ULL) {
        return lk_ro_ctor_get(tr, 1u);
      }
      return 0ULL;
    }
    if (tag == LK_H_CTRIE_INNER) {
      if (idx == 0ULL) {
        return 0ULL;
      }
      u64 next_tr = lk_ro_trie_find_child(lk_ro_ctor_get(tr, 1u), path[idx - 1ULL], 0u);
      if (next_tr == 0ULL) {
        return 0ULL;
      }
      tr = next_tr;
      idx = idx - 1ULL;
    } else if (tag == LK_H_CTRIE_NODE) {
      if (idx == 0ULL) {
        return lk_ro_ctor_get(tr, 1u);
      }
      u64 next_tr = lk_ro_trie_find_child(lk_ro_ctor_get(tr, 2u), path[idx - 1ULL], 0u);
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

/* Strictly read-only ImportedTree.findValAux: NEVER forces LkHookThunk (fails closed if 0). */
u64 lk_ro_itree_find(u64 tree, u64 *path, u64 idx) {
  while (1u) {
    if (lk_ro_is_ptr(tree) == 0u) {
      return 0ULL;
    }
    u32 tag = lk_ro_obj_tag(tree);
    if (tag == LK_H_ITREE_MOD) {
      return lk_ro_ctrie_find(lk_ro_ctor_get(tree, 1u), path, idx);
    }
    if (tag == LK_H_ITREE_MERGED || tag == LK_H_ITREE_LAZY) {
      if (idx == 0ULL) {
        u64 opt = lk_ro_ctor_get(tree, 1u);
        if (lk_ro_is_ptr(opt) == 0u || lk_ro_obj_tag(opt) != LK_H_OPT_SOME) {
          return 0ULL;
        }
        u64 pair = lk_ro_ctor_get(opt, 0u);
        if (lk_ro_is_ptr(pair) == 0u) {
          return 0ULL;
        }
        return lk_ro_ctor_get(pair, 0u);
      }
      u64 cs = lk_ro_ctor_get(tree, 2u);
      if (tag == LK_H_ITREE_LAZY) {
        if (lk_ro_is_ptr(cs) == 0u || lk_ro_obj_tag(cs) != LK_H_TAG_THUNK) {
          return 0ULL;
        }
        LkHookThunk *th = (LkHookThunk *)cs;
        u64 forced = th->m_value;
        if (forced == 0ULL) {
          return 0ULL;
        }
        cs = forced;
      }
      u64 next_t = lk_ro_trie_find_child(cs, path[idx - 1ULL], 1u);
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

/* Strictly read-only Kernel.Environment constant lookup: checks local map2 BEFORE imported map1. */
u64 lk_ro_env_find(u64 env, u64 name, u64 *path_buf, u64 path_cap) {
  if (lk_ro_is_ptr(env) == 0u) {
    return 0ULL;
  }
  u64 cmap = lk_ro_ctor_get(env, LK_H_ENV_CONSTANTS_IDX);
  if (lk_ro_is_ptr(cmap) == 0u) {
    return 0ULL;
  }
  u64 local_root = lk_ro_ctor_get(cmap, LK_H_CMAP_LOCAL_IDX);
  u64 h = lk_ro_name_hash(name);
  u64 loc = lk_ro_phashmap_find(local_root, name, h);
  if (loc != 0ULL) {
    return loc;
  }
  u64 iconsts = lk_ro_ctor_get(cmap, LK_H_CMAP_IMPORTED_IDX);
  if (lk_ro_is_ptr(iconsts) == 0u) {
    return 0ULL;
  }
  u64 tree = lk_ro_ctor_get(iconsts, 1u);
  if (lk_ro_is_ptr(tree) == 0u || (u64)path_buf == 0ULL) {
    return 0ULL;
  }
  u64 depth = 0ULL;
  u64 cur = name;
  while (cur != LK_H_NAME_ANON) {
    if (lk_ro_is_ptr(cur) == 0u || depth >= path_cap || depth >= (u64)LK_H_MAX_NAME_DEPTH) {
      return 0ULL;
    }
    path_buf[depth] = cur;
    depth = depth + 1ULL;
    cur = lk_ro_ctor_get(cur, 0u);
  }
  return lk_ro_itree_find(tree, path_buf, depth);
}
"

lk_hook_c0! lkHookEnvVerify "
#include \"c0_growable_alloc.h\"
#include \"lk_accel_hook.h\"

extern u32 lk_ro_is_ptr(u64 o);
extern u32 lk_ro_obj_tag(u64 o);
extern u64 lk_ro_ctor_get(u64 o, u32 i);
extern u32 lk_ro_ctor_get_u8(u64 o, u32 off);
extern u32 lk_ro_nat_eq(u64 a, u64 b);
extern u32 lk_ro_name_eq(u64 a, u64 b);
extern u32 lk_ro_list_name_eq(u64 a, u64 b);
extern u32 lk_ro_expr_eq(u64 a, u64 b, LkHookWorklist *wl);
extern u64 lk_ro_env_find(u64 env, u64 name, u64 *path_buf, u64 path_cap);

u32 lk_ro_check_cval(u64 got_cv, u64 exp_cv, LkHookWorklist *wl) {
  if (got_cv == exp_cv) {
    return 1u;
  }
  if (lk_ro_is_ptr(got_cv) == 0u || lk_ro_is_ptr(exp_cv) == 0u) {
    return 0u;
  }
  if (lk_ro_name_eq(lk_ro_ctor_get(got_cv, 0u), lk_ro_ctor_get(exp_cv, 0u)) == 0u) {
    return 0u;
  }
  if (lk_ro_list_name_eq(lk_ro_ctor_get(got_cv, 1u), lk_ro_ctor_get(exp_cv, 1u)) == 0u) {
    return 0u;
  }
  return lk_ro_expr_eq(lk_ro_ctor_get(got_cv, 2u), lk_ro_ctor_get(exp_cv, 2u), wl);
}

u32 lk_ro_check_rec_rules(u64 a, u64 b, LkHookWorklist *wl) {
  u32 steps = 0u;
  while (steps < 256u) {
    if (a == b) {
      return 1u;
    }
    if (a == LK_H_LIST_NIL || b == LK_H_LIST_NIL) {
      return 0u;
    }
    if (lk_ro_is_ptr(a) == 0u || lk_ro_is_ptr(b) == 0u) {
      return 0u;
    }
    if (lk_ro_obj_tag(a) != LK_H_LIST_CONS || lk_ro_obj_tag(b) != LK_H_LIST_CONS) {
      return 0u;
    }
    u64 ra = lk_ro_ctor_get(a, 0u);
    u64 rb = lk_ro_ctor_get(b, 0u);
    if (lk_ro_is_ptr(ra) == 0u || lk_ro_is_ptr(rb) == 0u) {
      return 0u;
    }
    if (lk_ro_name_eq(lk_ro_ctor_get(ra, 0u), lk_ro_ctor_get(rb, 0u)) == 0u) {
      return 0u;
    }
    if (lk_ro_nat_eq(lk_ro_ctor_get(ra, 1u), lk_ro_ctor_get(rb, 1u)) == 0u) {
      return 0u;
    }
    if (lk_ro_expr_eq(lk_ro_ctor_get(ra, 2u), lk_ro_ctor_get(rb, 2u), wl) == 0u) {
      return 0u;
    }
    a = lk_ro_ctor_get(a, 1u);
    b = lk_ro_ctor_get(b, 1u);
    steps = steps + 1u;
  }
  return (a == b) ? 1u : 0u;
}

/* Verify one ConstantInfo pin entry:
 * - LK_PIN_KIND_THM_OR_STUB (fuelAcc): accepts thmInfo (tag 2) OR pruned safe ax-stub (tag 0)
 *   (tag 0, isUnsafe == 0), pinning exact ConstantVal.{name, levelParams, type}.
 * - DEFN / INDUCT / CTOR / REC: pins exact tag, safe status, ConstantVal, value/rules/metadata. */
u32 lk_ro_check_pin_entry(u64 got_ci, u64 exp_ci, u32 pin_kind, LkHookWorklist *wl) {
  if (lk_ro_is_ptr(got_ci) == 0u || lk_ro_is_ptr(exp_ci) == 0u) {
    return 0u;
  }
  u32 gt = lk_ro_obj_tag(got_ci);
  u32 et = lk_ro_obj_tag(exp_ci);
  u64 gv = lk_ro_ctor_get(got_ci, 0u);
  u64 ev = lk_ro_ctor_get(exp_ci, 0u);
  if (lk_ro_is_ptr(gv) == 0u || lk_ro_is_ptr(ev) == 0u) {
    return 0u;
  }
  if (pin_kind == LK_PIN_KIND_THM_OR_STUB) {
    u32 g_ok = (gt == LK_CINFO_THM) ? 1u :
      ((gt == LK_CINFO_AXIOM && lk_ro_ctor_get_u8(gv, LK_AXIOM_IS_UNSAFE_OFF) == 0u) ? 1u : 0u);
    u32 e_ok = (et == LK_CINFO_THM) ? 1u :
      ((et == LK_CINFO_AXIOM && lk_ro_ctor_get_u8(ev, LK_AXIOM_IS_UNSAFE_OFF) == 0u) ? 1u : 0u);
    if (g_ok == 0u || e_ok == 0u) {
      return 0u;
    }
    return lk_ro_check_cval(lk_ro_ctor_get(gv, 0u), lk_ro_ctor_get(ev, 0u), wl);
  }
  if (gt != et) {
    return 0u;
  }
  if (pin_kind == LK_PIN_KIND_DEFN) {
    if (gt != LK_CINFO_DEFN) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_DEFN_SAFETY_OFF) != LK_DEF_SAFETY_SAFE) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(ev, LK_DEFN_SAFETY_OFF) != LK_DEF_SAFETY_SAFE) {
      return 0u;
    }
    if (lk_ro_check_cval(lk_ro_ctor_get(gv, 0u), lk_ro_ctor_get(ev, 0u), wl) == 0u) {
      return 0u;
    }
    if (lk_ro_expr_eq(lk_ro_ctor_get(gv, 1u), lk_ro_ctor_get(ev, 1u), wl) == 0u) {
      return 0u;
    }
    u64 gh = lk_ro_ctor_get(gv, 2u);
    u64 eh = lk_ro_ctor_get(ev, 2u);
    if (gh != eh) {
      if (lk_ro_is_ptr(gh) == 0u || lk_ro_is_ptr(eh) == 0u) {
        return 0u;
      }
      if (lk_ro_obj_tag(gh) != LK_H_RHINTS_REGULAR ||
          lk_ro_obj_tag(eh) != LK_H_RHINTS_REGULAR) {
        return 0u;
      }
      if (lk_ro_ctor_get_u8(gh, 0u) != lk_ro_ctor_get_u8(eh, 0u) ||
          lk_ro_ctor_get_u8(gh, 1u) != lk_ro_ctor_get_u8(eh, 1u) ||
          lk_ro_ctor_get_u8(gh, 2u) != lk_ro_ctor_get_u8(eh, 2u) ||
          lk_ro_ctor_get_u8(gh, 3u) != lk_ro_ctor_get_u8(eh, 3u)) {
        return 0u;
      }
    }
    return lk_ro_list_name_eq(lk_ro_ctor_get(gv, 3u), lk_ro_ctor_get(ev, 3u));
  }
  if (pin_kind == LK_PIN_KIND_INDUCT) {
    if (gt != LK_CINFO_INDUCT) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_IS_UNSAFE_OFF) != 0u ||
        lk_ro_ctor_get_u8(ev, LK_INDUCT_IS_UNSAFE_OFF) != 0u) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_IS_REC_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_IS_REC_OFF)) {
      return 0u;
    }
#if LK_LEAN_ABI_4_38
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_IS_IMPRED_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_IS_IMPRED_OFF)) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_IS_K_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_IS_K_OFF)) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_HAS_PROJS_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_HAS_PROJS_OFF)) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_HAS_ETA_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_HAS_ETA_OFF)) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_HAS_LARGE_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_HAS_LARGE_OFF)) {
      return 0u;
    }
#else
    if (lk_ro_ctor_get_u8(gv, LK_INDUCT_IS_REFL_OFF) !=
        lk_ro_ctor_get_u8(ev, LK_INDUCT_IS_REFL_OFF)) {
      return 0u;
    }
#endif
    if (lk_ro_check_cval(lk_ro_ctor_get(gv, 0u), lk_ro_ctor_get(ev, 0u), wl) == 0u) {
      return 0u;
    }
    if (lk_ro_nat_eq(lk_ro_ctor_get(gv, 1u), lk_ro_ctor_get(ev, 1u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 2u), lk_ro_ctor_get(ev, 2u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 5u), lk_ro_ctor_get(ev, 5u)) == 0u) {
      return 0u;
    }
    if (lk_ro_list_name_eq(lk_ro_ctor_get(gv, 3u), lk_ro_ctor_get(ev, 3u)) == 0u) {
      return 0u;
    }
    return lk_ro_list_name_eq(lk_ro_ctor_get(gv, 4u), lk_ro_ctor_get(ev, 4u));
  }
  if (pin_kind == LK_PIN_KIND_CTOR) {
    if (gt != LK_CINFO_CTOR) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_CTOR_IS_UNSAFE_OFF) != 0u ||
        lk_ro_ctor_get_u8(ev, LK_CTOR_IS_UNSAFE_OFF) != 0u) {
      return 0u;
    }
    if (lk_ro_check_cval(lk_ro_ctor_get(gv, 0u), lk_ro_ctor_get(ev, 0u), wl) == 0u) {
      return 0u;
    }
    if (lk_ro_name_eq(lk_ro_ctor_get(gv, 1u), lk_ro_ctor_get(ev, 1u)) == 0u) {
      return 0u;
    }
    if (lk_ro_nat_eq(lk_ro_ctor_get(gv, 2u), lk_ro_ctor_get(ev, 2u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 3u), lk_ro_ctor_get(ev, 3u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 4u), lk_ro_ctor_get(ev, 4u)) == 0u) {
      return 0u;
    }
    return 1u;
  }
  if (pin_kind == LK_PIN_KIND_REC) {
    if (gt != LK_CINFO_REC) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_REC_IS_UNSAFE_OFF) != 0u ||
        lk_ro_ctor_get_u8(ev, LK_REC_IS_UNSAFE_OFF) != 0u) {
      return 0u;
    }
    if (lk_ro_ctor_get_u8(gv, LK_REC_K_OFF) != lk_ro_ctor_get_u8(ev, LK_REC_K_OFF)) {
      return 0u;
    }
    if (lk_ro_check_cval(lk_ro_ctor_get(gv, 0u), lk_ro_ctor_get(ev, 0u), wl) == 0u) {
      return 0u;
    }
    if (lk_ro_list_name_eq(lk_ro_ctor_get(gv, 1u), lk_ro_ctor_get(ev, 1u)) == 0u) {
      return 0u;
    }
    if (lk_ro_nat_eq(lk_ro_ctor_get(gv, 2u), lk_ro_ctor_get(ev, 2u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 3u), lk_ro_ctor_get(ev, 3u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 4u), lk_ro_ctor_get(ev, 4u)) == 0u ||
        lk_ro_nat_eq(lk_ro_ctor_get(gv, 5u), lk_ro_ctor_get(ev, 5u)) == 0u) {
      return 0u;
    }
    return lk_ro_check_rec_rules(lk_ro_ctor_get(gv, 6u), lk_ro_ctor_get(ev, 6u), wl);
  }
  if (pin_kind == LK_PIN_KIND_QUOT) {
    if (gt != LK_CINFO_QUOT) {
      return 0u;
    }
    u32 gqk = lk_ro_ctor_get_u8(gv, LK_QUOTVAL_KIND_OFF);
    u32 eqk = lk_ro_ctor_get_u8(ev, LK_QUOTVAL_KIND_OFF);
    if (gqk != eqk) {
      return 0u;
    }
    if (gqk > 3u) {
      return 0u;
    }
    return lk_ro_check_cval(lk_ro_ctor_get(gv, 0u), lk_ro_ctor_get(ev, 0u), wl);
  }
  return 0u;
}

u32 lk_ro_verify_env_pinned(u64 env, LkPinEntry *pins, u64 num_pins, LkHookWorklist *wl) {
  if (lk_ro_is_ptr(env) == 0u || (u64)wl == 0ULL || (u64)wl->pairs == 0ULL) {
    return 0u;
  }
  if (wl->cap_pairs < 64ULL) {
    return 0u;
  }
  if (num_pins == 0ULL) {
    return 0u;
  }
  if ((u64)pins == 0ULL) {
    return 0u;
  }
  u64 i = 0ULL;
  while (i < num_pins) {
    u64 got_ci = lk_ro_env_find(env, pins[i].name_obj, wl->pairs, 64ULL);
    if (got_ci == 0ULL) {
      return 0u;
    }
    if (lk_ro_check_pin_entry(got_ci, pins[i].expected_cinfo, pins[i].pin_kind, wl) == 0u) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}
"

@[expose] def lkHookEnvFind_fns : List Fn :=
  lkHookEnvLookup_fns ++ lkHookEnvVerify_fns

@[expose] def lkHookEnv_fns : List Fn :=
  lkHookEnvCore_fns ++ lkHookEnvFind_fns

@[expose] def lkHookEnvMod : LeanQbe.T.Module :=
  { fns := lkHookCodecMod.fns ++ lkHookEnv_fns, externs := [], exits := [] }

end

#guard lkHookEnvCore_fns.length == 11
#guard lkHookEnvFind_fns.length == 10
#guard lkHookEnvMod.checkAcyclic == true
#guard lkHookEnv_fns.all (fun f => f.as.length <= 6)

public section

theorem lkHookEnvMod_checkAcyclic : lkHookEnvMod.checkAcyclic = true := by t_kernel_rfl

theorem lkHookEnv_fns_wf : ∀ f ∈ lkHookEnv_fns, f.Wf := by
  intro f hf
  simp only [lkHookEnv_fns, lkHookEnvCore_fns, lkHookEnvFind_fns, lkHookEnvLookup_fns,
    lkHookEnvVerify_fns, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_ro_name_hash_wf
  · exact lk_ro_name_last_part_eq_wf
  · exact lk_ro_name_eq_wf
  · exact lk_ro_list_name_eq_wf
  · exact lk_ro_expr_data_wf
  · exact lk_ro_expr_is_ground_wf
  · exact lk_ro_level_eq_buf_wf
  · exact lk_ro_list_level_eq_buf_wf
  · exact lk_ro_lit_eq_wf
  · exact lk_ro_expr_leaf_eq_wf
  · exact lk_ro_expr_eq_wf
  · exact lk_ro_phashmap_find_wf
  · exact lk_ro_trie_elem_key_wf
  · exact lk_ro_trie_find_child_wf
  · exact lk_ro_ctrie_find_wf
  · exact lk_ro_itree_find_wf
  · exact lk_ro_env_find_wf
  · exact lk_ro_check_cval_wf
  · exact lk_ro_check_rec_rules_wf
  · exact lk_ro_check_pin_entry_wf
  · exact lk_ro_verify_env_pinned_wf

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
