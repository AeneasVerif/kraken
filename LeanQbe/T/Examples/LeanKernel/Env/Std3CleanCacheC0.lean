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
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatInterp
import LeanQbe.T.Scc
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Scc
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
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Native.Std3Guard

/-!
# Self-Contained Incremental `std3Clean` & `EnvPinned` C0 Caching (`Env/Std3CleanCacheC0`)

Cleanly factored, one-shot revertible (`0` ISA imports, `0` `Accel/` imports, `0` `lk_up_*`
calls, `0` `stackalloc`, `<= 6` args, `0` externs, `0` exits, strictly acyclic Layer 1 module)
realizing `Spec/Std3CleanCache.lean`:
1. Zero-overhead flag/bit operations (`lk_env_clean_valid`, `lk_env_invalidate_clean`,
   `lk_env_pins_cache_hit`, `lk_env_pins_cache_set`, `lk_env_find_entry_state`,
   `lk_env_is_entry_clean`, `lk_env_find_clean_cinfo`, `lk_env_set_entry_clean`,
   `lk_env_mark_quot_clean4`) operating strictly on `LkEnv` (`64` B) & `LkEnvEntry` (`32` B).
2. Read-only canonical `<= std3` axiom & safe-declaration verifier matching
   `Spec/Std3CleanCache.lkConstInfoIsSafeDeclBool`.
3. O(|DAG|) incremental `add_decl` maintenance (`lk_env_update_clean_single`,
   `lk_env_update_clean_induct_block`, `lk_env_update_clean_quot_block`), `~200 ns` top-level
   `const`-proof fast path (`lk_env_const_proof_fastpath`), and Mode 3B zero-trust linear
   `.olean` hint verifier (`lk_verify_module_clean_hints`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0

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
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment

-- Architecture & Accel isolation guard: 0 ISA / 0 Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.Std3CleanCacheC0 leaked forbidden imports: {bad.toList}"

public section

c0_header! "lk_std3_clean.h" "
#ifndef LK_STD3_CLEAN_H
#define LK_STD3_CLEAN_H

#include \"lk_env.h\"

#define LK_HINT_BLK_SINGLE  0u
#define LK_HINT_BLK_INDUCT  1u
#define LK_HINT_BLK_QUOT    2u

typedef struct {
  u64 *names;
  u64  len;
} LkCleanBlock;

typedef struct {
  u32  kind;
  u32  hint;
  u64 *names;
  u64  num_names;
  u64  body_obj;
} LkHintBlock;

_Static_assert(sizeof(LkCleanBlock) == 16, \"LkCleanBlock size\");
_Static_assert(offsetof(LkCleanBlock, names) == 0, \"LkCleanBlock.names\");
_Static_assert(offsetof(LkCleanBlock, len) == 8, \"LkCleanBlock.len\");

_Static_assert(sizeof(LkHintBlock) == 32, \"LkHintBlock size\");
_Static_assert(offsetof(LkHintBlock, kind) == 0, \"LkHintBlock.kind\");
_Static_assert(offsetof(LkHintBlock, hint) == 4, \"LkHintBlock.hint\");
_Static_assert(offsetof(LkHintBlock, names) == 8, \"LkHintBlock.names\");
_Static_assert(offsetof(LkHintBlock, num_names) == 16, \"LkHintBlock.num_names\");
_Static_assert(offsetof(LkHintBlock, body_obj) == 24, \"LkHintBlock.body_obj\");

#endif
"

/-! ## 1. O(1) Flag, Pin-Cache, & Per-Entry Clean-Bit Operations -/

lk_c0! lkStd3CleanFlags "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_std3_clean.h\"

extern u64 lk_name_hash(u64 n);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);

u32 lk_env_clean_valid(LkEnv *env) {
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) {
    return 0u;
  }
  return ((env->quot_init & LK_ENV_FLAG_CLEAN_VALID) != 0u) ? 1u : 0u;
}

void lk_env_invalidate_clean(LkEnv *env) {
  if ((u64)env == 0ULL) {
    return;
  }
  env->quot_init = env->quot_init & LK_ENV_FLAG_QUOT_INIT;
}

u32 lk_env_pins_cache_hit(LkEnv *env, u64 pins_ptr, u64 num_pins) {
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) {
    return 0u;
  }
  if (pins_ptr == 0ULL || num_pins == 0ULL || num_pins > 65535ULL) {
    return 0u;
  }
  u32 fl = env->quot_init;
  if ((fl & LK_ENV_FLAG_CLEAN_VALID) == 0u || (fl & LK_ENV_FLAG_PINS_VERIFIED) == 0u) {
    return 0u;
  }
  if ((u64)(fl >> LK_ENV_PINS_COUNT_SHIFT) != num_pins) {
    return 0u;
  }
  return (env->upstream_gen == pins_ptr) ? 1u : 0u;
}

void lk_env_pins_cache_set(LkEnv *env, u64 pins_ptr, u64 num_pins) {
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) {
    return;
  }
  if (pins_ptr == 0ULL || num_pins == 0ULL || num_pins > 65535ULL) {
    return;
  }
  u32 fl = env->quot_init;
  if ((fl & LK_ENV_FLAG_CLEAN_VALID) == 0u) {
    return;
  }
  env->upstream_gen = pins_ptr;
  env->quot_init = (fl & 0xFFFFu) | LK_ENV_FLAG_PINS_VERIFIED |
                   (((u32)num_pins) << LK_ENV_PINS_COUNT_SHIFT);
}

u64 lk_env_find_entry_state(BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL || env->upstream_env != 0ULL) {
    return 0ULL;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0ULL;
  }
  u64 h = lk_name_hash(name);
  u64 mask = cap - 1ULL;
  u64 idx = h & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 raw_st = es[idx].state;
    u64 st = raw_st & LK_SLOT_STATE_MASK;
    if (st == LK_SLOT_EMPTY) {
      return 0ULL;
    }
    if (st == LK_SLOT_USED && es[idx].hash == h) {
      u64 kn = es[idx].name;
      if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
        return raw_st;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

u32 lk_env_is_entry_clean(BiPool *pool, LkEnv *env, u64 name) {
  if (lk_env_clean_valid(env) == 0u) {
    return 0u;
  }
  u64 st = lk_env_find_entry_state(pool, env, name);
  return ((st & LK_ENTRY_STD3_CLEAN) != 0ULL) ? 1u : 0u;
}

u64 lk_env_find_clean_cinfo(BiPool *pool, LkEnv *env, u64 name) {
  if (lk_env_clean_valid(env) == 0u || name == 0ULL) {
    return 0ULL;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0ULL;
  }
  u64 h = lk_name_hash(name);
  u64 mask = cap - 1ULL;
  u64 idx = h & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 raw_st = es[idx].state;
    u64 st = raw_st & LK_SLOT_STATE_MASK;
    if (st == LK_SLOT_EMPTY) {
      return 0ULL;
    }
    if (st == LK_SLOT_USED && es[idx].hash == h) {
      u64 kn = es[idx].name;
      if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
        return ((raw_st & LK_ENTRY_STD3_CLEAN) != 0ULL) ? es[idx].cinfo : 0ULL;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

u32 lk_env_set_entry_clean(BiPool *pool, LkEnv *env, u64 name) {
  if (lk_env_clean_valid(env) == 0u || name == 0ULL) {
    return 0u;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0u;
  }
  u64 h = lk_name_hash(name);
  u64 mask = cap - 1ULL;
  u64 idx = h & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 raw_st = es[idx].state;
    u64 st = raw_st & LK_SLOT_STATE_MASK;
    if (st == LK_SLOT_EMPTY) {
      return 0u;
    }
    if (st == LK_SLOT_USED && es[idx].hash == h) {
      u64 kn = es[idx].name;
      if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
        es[idx].state = raw_st | LK_ENTRY_STD3_CLEAN;
        return 1u;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0u;
}

void lk_env_mark_quot_clean4(
    BiPool *pool, LkEnv *env, u64 nm_q, u64 nm_mk, u64 nm_lift, u64 nm_ind) {
  (void)lk_env_set_entry_clean(pool, env, nm_q);
  (void)lk_env_set_entry_clean(pool, env, nm_mk);
  (void)lk_env_set_entry_clean(pool, env, nm_lift);
  (void)lk_env_set_entry_clean(pool, env, nm_ind);
}
"

/-! ## 2. Canonical `<= std3` Axiom & Safe-Declaration Checker (0 Allocs, 0 `Accel/`) -/

lk_c0! lkStd3CleanAxiom "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_std3_clean.h\"

extern u32 lk_obj_tag(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern u32 lk_ctor_get_uint8(u64 o, u32 off);
extern u64 lk_string_size(u64 o);
extern u32 lk_string_byte_at(u64 o, u64 i);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);

u32 lk_sc_str_eq_packed(u64 s, u64 sz, u64 w0, u64 w1) {
  if (sz == 0ULL || sz > 16ULL || s == 0ULL || (s & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_obj_tag(s) != LK_TAG_STRING || lk_string_size(s) != sz) {
    return 0u;
  }
  u64 i = 0ULL;
  while (i < sz) {
    u64 want = (i < 8ULL) ? ((w0 >> (i << 3ULL)) & 255ULL)
                          : ((w1 >> ((i - 8ULL) << 3ULL)) & 255ULL);
    if ((u64)lk_string_byte_at(s, i) != want) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

u32 lk_sc_name_is_str1(u64 nm, u64 sz, u64 w0, u64 w1) {
  if (nm == 0ULL || (nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  if (lk_ctor_get(nm, 0u) != LK_NAME_ANON) {
    return 0u;
  }
  return lk_sc_str_eq_packed(lk_ctor_get(nm, 1u), sz, w0, w1);
}

u32 lk_sc_name_is_str2(u64 nm, u64 p_sz, u64 p_w0, u64 p_w1, u64 s_sz, u64 s_w0) {
  if (nm == 0ULL || (nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  if (lk_sc_name_is_str1(lk_ctor_get(nm, 0u), p_sz, p_w0, p_w1) == 0u) {
    return 0u;
  }
  return lk_sc_str_eq_packed(lk_ctor_get(nm, 1u), s_sz, s_w0, 0ULL);
}

u32 lk_sc_std_quot_tag(u64 nm) {
  if (nm == 0ULL || (nm & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(nm) != LK_NAME_TAG_STR) {
    return 0u;
  }
  u64 pre = lk_ctor_get(nm, 0u);
  u64 seg = lk_ctor_get(nm, 1u);
  if (pre == LK_NAME_ANON) {
    return (lk_sc_str_eq_packed(seg, 5ULL, 0x00000000746F7551ULL, 0ULL) != 0u) ? 1u : 0u;
  }
  if (lk_sc_name_is_str1(pre, 5ULL, 0x00000000746F7551ULL, 0ULL) == 0u) {
    return 0u;
  }
  if (lk_sc_str_eq_packed(seg, 3ULL, 0x0000000000006B6DULL, 0ULL) != 0u) {
    return 2u;
  }
  if (lk_sc_str_eq_packed(seg, 5ULL, 0x000000007466696CULL, 0ULL) != 0u) {
    return 3u;
  }
  if (lk_sc_str_eq_packed(seg, 4ULL, 0x0000000000646E69ULL, 0ULL) != 0u) {
    return 4u;
  }
  return 0u;
}

u32 lk_sc_lvl_is_one(u64 lv) {
  if (lv == 0ULL || (lv & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(lv) != LK_LEVEL_TAG_SUCC) {
    return 0u;
  }
  return (lk_ctor_get(lv, 0u) == LK_LEVEL_ZERO) ? 1u : 0u;
}

u32 lk_sc_lvl_is_param(BiPool *pool, u64 lv, u64 u_nm) {
  if (lv == 0ULL || (lv & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(lv) != LK_LEVEL_TAG_PARAM) {
    return 0u;
  }
  u64 pn = lk_ctor_get(lv, 0u);
  return (pn == u_nm || lk_name_eq(pool, pn, u_nm) != 0u) ? 1u : 0u;
}

u32 lk_sc_lvl_is_max_one_param(BiPool *pool, u64 lv, u64 u_nm) {
  if (lv == 0ULL || (lv & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(lv) != LK_LEVEL_TAG_MAX) {
    return 0u;
  }
  if (lk_sc_lvl_is_one(lk_ctor_get(lv, 0u)) == 0u) {
    return 0u;
  }
  return lk_sc_lvl_is_param(pool, lk_ctor_get(lv, 1u), u_nm);
}

u32 lk_sc_expr_is_bvar(u64 e, u64 idx) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(e) != LK_EXPR_BVAR) {
    return 0u;
  }
  return (lk_ctor_get(e, 0u) == ((idx << 1ULL) | 1ULL)) ? 1u : 0u;
}

u32 lk_sc_expr_is_sort_zero(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(e) != LK_EXPR_SORT) {
    return 0u;
  }
  return (lk_ctor_get(e, 0u) == LK_LEVEL_ZERO) ? 1u : 0u;
}

u32 lk_sc_expr_is_const1_lvl(BiPool *pool, u64 e, u64 sz, u64 w0, u32 lvl_kind, u64 u_nm) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(e) != LK_EXPR_CONST) {
    return 0u;
  }
  if (lk_sc_name_is_str1(lk_ctor_get(e, 0u), sz, w0, 0ULL) == 0u) {
    return 0u;
  }
  u64 ls = lk_ctor_get(e, 1u);
  if (ls == 0ULL || (ls & LK_SCALAR_MASK) != 0ULL ||
      lk_obj_tag(ls) != LK_LIST_CONS_TAG || lk_ctor_get(ls, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 lv = lk_ctor_get(ls, 0u);
  if (lvl_kind == 0u) {
    return lk_sc_lvl_is_one(lv);
  }
  if (lvl_kind == 1u) {
    return lk_sc_lvl_is_param(pool, lv, u_nm);
  }
  if (lvl_kind == 2u) {
    if (lk_sc_lvl_is_max_one_param(pool, lv, u_nm) != 0u) {
      return 1u;
    }
    return lk_sc_lvl_is_param(pool, lv, u_nm);
  }
  return 0u;
}

u32 lk_sc_expr_is_quot_mk_app(BiPool *pool, u64 e, u64 u_nm, u64 a_bvar) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(e) != LK_EXPR_APP) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(e, 1u), a_bvar) == 0u) { return 0u; }
  u64 f1 = lk_ctor_get(e, 0u);
  if (f1 == 0ULL || (f1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(f1) != LK_EXPR_APP) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(f1, 1u), 3ULL) == 0u) { return 0u; }
  u64 f2 = lk_ctor_get(f1, 0u);
  if (f2 == 0ULL || (f2 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(f2) != LK_EXPR_APP) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(f2, 1u), 4ULL) == 0u) { return 0u; }
  u64 hd = lk_ctor_get(f2, 0u);
  if (hd == 0ULL || (hd & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(hd) != LK_EXPR_CONST) { return 0u; }
  if (lk_sc_name_is_str2(lk_ctor_get(hd, 0u),
        5ULL, 0x00000000746F7551ULL, 0ULL, 3ULL, 0x0000000000006B6DULL) == 0u) {
    return 0u;
  }
  u64 ls = lk_ctor_get(hd, 1u);
  if (ls == 0ULL || (ls & LK_SCALAR_MASK) != 0ULL ||
      lk_obj_tag(ls) != LK_LIST_CONS_TAG || lk_ctor_get(ls, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  return lk_sc_lvl_is_param(pool, lk_ctor_get(ls, 0u), u_nm);
}

u32 lk_sc_check_propext_type(BiPool *pool, u64 ty) {
  if (ty == 0ULL || (ty & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ty) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_sort_zero(lk_ctor_get(ty, 1u)) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(ty, 2u);
  if (b1 == 0ULL || (b1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b1) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_sort_zero(lk_ctor_get(b1, 1u)) == 0u) { return 0u; }
  u64 b2 = lk_ctor_get(b1, 2u);
  if (b2 == 0ULL || (b2 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b2) != LK_EXPR_FORALLE) {
    return 0u;
  }
  u64 d_iff = lk_ctor_get(b2, 1u);
  if (d_iff == 0ULL || (d_iff & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(d_iff) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(d_iff, 1u), 0ULL) == 0u) { return 0u; }
  u64 iff1 = lk_ctor_get(d_iff, 0u);
  if (iff1 == 0ULL || (iff1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(iff1) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(iff1, 1u), 1ULL) == 0u) { return 0u; }
  u64 iff_c = lk_ctor_get(iff1, 0u);
  if (iff_c == 0ULL || (iff_c & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(iff_c) != LK_EXPR_CONST) {
    return 0u;
  }
  if (lk_ctor_get(iff_c, 1u) != LK_LIST_NIL ||
      lk_sc_name_is_str1(lk_ctor_get(iff_c, 0u), 4ULL, 0x0000000000666649ULL, 0ULL) == 0u) {
    return 0u;
  }
  u64 ret = lk_ctor_get(b2, 2u);
  if (ret == 0ULL || (ret & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ret) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(ret, 1u), 1ULL) == 0u) { return 0u; }
  u64 eq2 = lk_ctor_get(ret, 0u);
  if (eq2 == 0ULL || (eq2 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(eq2) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(eq2, 1u), 2ULL) == 0u) { return 0u; }
  u64 eq1 = lk_ctor_get(eq2, 0u);
  if (eq1 == 0ULL || (eq1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(eq1) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_sort_zero(lk_ctor_get(eq1, 1u)) == 0u) { return 0u; }
  return lk_sc_expr_is_const1_lvl(
      pool, lk_ctor_get(eq1, 0u), 3ULL, 0x0000000000007145ULL, 0u, 0ULL);
}

u32 lk_sc_check_choice_type(BiPool *pool, u64 ty, u64 u_nm) {
  if (ty == 0ULL || (ty & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ty) != LK_EXPR_FORALLE) {
    return 0u;
  }
  u64 s_u = lk_ctor_get(ty, 1u);
  if (s_u == 0ULL || (s_u & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(s_u) != LK_EXPR_SORT) {
    return 0u;
  }
  if (lk_sc_lvl_is_param(pool, lk_ctor_get(s_u, 0u), u_nm) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(ty, 2u);
  if (b1 == 0ULL || (b1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b1) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(b1, 2u), 1ULL) == 0u) { return 0u; }
  u64 d_ne = lk_ctor_get(b1, 1u);
  if (d_ne == 0ULL || (d_ne & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(d_ne) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(d_ne, 1u), 0ULL) == 0u) { return 0u; }
  return lk_sc_expr_is_const1_lvl(
      pool, lk_ctor_get(d_ne, 0u), 9ULL, 0x7974706D656E6F4EULL, 1u, u_nm);
}

u32 lk_sc_check_quot_sound_type(BiPool *pool, u64 ty, u64 u_nm) {
  if (ty == 0ULL || (ty & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ty) != LK_EXPR_FORALLE) {
    return 0u;
  }
  u64 s_u = lk_ctor_get(ty, 1u);
  if (s_u == 0ULL || (s_u & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(s_u) != LK_EXPR_SORT) {
    return 0u;
  }
  if (lk_sc_lvl_is_param(pool, lk_ctor_get(s_u, 0u), u_nm) == 0u) { return 0u; }
  u64 b1 = lk_ctor_get(ty, 2u);
  if (b1 == 0ULL || (b1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b1) != LK_EXPR_FORALLE) {
    return 0u;
  }
  u64 r1 = lk_ctor_get(b1, 1u);
  if (r1 == 0ULL || (r1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(r1) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(r1, 1u), 0ULL) == 0u) { return 0u; }
  u64 r2 = lk_ctor_get(r1, 2u);
  if (r2 == 0ULL || (r2 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(r2) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(r2, 1u), 1ULL) == 0u) { return 0u; }
  if (lk_sc_expr_is_sort_zero(lk_ctor_get(r2, 2u)) == 0u) { return 0u; }
  u64 b2 = lk_ctor_get(b1, 2u);
  if (b2 == 0ULL || (b2 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b2) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(b2, 1u), 1ULL) == 0u) { return 0u; }
  u64 b3 = lk_ctor_get(b2, 2u);
  if (b3 == 0ULL || (b3 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b3) != LK_EXPR_FORALLE) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(b3, 1u), 2ULL) == 0u) { return 0u; }
  u64 b4 = lk_ctor_get(b3, 2u);
  if (b4 == 0ULL || (b4 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(b4) != LK_EXPR_FORALLE) {
    return 0u;
  }
  u64 h_ty = lk_ctor_get(b4, 1u);
  if (h_ty == 0ULL || (h_ty & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(h_ty) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(h_ty, 1u), 0ULL) == 0u) { return 0u; }
  u64 h1 = lk_ctor_get(h_ty, 0u);
  if (h1 == 0ULL || (h1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(h1) != LK_EXPR_APP) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(h1, 1u), 1ULL) == 0u) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(h1, 0u), 2ULL) == 0u) { return 0u; }
  u64 ret = lk_ctor_get(b4, 2u);
  if (ret == 0ULL || (ret & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ret) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_quot_mk_app(pool, lk_ctor_get(ret, 1u), u_nm, 1ULL) == 0u) { return 0u; }
  u64 eq2 = lk_ctor_get(ret, 0u);
  if (eq2 == 0ULL || (eq2 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(eq2) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_quot_mk_app(pool, lk_ctor_get(eq2, 1u), u_nm, 2ULL) == 0u) { return 0u; }
  u64 eq1 = lk_ctor_get(eq2, 0u);
  if (eq1 == 0ULL || (eq1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(eq1) != LK_EXPR_APP) {
    return 0u;
  }
  u64 qt = lk_ctor_get(eq1, 1u);
  if (qt == 0ULL || (qt & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(qt) != LK_EXPR_APP) { return 0u; }
  if (lk_sc_expr_is_bvar(lk_ctor_get(qt, 1u), 3ULL) == 0u) { return 0u; }
  u64 qt1 = lk_ctor_get(qt, 0u);
  if (qt1 == 0ULL || (qt1 & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(qt1) != LK_EXPR_APP) {
    return 0u;
  }
  if (lk_sc_expr_is_bvar(lk_ctor_get(qt1, 1u), 4ULL) == 0u) { return 0u; }
  if (lk_sc_expr_is_const1_lvl(pool, lk_ctor_get(qt1, 0u),
        5ULL, 0x00000000746F7551ULL, 1u, u_nm) == 0u) {
    return 0u;
  }
  return lk_sc_expr_is_const1_lvl(pool, lk_ctor_get(eq1, 0u),
      3ULL, 0x0000000000007145ULL, 2u, u_nm);
}

u32 lk_sc_check_canon_std3_axiom(BiPool *pool, u64 ci) {
  if (ci == 0ULL || (ci & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ci) != LK_CINFO_AXIOM) {
    return 0u;
  }
  u64 v = lk_ctor_get(ci, 0u);
  if (v == 0ULL || (v & LK_SCALAR_MASK) != 0ULL ||
      lk_ctor_get_uint8(v, LK_AXVAL_IS_UNSAFE_OFF) != 0u) {
    return 0u;
  }
  u64 cval = lk_ctor_get(v, 0u);
  if (cval == 0ULL || (cval & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 nm = lk_ctor_get(cval, 0u);
  u64 lps = lk_ctor_get(cval, 1u);
  u64 ty = lk_ctor_get(cval, 2u);
  if (lk_sc_name_is_str1(nm, 8ULL, 0x00747865706F7270ULL, 0ULL) != 0u) {
    if (lps != LK_LIST_NIL) { return 0u; }
    return lk_sc_check_propext_type(pool, ty);
  }
  if (lps == 0ULL || (lps & LK_SCALAR_MASK) != 0ULL ||
      lk_obj_tag(lps) != LK_LIST_CONS_TAG || lk_ctor_get(lps, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 u_nm = lk_ctor_get(lps, 0u);
  if (u_nm == 0ULL || (u_nm & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_sc_name_is_str2(nm, 5ULL, 0x00000000746F7551ULL, 0ULL,
        6ULL, 0x000000646E756F73ULL) != 0u) {
    return lk_sc_check_quot_sound_type(pool, ty, u_nm);
  }
  if (lk_sc_name_is_str2(nm, 10ULL, 0x6163697373616C43ULL, 0x000000000000006CULL,
        7ULL, 0x00006563696F6863ULL) != 0u) {
    return lk_sc_check_choice_type(pool, ty, u_nm);
  }
  return 0u;
}

u32 lk_sc_cinfo_is_safe_decl(BiPool *pool, u64 nm, u64 ci) {
  if (ci == 0ULL || (ci & LK_SCALAR_MASK) != 0ULL || nm == 0ULL) {
    return 0u;
  }
  u32 tag = lk_obj_tag(ci);
  if (tag > LK_CINFO_REC) {
    return 0u;
  }
  u64 v = lk_ctor_get(ci, 0u);
  if (v == 0ULL || (v & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 cval = lk_ctor_get(v, 0u);
  if (cval == 0ULL || (cval & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 cnm = lk_ctor_get(cval, 0u);
  if (cnm != nm && lk_name_eq(pool, cnm, nm) == 0u) {
    return 0u;
  }
  u32 qtag = lk_sc_std_quot_tag(nm);
  if (tag == LK_CINFO_QUOT) {
    u32 qkind = lk_ctor_get_uint8(v, LK_QUOTVAL_KIND_OFF);
    return (qtag != 0u && qtag == qkind + 1u) ? 1u : 0u;
  }
  if (qtag != 0u) {
    return 0u;
  }
  if (tag == LK_CINFO_AXIOM) {
    return lk_sc_check_canon_std3_axiom(pool, ci);
  }
  if (tag == LK_CINFO_DEFN) {
    return (lk_ctor_get_uint8(v, LK_DEFVAL_SAFETY_OFF) == LK_SAFETY_SAFE) ? 1u : 0u;
  }
  if (tag == LK_CINFO_THM) {
    return 1u;
  }
  if (tag == LK_CINFO_OPAQUE) {
    return 0u;
  }
  if (tag == LK_CINFO_INDUCT) {
    return (lk_ctor_get_uint8(v, LK_INDVAL_IS_UNSAFE_OFF) == 0u) ? 1u : 0u;
  }
  if (tag == LK_CINFO_CTOR) {
    return (lk_ctor_get_uint8(v, LK_CTORVAL_IS_UNSAFE_OFF) == 0u) ? 1u : 0u;
  }
  if (tag == LK_CINFO_REC) {
    return (lk_ctor_get_uint8(v, LK_RECVAL_IS_UNSAFE_OFF) == 0u) ? 1u : 0u;
  }
  return 0u;
}
"

/-! ## 3. Incremental O(|DAG|) Checkers, `~200 ns` Const Fast Path, & Mode 3B Hint Verifier -/

lk_c0! lkStd3CleanCheck "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_std3_clean.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);
extern u64 c0_mheap_realloc(C0MultiHeap *mh, u64 p, u64 new_sz);
extern u32 lk_obj_tag(u64 o);
extern u64 lk_ctor_get(u64 o, u32 i);
extern void lk_inc(u64 o);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_nat_beq(BiPool *pool, u64 a, u64 b);
extern u64 lk_name_hash(u64 n);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern void lk_hmap_init(LkHashMap *m);
extern void lk_hmap_destroy(C0MultiHeap *mh, LkHashMap *m);
extern u64 lk_hmap_get_or(LkHashMap *m, u64 key, u64 dflt);
extern u64 lk_hmap_insert(C0MultiHeap *mh, LkHashMap *m, u64 key, u64 val);
extern u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
extern u64 lk_cinfo_name(u64 ci);
extern u64 lk_cinfo_lparams(u64 ci);
extern u64 lk_cinfo_type(u64 ci);
extern u32 lk_env_clean_valid(LkEnv *env);
extern u32 lk_env_is_entry_clean(BiPool *pool, LkEnv *env, u64 name);
extern u64 lk_env_find_clean_cinfo(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_env_set_entry_clean(BiPool *pool, LkEnv *env, u64 name);
extern u32 lk_sc_cinfo_is_safe_decl(BiPool *pool, u64 nm, u64 ci);

u64 lk_sc_env_find_local(BiPool *pool, LkEnv *env, u64 name) {
  if ((u64)env == 0ULL || name == 0ULL || env->upstream_env != 0ULL) {
    return 0ULL;
  }
  u64 cap = env->cap;
  LkEnvEntry *es = env->entries;
  if (cap == 0ULL || (u64)es == 0ULL) {
    return 0ULL;
  }
  u64 h = lk_name_hash(name);
  u64 mask = cap - 1ULL;
  u64 idx = h & mask;
  u64 step = 0ULL;
  while (step < cap) {
    u64 st = es[idx].state & LK_SLOT_STATE_MASK;
    if (st == LK_SLOT_EMPTY) {
      return 0ULL;
    }
    if (st == LK_SLOT_USED && es[idx].hash == h) {
      u64 kn = es[idx].name;
      if (kn == name || lk_name_eq(pool, kn, name) != 0u) {
        return es[idx].cinfo;
      }
    }
    idx = (idx + 1ULL) & mask;
    step = step + 1ULL;
  }
  return 0ULL;
}

u32 lk_sc_name_in_list(BiPool *pool, u64 lps, u64 nm) {
  u64 cur = lps;
  u32 steps = 0u;
  while (steps < 256u) {
    if (cur == LK_LIST_NIL) {
      return 0u;
    }
    if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(cur) != LK_LIST_CONS_TAG) {
      return 0u;
    }
    u64 hd = lk_ctor_get(cur, 0u);
    if (hd == nm || lk_name_eq(pool, hd, nm) != 0u) {
      return 1u;
    }
    cur = lk_ctor_get(cur, 1u);
    steps = steps + 1u;
  }
  return 0u;
}

u32 lk_sc_name_ok(BiPool *pool, LkEnv *env, LkCleanBlock *blk, u64 nm) {
  if (nm == 0ULL) {
    return 0u;
  }
  if ((u64)blk != 0ULL) {
    u64 i = 0ULL;
    while (i < blk->len) {
      u64 bn = blk->names[i];
      if (bn == nm || lk_name_eq(pool, bn, nm) != 0u) {
        return 1u;
      }
      i = i + 1ULL;
    }
  }
  return lk_env_is_entry_clean(pool, env, nm);
}

u32 lk_sc_name_list_ok(BiPool *pool, LkEnv *env, LkCleanBlock *blk, u64 self_nm, u64 nms) {
  u64 cur = nms;
  u32 steps = 0u;
  while (steps < 256u) {
    if (cur == LK_LIST_NIL) {
      return 1u;
    }
    if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(cur) != LK_LIST_CONS_TAG) {
      return 0u;
    }
    u64 d = lk_ctor_get(cur, 0u);
    u32 ok = 0u;
    if (self_nm != 0ULL && (d == self_nm || lk_name_eq(pool, d, self_nm) != 0u)) {
      ok = 1u;
    } else {
      ok = lk_sc_name_ok(pool, env, blk, d);
    }
    if (ok == 0u) {
      return 0u;
    }
    cur = lk_ctor_get(cur, 1u);
    steps = steps + 1u;
  }
  return (cur == LK_LIST_NIL) ? 1u : 0u;
}

u32 lk_sc_cinfo_names_ok(BiPool *pool, LkEnv *env, LkCleanBlock *blk, u64 nm, u64 ci) {
  u32 tag = lk_obj_tag(ci);
  u64 v = lk_ctor_get(ci, 0u);
  if (tag == LK_CINFO_DEFN) {
    return lk_sc_name_list_ok(pool, env, blk, nm, lk_ctor_get(v, 3u));
  }
  if (tag == LK_CINFO_THM) {
    return lk_sc_name_list_ok(pool, env, blk, nm, lk_ctor_get(v, 2u));
  }
  if (tag == LK_CINFO_INDUCT) {
    if (lk_sc_name_list_ok(pool, env, blk, 0ULL, lk_ctor_get(v, 3u)) == 0u) {
      return 0u;
    }
    return lk_sc_name_list_ok(pool, env, blk, 0ULL, lk_ctor_get(v, 4u));
  }
  if (tag == LK_CINFO_CTOR) {
    return lk_sc_name_ok(pool, env, blk, lk_ctor_get(v, 1u));
  }
  if (tag == LK_CINFO_REC) {
    if (lk_sc_name_list_ok(pool, env, blk, 0ULL, lk_ctor_get(v, 1u)) == 0u) {
      return 0u;
    }
    u64 rs = lk_ctor_get(v, 6u);
    u32 steps = 0u;
    while (steps < 256u) {
      if (rs == LK_LIST_NIL) {
        return 1u;
      }
      if (rs == 0ULL || (rs & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(rs) != LK_LIST_CONS_TAG) {
        return 0u;
      }
      u64 rr = lk_ctor_get(rs, 0u);
      if (rr == 0ULL || (rr & LK_SCALAR_MASK) != 0ULL) {
        return 0u;
      }
      if (lk_sc_name_ok(pool, env, blk, lk_ctor_get(rr, 0u)) == 0u) {
        return 0u;
      }
      rs = lk_ctor_get(rs, 1u);
      steps = steps + 1u;
    }
    return (rs == LK_LIST_NIL) ? 1u : 0u;
  }
  return 1u;
}

u32 lk_sc_level_closed(LkRuntime *rt, BiPool *pool, u64 lv, u64 lparams) {
  if (lv == LK_LEVEL_ZERO) {
    return 1u;
  }
  u64 cap = 32ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (sraw == 0ULL) {
    return 0u;
  }
  u64 *stk = (u64 *)sraw;
  stk[0ULL] = lv;
  u64 sp = 1ULL;
  u64 steps = 0ULL;
  u32 ok = 1u;
  while (sp > 0ULL) {
    if (steps >= 65536ULL) {
      ok = 0u;
      break;
    }
    steps = steps + 1ULL;
    sp = sp - 1ULL;
    u64 cur = stk[sp];
    if (cur == LK_LEVEL_ZERO) {
      continue;
    }
    if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL) {
      ok = 0u;
      break;
    }
    u32 lt = lk_obj_tag(cur);
    if (lt == 0u) {
      continue;
    }
    if (lt == LK_LEVEL_TAG_PARAM) {
      if (lk_sc_name_in_list(pool, lparams, lk_ctor_get(cur, 0u)) == 0u) {
        ok = 0u;
        break;
      }
      continue;
    }
    if (lt == LK_LEVEL_TAG_SUCC) {
      if (sp + 1ULL > cap) {
        u64 ncap = cap << 1ULL;
        if (ncap <= cap || ncap > 65536ULL) { ok = 0u; break; }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
        if (np == 0ULL) { ok = 0u; break; }
        stk = (u64 *)np;
        cap = ncap;
      }
      stk[sp] = lk_ctor_get(cur, 0u);
      sp = sp + 1ULL;
      continue;
    }
    if (lt == LK_LEVEL_TAG_MAX || lt == LK_LEVEL_TAG_IMAX) {
      if (sp + 2ULL > cap) {
        u64 ncap = cap << 1ULL;
        if (ncap <= cap || ncap > 65536ULL) { ok = 0u; break; }
        u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
        if (np == 0ULL) { ok = 0u; break; }
        stk = (u64 *)np;
        cap = ncap;
      }
      stk[sp] = lk_ctor_get(cur, 0u);
      stk[sp + 1ULL] = lk_ctor_get(cur, 1u);
      sp = sp + 2ULL;
      continue;
    }
    ok = 0u;
    break;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return ok;
}

u32 lk_sc_level_list_closed(LkRuntime *rt, BiPool *pool, u64 us, u64 lparams) {
  u64 cur = us;
  u32 steps = 0u;
  while (steps < 256u) {
    if (cur == LK_LIST_NIL) {
      return 1u;
    }
    if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(cur) != LK_LIST_CONS_TAG) {
      return 0u;
    }
    if (lk_sc_level_closed(rt, pool, lk_ctor_get(cur, 0u), lparams) == 0u) {
      return 0u;
    }
    cur = lk_ctor_get(cur, 1u);
    steps = steps + 1u;
  }
  return (cur == LK_LIST_NIL) ? 1u : 0u;
}

/* O(|DAG|) post-order expression closedness + direct-dep cleanliness check (0 stackalloc).
 * Rejects forged cycles, loose bvars, fvar/mvar, Level.mvar, out-of-scope Level.param, and
 * any constant not in `blk` and not marked `LK_ENTRY_STD3_CLEAN` in `env`. */
u32 lk_sc_expr_deps_clean(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 e, u64 lparams, LkCleanBlock *blk) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 vis_raw = c0_mheap_malloc(&rt->mh, sizeof(LkHashMap));
  if (vis_raw == 0ULL) {
    return 0u;
  }
  LkHashMap *vis = (LkHashMap *)vis_raw;
  lk_hmap_init(vis);
  u64 cap = 64ULL;
  u64 sraw = c0_mheap_malloc(&rt->mh, cap << 4ULL);
  if (sraw == 0ULL) {
    lk_hmap_destroy(&rt->mh, vis);
    c0_mheap_free(&rt->mh, vis_raw);
    return 0u;
  }
  u64 *stk = (u64 *)sraw;
  stk[0ULL] = e;
  stk[1ULL] = 0ULL;
  u64 sp = 1ULL;
  u32 ok = 1u;
  while (sp > 0ULL) {
    sp = sp - 1ULL;
    u64 cur = stk[sp << 1ULL];
    u64 td = stk[(sp << 1ULL) + 1ULL];
    u64 post = td & 1ULL;
    u64 depth = td >> 1ULL;
    if (post != 0ULL) {
      if (lk_hmap_insert(&rt->mh, vis, cur, depth + 1ULL) == 0ULL) {
        ok = 0u;
        break;
      }
      continue;
    }
    if (cur == 0ULL || (cur & LK_SCALAR_MASK) != 0ULL) {
      ok = 0u;
      break;
    }
    u64 seen = lk_hmap_get_or(vis, cur, 0ULL);
    if (seen == 0xFFFFFFFFFFFFFFFFULL) {
      ok = 0u;
      break;
    }
    if (seen != 0ULL && seen <= depth + 1ULL) {
      continue;
    }
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_BVAR) {
      u64 idx_o = lk_ctor_get(cur, 0u);
      if ((idx_o & LK_SCALAR_MASK) == 0ULL || (idx_o >> 1ULL) >= depth) {
        ok = 0u;
        break;
      }
      continue;
    }
    if (tag == LK_EXPR_LIT) {
      continue;
    }
    if (tag == LK_EXPR_FVAR || tag == LK_EXPR_MVAR || tag > LK_EXPR_PROJ) {
      ok = 0u;
      break;
    }
    if (tag == LK_EXPR_SORT) {
      if (lk_sc_level_closed(rt, pool, lk_ctor_get(cur, 0u), lparams) == 0u) {
        ok = 0u;
        break;
      }
      continue;
    }
    if (tag == LK_EXPR_CONST) {
      if (lk_sc_name_ok(pool, env, blk, lk_ctor_get(cur, 0u)) == 0u ||
          lk_sc_level_list_closed(rt, pool, lk_ctor_get(cur, 1u), lparams) == 0u) {
        ok = 0u;
        break;
      }
      continue;
    }
    if (tag == LK_EXPR_PROJ) {
      if (lk_sc_name_ok(pool, env, blk, lk_ctor_get(cur, 0u)) == 0u) {
        ok = 0u;
        break;
      }
    }
    if (lk_hmap_insert(&rt->mh, vis, cur, 0xFFFFFFFFFFFFFFFFULL) == 0ULL) {
      ok = 0u;
      break;
    }
    if (sp + 4ULL > cap) {
      u64 ncap = cap << 1ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) { ok = 0u; break; }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 4ULL);
      if (np == 0ULL) { ok = 0u; break; }
      stk = (u64 *)np;
      cap = ncap;
    }
    stk[sp << 1ULL] = cur;
    stk[(sp << 1ULL) + 1ULL] = (depth << 1ULL) | 1ULL;
    sp = sp + 1ULL;
    if (tag == LK_EXPR_APP) {
      stk[sp << 1ULL] = lk_ctor_get(cur, 0u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
    } else if (tag == LK_EXPR_LAM || tag == LK_EXPR_FORALLE) {
      if (depth >= 0x3FFFFFFFFFFFFFFFULL) { ok = 0u; break; }
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(sp << 1ULL) + 1ULL] = (depth + 1ULL) << 1ULL;
      sp = sp + 1ULL;
    } else if (tag == LK_EXPR_LETE) {
      if (depth >= 0x3FFFFFFFFFFFFFFFULL) { ok = 0u; break; }
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
      stk[sp << 1ULL] = lk_ctor_get(cur, 3u);
      stk[(sp << 1ULL) + 1ULL] = (depth + 1ULL) << 1ULL;
      sp = sp + 1ULL;
    } else if (tag == LK_EXPR_MDATA) {
      stk[sp << 1ULL] = lk_ctor_get(cur, 1u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
    } else if (tag == LK_EXPR_PROJ) {
      stk[sp << 1ULL] = lk_ctor_get(cur, 2u);
      stk[(sp << 1ULL) + 1ULL] = depth << 1ULL;
      sp = sp + 1ULL;
    } else {
      ok = 0u;
      break;
    }
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  lk_hmap_destroy(&rt->mh, vis);
  c0_mheap_free(&rt->mh, vis_raw);
  return ok;
}

/* Incremental O(|d|) `std3Clean` update for single non-inductive `check == 1` declaration.
 * Forbids self-cycles and mutual `defn`/`thm` cycles by passing `blk = NULL` to expr scan. */
u32 lk_env_update_clean_single(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo) {
  if (lk_env_clean_valid(env) == 0u || cinfo == 0ULL || (cinfo & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u32 tag = lk_obj_tag(cinfo);
  if (tag != LK_CINFO_AXIOM && tag != LK_CINFO_DEFN && tag != LK_CINFO_THM) {
    return 0u;
  }
  u64 nm = lk_cinfo_name(cinfo);
  if (lk_sc_env_find_local(pool, env, nm) != cinfo) {
    return 0u;
  }
  if (lk_sc_cinfo_is_safe_decl(pool, nm, cinfo) == 0u) {
    return 0u;
  }
  if (lk_sc_cinfo_names_ok(pool, env, (LkCleanBlock *)0ULL, nm, cinfo) == 0u) {
    return 0u;
  }
  u64 lps = lk_cinfo_lparams(cinfo);
  u64 ty = lk_cinfo_type(cinfo);
  if (lk_sc_expr_deps_clean(rt, pool, env, ty, lps, (LkCleanBlock *)0ULL) == 0u) {
    return 0u;
  }
  if (tag == LK_CINFO_DEFN || tag == LK_CINFO_THM) {
    u64 v = lk_ctor_get(cinfo, 0u);
    u64 val = lk_ctor_get(v, 1u);
    if (lk_sc_expr_deps_clean(rt, pool, env, val, lps, (LkCleanBlock *)0ULL) == 0u) {
      return 0u;
    }
  }
  return lk_env_set_entry_clean(pool, env, nm);
}

/* Atomic O(|B|) mutual/nested inductive block `std3Clean` update.
 * Strictly restricted to `{inductInfo, ctorInfo, recInfo}` so cyclic `defn`/`thm` smuggling
 * fails. */
u32 lk_env_update_clean_induct_block(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 *names, u64 num_names) {
  if (lk_env_clean_valid(env) == 0u || (u64)rt == 0ULL ||
      (u64)names == 0ULL || num_names == 0ULL) {
    return 0u;
  }
  u64 braw = c0_mheap_malloc(&rt->mh, sizeof(LkCleanBlock));
  if (braw == 0ULL) {
    return 0u;
  }
  LkCleanBlock *blk = (LkCleanBlock *)braw;
  blk->names = names;
  blk->len = num_names;
  u32 ok = 1u;
  u64 i = 0ULL;
  while (i < num_names && ok != 0u) {
    u64 nm = names[i];
    u64 ci = lk_sc_env_find_local(pool, env, nm);
    if (ci == 0ULL || (ci & LK_SCALAR_MASK) != 0ULL) {
      ok = 0u;
      break;
    }
    u32 tag = lk_obj_tag(ci);
    if (tag != LK_CINFO_INDUCT && tag != LK_CINFO_CTOR && tag != LK_CINFO_REC) {
      ok = 0u;
      break;
    }
    if (lk_sc_cinfo_is_safe_decl(pool, nm, ci) == 0u ||
        lk_sc_cinfo_names_ok(pool, env, blk, nm, ci) == 0u) {
      ok = 0u;
      break;
    }
    u64 lps = lk_cinfo_lparams(ci);
    if (lk_sc_expr_deps_clean(rt, pool, env, lk_cinfo_type(ci), lps, blk) == 0u) {
      ok = 0u;
      break;
    }
    if (tag == LK_CINFO_REC) {
      u64 v = lk_ctor_get(ci, 0u);
      u64 rs = lk_ctor_get(v, 6u);
      u32 steps = 0u;
      while (steps < 256u) {
        if (rs == LK_LIST_NIL) {
          break;
        }
        if (rs == 0ULL || (rs & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(rs) != LK_LIST_CONS_TAG) {
          ok = 0u;
          break;
        }
        u64 rr = lk_ctor_get(rs, 0u);
        if (rr == 0ULL || (rr & LK_SCALAR_MASK) != 0ULL ||
            lk_sc_expr_deps_clean(rt, pool, env, lk_ctor_get(rr, 2u), lps, blk) == 0u) {
          ok = 0u;
          break;
        }
        rs = lk_ctor_get(rs, 1u);
        steps = steps + 1u;
      }
      if (rs != LK_LIST_NIL) {
        ok = 0u;
      }
    }
    i = i + 1ULL;
  }
  if (ok != 0u) {
    u64 j = 0ULL;
    while (j < num_names) {
      (void)lk_env_set_entry_clean(pool, env, names[j]);
      j = j + 1ULL;
    }
  }
  c0_mheap_free(&rt->mh, braw);
  return ok;
}

u64 lk_sc_mk_short_name(LkRuntime *rt, u64 pre_borrowed, u64 blen, u64 raw_b) {
  u64 s = lk_alloc_string(rt, blen + 1ULL, blen + 1ULL, blen);
  if (s == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(s + 32ULL);
  u64 i = 0ULL;
  while (i < blen) {
    dst[i] = (u8)((raw_b >> (i << 3ULL)) & 255ULL);
    i = i + 1ULL;
  }
  dst[blen] = (u8)0u;
  lk_inc(pre_borrowed);
  return lk_name_mk_str(rt, pre_borrowed, s);
}

/* Full untrusted atomic 4-const `Quot` block verification (Mode 3B). */
u32 lk_env_update_clean_quot_block(LkRuntime *rt, BiPool *pool, LkEnv *env) {
  if (lk_env_clean_valid(env) == 0u || (u64)rt == 0ULL) {
    return 0u;
  }
  u64 nq = lk_sc_mk_short_name(rt, LK_NAME_ANON, 4ULL, 0x746F7551ULL);
  if (nq == 0ULL) { return 0u; }
  u64 nmk = lk_sc_mk_short_name(rt, nq, 2ULL, 0x00006B6DULL);
  u64 nlf = lk_sc_mk_short_name(rt, nq, 4ULL, 0x7466696CULL);
  u64 nin = lk_sc_mk_short_name(rt, nq, 3ULL, 0x00646E69ULL);
  u64 raw = c0_mheap_malloc(&rt->mh, 48ULL);
  u32 ok = 0u;
  if (nmk != 0ULL && nlf != 0ULL && nin != 0ULL && raw != 0ULL) {
    LkCleanBlock *blk = (LkCleanBlock *)raw;
    u64 *qnames = (u64 *)(raw + 16ULL);
    qnames[0ULL] = nq;
    qnames[1ULL] = nmk;
    qnames[2ULL] = nlf;
    qnames[3ULL] = nin;
    blk->names = qnames;
    blk->len = 4ULL;
    ok = 1u;
    u64 i = 0ULL;
    while (i < 4ULL && ok != 0u) {
      u64 ci = lk_sc_env_find_local(pool, env, qnames[i]);
      if (ci == 0ULL || (ci & LK_SCALAR_MASK) != 0ULL || lk_obj_tag(ci) != LK_CINFO_QUOT ||
          lk_sc_cinfo_is_safe_decl(pool, qnames[i], ci) == 0u ||
          lk_sc_expr_deps_clean(
            rt, pool, env, lk_cinfo_type(ci), lk_cinfo_lparams(ci), blk) == 0u) {
        ok = 0u;
      }
      i = i + 1ULL;
    }
    if (ok != 0u) {
      u64 j = 0ULL;
      while (j < 4ULL) {
        (void)lk_env_set_entry_clean(pool, env, qnames[j]);
        j = j + 1ULL;
      }
    }
  }
  if (raw != 0ULL) { c0_mheap_free(&rt->mh, raw); }
  if (nin != 0ULL) { (void)lk_dec(rt, nin); }
  if (nlf != 0ULL) { (void)lk_dec(rt, nlf); }
  if (nmk != 0ULL) { (void)lk_dec(rt, nmk); }
  (void)lk_dec(rt, nq);
  return ok;
}

/* Zero-alloc fast structural equality for binder-free `App(Const c [], Lit.natVal ...)` spines
 * (implies `lk_expr_equal(a, b) == 1u`, avoiding heap allocations on `CallSafe[Within]` types). */
u32 lk_sc_fast_app_lit_eq(BiPool *pool, u64 a, u64 b) {
  u32 depth = 0u;
  while (depth < 16u) {
    if (a == b) {
      return 1u;
    }
    if (a == 0ULL || b == 0ULL || (a & LK_SCALAR_MASK) != 0ULL || (b & LK_SCALAR_MASK) != 0ULL) {
      return 0u;
    }
    u32 ta = lk_obj_tag(a);
    u32 tb = lk_obj_tag(b);
    if (ta != tb) {
      return 0u;
    }
    if (ta == LK_EXPR_CONST) {
      if (lk_ctor_get(a, 1u) != LK_LIST_NIL || lk_ctor_get(b, 1u) != LK_LIST_NIL) {
        return 0u;
      }
      u64 na = lk_ctor_get(a, 0u);
      u64 nb = lk_ctor_get(b, 0u);
      return (na == nb || lk_name_eq(pool, na, nb) != 0u) ? 1u : 0u;
    }
    if (ta != LK_EXPR_APP) {
      return 0u;
    }
    u64 aa = lk_ctor_get(a, 1u);
    u64 ab = lk_ctor_get(b, 1u);
    if (aa != ab) {
      if (aa == 0ULL || ab == 0ULL ||
          (aa & LK_SCALAR_MASK) != 0ULL || (ab & LK_SCALAR_MASK) != 0ULL ||
          lk_obj_tag(aa) != LK_EXPR_LIT || lk_obj_tag(ab) != LK_EXPR_LIT) {
        return 0u;
      }
      u64 la = lk_ctor_get(aa, 0u);
      u64 lb = lk_ctor_get(ab, 0u);
      if (la == 0ULL || lb == 0ULL ||
          (la & LK_SCALAR_MASK) != 0ULL || (lb & LK_SCALAR_MASK) != 0ULL ||
          lk_obj_tag(la) != 0u || lk_obj_tag(lb) != 0u) {
        return 0u;
      }
      if (lk_nat_beq(pool, lk_ctor_get(la, 0u), lk_ctor_get(lb, 0u)) == 0ULL) {
        return 0u;
      }
    }
    a = lk_ctor_get(a, 0u);
    b = lk_ctor_get(b, 0u);
    depth = depth + 1u;
  }
  return 0u;
}

/* ~200 ns top-level `const`-proof fast path (skips transitive std3 DFS AND inner `lk_tc_check`):
 * succeeds iff `clean_valid == 1`, `proof_o = .const c []`, entry `c` has `LK_ENTRY_STD3_CLEAN`,
 * `cinfo.lparams == nil`, and `lk_expr_equal(cinfo.type, expected_ty) == 1`. */
u32 lk_env_const_proof_fastpath(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 proof_o, u64 expected_ty) {
  if (lk_env_clean_valid(env) == 0u || proof_o == 0ULL || (proof_o & LK_SCALAR_MASK) != 0ULL ||
      expected_ty == 0ULL || (expected_ty & LK_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  if (lk_obj_tag(proof_o) != LK_EXPR_CONST || lk_ctor_get(proof_o, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 c = lk_ctor_get(proof_o, 0u);
  u64 ci = lk_env_find_clean_cinfo(pool, env, c);
  if (ci == 0ULL || lk_cinfo_lparams(ci) != LK_LIST_NIL) {
    return 0u;
  }
  u64 cty = lk_cinfo_type(ci);
  if (lk_sc_fast_app_lit_eq(pool, cty, expected_ty) != 0u) {
    return 1u;
  }
  if ((u64)rt == 0ULL) {
    return 0u;
  }
  return (lk_expr_equal(rt, pool, cty, expected_ty) == 1u) ? 1u : 0u;
}

/* Mode 3B zero-trust linear `.olean` hint verifier (`verifyModuleCleanHints` in C0):
 * fail-closed on pruned/tampered theorem/defn bodies, forged `sorryAx`, spoofed `propext : False`,
 * and forged dependency cycles (incl. `defn`/`thm` smuggled into `.inductBlock`). */
u32 lk_verify_module_clean_hints(
    LkRuntime *rt, BiPool *pool, LkEnv *env, LkHintBlock *blocks, u64 num_blocks) {
  if (lk_env_clean_valid(env) == 0u || (u64)rt == 0ULL || (u64)blocks == 0ULL) {
    return 0u;
  }
  u32 verified = 0u;
  u64 i = 0ULL;
  while (i < num_blocks) {
    if (blocks[i].hint != 0u) {
      u32 k = blocks[i].kind;
      if (k == LK_HINT_BLK_SINGLE) {
        if (blocks[i].num_names == 1ULL && (u64)blocks[i].names != 0ULL) {
          u64 nm = blocks[i].names[0ULL];
          u64 ci = lk_sc_env_find_local(pool, env, nm);
          if (ci != 0ULL && (ci & LK_SCALAR_MASK) == 0ULL) {
            u32 ctag = lk_obj_tag(ci);
            u32 body_ok = 0u;
            if (ctag == LK_CINFO_AXIOM || ctag == LK_CINFO_DEFN || ctag == LK_CINFO_THM) {
              u64 v = lk_ctor_get(ci, 0u);
              if (v != 0ULL && (v & LK_SCALAR_MASK) == 0ULL &&
                  lk_name_eq(pool, lk_cinfo_name(ci), nm) != 0u) {
                body_ok = 1u;
                if (ctag == LK_CINFO_DEFN || ctag == LK_CINFO_THM) {
                  u64 val = lk_ctor_get(v, 1u);
                  u64 bo = blocks[i].body_obj;
                  if (val == 0ULL || (val & LK_SCALAR_MASK) != 0ULL ||
                      bo == 0ULL || (bo & LK_SCALAR_MASK) != 0ULL ||
                      lk_expr_equal(rt, pool, bo, val) != 1u) {
                    body_ok = 0u;
                  }
                }
              }
            }
            if (body_ok != 0u && lk_env_update_clean_single(rt, pool, env, ci) != 0u) {
              verified = verified + 1u;
            }
          }
        }
      } else if (k == LK_HINT_BLK_INDUCT) {
        if (lk_env_update_clean_induct_block(
              rt, pool, env, blocks[i].names, blocks[i].num_names) != 0u) {
          verified = verified + 1u;
        }
      } else if (k == LK_HINT_BLK_QUOT) {
        if (lk_env_update_clean_quot_block(rt, pool, env) != 0u) {
          verified = verified + 1u;
        }
      }
    }
    i = i + 1ULL;
  }
  return verified;
}
"

/-- All self-contained `Env/Std3CleanCacheC0` functions (`9` flags + `16` axiom + `15` checkers
= `40`). -/
@[expose] def lkStd3CleanCache_fns : List Fn :=
  lkStd3CleanFlags_fns ++ lkStd3CleanAxiom_fns ++ lkStd3CleanCheck_fns

/-- Closed acyclic `LeanQbe.T.Module` combining `lkEnvMod`, `lkExprEq_fns`, and
`lkStd3CleanCache_fns`. -/
@[expose] def lkStd3CleanCacheMod : LeanQbe.T.Module :=
  { fns := lkEnvMod.fns ++ lkExprEq_fns ++ lkStd3CleanCache_fns
    externs := []
    exits := [] }

end

#guard lkStd3CleanFlags_fns.length == 9
#guard lkStd3CleanAxiom_fns.length == 16
#guard lkStd3CleanCheck_fns.length == 15
#guard lkStd3CleanCache_fns.length == 40
#guard lkStd3CleanCache_fns.all Fn.noStackAlloc
#guard lkStd3CleanCache_fns.all (fun f => f.as.length <= 6)
#guard lkStd3CleanCache_fns.all (fun f => f.checkCallsOk (lkStd3CleanCacheMod.fns.map Fn.sig) [])
#guard (lkStd3CleanCacheMod.fns.map Fn.name).eraseDups.length == lkStd3CleanCacheMod.fns.length
#guard lkStd3CleanCacheMod.checkAcyclicTrie == true
-- ZERO `lk_up_*` upstream-env calls anywhere in `lkStd3CleanCache_fns`!
#guard lkStd3CleanCache_fns.all (fun f => f.callees.all fun c => !c.1.startsWith "lk_up_")

public section

theorem lkStd3CleanCacheMod_checkAcyclic : lkStd3CleanCacheMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkStd3CleanFlags_fns_wf : ∀ f ∈ lkStd3CleanFlags_fns, f.Wf := by
  intro f hf
  simp only [lkStd3CleanFlags_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_env_clean_valid_wf
  · exact lk_env_invalidate_clean_wf
  · exact lk_env_pins_cache_hit_wf
  · exact lk_env_pins_cache_set_wf
  · exact lk_env_find_entry_state_wf
  · exact lk_env_is_entry_clean_wf
  · exact lk_env_find_clean_cinfo_wf
  · exact lk_env_set_entry_clean_wf
  · exact lk_env_mark_quot_clean4_wf

theorem lkStd3CleanAxiom_fns_wf : ∀ f ∈ lkStd3CleanAxiom_fns, f.Wf := by
  intro f hf
  simp only [lkStd3CleanAxiom_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact lk_sc_str_eq_packed_wf
  · exact lk_sc_name_is_str1_wf
  · exact lk_sc_name_is_str2_wf
  · exact lk_sc_std_quot_tag_wf
  · exact lk_sc_lvl_is_one_wf
  · exact lk_sc_lvl_is_param_wf
  · exact lk_sc_lvl_is_max_one_param_wf
  · exact lk_sc_expr_is_bvar_wf
  · exact lk_sc_expr_is_sort_zero_wf
  · exact lk_sc_expr_is_const1_lvl_wf
  · exact lk_sc_expr_is_quot_mk_app_wf
  · exact lk_sc_check_propext_type_wf
  · exact lk_sc_check_choice_type_wf
  · exact lk_sc_check_quot_sound_type_wf
  · exact lk_sc_check_canon_std3_axiom_wf
  · exact lk_sc_cinfo_is_safe_decl_wf

theorem lkStd3CleanCheck_fns_wf : ∀ f ∈ lkStd3CleanCheck_fns, f.Wf := by
  intro f hf
  simp only [lkStd3CleanCheck_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact lk_sc_env_find_local_wf
  · exact lk_sc_name_in_list_wf
  · exact lk_sc_name_ok_wf
  · exact lk_sc_name_list_ok_wf
  · exact lk_sc_cinfo_names_ok_wf
  · exact lk_sc_level_closed_wf
  · exact lk_sc_level_list_closed_wf
  · exact lk_sc_expr_deps_clean_wf
  · exact lk_env_update_clean_single_wf
  · exact lk_env_update_clean_induct_block_wf
  · exact lk_sc_mk_short_name_wf
  · exact lk_env_update_clean_quot_block_wf
  · exact lk_sc_fast_app_lit_eq_wf
  · exact lk_env_const_proof_fastpath_wf
  · exact lk_verify_module_clean_hints_wf

theorem lkStd3CleanCache_fns_wf : ∀ f ∈ lkStd3CleanCache_fns, f.Wf := by
  intro f hf
  simp only [lkStd3CleanCache_fns, List.mem_append] at hf
  rcases hf with (h1 | h2) | h3
  · exact lkStd3CleanFlags_fns_wf f h1
  · exact lkStd3CleanAxiom_fns_wf f h2
  · exact lkStd3CleanCheck_fns_wf f h3

end

#assert_std3 lkStd3CleanCacheMod_checkAcyclic
#assert_std3 lkStd3CleanCache_fns_wf

end LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheC0
