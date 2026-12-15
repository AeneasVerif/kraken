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
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Logic.CanonicalEnv
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.BigNum.LeanNat.Src.LeanNat
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Expr
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Native.Std3Guard

/-!
# Upstream-Faithful `LocalCtx` & `NameGenerator` (`TypeChecker/LocalCtx`, `LK-3a.2`)

100% architecture-free (`0` ISA imports, `0` `stackalloc`, acyclic, `<= 6` args, `<= std3`) C++0
port of upstream Lean `4.38.0` (`6cb9bf8b09`) `src/kernel/local_ctx.{h,cpp}` and
`src/util/name_generator.{h,cpp}` registering `cpp0_header! "lk_local_ctx.hpp"`:

1. **`LkNameGen` (`sizeof == 16`)**:
   - `{ u64 prefix; u64 next_idx; }` with `lk_ngen_init`, `lk_ngen_init_kernel_fresh` (allocating
     `_kernel_fresh` without `.rodata` or `stackalloc`), `lk_ngen_next` rotating
     `prefix := Name.num prefix UINT_MAX; next_idx := 0` on `0xFFFFFFFFULL`
     (`util/name_generator.cpp:21-30`) with zero-leak OOM rollback, `lk_ngen_mk_child`, and
     `lk_ngen_destroy`.
   - Monotonic across `LkTcState` so `fvar` IDs remain globally unique even when `LkLocalCtx` is
     saved and restored across binders (`type_checker.h:33-35`).
2. **`LkLocalDecl` (upstream `LocalDecl` tags `0`/`1` stored as `LkCtor` in `C0MultiHeap`)**:
   - Tag `0` (`cdecl`): `num_objs = 4` (`index`, `fvar_id`, `user_name`, `type`), `scalar_sz = 1`
     (`u8 bi` at scalar offset `32`).
   - Tag `1` (`ldecl`): `num_objs = 5` (`index`, `fvar_id`, `user_name`, `type`, `val`),
     `scalar_sz = 0`.
   - Full `lk_inc`/`lk_dec` RC management automatically via `LkCtor`.
3. **`LkLocalCtx` (`sizeof == 24`) & `lean::ScopedLctx` (`sizeof == 32`, `.sroa` RAII guard)**:
   - Persistent `LkCtor` cons-list (`tag = 0, num_objs = 2, scalar_sz = 8` caching `lk_name_hash`
     for O(1) fast-reject), enabling O(1) snapshot/restore (`lean::ScopedLctx` matching upstream
     `flet<local_ctx>`!).
   - `lk_lctx_mk_cdecl`, `lk_lctx_mk_ldecl`, `lk_lctx_mk_cdecl_fresh`, `lk_lctx_mk_ldecl_fresh`,
     `lk_lctx_find_decl`, `lk_lctx_find_decl_fvar`, `lk_lctx_get_type`, `lk_lctx_is_let_fvar`,
     `lk_lctx_get_let_value`, and `lk_lctx_whnf_fvar` (for ζ-reduction!).
4. **`lk_lctx_mk_binding` / `lk_lctx_mk_lambda` / `lk_lctx_mk_pi`**:
   - Exact match to `local_ctx.cpp:66-98`: abstracts `body` over `fvars[0..num-1]`, walks
     `i = num - 1` down to `0`, handles `ldecl` with `remove_dead_let`
     (`!remove_dead_let || has_loose_bvar(r, 0)` else `lower_loose_bvars(r, 1, 1)`) and `cdecl`
     (`mk_lam` / `mk_forall` with `user_name` and `bi`), with `lean::scoped_obj_ref` zero-leak OOM
     cleanup on every allocation point!
5. **Pure Lean Models & Global-Uniqueness / `mk_binding` Theorems (`<= std3`)**:
   - `LkNameGenModel`, `lkNgenNextPure`, `lkNgenStepN_injective` (global uniqueness across
     arbitrarily many `UINT_MAX` prefix rotations!), `LkLocalDeclModel`, `lkLctxFindPure`,
     `lkLctxMkBindingPure`, and `lkLctxMkBindingPure_deadLet_removed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec

-- Architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "TypeChecker.LocalCtx leaked arch imports: {arch.toList}"

public section

cpp0_header! "lk_local_ctx.hpp" "
#ifndef LK_LOCAL_CTX_HPP
#define LK_LOCAL_CTX_HPP

#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_object_ref.hpp\"
#include \"lk_name.h\"
#include \"lk_expr.h\"

#define LK_NGEN_UINT_MAX              0xFFFFFFFFULL

#define LK_LDECL_CDECL                0u
#define LK_LDECL_LDECL                1u
#define LK_LDECL_CDECL_BI_OFF         32u

#define LK_LCTX_NIL                   1ULL
#define LK_LCTX_TAG_CONS              0u
#define LK_LCTX_HASH_OFF              16u

#define LK_LCTX_BIND_LAMBDA           1u
#define LK_LCTX_BIND_REMOVE_DEAD_LET  2u

#define LK_LCTX_ERR_OK                0u
#define LK_LCTX_ERR_UNKNOWN_FVAR      1u
#define LK_LCTX_ERR_OOM               2u

extern \"C\" {
  u64 lk_box(u64 n);
  u32 lk_ctor_get_uint8(u64 o, u32 off);
  void lk_ctor_set_uint8(u64 o, u32 off, u32 v);
  u64 lk_ctor_get_uint64(u64 o, u32 off);
  void lk_ctor_set_uint64(u64 o, u32 off, u64 v);
  u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
  u64 lk_name_anon(void);
  u64 lk_name_hash(u64 n);
  u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
  u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
  u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
  u64 lk_expr_mk_fvar(LkRuntime *rt, u64 id);
  u64 lk_expr_mk_lam(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
  u64 lk_expr_mk_forall(LkRuntime *rt, u64 name, u64 ty, u64 body, u32 bi);
  u64 lk_expr_mk_let(LkRuntime *rt, u64 name, u64 ty, u64 val, u64 body, u32 nondep);
  u64 lk_expr_abstract(LkRuntime *rt, BiPool *pool, u64 e, u64 n, u64 *subst);
  u32 lk_expr_has_loose_bvar(LkRuntime *rt, u64 e, u64 idx);
  u64 lk_expr_lower_loose_bvars(LkRuntime *rt, u64 e, u64 s, u64 d);
}

/* Upstream `lean::name_generator`: monotonic unique-name stream rotating `prefix` on `UINT_MAX`. */
struct LkNameGen {
  u64 prefix;
  u64 next_idx;
};

static_assert(sizeof(LkNameGen) == 16ULL, \"LkNameGen size must be 16 bytes\");
static_assert(offsetof(LkNameGen, prefix) == 0ULL, \"LkNameGen.prefix offset\");
static_assert(offsetof(LkNameGen, next_idx) == 8ULL, \"LkNameGen.next_idx offset\");

/* Upstream `lean::local_ctx`: persistent `LkCtor` cons-list of `LkLocalDecl` with cached
   `fvar_id` name hashes, O(1) snapshot/restore, and monotonic `num_indices`. */
struct LkLocalCtx {
  u64     head;
  u64     num_indices;
  BiPool *pool;
};

static_assert(sizeof(LkLocalCtx) == 24ULL, \"LkLocalCtx size must be 24 bytes\");
static_assert(offsetof(LkLocalCtx, head) == 0ULL, \"LkLocalCtx.head offset\");
static_assert(offsetof(LkLocalCtx, num_indices) == 8ULL, \"LkLocalCtx.num_indices offset\");
static_assert(offsetof(LkLocalCtx, pool) == 16ULL, \"LkLocalCtx.pool offset\");

namespace lean {

/* Lexical C++0 RAII guard (.sroa) matching upstream `flet<local_ctx>`:
   snapshots `(head, num_indices)` with an O(1) `lk_inc(head)` on construction and restores
   them on EVERY exit path while releasing newly pushed nodes via `lk_dec(m_rt, cur)`. */
class ScopedLctx {
private:
  LkRuntime  *m_rt;
  LkLocalCtx *m_lctx;
  u64         m_saved_head;
  u64         m_saved_num;
public:
  inline ScopedLctx(LkRuntime *rt, LkLocalCtx *lctx)
    : m_rt(rt), m_lctx(lctx), m_saved_head(lctx->head), m_saved_num(lctx->num_indices) {
    lk_inc(m_saved_head);
  }
  ScopedLctx(const ScopedLctx &) = delete;
  ScopedLctx & operator=(const ScopedLctx &) = delete;
  inline ~ScopedLctx() {
    u64 cur = m_lctx->head;
    m_lctx->head = m_saved_head;
    m_lctx->num_indices = m_saved_num;
    lk_dec(m_rt, cur);
  }
  inline u64 saved_head(void) const { return m_saved_head; }
  inline u64 saved_num(void) const { return m_saved_num; }
};

static_assert(sizeof(ScopedLctx) == 32ULL, \"ScopedLctx must be 32 bytes\");

} // namespace lean

#endif
"

lk_cpp0! lkLocalCtxCoreSrc "
#include \"lk_local_ctx.hpp\"

/* ---- 1. Monotonic `LkNameGen` (upstream `util/name_generator.cpp:21-30`) ---- */

extern \"C\" void lk_ngen_init(LkNameGen *ng, u64 prefix) {
  lk_inc(prefix);
  ng->prefix = prefix;
  ng->next_idx = 0ULL;
}

extern \"C\" void lk_ngen_destroy(LkRuntime *rt, LkNameGen *ng) {
  u64 p = ng->prefix;
  ng->prefix = LK_NAME_ANON;
  ng->next_idx = 0ULL;
  lk_dec(rt, p);
}

extern \"C\" u64 lk_ngen_next(LkRuntime *rt, LkNameGen *ng) {
  u64 idx = ng->next_idx;
  if (idx == LK_NGEN_UINT_MAX) {
    u64 old_p = ng->prefix;
    lk_inc(old_p);
    u64 np = lk_name_mk_num(rt, old_p, lk_box(LK_NGEN_UINT_MAX));
    if (np == 0ULL) {
      return 0ULL;
    }
    lk_inc(np);
    u64 r = lk_name_mk_num(rt, np, lk_box(0ULL));
    if (r == 0ULL) {
      lk_dec(rt, np);
      return 0ULL;
    }
    lk_dec(rt, old_p);
    ng->prefix = np;
    ng->next_idx = 1ULL;
    return r;
  }
  u64 p = ng->prefix;
  lk_inc(p);
  u64 r = lk_name_mk_num(rt, p, lk_box(idx));
  if (r == 0ULL) {
    return 0ULL;
  }
  ng->next_idx = idx + 1ULL;
  return r;
}

extern \"C\" u32 lk_ngen_mk_child(LkRuntime *rt, LkNameGen *ng, LkNameGen *child_out) {
  u64 p = lk_ngen_next(rt, ng);
  if (p == 0ULL) {
    return 0u;
  }
  child_out->prefix = p;
  child_out->next_idx = 0ULL;
  return 1u;
}

/* ---- 2. `LkLocalDecl` (`LkCtor` tag 0 = `cdecl`, tag 1 = `ldecl`) ---- */

extern \"C\" u64 lk_ldecl_mk_cdecl(
    LkRuntime *rt, u64 idx, u64 fvar_id, u64 user_name, u64 type, u32 bi) {
  u64 o = lk_alloc_ctor(rt, LK_LDECL_CDECL, 4u, 1u);
  if (o == 0ULL) {
    lk_dec(rt, idx);
    lk_dec(rt, fvar_id);
    lk_dec(rt, user_name);
    lk_dec(rt, type);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, idx);
  lk_ctor_set(o, 1u, fvar_id);
  lk_ctor_set(o, 2u, user_name);
  lk_ctor_set(o, 3u, type);
  lk_ctor_set_uint8(o, LK_LDECL_CDECL_BI_OFF, bi & 3u);
  return o;
}

extern \"C\" u64 lk_ldecl_mk_ldecl(
    LkRuntime *rt, u64 idx, u64 fvar_id, u64 user_name, u64 type, u64 val) {
  u64 o = lk_alloc_ctor(rt, LK_LDECL_LDECL, 5u, 0u);
  if (o == 0ULL) {
    lk_dec(rt, idx);
    lk_dec(rt, fvar_id);
    lk_dec(rt, user_name);
    lk_dec(rt, type);
    lk_dec(rt, val);
    return 0ULL;
  }
  lk_ctor_set(o, 0u, idx);
  lk_ctor_set(o, 1u, fvar_id);
  lk_ctor_set(o, 2u, user_name);
  lk_ctor_set(o, 3u, type);
  lk_ctor_set(o, 4u, val);
  return o;
}

extern \"C\" u32 lk_ldecl_is_let(u64 d) {
  return (lk_obj_tag(d) == LK_LDECL_LDECL) ? 1u : 0u;
}

extern \"C\" u64 lk_ldecl_idx(u64 d) {
  return lk_ctor_get(d, 0u);
}

extern \"C\" u64 lk_ldecl_fvar_id(u64 d) {
  return lk_ctor_get(d, 1u);
}

extern \"C\" u64 lk_ldecl_user_name(u64 d) {
  return lk_ctor_get(d, 2u);
}

extern \"C\" u64 lk_ldecl_type(u64 d) {
  return lk_ctor_get(d, 3u);
}

extern \"C\" u64 lk_ldecl_value(u64 d) {
  if (lk_obj_tag(d) == LK_LDECL_LDECL) {
    return lk_ctor_get(d, 4u);
  }
  return 0ULL;
}

extern \"C\" u32 lk_ldecl_binder_info(u64 d) {
  if (lk_obj_tag(d) == LK_LDECL_CDECL) {
    return lk_ctor_get_uint8(d, LK_LDECL_CDECL_BI_OFF);
  }
  return LK_BI_DEFAULT;
}

extern \"C\" u64 lk_ldecl_mk_ref(LkRuntime *rt, u64 d) {
  u64 fid = lk_ctor_get(d, 1u);
  lk_inc(fid);
  return lk_expr_mk_fvar(rt, fid);
}

/* ---- 3. Persistent `LkLocalCtx` Core Lifecycle & Declaration Insertion ---- */

extern \"C\" void lk_lctx_init(LkLocalCtx *lctx, BiPool *pool) {
  lctx->head = LK_LCTX_NIL;
  lctx->num_indices = 0ULL;
  lctx->pool = pool;
}

extern \"C\" void lk_lctx_destroy(LkRuntime *rt, LkLocalCtx *lctx) {
  u64 cur = lctx->head;
  lctx->head = LK_LCTX_NIL;
  lctx->num_indices = 0ULL;
  lk_dec(rt, cur);
}

extern \"C\" u64 lk_lctx_num_indices(LkLocalCtx *lctx) {
  return lctx->num_indices;
}

extern \"C\" u64 lk_lctx_snapshot(LkLocalCtx *lctx) {
  u64 h = lctx->head;
  lk_inc(h);
  return h;
}

extern \"C\" void lk_lctx_restore(
    LkRuntime *rt, LkLocalCtx *lctx, u64 saved_head, u64 saved_num) {
  u64 cur = lctx->head;
  lctx->head = saved_head;
  lctx->num_indices = saved_num;
  lk_dec(rt, cur);
}

extern \"C\" u64 lk_lctx_mk_cdecl(
    LkRuntime *rt, LkLocalCtx *lctx, u64 fvar_id, u64 user_name, u64 type, u32 bi) {
  if ((u64)lctx == 0ULL || fvar_id == 0ULL || user_name == 0ULL || type == 0ULL) {
    return 0ULL;
  }
  u64 idx_num = lctx->num_indices;
  if (idx_num > LK_MAX_SMALL_NAT) {
    return 0ULL;
  }
  lk_inc(fvar_id);
  lk_inc(user_name);
  lk_inc(type);
  u64 decl = lk_ldecl_mk_cdecl(rt, lk_box(idx_num), fvar_id, user_name, type, bi);
  if (decl == 0ULL) {
    return 0ULL;
  }
  u64 node = lk_alloc_ctor(rt, LK_LCTX_TAG_CONS, 2u, 8u);
  if (node == 0ULL) {
    lk_dec(rt, decl);
    return 0ULL;
  }
  u64 h = lk_name_hash(fvar_id);
  lk_inc(decl);
  lk_ctor_set(node, 0u, decl);
  lk_ctor_set(node, 1u, lctx->head);
  lk_ctor_set_uint64(node, LK_LCTX_HASH_OFF, h);
  lctx->head = node;
  lctx->num_indices = idx_num + 1ULL;
  return decl;
}

extern \"C\" u64 lk_lctx_mk_ldecl(
    LkRuntime *rt, LkLocalCtx *lctx, u64 fvar_id, u64 user_name, u64 type, u64 val) {
  if ((u64)lctx == 0ULL || fvar_id == 0ULL || user_name == 0ULL ||
      type == 0ULL || val == 0ULL) {
    return 0ULL;
  }
  u64 idx_num = lctx->num_indices;
  if (idx_num > LK_MAX_SMALL_NAT) {
    return 0ULL;
  }
  lk_inc(fvar_id);
  lk_inc(user_name);
  lk_inc(type);
  lk_inc(val);
  u64 decl = lk_ldecl_mk_ldecl(rt, lk_box(idx_num), fvar_id, user_name, type, val);
  if (decl == 0ULL) {
    return 0ULL;
  }
  u64 node = lk_alloc_ctor(rt, LK_LCTX_TAG_CONS, 2u, 8u);
  if (node == 0ULL) {
    lk_dec(rt, decl);
    return 0ULL;
  }
  u64 h = lk_name_hash(fvar_id);
  lk_inc(decl);
  lk_ctor_set(node, 0u, decl);
  lk_ctor_set(node, 1u, lctx->head);
  lk_ctor_set_uint64(node, LK_LCTX_HASH_OFF, h);
  lctx->head = node;
  lctx->num_indices = idx_num + 1ULL;
  return decl;
}

extern \"C\" u64 lk_lctx_mk_cdecl_fresh(
    LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng, u64 user_name, u64 type, u32 bi) {
  if ((u64)lctx == 0ULL || (u64)ng == 0ULL) {
    return 0ULL;
  }
  u64 fid = lk_ngen_next(rt, ng);
  if (fid == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_fid(rt, fid);
  lk_inc(own_fid.raw());
  u64 fv = lk_expr_mk_fvar(rt, own_fid.raw());
  if (fv == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_fv(rt, fv);
  u64 decl = lk_lctx_mk_cdecl(rt, lctx, own_fid.raw(), user_name, type, bi);
  if (decl == 0ULL) {
    return 0ULL;
  }
  lk_dec(rt, decl);
  return own_fv.steal();
}

extern \"C\" u64 lk_lctx_mk_ldecl_fresh(
    LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng, u64 user_name, u64 type, u64 val) {
  if ((u64)lctx == 0ULL || (u64)ng == 0ULL) {
    return 0ULL;
  }
  u64 fid = lk_ngen_next(rt, ng);
  if (fid == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_fid(rt, fid);
  lk_inc(own_fid.raw());
  u64 fv = lk_expr_mk_fvar(rt, own_fid.raw());
  if (fv == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_fv(rt, fv);
  u64 decl = lk_lctx_mk_ldecl(rt, lctx, own_fid.raw(), user_name, type, val);
  if (decl == 0ULL) {
    return 0ULL;
  }
  lk_dec(rt, decl);
  return own_fv.steal();
}
"

lk_cpp0! lkLocalCtxOpsSrc "
#include \"lk_local_ctx.hpp\"

extern \"C\" {
  void lk_ngen_init(LkNameGen *ng, u64 prefix);
}

/* Allocate `_kernel_fresh` prefix string without `.rodata` or `stackalloc`
   (upstream `type_checker.cpp:1333 @ 6cb9bf8b09`). Returns `1u` on success, `0u` on OOM. */
extern \"C\" u32 lk_ngen_init_kernel_fresh(LkRuntime *rt, LkNameGen *ng) {
  u64 s = lk_alloc_string(rt, 14ULL, 14ULL, 13ULL);
  if (s == 0ULL) {
    ng->prefix = LK_NAME_ANON;
    ng->next_idx = 0ULL;
    return 0u;
  }
  u8 *dst = (u8 *)(s + 32ULL);
  dst[0ULL]  = 0x5Fu; /* '_' */
  dst[1ULL]  = 0x6Bu; /* 'k' */
  dst[2ULL]  = 0x65u; /* 'e' */
  dst[3ULL]  = 0x72u; /* 'r' */
  dst[4ULL]  = 0x6Eu; /* 'n' */
  dst[5ULL]  = 0x65u; /* 'e' */
  dst[6ULL]  = 0x6Cu; /* 'l' */
  dst[7ULL]  = 0x5Fu; /* '_' */
  dst[8ULL]  = 0x66u; /* 'f' */
  dst[9ULL]  = 0x72u; /* 'r' */
  dst[10ULL] = 0x65u; /* 'e' */
  dst[11ULL] = 0x73u; /* 's' */
  dst[12ULL] = 0x68u; /* 'h' */
  dst[13ULL] = 0x00u; /* NUL */
  u64 nm = lk_name_mk_str(rt, lk_name_anon(), s);
  if (nm == 0ULL) {
    ng->prefix = LK_NAME_ANON;
    ng->next_idx = 0ULL;
    return 0u;
  }
  ng->prefix = nm;
  ng->next_idx = 0ULL;
  return 1u;
}

extern \"C\" u64 lk_lctx_find_decl(LkLocalCtx *lctx, u64 fvar_name) {
  if ((u64)lctx == 0ULL || fvar_name == 0ULL) {
    return 0ULL;
  }
  u64 h = lk_name_hash(fvar_name);
  BiPool *pool = lctx->pool;
  u64 cur = lctx->head;
  while (cur != 0ULL && lk_is_scalar(cur) == 0u) {
    if (lk_ctor_get_uint64(cur, LK_LCTX_HASH_OFF) == h) {
      u64 d = lk_ctor_get(cur, 0u);
      if (lk_name_eq(pool, lk_ctor_get(d, 1u), fvar_name) != 0u) {
        return d;
      }
    }
    cur = lk_ctor_get(cur, 1u);
  }
  return 0ULL;
}

extern \"C\" u64 lk_lctx_find_decl_fvar(LkLocalCtx *lctx, u64 e) {
  if ((u64)lctx == 0ULL || e == 0ULL || lk_is_scalar(e) != 0u) {
    return 0ULL;
  }
  if (lk_obj_tag(e) != LK_EXPR_FVAR) {
    return 0ULL;
  }
  return lk_lctx_find_decl(lctx, lk_ctor_get(e, 0u));
}

extern \"C\" u64 lk_lctx_get_type(LkLocalCtx *lctx, u64 fvar_name) {
  u64 d = lk_lctx_find_decl(lctx, fvar_name);
  if (d == 0ULL) {
    return 0ULL;
  }
  return lk_ctor_get(d, 3u);
}

extern \"C\" u32 lk_lctx_is_let_fvar(LkLocalCtx *lctx, u64 e) {
  u64 d = lk_lctx_find_decl_fvar(lctx, e);
  if (d == 0ULL) {
    return 0u;
  }
  return (lk_obj_tag(d) == LK_LDECL_LDECL) ? 1u : 0u;
}

extern \"C\" u64 lk_lctx_get_let_value(LkLocalCtx *lctx, u64 e) {
  u64 d = lk_lctx_find_decl_fvar(lctx, e);
  if (d == 0ULL || lk_obj_tag(d) != LK_LDECL_LDECL) {
    return 0ULL;
  }
  return lk_ctor_get(d, 4u);
}

/* Single ζ-reduction step for `whnf_fvar` (`type_checker.cpp:399-407,446-453 @ 6cb9bf8b09`):
   returns an owned `lk_inc`-ed let value if `e` is a let-bound `Expr.fvar`, else `0ULL`. */
extern \"C\" u64 lk_lctx_whnf_fvar(LkLocalCtx *lctx, u64 e) {
  u64 v = lk_lctx_get_let_value(lctx, e);
  if (v == 0ULL) {
    return 0ULL;
  }
  lk_inc(v);
  return v;
}

/* Validate that every entry `fvars[0..num-1]` is a valid `Expr.fvar` declared in `lctx`
   (`P1-9`). Returns `1u` if valid (including `num == 0`), `0u` on null `lctx`, null `fvars`
   (when `num > 0`), malformed entry, or unknown free variable. Callers of
   `lk_lctx_mk_binding` / `lk_lctx_mk_lambda` / `lk_lctx_mk_pi` can distinguish unknown-fvar
   (`0u`) from OOM (`1u` when `mk_binding` returns `0ULL`) with zero ABI churn. */
extern \"C\" u32 lk_lctx_validate_fvars(LkLocalCtx *lctx, u64 num, u64 *fvars) {
  if ((u64)lctx == 0ULL) {
    return 0u;
  }
  if (num == 0ULL) {
    return 1u;
  }
  if ((u64)fvars == 0ULL) {
    return 0u;
  }
  u64 k = 0ULL;
  while (k < num) {
    if (lk_lctx_find_decl_fvar(lctx, fvars[k]) == 0ULL) {
      return 0u;
    }
    k = k + 1ULL;
  }
  return 1u;
}

/* Upstream `local_ctx::mk_binding<is_lambda>` (`local_ctx.cpp:66-98`):
   abstracts `body` over `fvars[0..num-1]`, walks `i = num - 1` down to `0`, handles `ldecl`
   with `remove_dead_let` (`!remove_dead_let || has_loose_bvar(r, 0)` else
   `lower_loose_bvars(r, 1, 1)`) and `cdecl` (`mk_lam` / `mk_forall` with `user_name` and `bi`).
   Returns an owned `Expr` or `0ULL` on OOM / invalid fvar, with zero-leak RAII cleanup! */
extern \"C\" u64 lk_lctx_mk_binding(
    LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars, u64 body, u32 flags) {
  if ((u64)lctx == 0ULL || body == 0ULL) {
    return 0ULL;
  }
  /* Pre-validate every `fvars[0..num-1]` in `lctx` before invoking `lk_expr_abstract` so
     malformed or unknown free variables fail closed without allocating. */
  if (lk_lctx_validate_fvars(lctx, num, fvars) == 0u) {
    return 0ULL;
  }
  u32 is_lambda = flags & LK_LCTX_BIND_LAMBDA;
  u32 remove_dead_let = flags & LK_LCTX_BIND_REMOVE_DEAD_LET;
  BiPool *pool = lctx->pool;
  u64 r0 = lk_expr_abstract(rt, pool, body, num, fvars);
  if (r0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_r(rt, r0);
  u64 i = num;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 fv = fvars[i];
    if (fv == 0ULL || lk_is_scalar(fv) != 0u || lk_obj_tag(fv) != LK_EXPR_FVAR) {
      return 0ULL;
    }
    u64 decl = lk_lctx_find_decl(lctx, lk_ctor_get(fv, 0u));
    if (decl == 0ULL) {
      return 0ULL;
    }
    u64 uname = lk_ctor_get(decl, 2u);
    u64 dtype = lk_ctor_get(decl, 3u);
    if (lk_obj_tag(decl) == LK_LDECL_LDECL) {
      u32 keep = 1u;
      if (remove_dead_let != 0u) {
        u32 has0 = lk_expr_has_loose_bvar(rt, own_r.raw(), 0ULL);
        if (has0 == LK_RES_OOM) {
          return 0ULL;
        }
        keep = has0;
      }
      if (keep != 0u) {
        u64 atype = lk_expr_abstract(rt, pool, dtype, i, fvars);
        if (atype == 0ULL) {
          return 0ULL;
        }
        lean::scoped_obj_ref own_ty(rt, atype);
        u64 aval = lk_expr_abstract(rt, pool, lk_ctor_get(decl, 4u), i, fvars);
        if (aval == 0ULL) {
          return 0ULL;
        }
        lk_inc(uname);
        u64 next_r = lk_expr_mk_let(rt, uname, own_ty.steal(), aval, own_r.steal(), 0u);
        if (next_r == 0ULL) {
          return 0ULL;
        }
        own_r.reset(next_r);
      } else {
        u64 next_r = lk_expr_lower_loose_bvars(rt, own_r.raw(), 1ULL, 1ULL);
        if (next_r == 0ULL) {
          return 0ULL;
        }
        own_r.reset(next_r);
      }
    } else {
      u64 atype = lk_expr_abstract(rt, pool, dtype, i, fvars);
      if (atype == 0ULL) {
        return 0ULL;
      }
      u32 bi = lk_ctor_get_uint8(decl, LK_LDECL_CDECL_BI_OFF);
      lk_inc(uname);
      u64 cur_r = own_r.steal();
      u64 next_r = (is_lambda != 0u)
        ? lk_expr_mk_lam(rt, uname, atype, cur_r, bi)
        : lk_expr_mk_forall(rt, uname, atype, cur_r, bi);
      if (next_r == 0ULL) {
        return 0ULL;
      }
      own_r.reset(next_r);
    }
  }
  return own_r.steal();
}

extern \"C\" u64 lk_lctx_mk_lambda(
    LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars, u64 body, u32 remove_dead_let) {
  u32 flags = LK_LCTX_BIND_LAMBDA | ((remove_dead_let != 0u) ? LK_LCTX_BIND_REMOVE_DEAD_LET : 0u);
  return lk_lctx_mk_binding(rt, lctx, num, fvars, body, flags);
}

extern \"C\" u64 lk_lctx_mk_pi(
    LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars, u64 body, u32 remove_dead_let) {
  u32 flags = (remove_dead_let != 0u) ? LK_LCTX_BIND_REMOVE_DEAD_LET : 0u;
  return lk_lctx_mk_binding(rt, lctx, num, fvars, body, flags);
}
"

/-- Certified core subset (`23` functions depending ONLY on `lkCoreCertMod`). -/
@[expose] def lkLocalCtxCore_fns : List Fn :=
  lkLocalCtxCoreSrc_fns

/-- Extended lookup / `whnf_fvar` / `validate_fvars` / `mk_binding` subset (`11` functions). -/
@[expose] def lkLocalCtxOps_fns : List Fn :=
  lkLocalCtxOpsSrc_fns

/-- All `34` C++0 `LocalCtx` & `NameGenerator` functions. -/
@[expose] def lkLocalCtx_fns : List Fn :=
  lkLocalCtxCore_fns ++ lkLocalCtxOps_fns

/-- Closed acyclic module combining `lkCoreFullMod` + all `34` `LocalCtx` / `NameGen` functions. -/
@[expose] def lkLocalCtxFullMod : LeanQbe.T.Module :=
  { fns := lkCoreFullMod.fns ++ lkLocalCtx_fns
    externs := []
    exits := [] }

end

#guard lkLocalCtxCore_fns.length == 23
#guard lkLocalCtxOps_fns.length == 11
#guard lkLocalCtx_fns.length == 34
#guard lkLocalCtx_fns.all (fun f => f.as.length <= 6)
#guard (lkLocalCtxFullMod.fns.map Fn.name).eraseDups.length == lkLocalCtxFullMod.fns.length
#guard lkLocalCtxFullMod.checkAcyclicTrie == true

public section

theorem lkLocalCtxFullMod_checkAcyclicTrie : lkLocalCtxFullMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkLocalCtxCore_fns_wf : ∀ f ∈ lkLocalCtxCore_fns, f.Wf :=
  lkLocalCtxCoreSrc_fns_wf

theorem lkLocalCtxOps_fns_wf : ∀ f ∈ lkLocalCtxOps_fns, f.Wf :=
  lkLocalCtxOpsSrc_fns_wf

theorem lkLocalCtx_fns_wf : ∀ f ∈ lkLocalCtx_fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact lkLocalCtxCore_fns_wf f h
  · exact lkLocalCtxOps_fns_wf f h

/-! ## Pure Mathematical Models & Invariants (`<= std3`) -/

/-- Exact `UINT_MAX` rotation threshold matching upstream `util/name_generator.cpp:22`. -/
@[expose] def lkNgenUintMax : Nat := 0xFFFFFFFF

/-- Pure model of `LkNameGen` (`prefix`, `nextIdx`). -/
structure LkNameGenModel where
  pfx     : LkName
  nextIdx : Nat := 0
  deriving DecidableEq, Repr

/-- Single step of upstream `name_generator::next()` (`util/name_generator.cpp:21-30`). -/
@[expose] def lkNgenNextPure (ng : LkNameGenModel) : LkName × LkNameGenModel :=
  if ng.nextIdx == lkNgenUintMax then
    let p' := LkName.num ng.pfx lkNgenUintMax
    (LkName.num p' 0, ⟨p', 1⟩)
  else
    (LkName.num ng.pfx ng.nextIdx, ⟨ng.pfx, ng.nextIdx + 1⟩)

/-- State after `k` calls to `lkNgenNextPure`. -/
@[expose] def lkNgenAdvance (ng : LkNameGenModel) : Nat → LkNameGenModel
  | 0 => ng
  | k + 1 => (lkNgenNextPure (lkNgenAdvance ng k)).2

/-- The `k`-th generated name from `ng`. -/
@[expose] def lkNgenAt (ng : LkNameGenModel) (k : Nat) : LkName :=
  (lkNgenNextPure (lkNgenAdvance ng k)).1

/-- Depth of an `LkName` (number of `.str`/`.num` constructors). -/
@[expose] def lkNameDepth : LkName → Nat
  | .anonymous => 0
  | .str p _ => lkNameDepth p + 1
  | .num p _ => lkNameDepth p + 1

private theorem lkNgenAdvance_inv (ng0 : LkNameGenModel) (h0 : ng0.nextIdx ≤ lkNgenUintMax) :
    ∀ k : Nat,
      (lkNgenAdvance ng0 k).nextIdx ≤ lkNgenUintMax ∧
      lkNameDepth (lkNgenAdvance ng0 k).pfx * lkNgenUintMax + (lkNgenAdvance ng0 k).nextIdx =
        lkNameDepth ng0.pfx * lkNgenUintMax + ng0.nextIdx + k
  | 0 => ⟨h0, by dsimp only [lkNgenAdvance]; omega⟩
  | k + 1 => by
    obtain ⟨hle, heq⟩ := lkNgenAdvance_inv ng0 h0 k
    dsimp only [lkNgenAdvance, lkNgenNextPure]
    by_cases hmax : (lkNgenAdvance ng0 k).nextIdx == lkNgenUintMax
    · rw [ite_eq_left (by simp [hmax])]
      have hidx : (lkNgenAdvance ng0 k).nextIdx = lkNgenUintMax := by
        simpa [beq_iff_eq] using hmax
      refine ⟨by dsimp only; decide, ?_⟩
      dsimp only [lkNameDepth]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [ite_eq_right (by simp [hmax])]
      have hne : (lkNgenAdvance ng0 k).nextIdx ≠ lkNgenUintMax := by
        simpa [beq_iff_eq] using hmax
      dsimp only
      exact ⟨by omega, by omega⟩

/-- **Global Monotonicity / Uniqueness Theorem for `LkNameGen` (`<= std3`):**
For ANY starting `ng0` (`ng0.nextIdx ≤ UINT_MAX`) and ANY two distinct step indices `k₁ ≠ k₂`,
`lkNgenAt ng0 k₁ ≠ lkNgenAt ng0 k₂` — even across arbitrarily many `UINT_MAX` prefix rotations! -/
theorem lkNgenAt_injective (ng0 : LkNameGenModel) (h0 : ng0.nextIdx ≤ lkNgenUintMax)
    {k₁ k₂ : Nat} (hne : k₁ ≠ k₂) :
    lkNgenAt ng0 k₁ ≠ lkNgenAt ng0 k₂ := by
  intro heq
  obtain ⟨hle1, hpos1⟩ := lkNgenAdvance_inv ng0 h0 k₁
  obtain ⟨hle2, hpos2⟩ := lkNgenAdvance_inv ng0 h0 k₂
  have hAt : ∀ (st : LkNameGenModel), st.nextIdx ≤ lkNgenUintMax →
      ∃ p i, (lkNgenNextPure st).1 = LkName.num p i ∧
        i < lkNgenUintMax ∧
        lkNameDepth p * lkNgenUintMax + i = lkNameDepth st.pfx * lkNgenUintMax + st.nextIdx := by
    intro st hle
    unfold lkNgenNextPure
    by_cases hmax : st.nextIdx == lkNgenUintMax
    · rw [ite_eq_left (by simp [hmax])]
      have hidx : st.nextIdx = lkNgenUintMax := by simpa [beq_iff_eq] using hmax
      refine ⟨LkName.num st.pfx lkNgenUintMax, 0, rfl, by decide, ?_⟩
      dsimp only [lkNameDepth]
      rw [Nat.add_mul, Nat.one_mul, hidx]; omega
    · rw [ite_eq_right (by simp [hmax])]
      have hne' : st.nextIdx ≠ lkNgenUintMax := by simpa [beq_iff_eq] using hmax
      exact ⟨st.pfx, st.nextIdx, rfl, by omega, rfl⟩
  obtain ⟨p1, i1, h1, _, hd1⟩ := hAt (lkNgenAdvance ng0 k₁) hle1
  obtain ⟨p2, i2, h2, _, hd2⟩ := hAt (lkNgenAdvance ng0 k₂) hle2
  unfold lkNgenAt at heq
  rw [h1, h2] at heq
  injection heq with hp hi
  subst hp; subst hi
  omega

/-- Pure model of Lean `4.37.0` `LocalDecl` (`cdecl` vs `ldecl`). -/
inductive LkLocalDeclModel where
  | cdecl (index : Nat) (fvarId userName : LkName) (type : LkExpr) (bi : LkBinderInfo)
  | ldecl (index : Nat) (fvarId userName : LkName) (type val : LkExpr)
  deriving DecidableEq, Repr

@[expose] def LkLocalDeclModel.fvarId : LkLocalDeclModel → LkName
  | .cdecl _ fid _ _ _ => fid
  | .ldecl _ fid _ _ _ => fid

@[expose] def LkLocalDeclModel.userName : LkLocalDeclModel → LkName
  | .cdecl _ _ un _ _ => un
  | .ldecl _ _ un _ _ => un

@[expose] def LkLocalDeclModel.type : LkLocalDeclModel → LkExpr
  | .cdecl _ _ _ ty _ => ty
  | .ldecl _ _ _ ty _ => ty

@[expose] def LkLocalDeclModel.value? : LkLocalDeclModel → Option LkExpr
  | .cdecl _ _ _ _ _ => none
  | .ldecl _ _ _ _ val => some val

@[expose] def LkLocalDeclModel.binderInfo : LkLocalDeclModel → LkBinderInfo
  | .cdecl _ _ _ _ bi => bi
  | .ldecl _ _ _ _ _ => .default

/-- Pure persistent local context (`head`-first cons list matching `LkLocalCtx`). -/
abbrev LkLocalCtxModel : Type := List LkLocalDeclModel

/-- Pure `find_local_decl` matching `lk_lctx_find_decl` (most recent binding wins). -/
@[expose] def lkLctxFindPure (lctx : LkLocalCtxModel) (fid : LkName) : Option LkLocalDeclModel :=
  lctx.find? (fun d => d.fvarId == fid)

/-- Pure `is_let_fvar` matching `lk_lctx_is_let_fvar`. -/
@[expose] def lkLctxIsLetFVarPure (lctx : LkLocalCtxModel) : LkExpr → Bool
  | .fvar fid =>
    match lkLctxFindPure lctx fid with
    | some (.ldecl _ _ _ _ _) => true
    | _ => false
  | _ => false

/-- Pure `get_let_value` matching `lk_lctx_get_let_value` / `whnf_fvar`. -/
@[expose] def lkLctxGetLetValuePure (lctx : LkLocalCtxModel) : LkExpr → Option LkExpr
  | .fvar fid =>
    match lkLctxFindPure lctx fid with
    | some (.ldecl _ _ _ _ val) => some val
    | _ => none
  | _ => none

/-- Pure `Expr.hasLooseBVar` matching `lk_expr_has_loose_bvar`. -/
@[expose] def lkExprHasLooseBVarPure : LkExpr → Nat → Bool
  | .bvar i, idx => i == idx
  | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => false
  | .app f a, idx => lkExprHasLooseBVarPure f idx || lkExprHasLooseBVarPure a idx
  | .lam _ ty b _, idx | .forallE _ ty b _, idx =>
      lkExprHasLooseBVarPure ty idx || lkExprHasLooseBVarPure b (idx + 1)
  | .letE _ ty val b _, idx =>
      lkExprHasLooseBVarPure ty idx || lkExprHasLooseBVarPure val idx ||
      lkExprHasLooseBVarPure b (idx + 1)
  | .mdata _ inner, idx | .proj _ _ inner, idx => lkExprHasLooseBVarPure inner idx

/-- Pure binder-wrapping loop matching `local_ctx::mk_binding` (`local_ctx.cpp:68-89`). -/
@[expose] def lkLctxMkBindingLoop (lctx : LkLocalCtxModel) (isLambda removeDeadLet : Bool)
    (fvars : List LkExpr) : Nat → LkExpr → Option LkExpr
  | 0, r => some r
  | i + 1, r =>
    match fvars[i]? with
    | some (.fvar fid) =>
      match lkLctxFindPure lctx fid with
      | none => none
      | some (.ldecl _ _ uname dtype dval) =>
        if !removeDeadLet || lkExprHasLooseBVarPure r 0 then
          let pfx := fvars.take i
          let ty := dtype.abstractPure 0 pfx
          let vl := dval.abstractPure 0 pfx
          lkLctxMkBindingLoop lctx isLambda removeDeadLet fvars i (.letE uname ty vl r false)
        else
          lkLctxMkBindingLoop lctx isLambda removeDeadLet fvars i (r.lowerLooseBVarsPure 1 1)
      | some (.cdecl _ _ uname dtype bi) =>
        let ty := dtype.abstractPure 0 (fvars.take i)
        let r' := if isLambda then .lam uname ty r bi else .forallE uname ty r bi
        lkLctxMkBindingLoop lctx isLambda removeDeadLet fvars i r'
    | _ => none

/-- Pure `lk_lctx_validate_fvars`: `true` iff every entry is an `Expr.fvar` declared in `lctx`. -/
@[expose] def lkLctxValidateFvarsPure (lctx : LkLocalCtxModel) (fvars : List LkExpr) : Bool :=
  fvars.all fun
    | .fvar fid => (lkLctxFindPure lctx fid).isSome
    | _ => false

/-- Pure `local_ctx::mk_binding` (`local_ctx.cpp:66-98`). -/
@[expose] def lkLctxMkBindingPure (lctx : LkLocalCtxModel) (isLambda removeDeadLet : Bool)
    (fvars : List LkExpr) (body : LkExpr) : Option LkExpr :=
  lkLctxMkBindingLoop lctx isLambda removeDeadLet fvars fvars.length (body.abstractPure 0 fvars)

private theorem lkLctxMkBindingLoop_none_of_bad (lctx : LkLocalCtxModel)
    (isLambda removeDeadLet : Bool) (fvars : List LkExpr) :
    ∀ (k : Nat) (r : LkExpr),
      (∃ j < k, match fvars[j]? with
        | some (.fvar fid) => lkLctxFindPure lctx fid = none
        | _ => True) →
      lkLctxMkBindingLoop lctx isLambda removeDeadLet fvars k r = none
  | 0, _, ⟨_, hlt, _⟩ => by omega
  | k + 1, r, ⟨j, hlt, hbad⟩ => by
    unfold lkLctxMkBindingLoop
    by_cases hjk : j = k
    · subst hjk
      cases hget : fvars[j]? with
      | none => rfl
      | some e =>
        rw [hget] at hbad
        cases e with
        | fvar fid =>
          dsimp only at hbad
          simp [hbad]
        | _ => rfl
    · have hjlt : j < k := by omega
      cases hget : fvars[k]? with
      | none => rfl
      | some e =>
        cases e with
        | fvar fid =>
          cases hfind : lkLctxFindPure lctx fid with
          | none => simp [hfind]
          | some d =>
            cases d with
            | cdecl idx fid' uname dtype bi =>
              simp only [hfind]
              exact lkLctxMkBindingLoop_none_of_bad lctx isLambda removeDeadLet fvars k _
                ⟨j, hjlt, hbad⟩
            | ldecl idx fid' uname dtype dval =>
              simp only [hfind]
              split <;>
                exact lkLctxMkBindingLoop_none_of_bad lctx isLambda removeDeadLet fvars k _
                  ⟨j, hjlt, hbad⟩
        | _ => rfl

/-- If `lkLctxValidateFvarsPure lctx fvars = false`, then `lkLctxMkBindingPure` returns `none`. -/
theorem lkLctxMkBindingPure_none_of_not_valid (lctx : LkLocalCtxModel)
    (isLambda removeDeadLet : Bool) (fvars : List LkExpr) (body : LkExpr)
    (hinv : lkLctxValidateFvarsPure lctx fvars = false) :
    lkLctxMkBindingPure lctx isLambda removeDeadLet fvars body = none := by
  unfold lkLctxValidateFvarsPure at hinv
  rw [List.all_eq_false] at hinv
  rcases hinv with ⟨e, hmem, hnot⟩
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
  apply lkLctxMkBindingLoop_none_of_bad
  refine ⟨j, hj, ?_⟩
  rw [List.getElem?_eq_getElem hj, hget]
  cases e with
  | fvar fid =>
    dsimp only at hnot ⊢
    cases hfind : lkLctxFindPure lctx fid with
    | none => rfl
    | some _ => simp [hfind] at hnot
  | _ => trivial

/-- Single dead `let` removal theorem: if `body` does not mention `x`, then
`mk_binding (removeDeadLet := true) [fvar x] body` drops the dead `let` completely and returns
`body` (assuming `body` has no loose bvars `>= 1`, e.g. `body` is closed)! -/
theorem lkLctxMkBindingPure_deadLet_single (lctx : LkLocalCtxModel) (isLambda : Bool)
    (fid uname : LkName) (idx : Nat) (ty val body : LkExpr)
    (hfind : lkLctxFindPure lctx fid = some (.ldecl idx fid uname ty val))
    (habs : body.abstractPure 0 [.fvar fid] = body)
    (hno0 : lkExprHasLooseBVarPure body 0 = false)
    (hlow : body.lowerLooseBVarsPure 1 1 = body) :
    lkLctxMkBindingPure lctx isLambda true [.fvar fid] body = some body := by
  unfold lkLctxMkBindingPure lkLctxMkBindingLoop
  simp [habs, hfind, hno0, hlow]
  rfl

/-- Single live `let` preservation theorem: if `bvar 0` occurs loose after abstracting `x`,
`mk_binding (removeDeadLet := true) [fvar x] body` keeps the `letE` binder! -/
theorem lkLctxMkBindingPure_liveLet_single (lctx : LkLocalCtxModel) (isLambda : Bool)
    (fid uname : LkName) (idx : Nat) (ty val body : LkExpr)
    (hfind : lkLctxFindPure lctx fid = some (.ldecl idx fid uname ty val))
    (hhas0 : lkExprHasLooseBVarPure (body.abstractPure 0 [.fvar fid]) 0 = true) :
    lkLctxMkBindingPure lctx isLambda true [.fvar fid] body =
      some (.letE uname (ty.abstractPure 0 []) (val.abstractPure 0 [])
        (body.abstractPure 0 [.fvar fid]) false) := by
  unfold lkLctxMkBindingPure lkLctxMkBindingLoop
  simp [hfind, hhas0]
  rfl

end

private theorem lkLocalCtx_std3_bundle : True := by
  let _ := @lkLocalCtxFullMod_checkAcyclicTrie
  let _ := @lkLocalCtx_fns_wf
  let _ := @lkNgenAt_injective
  let _ := @lkLctxMkBindingPure_deadLet_single
  let _ := @lkLctxMkBindingPure_liveLet_single
  let _ := @lkLctxMkBindingPure_none_of_not_valid
  trivial

#assert_std3 lkLocalCtx_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
