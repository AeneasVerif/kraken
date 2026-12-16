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
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.Core.ForEach
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
public import LeanQbe.T.Examples.LeanKernel.Env.Inductive
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Scc
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Logic.CanonicalEnv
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
meta import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
meta import LeanQbe.T.Examples.LeanKernel.Core.Replace
meta import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
meta import LeanQbe.T.Examples.LeanKernel.Core.Abstract
meta import LeanQbe.T.Examples.LeanKernel.Core.ForEach
meta import LeanQbe.T.Examples.LeanKernel.Env.Decl
meta import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
meta import LeanQbe.T.Examples.LeanKernel.Env.Environment
meta import LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
meta import LeanQbe.T.Examples.LeanKernel.Env.Inductive
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase 2 Nested Inductives & Full Entrypoint (`Env/InductiveNested`, Wave 4 `c0++1` 1:1 Port)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `0` `stackalloc`, `0` `.exit`,
acyclic, `<= 6` args, `<= std3`) `c0++1` (`contextParam` `LkRuntime *__lk_rt`) 1:1 port of
upstream Lean `4.38.0` (`6cb9bf8b09`) `src/kernel/inductive.cpp` lines `880-1356`:
1. **`class elim_nested_inductive_fn` (`inductive.cpp:979-1180`)**:
   - Worklist loop (`qhead < new_types.size`), `is_nested_inductive_app`, `replace_if_nested`
     (closing `P1-14` sites 6 & 7 via explicit lparam-length validation vs OOM, using
     `lk_name_replace_prefix` from `Core/Name`, `ind_lctx_mk_pi` with `lk_lctx_validate_fvars`,
     and preserving all 5 Lean `4.38.0` flags with `has_eta = false` on `auxJ`), single-pointer
     `[ctx]` capture (`<= 6` slots, `0` `.exit`) at `replace_all_nested`.
2. **`class elim_nested_inductive_result` (`inductive.cpp:881-970, 1191-1217, 1267-1353`)**:
   - Single canonical `find_aux_rec_idx` (deleting duplicate `entry_find_aux_rec_idx`),
     `restore_constructor_name` (`lk_name_replace_prefix`), `restore_nested` (single-pointer
     `[ctx]` capture, `<= 6` slots, `0` `.exit`), `mk_aux_rec_name_map`, `process_rec`,
     `check_aux2nested_params`, and `post_checks`.
3. **Top-Level `lean::env_add_inductive` & `lk_env_add_inductive` (`inductive.cpp:1235-1356`)**:
   - `lk_is_scalar(nparams)` guard (`P1-16`), `precheck_decl` (`P0-B13`), `nnested == 0` fast
     path, throwaway `EnvBox` (`lk_env_clone_for_nested` copying `upstream_env`/`upstream_gen`
     after replaying `src->entries`, `P1-16`), `.sroa` `ScopedEnvRollback` (backed by
     `lkC0pp1Util_fns`'s `lk_env_erase_vec`), and 4.38.0 2-pass restoration (`InductiveVal`s ->
     `m_aux2nested` check BEFORE ctors/recs exist -> `ConstructorVal`s/`RecursorVal`s ->
     `post_checks`, `P0-B14`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveNested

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
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ForEach
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx

-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then
    throwError "Env.InductiveNested leaked forbidden imports: {bad.toList}"

public section

cpp0_header! "lk_inductive_nested.hpp" "
#ifndef LK_INDUCTIVE_NESTED_HPP
#define LK_INDUCTIVE_NESTED_HPP

#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"
#include \"lk_replace_cpp.hpp\"

/* Heap-allocated Phase 2 nested elimination + restoration state (zero stackalloc). */
struct LkNestedState {
  LkRuntime   *rt;
  BiPool      *pool;
  LkEnv       *env;
  LkIndTcOps  *ops;
  LkNameGen    ngen;
  LkLocalCtx   params_lctx;
  u64          lparams;
  u64          nparams;
  u32          is_unsafe;
  u32          safety;
  u64          lvls;
  u64          g_nested;
  u64          next_idx;
  u64          orig_ntypes;
  LkIndObjVec  params;
  LkIndObjVec  nested_exprs;
  LkIndObjVec  nested_aux_names;
  LkIndObjVec  new_types;
  LkIndObjVec  aux_rec_old_names;
  LkIndObjVec  aux_rec_new_names;
  LkIndObjVec  new_rec_names;
  LkIndObjVec  restored_names;
};

/* Single-pointer capture contexts keeping `replace_tpl_all` at `6 <= 6` slots & 0 `.exit`. */
struct LkNestedElimCtx {
  LkNestedState *st;
  LkLocalCtx    *lctx;
  LkIndObjVec   *As;
  u32            err;
  u32            _pad;
};

struct LkNestedRestoreCtx {
  LkNestedState *st;
  LkEnv         *aux_env;
  LkIndObjVec   *As;
  u32            use_rec_map;
  u32            err;
};

static_assert(sizeof(LkNestedElimCtx) == 32ULL, \"LkNestedElimCtx must be 32 bytes\");
static_assert(sizeof(LkNestedRestoreCtx) == 32ULL, \"LkNestedRestoreCtx must be 32 bytes\");

extern \"C\" {
  void lk_nested_state_destroy(LkNestedState *st, u32 do_rollback);
  LkNestedState * lk_nested_state_new(LkRuntime *rt, BiPool *pool, LkEnv *env,
      u64 decl, LkIndTcOps *ops);
  LkEnv * lk_env_clone_for_nested(LkRuntime *rt, BiPool *pool, LkEnv *src);
  void lk_nested_env_delete(LkRuntime *rt, LkEnv *env);
  u32 lk_env_add_inductive(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, LkIndTcOps *ops);
}

namespace lean {

/* 8B `.regHandle` RAII owner for throwaway `aux_env` (`LkEnv *`, u64 handle: 0 stackalloc). */
class EnvBox {
private:
  u64 m_raw;
public:
  inline EnvBox() : m_raw(0ULL) {}
  inline EnvBox(u64 p, u32 _tag) : m_raw(p) { (void)_tag; }
  EnvBox(const EnvBox &) = delete;
  EnvBox & operator=(const EnvBox &) = delete;
  inline EnvBox(EnvBox && o) : m_raw(o.m_raw) { o.m_raw = 0ULL; }
  inline EnvBox & operator=(EnvBox && o) {
    if (this != &o) {
      lk_nested_env_delete(__lk_rt, reinterpret_cast<LkEnv *>(m_raw));
      m_raw = o.m_raw;
      o.m_raw = 0ULL;
    }
    return *this;
  }
  inline ~EnvBox() { lk_nested_env_delete(__lk_rt, reinterpret_cast<LkEnv *>(m_raw)); }
  inline LkEnv * ptr(void) const { return reinterpret_cast<LkEnv *>(m_raw); }
};
static_assert(sizeof(EnvBox) == 8ULL, \"EnvBox must be 8B .regHandle\");

/* 8B `.regHandle` RAII owner for heap `LkNestedState *` (u64 handle: 0 stackalloc). */
class NestedStateBox {
private:
  u64 m_raw;
public:
  inline NestedStateBox() : m_raw(0ULL) {}
  inline NestedStateBox(u64 p, u32 _tag) : m_raw(p) { (void)_tag; }
  NestedStateBox(const NestedStateBox &) = delete;
  NestedStateBox & operator=(const NestedStateBox &) = delete;
  inline NestedStateBox(NestedStateBox && o) : m_raw(o.m_raw) { o.m_raw = 0ULL; }
  inline NestedStateBox & operator=(NestedStateBox && o) {
    if (this != &o) {
      lk_nested_state_destroy(reinterpret_cast<LkNestedState *>(m_raw), 0u);
      m_raw = o.m_raw;
      o.m_raw = 0ULL;
    }
    return *this;
  }
  inline ~NestedStateBox() {
    lk_nested_state_destroy(reinterpret_cast<LkNestedState *>(m_raw), 0u);
  }
  inline LkNestedState * ptr(void) const { return reinterpret_cast<LkNestedState *>(m_raw); }
};
static_assert(sizeof(NestedStateBox) == 8ULL, \"NestedStateBox must be 8B .regHandle\");

/* Upstream `struct elim_nested_inductive_fn` (`src/kernel/inductive.cpp:979-1180 @ 6cb9bf8b09`).
   Standard-layout `.memOnly` view overlaid directly on heap `LkNestedState` (0 stackalloc). */
class elim_nested_inductive_fn {
public:
  LkNestedState m_s;

  expected<name, KernelErr> mk_unique_name(bname n);
  expected<expr, KernelErr> replace_params(bexpr e, LkIndObjVec *As);
  expected<optional<u64>, KernelErr> is_nested_inductive_app(bexpr e);
  expected<expr, KernelErr> instantiate_pi_params(bexpr e, u64 nparams, u64 *args);
  expected<optional<expr>, KernelErr> replace_if_nested(
      LkLocalCtx *lctx, LkIndObjVec *As, bexpr e);
  expected<expr, KernelErr> replace_all_nested(
      LkLocalCtx *lctx, LkIndObjVec *As, bexpr e);
  expected<expr, KernelErr> get_params(
      bexpr type, LkLocalCtx *lctx, LkIndObjVec *out_params);
  expected<declaration, KernelErr> run(void);
};
static_assert(offsetof(elim_nested_inductive_fn, m_s) == 0ULL, \"elim_nested_inductive_fn.s\");

/* Upstream `struct elim_nested_inductive_result` (`src/kernel/inductive.cpp:881-970 @ 6cb9bf8b09`)
   + post-restoration helpers (`1191-1217, 1267-1353`). Single canonical `find_aux_rec_idx`! */
class elim_nested_inductive_result {
public:
  LkNestedState m_s;

  optional<u64> find_aux_idx(bname aux_name);
  optional<u64> find_aux_rec_idx(bname rec_name);
  expected<void, KernelErr> add_const_tracked(bcinfo ci, bname nm);
  expected<name, KernelErr> restore_constructor_name(LkEnv *aux_env, bname cnstr_name);
  expected<optional<expr>, KernelErr> restore_nested_step(
      LkNestedRestoreCtx *ctx, bexpr t);
  expected<expr, KernelErr> restore_nested(bexpr e, LkEnv *aux_env, u32 use_rec_map);
  expected<void, KernelErr> mk_aux_rec_name_map(LkEnv *aux_env, bdecl orig_decl);
  expected<void, KernelErr> process_rec(
      LkEnv *aux_env, bname rec_name, blist all_ind_names);
  expected<void, KernelErr> check_aux2nested_params(bdecl orig_decl);
  expected<void, KernelErr> post_checks(bdecl orig_decl);
};
static_assert(offsetof(elim_nested_inductive_result, m_s) == 0ULL, \"nested_result.s\");

expected<void, KernelErr> env_add_inductive(
    BiPool *pool, LkEnv *env, bdecl decl, LkIndTcOps *ops);

} // namespace lean

#endif
"

/-! ## 1. `LkNestedState` Lifecycle & `elim_nested_inductive_fn` (`inductive.cpp:979-1180`) -/

lk_c0pp1! lkIndNestedStateSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive_nested.hpp\"

/* Tear down `LkNestedState` with optional reverse-order env rollback. */
extern \"C\" void lk_nested_state_destroy(LkNestedState *st, u32 do_rollback) {
  if ((u64)st == 0ULL) {
    return;
  }
  LkRuntime *rt = st->rt;
  if (do_rollback != 0u) {
    lk_env_erase_vec(rt, st->pool, st->env, &st->restored_names);
  }
  lk_ind_objvec_destroy(rt, &st->restored_names);
  lk_ind_objvec_destroy(rt, &st->new_rec_names);
  lk_ind_objvec_destroy(rt, &st->aux_rec_new_names);
  lk_ind_objvec_destroy(rt, &st->aux_rec_old_names);
  lk_ind_objvec_destroy(rt, &st->new_types);
  lk_ind_objvec_destroy(rt, &st->nested_aux_names);
  lk_ind_objvec_destroy(rt, &st->nested_exprs);
  lk_ind_objvec_destroy(rt, &st->params);
  lk_dec(rt, st->g_nested);
  lk_dec(rt, st->lvls);
  lk_lctx_destroy(rt, &st->params_lctx);
  lk_ngen_destroy(rt, &st->ngen);
  c0_mheap_free(&rt->mh, (u64)st);
}

/* Upstream: src/kernel/inductive.cpp:990-993,1147 @ 6cb9bf8b09 (elim_nested_inductive_fn ctor)
   [DIV-ALLOC] [DIV-NOGLOB] Checks `lk_is_scalar(nparams)` before unboxing (`P1-16`). */
extern \"C\" LkNestedState * lk_nested_state_new(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, LkIndTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  lean::bdecl bd(decl);
  u64 np_obj = bd.induct_nparams_raw();
  if (lk_is_scalar(np_obj) == 0u) {
    return (LkNestedState *)0ULL;
  }
  u64 raw = c0_mheap_malloc(&__lk_rt->mh, sizeof(LkNestedState));
  if (raw == 0ULL) {
    return (LkNestedState *)0ULL;
  }
  LkNestedState *st = (LkNestedState *)raw;
  st->rt = __lk_rt;
  st->pool = pool;
  st->env = env;
  st->ops = ops;
  st->ngen.prefix = LK_NAME_ANON;
  st->ngen.next_idx = 0ULL;
  lk_lctx_init(&st->params_lctx, pool);
  st->lparams = bd.induct_lparams().raw();
  st->nparams = lk_unbox(np_obj);
  st->is_unsafe = bd.is_unsafe_induct() ? 1u : 0u;
  st->safety = (st->is_unsafe != 0u) ? LK_SAFETY_UNSAFE : LK_SAFETY_SAFE;
  st->lvls = LK_LIST_NIL;
  st->g_nested = LK_NAME_ANON;
  st->next_idx = 1ULL;
  st->orig_ntypes = 0ULL;
  lk_ind_objvec_init(&st->params);
  lk_ind_objvec_init(&st->nested_exprs);
  lk_ind_objvec_init(&st->nested_aux_names);
  lk_ind_objvec_init(&st->new_types);
  lk_ind_objvec_init(&st->aux_rec_old_names);
  lk_ind_objvec_init(&st->aux_rec_new_names);
  lk_ind_objvec_init(&st->new_rec_names);
  lk_ind_objvec_init(&st->restored_names);
  u64 pfx_raw = lk_ind_mk_nested_fresh_name(__lk_rt);
  if (pfx_raw == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return (LkNestedState *)0ULL;
  }
  {
    lean::name pfx = lean::name::adopt(pfx_raw);
    lk_ngen_init(&st->ngen, pfx.raw());
  }
  u64 gn = lk_ind_mk_nested_name(__lk_rt);
  if (gn == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return (LkNestedState *)0ULL;
  }
  st->g_nested = gn;
  u64 lvls = lk_level_lparams_to_levels(__lk_rt, st->lparams);
  if (lvls == 0ULL) {
    lk_nested_state_destroy(st, 0u);
    return (LkNestedState *)0ULL;
  }
  st->lvls = lvls;
  lean::blist ts = bd.induct_types();
  while (ts.is_cons()) {
    if (lk_ind_objvec_push_borrowed(__lk_rt, &st->new_types, ts.head_raw()) == 0u) {
      lk_nested_state_destroy(st, 0u);
      return (LkNestedState *)0ULL;
    }
    ts = ts.tail();
  }
  st->orig_ntypes = st->new_types.size;
  return st;
}

/* Clone `LkEnv` for throwaway `aux_env`; copies `upstream_env`/`upstream_gen` AFTER replaying
   `src->entries` (`P1-16`) so local entries never collide with upstream lookup during replay! */
extern \"C\" LkEnv * lk_env_clone_for_nested(LkRuntime *rt, BiPool *pool, LkEnv *src) {
  u64 raw = c0_mheap_malloc(&rt->mh, sizeof(LkEnv));
  if (raw == 0ULL) {
    return (LkEnv *)0ULL;
  }
  LkEnv *dst = (LkEnv *)raw;
  lk_env_init(dst, src->trust_level);
  dst->quot_init = src->quot_init & LK_ENV_FLAG_QUOT_INIT;
  if (src->cap != 0ULL && (u64)src->entries != 0ULL) {
    u64 i = 0ULL;
    while (i < src->cap) {
      if ((src->entries[i].state & LK_SLOT_STATE_MASK) == LK_SLOT_USED) {
        u32 rc = lk_env_add_const(rt, pool, dst, src->entries[i].cinfo);
        if (rc != LK_ENV_OK) {
          lk_env_destroy(rt, dst);
          c0_mheap_free(&rt->mh, raw);
          return (LkEnv *)0ULL;
        }
      }
      i = i + 1ULL;
    }
  }
  dst->upstream_env = src->upstream_env;
  dst->upstream_gen = src->upstream_gen;
  return dst;
}

extern \"C\" void lk_nested_env_delete(LkRuntime *rt, LkEnv *env) {
  if ((u64)env == 0ULL) {
    return;
  }
  lk_env_destroy(rt, env);
  c0_mheap_free(&rt->mh, (u64)env);
}
"

lk_c0pp1! lkIndNestedElimSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive_nested.hpp\"

namespace lean {

/* Upstream: src/kernel/inductive.cpp:995-1001 @ 6cb9bf8b09 (mk_unique_name) [DIV-EXN]. */
expected<name, KernelErr> elim_nested_inductive_fn::mk_unique_name(bname n) {
  while (1) {
    u64 idx = m_s.next_idx;
    m_s.next_idx = idx + 1ULL;
    TRY(name r, adopt_ind_name(lk_name_append_index_after(__lk_rt, n.raw(), idx)));
    if (lk_env_contains(m_s.pool, m_s.env, r.raw()) == 0u) {
      return expected<name, KernelErr>::ok(std::move(r));
    }
  }
  return expected<name, KernelErr>::err(LK_IND_ERR_OOM);
}

/* Upstream: src/kernel/inductive.cpp:1007-1010 @ 6cb9bf8b09 (replace_params) [DIV-EXN]. */
expected<expr, KernelErr> elim_nested_inductive_fn::replace_params(
    bexpr e, LkIndObjVec *As) {
  TRY(expr abs, adopt_ind_expr(
    lk_expr_abstract(__lk_rt, m_s.pool, e.raw(), As->size, As->data)));
  return adopt_ind_expr(
    lk_expr_instantiate_rev(__lk_rt, abs.raw(), m_s.params.size, m_s.params.data));
}

/* Upstream: src/kernel/inductive.cpp:1017-1049 @ 6cb9bf8b09 (is_nested_inductive_app)
   [DIV-EXN] Returns borrowed `InductiveVal` pointer wrapped in `optional<u64>`. */
expected<optional<u64>, KernelErr> elim_nested_inductive_fn::is_nested_inductive_app(
    bexpr e) {
  if (!e.is_app()) {
    return expected<optional<u64>, KernelErr>::ok(std::nullopt);
  }
  bexpr fn = e.get_app_fn();
  if (!fn.is_const()) {
    return expected<optional<u64>, KernelErr>::ok(std::nullopt);
  }
  bcinfo info(lk_env_find_rt(__lk_rt, m_s.pool, m_s.env, fn.const_name().raw()));
  if (info.is_null() || !info.is_induct()) {
    return expected<optional<u64>, KernelErr>::ok(std::nullopt);
  }
  binduct_val ival = info.to_induct_val();
  u64 i_nparams = ival.nparams_u64();
  TRY(IndVecBox args, IndVecBox::create());
  if (lk_ind_get_app_args(__lk_rt, e.raw(), args.ptr()) == 0ULL) {
    return expected<optional<u64>, KernelErr>::err(LK_IND_ERR_OOM);
  }
  if (i_nparams > args.size()) {
    return expected<optional<u64>, KernelErr>::ok(std::nullopt);
  }
  u32 is_nested = 0u;
  u32 loose_bvars = 0u;
  LkNestedState *st = &m_s;
  u64 i = 0ULL;
  while (i < i_nparams) {
    bexpr arg(args.get(i));
    if (arg.has_loose_bvars()) {
      loose_bvars = 1u;
    }
    u64 found = find_tpl(__lk_rt, arg.raw(), [st](u64 t, u64) -> bool {
      if (lk_obj_tag(t) != LK_EXPR_CONST) {
        return false;
      }
      u64 nm = lk_ctor_get(t, 0u);
      u64 k = 0ULL;
      while (k < st->new_types.size) {
        if (lk_name_eq(st->pool, nm, lk_indtype_name(st->new_types.data[k])) != 0u) {
          return true;
        }
        k = k + 1ULL;
      }
      return false;
    });
    if (found == LK_FIND_OOM) {
      return expected<optional<u64>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    if (found != 0ULL) {
      is_nested = 1u;
    }
    i = i + 1ULL;
  }
  if (is_nested == 0u) {
    return expected<optional<u64>, KernelErr>::ok(std::nullopt);
  }
  if (loose_bvars != 0u) {
    return expected<optional<u64>, KernelErr>::err(LK_IND_ERR_NESTED_LOOSE_BV);
  }
  return expected<optional<u64>, KernelErr>::ok(optional<u64>(ival.raw()));
}

/* Upstream: src/kernel/inductive.cpp:1051-1057 @ 6cb9bf8b09 (instantiate_pi_params) [DIV-EXN]. */
expected<expr, KernelErr> elim_nested_inductive_fn::instantiate_pi_params(
    bexpr e, u64 nparams, u64 *args) {
  bexpr cur = e;
  u64 i = 0ULL;
  while (i < nparams) {
    if (!cur.is_pi()) {
      return expected<expr, KernelErr>::err(LK_IND_ERR_INVALID);
    }
    cur = cur.binding_body();
    i = i + 1ULL;
  }
  return adopt_ind_expr(lk_expr_instantiate_rev(__lk_rt, cur.raw(), nparams, args));
}

/* Upstream: src/kernel/inductive.cpp:1060-1128 @ 6cb9bf8b09 (replace_if_nested)
   [DIV-EXN] [DIV-ALLOC] Closes `P1-14` sites 6-7 (lparams-length vs OOM), uses
   `lk_name_replace_prefix`, `ind_lctx_mk_pi`, and preserves 4.38.0 flags (`has_eta = false`). */
expected<optional<expr>, KernelErr> elim_nested_inductive_fn::replace_if_nested(
    LkLocalCtx *lctx, LkIndObjVec *As, bexpr e) {
  TRY(optional<u64> ival_opt, is_nested_inductive_app(e));
  if (!ival_opt.has_value()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  binduct_val ival(ival_opt.value_unchecked());
  TRY(IndVecBox args, IndVecBox::create());
  u64 fn_raw = lk_ind_get_app_args(__lk_rt, e.raw(), args.ptr());
  if (fn_raw == 0ULL) {
    return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
  }
  bexpr fn(fn_raw);
  bname i_name = fn.const_name();
  blist i_lvls = fn.const_levels();
  u64 i_nparams = ival.nparams_u64();
  u64 extra = args.size() - i_nparams;
  TRY(expr i_as, adopt_ind_expr(lk_ind_mk_app_borrowed(__lk_rt, fn.raw(), i_nparams, args.data())));
  TRY(expr i_params, replace_params(i_as.ref(), As));
  u64 k = 0ULL;
  while (k < m_s.nested_exprs.size) {
    u32 eq = lk_expr_eqv(__lk_rt, m_s.pool, m_s.nested_exprs.data[k], i_params.raw());
    if (eq == LK_RES_OOM) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    if (eq == 1u) {
      bname aux_nm(m_s.nested_aux_names.data[k]);
      lk_inc(m_s.lvls);
      TRY(expr a0, adopt_ind_expr(lk_expr_mk_const(__lk_rt, aux_nm.inc_raw(), m_s.lvls)));
      TRY(expr aux_i, adopt_ind_expr(lk_ind_mk_app_n(__lk_rt, a0.steal(), As->size, As->data)));
      if (extra > 0ULL) {
        TRY(expr a2, adopt_ind_expr(
          lk_ind_mk_app_n(__lk_rt, aux_i.steal(), extra, args.data() + i_nparams)));
        aux_i = std::move(a2);
      }
      return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(aux_i)));
    }
    k = k + 1ULL;
  }

  /* Not yet seen: copy every inductive `J` in `I_val.all` into `m_s.new_types`. */
  expr result;
  bool has_result = false;
  blist all = ival.all();
  while (all.is_cons()) {
    bname j_name(all.head_raw());
    bcinfo j_info(lk_env_find_rt(__lk_rt, m_s.pool, m_s.env, j_name.raw()));
    if (j_info.is_null() || !j_info.is_induct()) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_INVALID);
    }
    TRY(expr j_const, adopt_ind_expr(
      lk_expr_mk_const(__lk_rt, j_name.inc_raw(), i_lvls.inc_raw())));
    TRY(expr j_as, adopt_ind_expr(
      lk_ind_mk_app_n(__lk_rt, j_const.steal(), i_nparams, args.data())));
    TRY(name j_base, adopt_ind_name(lk_name_append_core(__lk_rt, m_s.g_nested, j_name.raw())));
    TRY(name aux_j_name, mk_unique_name(j_base.ref()));
    blist j_lps = j_info.lparams();
    if (lk_list_len(j_lps.raw()) != lk_list_len(i_lvls.raw())) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_INVALID);
    }
    TRY(expr j_ty0, adopt_ind_expr(lk_expr_instantiate_lparams_checked(
      __lk_rt, m_s.pool, j_info.type().raw(), j_lps.raw(), i_lvls.raw())));
    TRY(expr j_ty1, instantiate_pi_params(j_ty0.ref(), i_nparams, args.data()));
    TRY(expr aux_j_ty, ind_lctx_mk_pi(lctx, As->size, As->data, j_ty1.ref()));
    TRY(expr j_params, replace_params(j_as.ref(), As));
    if (lk_ind_objvec_push_owned(__lk_rt, &m_s.nested_exprs, j_params.steal()) == 0u) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    if (lk_ind_objvec_push_borrowed(__lk_rt, &m_s.nested_aux_names, aux_j_name.raw()) == 0u) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    if (j_name.eq(m_s.pool, i_name)) {
      lk_inc(m_s.lvls);
      TRY(expr a0, adopt_ind_expr(
        lk_expr_mk_const(__lk_rt, aux_j_name.inc_raw(), m_s.lvls)));
      TRY(expr aux_i, adopt_ind_expr(lk_ind_mk_app_n(__lk_rt, a0.steal(), As->size, As->data)));
      if (extra > 0ULL) {
        TRY(expr a2, adopt_ind_expr(
          lk_ind_mk_app_n(__lk_rt, aux_i.steal(), extra, args.data() + i_nparams)));
        aux_i = std::move(a2);
      }
      result = std::move(aux_i);
      has_result = true;
    }
    TRY(IndVecBox aux_ctors, IndVecBox::create());
    binduct_val j_val = j_info.to_induct_val();
    blist j_cs = j_val.ctors();
    while (j_cs.is_cons()) {
      bname jc_nm(j_cs.head_raw());
      bcinfo jc_info(lk_env_find_rt(__lk_rt, m_s.pool, m_s.env, jc_nm.raw()));
      if (jc_info.is_null()) {
        return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_INVALID);
      }
      TRY(name ac_nm, adopt_ind_name(
        lk_name_replace_prefix(__lk_rt, m_s.pool, jc_nm.raw(), j_name.raw(), aux_j_name.raw())));
      blist jc_lps = jc_info.lparams();
      if (lk_list_len(jc_lps.raw()) != lk_list_len(i_lvls.raw())) {
        return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_INVALID);
      }
      TRY(expr jc_ty0, adopt_ind_expr(lk_expr_instantiate_lparams_checked(
        __lk_rt, m_s.pool, jc_info.type().raw(), jc_lps.raw(), i_lvls.raw())));
      TRY(expr jc_ty1, instantiate_pi_params(jc_ty0.ref(), i_nparams, args.data()));
      TRY(expr ac_ty, ind_lctx_mk_pi(lctx, As->size, As->data, jc_ty1.ref()));
      TRY(obj cd, adopt_ind_obj(lk_ctor_decl_mk(__lk_rt, ac_nm.steal(), ac_ty.steal())));
      TRY_VOID(aux_ctors.push_owned(cd.steal()));
      j_cs = j_cs.tail();
    }
    TRY(obj_list ac_list, aux_ctors.to_list());
    bind_type nt0(m_s.new_types.data[0ULL]);
    u32 aux_flags = (nt0.is_impredicative() ? 1u : 0u) |
      ((j_val.is_k() ? 1u : 0u) << 1u) |
      ((j_val.has_projections() ? 1u : 0u) << 2u) |
      ((nt0.has_large_elim() ? 1u : 0u) << 4u);
    TRY(obj aux_it, adopt_ind_obj(lk_indtype_mk_flags(
      __lk_rt, aux_j_name.steal(), aux_j_ty.steal(), ac_list.steal(), aux_flags)));
    if (lk_ind_objvec_push_owned(__lk_rt, &m_s.new_types, aux_it.steal()) == 0u) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    all = all.tail();
  }
  if (!has_result) {
    return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(result)));
}

/* Upstream: src/kernel/inductive.cpp:1131-1133 @ 6cb9bf8b09 (replace_all_nested)
   [DIV-EXN] Single-pointer `[ctx]` capture keeps `replace_tpl_all` <= 6 slots & 0 `.exit`. */
expected<expr, KernelErr> elim_nested_inductive_fn::replace_all_nested(
    LkLocalCtx *lctx, LkIndObjVec *As, bexpr e) {
  TRY(RawMemBox ctx_box, RawMemBox::alloc(sizeof(LkNestedElimCtx)));
  LkNestedElimCtx *ctx = reinterpret_cast<LkNestedElimCtx *>(ctx_box.raw());
  ctx->st = &m_s;
  ctx->lctx = lctx;
  ctx->As = As;
  ctx->err = LK_IND_OK;
  ctx->_pad = 0u;
  u64 rep = replace_tpl_all(__lk_rt, e.raw(), [ctx](u64 cur, u64) -> u64 {
    elim_nested_inductive_fn *efn = reinterpret_cast<elim_nested_inductive_fn *>(ctx->st);
    expected<optional<expr>, KernelErr> r =
      efn->replace_if_nested(ctx->lctx, ctx->As, bexpr(cur));
    if (!r.has_value()) {
      ctx->err = r.error_unchecked();
      return LK_REP_ERR;
    }
    optional<expr> opt = std::move(r).value_unchecked();
    if (!opt.has_value()) {
      return 0ULL;
    }
    expr out = std::move(opt).value_unchecked();
    return out.steal();
  }, true);
  if (rep == 0ULL) {
    return expected<expr, KernelErr>::err((ctx->err != LK_IND_OK) ? ctx->err : LK_IND_ERR_OOM);
  }
  return expected<expr, KernelErr>::ok(expr::adopt(rep));
}

/* Upstream: src/kernel/inductive.cpp:1135-1143 @ 6cb9bf8b09 (get_params) [DIV-EXN]. */
expected<expr, KernelErr> elim_nested_inductive_fn::get_params(
    bexpr type, LkLocalCtx *lctx, LkIndObjVec *out_params) {
  expr cur = type.to_owned();
  u64 i = 0ULL;
  while (i < m_s.nparams) {
    if (!cur.is_pi()) {
      return expected<expr, KernelErr>::err(LK_IND_ERR_PARAM_MISMATCH);
    }
    TRY(expr fv, adopt_ind_expr(lk_lctx_mk_cdecl_fresh(
      __lk_rt, lctx, &m_s.ngen,
      cur.binding_name().raw(), cur.binding_domain().raw(), cur.binder_info())));
    u64 fv_raw = fv.raw();
    if (lk_ind_objvec_push_owned(__lk_rt, out_params, fv.steal()) == 0u) {
      return expected<expr, KernelErr>::err(LK_IND_ERR_OOM);
    }
    TRY(expr nxt, adopt_ind_expr(lk_expr_instantiate1(__lk_rt, cur.binding_body().raw(), fv_raw)));
    cur = std::move(nxt);
    i = i + 1ULL;
  }
  return expected<expr, KernelErr>::ok(std::move(cur));
}

/* Upstream: src/kernel/inductive.cpp:1145-1179 @ 6cb9bf8b09 (elim_nested_inductive_fn::operator())
   [DIV-EXN] [DIV-ALLOC] Preserves all 5 4.38.0 `InductiveType` flags (`P0-B14`). */
expected<declaration, KernelErr> elim_nested_inductive_fn::run(void) {
  if (m_s.new_types.size == 0ULL) {
    return expected<declaration, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  TRY(expr body0, get_params(
    bind_type(m_s.new_types.data[0ULL]).type(), &m_s.params_lctx, &m_s.params));
  (void)body0.raw();
  u64 qhead = 0ULL;
  while (qhead < m_s.new_types.size) {
    obj own_it = obj::borrow(m_s.new_types.data[qhead]);
    bind_type it(own_it.raw());
    TRY(IndVecBox new_cnstrs, IndVecBox::create());
    blist cs = it.ctors();
    while (cs.is_cons()) {
      u64 cnstr = cs.head_raw();
      bname cnm(lk_ctor_decl_name(cnstr));
      expr final_cty;
      {
        TRY(LctxBox lctx, LctxBox::create(m_s.pool));
        TRY(IndVecBox As, IndVecBox::create());
        TRY(expr cty_body, get_params(bexpr(lk_ctor_decl_type(cnstr)), lctx.ptr(), As.ptr()));
        TRY(expr rep, replace_all_nested(lctx.ptr(), As.ptr(), cty_body.ref()));
        TRY(expr built, ind_lctx_mk_pi(lctx.ptr(), As.size(), As.data(), rep.ref()));
        final_cty = std::move(built);
      }
      TRY(obj ncd, adopt_ind_obj(lk_ctor_decl_mk(__lk_rt, cnm.inc_raw(), final_cty.steal())));
      TRY_VOID(new_cnstrs.push_owned(ncd.steal()));
      cs = cs.tail();
    }
    TRY(obj_list nc_list, new_cnstrs.to_list());
    u32 it_flags = (it.is_impredicative() ? 1u : 0u) |
      ((it.is_k() ? 1u : 0u) << 1u) |
      ((it.has_projections() ? 1u : 0u) << 2u) |
      ((it.has_eta() ? 1u : 0u) << 3u) |
      ((it.has_large_elim() ? 1u : 0u) << 4u);
    TRY(obj upd_it, adopt_ind_obj(lk_indtype_mk_flags(
      __lk_rt, it.name().inc_raw(), it.type().inc_raw(), nc_list.steal(), it_flags)));
    u64 old_it = m_s.new_types.data[qhead];
    m_s.new_types.data[qhead] = upd_it.steal();
    lk_dec(__lk_rt, old_it);
    qhead = qhead + 1ULL;
  }
  TRY(obj_list types_list, adopt_ind_list(
    lk_ind_vec_to_list(__lk_rt, m_s.new_types.data, m_s.new_types.size)));
  lk_inc(m_s.lparams);
  return adopt_ind_decl(lk_decl_mk_induct(
    __lk_rt, m_s.lparams, lk_box(m_s.nparams), types_list.steal(), m_s.is_unsafe));
}

} // namespace lean
"

/-! ## 2. `elim_nested_inductive_result` Restoration, Post-Checks, & `lk_env_add_inductive` -/

lk_c0pp1! lkIndNestedRestoreSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive_nested.hpp\"

namespace lean {

optional<u64> elim_nested_inductive_result::find_aux_idx(bname aux_name) {
  u64 i = 0ULL;
  while (i < m_s.nested_aux_names.size) {
    if (lk_name_eq(m_s.pool, m_s.nested_aux_names.data[i], aux_name.raw()) != 0u) {
      return optional<u64>(i);
    }
    i = i + 1ULL;
  }
  return std::nullopt;
}

/* Single canonical aux-recursor index lookup (deduplicates `find_aux_rec_idx`). */
optional<u64> elim_nested_inductive_result::find_aux_rec_idx(bname rec_name) {
  u64 i = 0ULL;
  while (i < m_s.aux_rec_old_names.size) {
    if (lk_name_eq(m_s.pool, m_s.aux_rec_old_names.data[i], rec_name.raw()) != 0u) {
      return optional<u64>(i);
    }
    i = i + 1ULL;
  }
  return std::nullopt;
}

expected<void, KernelErr> elim_nested_inductive_result::add_const_tracked(
    bcinfo ci, bname nm) {
  u32 rc = lk_env_add_const(__lk_rt, m_s.pool, m_s.env, ci.raw());
  if (rc == LK_ENV_DUP) { return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME); }
  if (rc != LK_ENV_OK) { return expected<void, KernelErr>::err(LK_IND_ERR_OOM); }
  if (lk_ind_objvec_push_borrowed(__lk_rt, &m_s.restored_names, nm.raw()) == 0u) {
    lk_env_erase(__lk_rt, m_s.pool, m_s.env, nm.raw());
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:910-919 @ 6cb9bf8b09 (restore_constructor_name) [DIV-EXN]. */
expected<name, KernelErr> elim_nested_inductive_result::restore_constructor_name(
    LkEnv *aux_env, bname cnstr_name) {
  bcinfo ci(lk_env_find_rt(__lk_rt, m_s.pool, aux_env, cnstr_name.raw()));
  if (ci.is_null() || !ci.is_ctor()) {
    return expected<name, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
  }
  bname aux_i_nm = ci.to_ctor_val().induct();
  optional<u64> k = find_aux_idx(aux_i_nm);
  if (!k.has_value()) {
    return expected<name, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
  }
  bexpr i_fn = bexpr(m_s.nested_exprs.data[k.value_unchecked()]).get_app_fn();
  if (!i_fn.is_const()) {
    return expected<name, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
  }
  return adopt_ind_name(lk_name_replace_prefix(
    __lk_rt, m_s.pool, cnstr_name.raw(), aux_i_nm.raw(), i_fn.const_name().raw()));
}

/* Upstream: src/kernel/inductive.cpp:931-967 @ 6cb9bf8b09 (restore_nested callback) [DIV-EXN]. */
expected<optional<expr>, KernelErr> elim_nested_inductive_result::restore_nested_step(
    LkNestedRestoreCtx *ctx, bexpr t) {
  if (ctx->use_rec_map != 0u && t.is_const()) {
    optional<u64> rk = find_aux_rec_idx(t.const_name());
    if (rk.has_value()) {
      bname nr(m_s.aux_rec_new_names.data[rk.value_unchecked()]);
      TRY(expr out, adopt_ind_expr(
        lk_expr_mk_const(__lk_rt, nr.inc_raw(), t.const_levels().inc_raw())));
      return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(out)));
    }
  }
  bexpr fn = t.get_app_fn();
  if (!fn.is_const()) {
    return expected<optional<expr>, KernelErr>::ok(std::nullopt);
  }
  bname fn_nm = fn.const_name();
  optional<u64> ak = find_aux_idx(fn_nm);
  if (ak.has_value()) {
    TRY(IndVecBox args, IndVecBox::create());
    if (lk_ind_get_app_args(__lk_rt, t.raw(), args.ptr()) == 0ULL) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    if (args.size() < m_s.params.size) {
      return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
    }
    TRY(expr abs, adopt_ind_expr(lk_expr_abstract(
      __lk_rt, m_s.pool, m_s.nested_exprs.data[ak.value_unchecked()],
      m_s.params.size, m_s.params.data)));
    TRY(expr new_t, adopt_ind_expr(
      lk_expr_instantiate_rev(__lk_rt, abs.raw(), ctx->As->size, ctx->As->data)));
    u64 extra = args.size() - m_s.params.size;
    if (extra > 0ULL) {
      TRY(expr nt2, adopt_ind_expr(
        lk_ind_mk_app_n(__lk_rt, new_t.steal(), extra, args.data() + m_s.params.size)));
      new_t = std::move(nt2);
    }
    return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(new_t)));
  }
  bcinfo c_ci(lk_env_find_rt(__lk_rt, m_s.pool, ctx->aux_env, fn_nm.raw()));
  if (!c_ci.is_null() && c_ci.is_ctor()) {
    bname aux_i_nm = c_ci.to_ctor_val().induct();
    optional<u64> ck = find_aux_idx(aux_i_nm);
    if (ck.has_value()) {
      TRY(IndVecBox args, IndVecBox::create());
      if (lk_ind_get_app_args(__lk_rt, t.raw(), args.ptr()) == 0ULL) {
        return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
      }
      if (args.size() < m_s.params.size) {
        return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
      }
      TRY(expr abs, adopt_ind_expr(lk_expr_abstract(
        __lk_rt, m_s.pool, m_s.nested_exprs.data[ck.value_unchecked()],
        m_s.params.size, m_s.params.data)));
      TRY(expr new_nested, adopt_ind_expr(
        lk_expr_instantiate_rev(__lk_rt, abs.raw(), ctx->As->size, ctx->As->data)));
      TRY(IndVecBox i_args, IndVecBox::create());
      u64 i_head_raw = lk_ind_get_app_args(__lk_rt, new_nested.raw(), i_args.ptr());
      if (i_head_raw == 0ULL) {
        return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_OOM);
      }
      bexpr i_head(i_head_raw);
      if (!i_head.is_const()) {
        return expected<optional<expr>, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
      }
      TRY(name new_fn_nm, adopt_ind_name(lk_name_replace_prefix(
        __lk_rt, m_s.pool, fn_nm.raw(), aux_i_nm.raw(), i_head.const_name().raw())));
      TRY(expr new_fn, adopt_ind_expr(
        lk_expr_mk_const(__lk_rt, new_fn_nm.steal(), i_head.const_levels().inc_raw())));
      TRY(expr new_t, adopt_ind_expr(
        lk_ind_mk_app_n(__lk_rt, new_fn.steal(), i_args.size(), i_args.data())));
      u64 extra = args.size() - m_s.params.size;
      if (extra > 0ULL) {
        TRY(expr nt2, adopt_ind_expr(
          lk_ind_mk_app_n(__lk_rt, new_t.steal(), extra, args.data() + m_s.params.size)));
        new_t = std::move(nt2);
      }
      return expected<optional<expr>, KernelErr>::ok(optional<expr>(std::move(new_t)));
    }
  }
  return expected<optional<expr>, KernelErr>::ok(std::nullopt);
}

/* Upstream: src/kernel/inductive.cpp:921-969 @ 6cb9bf8b09 (restore_nested)
   [DIV-EXN] Single-pointer `[ctx]` capture keeps `replace_tpl_all` <= 6 slots & 0 `.exit`. */
expected<expr, KernelErr> elim_nested_inductive_result::restore_nested(
    bexpr e, LkEnv *aux_env, u32 use_rec_map) {
  TRY(LctxBox lctx, LctxBox::create(m_s.pool));
  TRY(IndVecBox As, IndVecBox::create());
  bool is_pi_flag = e.is_pi();
  expr cur = e.to_owned();
  u64 i = 0ULL;
  while (i < m_s.params.size) {
    if (!cur.is_binding()) {
      return expected<expr, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
    }
    TRY(expr fv, adopt_ind_expr(lk_lctx_mk_cdecl_fresh(
      __lk_rt, lctx.ptr(), &m_s.ngen,
      cur.binding_name().raw(), cur.binding_domain().raw(), cur.binder_info())));
    u64 fv_raw = fv.raw();
    TRY_VOID(As.push_owned(fv.steal()));
    TRY(expr nxt, adopt_ind_expr(lk_expr_instantiate1(__lk_rt, cur.binding_body().raw(), fv_raw)));
    cur = std::move(nxt);
    i = i + 1ULL;
  }
  TRY(RawMemBox ctx_box, RawMemBox::alloc(sizeof(LkNestedRestoreCtx)));
  LkNestedRestoreCtx *ctx = reinterpret_cast<LkNestedRestoreCtx *>(ctx_box.raw());
  ctx->st = &m_s;
  ctx->aux_env = aux_env;
  ctx->As = As.ptr();
  ctx->use_rec_map = use_rec_map;
  ctx->err = LK_IND_OK;
  u64 rep = replace_tpl_all(__lk_rt, cur.raw(), [ctx](u64 t, u64) -> u64 {
    expected<optional<expr>, KernelErr> r =
      reinterpret_cast<elim_nested_inductive_result *>(ctx->st)->restore_nested_step(ctx, bexpr(t));
    if (!r.has_value()) {
      ctx->err = r.error_unchecked();
      return LK_REP_ERR;
    }
    optional<expr> opt = std::move(r).value_unchecked();
    if (!opt.has_value()) {
      return 0ULL;
    }
    expr out = std::move(opt).value_unchecked();
    return out.steal();
  }, true);
  if (rep == 0ULL) {
    return expected<expr, KernelErr>::err((ctx->err != LK_IND_OK) ? ctx->err : LK_IND_ERR_OOM);
  }
  expr own_rep = expr::adopt(rep);
  if (is_pi_flag) {
    TRY(expr out, ind_lctx_mk_pi(lctx.ptr(), As.size(), As.data(), own_rep.ref()));
    return expected<expr, KernelErr>::ok(std::move(out));
  }
  TRY(expr out, ind_lctx_mk_lambda(lctx.ptr(), As.size(), As.data(), own_rep.ref()));
  return expected<expr, KernelErr>::ok(std::move(out));
}

/* Upstream: src/kernel/inductive.cpp:1191-1217 @ 6cb9bf8b09 (mk_aux_rec_name_map) [DIV-EXN]. */
expected<void, KernelErr> elim_nested_inductive_result::mk_aux_rec_name_map(
    LkEnv *aux_env, bdecl orig_decl) {
  bname main_nm = bind_type(orig_decl.induct_types().head_raw()).name();
  bcinfo main_ci(lk_env_find_rt(__lk_rt, m_s.pool, aux_env, main_nm.raw()));
  if (main_ci.is_null() || !main_ci.is_induct()) {
    return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
  }
  TRY(name main_rec_base, adopt_ind_name(lk_mk_rec_name(__lk_rt, main_nm.raw())));
  blist all = main_ci.to_induct_val().all();
  u64 i = 0ULL;
  u64 next_idx = 1ULL;
  while (all.is_cons()) {
    if (i >= m_s.orig_ntypes) {
      bname ind_nm(all.head_raw());
      TRY(name old_rec, adopt_ind_name(lk_mk_rec_name(__lk_rt, ind_nm.raw())));
      TRY(name new_rec, adopt_ind_name(
        lk_name_append_index_after(__lk_rt, main_rec_base.raw(), next_idx)));
      if (lk_ind_objvec_push_owned(__lk_rt, &m_s.aux_rec_old_names, old_rec.steal()) == 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
      }
      if (lk_ind_objvec_push_owned(__lk_rt, &m_s.aux_rec_new_names, new_rec.steal()) == 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
      }
      next_idx = next_idx + 1ULL;
    }
    i = i + 1ULL;
    all = all.tail();
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:1267-1291 @ 6cb9bf8b09 (process_rec) [DIV-EXN] [DIV-ALLOC]. */
expected<void, KernelErr> elim_nested_inductive_result::process_rec(
    LkEnv *aux_env, bname rec_name, blist all_ind_names) {
  optional<u64> rk = find_aux_rec_idx(rec_name);
  bool is_aux_rec = rk.has_value();
  bname new_rec_nm = is_aux_rec
    ? bname(m_s.aux_rec_new_names.data[rk.value_unchecked()])
    : rec_name;
  bcinfo rec_ci(lk_env_find_rt(__lk_rt, m_s.pool, aux_env, rec_name.raw()));
  if (rec_ci.is_null() || !rec_ci.is_rec()) {
    return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
  }
  TRY(expr new_rec_ty, restore_nested(rec_ci.type(), aux_env, 1u));
  brec_val rval = rec_ci.to_rec_val();
  TRY(IndVecBox new_rules, IndVecBox::create());
  blist rs = rval.rules();
  while (rs.is_cons()) {
    brec_rule rule(rs.head_raw());
    TRY(expr new_rhs, restore_nested(rule.rhs(), aux_env, 1u));
    bname cnm = rule.ctor();
    name new_cnm;
    if (is_aux_rec) {
      TRY(name rcnm, restore_constructor_name(aux_env, cnm));
      new_cnm = std::move(rcnm);
    } else {
      new_cnm = cnm.to_owned();
    }
    u64 nf = rule.nfields();
    lk_inc(nf);
    TRY(obj nr, adopt_ind_obj(lk_rec_rule_mk(__lk_rt, new_cnm.steal(), nf, new_rhs.steal())));
    TRY_VOID(new_rules.push_owned(nr.steal()));
    rs = rs.tail();
  }
  if (lk_env_contains(m_s.pool, m_s.env, new_rec_nm.raw()) != 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
  }
  TRY(obj_list nr_list, new_rules.to_list());
  TRY(obj cval, adopt_ind_obj(lk_cval_mk(
    __lk_rt, new_rec_nm.inc_raw(), rec_ci.lparams().inc_raw(), new_rec_ty.steal())));
  u64 np = rval.nparams();
  u64 ni = rval.nindices();
  u64 nmot = rval.nmotives();
  u64 nmin = rval.nminors();
  u32 flags = (rval.is_k() ? 1u : 0u) | ((rval.is_unsafe() ? 1u : 0u) << 1u);
  lk_inc(np); lk_inc(ni); lk_inc(nmot);
  TRY(obj nv0, adopt_ind_obj(lk_rec_val_mk(
    __lk_rt, cval.steal(), all_ind_names.inc_raw(), np, ni, nmot)));
  lk_inc(nmin);
  TRY(obj nv, adopt_ind_obj(
    lk_rec_val_finish(__lk_rt, nv0.steal(), nmin, nr_list.steal(), flags)));
  TRY(constant_info ci, adopt_ind_cinfo(lk_cinfo_mk_rec(__lk_rt, nv.steal())));
  TRY_VOID(add_const_tracked(ci.ref(), new_rec_nm));
  if (lk_ind_objvec_push_borrowed(__lk_rt, &m_s.new_rec_names, new_rec_nm.raw()) == 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:1308-1313 @ 6cb9bf8b09 (m_aux2nested param check)
   [DIV-EXN] Runs BEFORE constructors & recursors exist in `env` (`P0-B14`). */
expected<void, KernelErr> elim_nested_inductive_result::check_aux2nested_params(
    bdecl orig_decl) {
  u64 lps = orig_decl.induct_lparams().raw();
  u64 i = 0ULL;
  while (i < m_s.nested_exprs.size) {
    u64 chk = m_s.ops->check_fn(
      m_s.ops->tc_ctx, m_s.env, &m_s.params_lctx, m_s.safety,
      m_s.nested_exprs.data[i], lps);
    if (chk == 0ULL) { return expected<void, KernelErr>::err(LK_IND_ERR_TC_FAILED); }
    lk_dec(__lk_rt, chk);
    i = i + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:1339-1353 @ 6cb9bf8b09 (post-restoration defensive re-check)
   [DIV-EXN]. */
expected<void, KernelErr> elim_nested_inductive_result::post_checks(bdecl orig_decl) {
  u64 lps = orig_decl.induct_lparams().raw();
  TRY(LctxBox elctx, LctxBox::create(m_s.pool));
  blist ts = orig_decl.induct_types();
  while (ts.is_cons()) {
    blist cs = bind_type(ts.head_raw()).ctors();
    while (cs.is_cons()) {
      bname cnm(lk_ctor_decl_name(cs.head_raw()));
      bcinfo cci(lk_env_find_rt(__lk_rt, m_s.pool, m_s.env, cnm.raw()));
      if (cci.is_null()) { return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE); }
      u64 chk = m_s.ops->check_fn(
        m_s.ops->tc_ctx, m_s.env, elctx.ptr(), m_s.safety, cci.type().raw(), lps);
      if (chk == 0ULL) { return expected<void, KernelErr>::err(LK_IND_ERR_TC_FAILED); }
      lk_dec(__lk_rt, chk);
      cs = cs.tail();
    }
    ts = ts.tail();
  }
  u64 ri = 0ULL;
  while (ri < m_s.new_rec_names.size) {
    bcinfo rci(lk_env_find_rt(__lk_rt, m_s.pool, m_s.env, m_s.new_rec_names.data[ri]));
    if (rci.is_null()) { return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE); }
    u64 rlps = rci.lparams().raw();
    u64 chk = m_s.ops->check_fn(
      m_s.ops->tc_ctx, m_s.env, elctx.ptr(), m_s.safety, rci.type().raw(), rlps);
    if (chk == 0ULL) { return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK); }
    lk_dec(__lk_rt, chk);
    blist rs = rci.to_rec_val().rules();
    while (rs.is_cons()) {
      u64 rchk = m_s.ops->check_fn(
        m_s.ops->tc_ctx, m_s.env, elctx.ptr(), m_s.safety,
        brec_rule(rs.head_raw()).rhs().raw(), rlps);
      if (rchk == 0ULL) { return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK); }
      lk_dec(__lk_rt, rchk);
      rs = rs.tail();
    }
    ri = ri + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean
"

lk_c0pp1! lkIndNestedEntrySrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive_nested.hpp\"

namespace lean {

/* Upstream: src/kernel/inductive.cpp:60-64 @ 6cb9bf8b09 (get_all_inductive_names(inductive_decl))
   [DIV-EXN]. */
static expected<obj_list, KernelErr> orig_all_names_list(bdecl orig_decl) {
  TRY(IndVecBox v, IndVecBox::create());
  blist ts = orig_decl.induct_types();
  while (ts.is_cons()) {
    TRY_VOID(v.push_borrowed(bind_type(ts.head_raw()).name().raw()));
    ts = ts.tail();
  }
  return v.to_list();
}

/* Upstream: src/kernel/inductive.cpp:1235-1356 @ 6cb9bf8b09 (environment::add_inductive)
   [DIV-EXN] [DIV-ALLOC] `.sroa` `ScopedEnvRollback` + 2-pass `m_aux2nested` restoration. */
expected<void, KernelErr> env_add_inductive(
    BiPool *pool, LkEnv *env, bdecl decl, LkIndTcOps *ops) {
  if (env == nullptr || ops == nullptr || decl.is_null() || lk_is_scalar(decl.raw()) != 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  if (decl.kind() != LK_DECL_INDUCT || lk_is_scalar(decl.induct_nparams_raw()) == 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  TRY_VOID(precheck_decl(pool, decl));
  LkNestedState *st_raw = lk_nested_state_new(__lk_rt, pool, env, decl.raw(), ops);
  if (st_raw == nullptr) {
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  NestedStateBox own_st(reinterpret_cast<u64>(st_raw), 0u);
  LkNestedState *st = own_st.ptr();
  elim_nested_inductive_fn *elim_fn = reinterpret_cast<elim_nested_inductive_fn *>(st);
  TRY(declaration aux_decl, elim_fn->run());
  u64 nnested = st->nested_aux_names.size;
  if (nnested == 0ULL) {
    TRY_VOID(add_inductive_core(pool, env, aux_decl.ref(), 0ULL, ops));
    return expected<void, KernelErr>::ok();
  }

  /* Nested path: Phase 1 in throwaway `aux_env`, then 2-pass restore + post-checks into `env`. */
  LkEnv *aux_raw = lk_env_clone_for_nested(__lk_rt, pool, env);
  if (aux_raw == nullptr) {
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  EnvBox aux_env(reinterpret_cast<u64>(aux_raw), 0u);
  TRY_VOID(add_inductive_core(pool, aux_env.ptr(), aux_decl.ref(), nnested, ops));
  ScopedEnvRollback rb(pool, env, &st->restored_names);
  elim_nested_inductive_result *res = reinterpret_cast<elim_nested_inductive_result *>(st);
  TRY_VOID(res->mk_aux_rec_name_map(aux_env.ptr(), decl));
  TRY(obj_list all_names, orig_all_names_list(decl));

  /* Pass 1: Add all restored 7-flag `InductiveVal`s (`inductive.cpp:1292-1303`). */
  blist ts = decl.induct_types();
  while (ts.is_cons()) {
    bname inm = bind_type(ts.head_raw()).name();
    bcinfo ici(lk_env_find_rt(__lk_rt, pool, aux_env.ptr(), inm.raw()));
    if (ici.is_null() || !ici.is_induct()) {
      return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
    }
    if (lk_env_contains(pool, env, inm.raw()) != 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
    }
    binduct_val iv = ici.to_induct_val();
    u64 inp = iv.nparams();
    u64 ini = iv.nindices();
    u64 ictors = iv.ctors().raw();
    u64 inn = iv.nnested();
    u32 iflags = (iv.is_rec() ? 1u : 0u) |
      ((iv.is_unsafe() ? 1u : 0u) << 1u) |
      ((iv.is_impredicative() ? 1u : 0u) << 2u) |
      ((iv.is_k() ? 1u : 0u) << 3u) |
      ((iv.has_projections() ? 1u : 0u) << 4u) |
      ((iv.has_eta() ? 1u : 0u) << 5u) |
      ((iv.has_large_elim() ? 1u : 0u) << 6u);
    TRY(obj cval, adopt_ind_obj(lk_cval_mk(
      __lk_rt, inm.inc_raw(), ici.lparams().inc_raw(), ici.type().inc_raw())));
    lk_inc(inp); lk_inc(ini); lk_inc(ictors);
    TRY(obj niv0, adopt_ind_obj(lk_induct_val_mk(
      __lk_rt, cval.steal(), inp, ini, all_names.inc_raw(), ictors)));
    lk_inc(inn);
    TRY(obj niv, adopt_ind_obj(lk_induct_val_finish(__lk_rt, niv0.steal(), inn, iflags)));
    TRY(constant_info nci, adopt_ind_cinfo(lk_cinfo_mk_induct(__lk_rt, niv.steal())));
    TRY_VOID(res->add_const_tracked(nci.ref(), inm));
    ts = ts.tail();
  }

  /* Nested param check BEFORE constructors/recursors exist (`inductive.cpp:1308-1313`)! */
  TRY_VOID(res->check_aux2nested_params(decl));

  /* Pass 2: Add restored `ConstructorVal`s and `RecursorVal`s (`inductive.cpp:1314-1330`). */
  ts = decl.induct_types();
  while (ts.is_cons()) {
    bname inm = bind_type(ts.head_raw()).name();
    bcinfo ici(lk_env_find_rt(__lk_rt, pool, aux_env.ptr(), inm.raw()));
    if (ici.is_null() || !ici.is_induct()) {
      return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
    }
    blist cs = ici.to_induct_val().ctors();
    while (cs.is_cons()) {
      bname cnm(cs.head_raw());
      bcinfo cci(lk_env_find_rt(__lk_rt, pool, aux_env.ptr(), cnm.raw()));
      if (cci.is_null() || !cci.is_ctor()) {
        return expected<void, KernelErr>::err(LK_IND_ERR_NESTED_RESTORE);
      }
      if (lk_env_contains(pool, env, cnm.raw()) != 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
      }
      TRY(expr new_cty, res->restore_nested(cci.type(), aux_env.ptr(), 0u));
      bctor_val cv = cci.to_ctor_val();
      u64 cind = cv.induct().raw();
      u64 ccidx = cv.cidx();
      u64 cnp = cv.nparams();
      u64 cnf = cv.nfields();
      TRY(obj ccval, adopt_ind_obj(lk_cval_mk(
        __lk_rt, cnm.inc_raw(), cci.lparams().inc_raw(), new_cty.steal())));
      lk_inc(cind); lk_inc(ccidx); lk_inc(cnp); lk_inc(cnf);
      TRY(obj ncv, adopt_ind_obj(lk_ctor_val_mk(
        __lk_rt, ccval.steal(), cind, ccidx, cnp, cnf)));
      u64 ncv_raw = lk_ctor_val_set_unsafe(ncv.steal(), cv.is_unsafe() ? 1u : 0u);
      TRY(constant_info ncci, adopt_ind_cinfo(lk_cinfo_mk_ctor(__lk_rt, ncv_raw)));
      TRY_VOID(res->add_const_tracked(ncci.ref(), cnm));
      cs = cs.tail();
    }
    TRY(name rnm, adopt_ind_name(lk_mk_rec_name(__lk_rt, inm.raw())));
    TRY_VOID(res->process_rec(aux_env.ptr(), rnm.ref(), all_names.ref()));
    ts = ts.tail();
  }
  u64 ai = 0ULL;
  while (ai < st->aux_rec_old_names.size) {
    TRY_VOID(res->process_rec(
      aux_env.ptr(), bname(st->aux_rec_old_names.data[ai]), all_names.ref()));
    ai = ai + 1ULL;
  }

  /* Pass 3: Defensive post-restoration `tc.check` on ctors & recs (`inductive.cpp:1339-1353`). */
  TRY_VOID(res->post_checks(decl));
  rb.commit();
  /* [STD3-CLEAN-CACHE] Atomic O(|B|) nested-inductive block clean update. */
  (void)lk_env_update_clean_induct_block(
      __lk_rt, pool, env, st->restored_names.data, st->restored_names.size);
  return expected<void, KernelErr>::ok();
}

} // namespace lean

/* Top-level C ABI entrypoint (`environment::add_inductive`, `inductive.cpp:1235-1356`). */
extern \"C\" u32 lk_env_add_inductive(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, LkIndTcOps *ops) {
  if ((u64)rt == 0ULL) {
    return LK_IND_ERR_INVALID;
  }
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res =
    lean::env_add_inductive(pool, env, lean::bdecl(decl), ops);
  return res.has_value() ? LK_IND_OK : res.error_unchecked();
}
"

/-- All Phase 2 nested-inductive & top-level `lk_env_add_inductive` `c0++1` functions. -/
@[expose] def lkIndNested_fns : List Fn :=
  lkIndNestedStateSrc_fns ++ lkIndNestedElimSrc_fns ++
  lkIndNestedRestoreSrc_fns ++ lkIndNestedEntrySrc_fns

/-- Closed acyclic module combining Phase 1 (`lkIndMod`) + Phase 2 (`lkIndNested_fns`). -/
@[expose] def lkIndFullMod : LeanQbe.T.Module :=
  { fns := lkIndMod.fns ++ lkIndNested_fns
    externs := []
    exits := [] }

end

#guard lkIndNested_fns.all Fn.noStackAlloc
#guard lkIndNested_fns.all (fun f => f.as.length <= 6)
#guard lkIndNested_fns.all (fun f => f.checkCallsOk f.callees [])
#guard (lkIndFullMod.fns.map Fn.name).eraseDups.length == lkIndFullMod.fns.length
#guard lkIndFullMod.checkAcyclicTrie == true

public section

theorem lkIndFullMod_checkAcyclicTrie : lkIndFullMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkIndNested_fns_wf : ∀ f ∈ lkIndNested_fns, f.Wf := by
  intro f hf
  simp only [lkIndNested_fns, List.mem_append] at hf
  rcases hf with ((h1 | h2) | h3) | h4
  · exact lkIndNestedStateSrc_fns_wf f h1
  · exact lkIndNestedElimSrc_fns_wf f h2
  · exact lkIndNestedRestoreSrc_fns_wf f h3
  · exact lkIndNestedEntrySrc_fns_wf f h4

end

#assert_std3 lkIndFullMod_checkAcyclicTrie
#assert_std3 lkIndNested_fns_wf

end LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
