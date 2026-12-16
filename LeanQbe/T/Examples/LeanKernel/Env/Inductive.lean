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
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase 1 Mutual Non-Nested Inductives (`Env/Inductive`, Wave 4 `c0++1` 1:1 Port)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `0` `stackalloc`, acyclic, `<= 6`
args, `<= std3`) `c0++1` (`contextParam` `LkRuntime *__lk_rt`) 1:1 port of upstream Lean `4.38.0`
(`6cb9bf8b09`) `src/kernel/inductive.cpp` lines `119-874` and `1222-1250`:
1. **Clean POD TypeChecker Callback Table (`LkIndTcOps`, `sizeof == 56`) & `LkIndState` (`288` B)**:
   - Preserves `LkIndTcOps` (`56` B) and `LkIndState` (`288` B, prefix `+0..+248` & tail
     `+264..+280`) byte-for-byte for `InductiveWp*` & `FullKernel` ABI compatibility.
   - Replaces all 6 standalone `lk_ind_tc_*` C wrappers with `add_inductive_fn` methods
     (`whnf`, `infer_type`, `tc_check`, `ensure_sort`, `ensure_type`, `is_def_eq`) returning
     `expected<..., KernelErr>`.
2. **Pre-Checks (`inductive.cpp:119-149, 1222-1250`)**:
   - `lk_ind_check_no_nested_aux`, `lean::check_uniform_ind_occs` (1-pointer `[ctx]` capture),
     `lean::precheck_decl` / `lk_ind_precheck_decl` (no mvar/fvar, no loose bvars, no `_nested`,
     uniform occs).
3. **1:1 Upstream `class add_inductive_fn` (`inductive.cpp:152-875`)**:
   - Full 12-step Lean `4.38.0` pipeline using `expected<T, KernelErr>` + `TRY`/`TRY_VOID`
     (closing `P1-14`), automatic 8B `.regHandle` RAII handles (`expr`/`name`/`level`/`obj`/
     `obj_list`/`constant_info`/`IndVecBox`/`RawMemBox`/`IndStateBox`, closing `P1-15`),
     `.sroa` `ScopedAxiomDecls` (issue 16649), `ScopedLctxCtx`, `ScopedEnvRollback` (backed by
     `lkC0pp1Util_fns`'s `lk_env_erase_vec`), `lk_name_replace_prefix` (`Core/Name`), and
     `lk_lctx_validate_fvars` (`TypeChecker/LocalCtx`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Inductive

open LeanQbe.T LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
  LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
  LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
  LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.ExprEq
  LeanQbe.T.Examples.LeanKernel.Core.Replace LeanQbe.T.Examples.LeanKernel.Core.Instantiate
  LeanQbe.T.Examples.LeanKernel.Core.Abstract LeanQbe.T.Examples.LeanKernel.Core.ForEach
open LeanQbe.T.Examples.LeanKernel.Env.Decl LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
  LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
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
    throwError "Env.Inductive leaked forbidden imports: {bad.toList}"

public section

cpp0_header! "lk_inductive.hpp" "
#ifndef LK_INDUCTIVE_HPP
#define LK_INDUCTIVE_HPP

#ifndef LK_OBJ_VEC_POD_DEFINED
#define LK_OBJ_VEC_POD_DEFINED
struct LkIndObjVec {
  u64 *data;
  u64  size;
  u64  cap;
};
static_assert(sizeof(LkIndObjVec) == 24ULL, \"LkIndObjVec must be 24 bytes\");
#endif

#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_for_each.hpp\"

/* Error / status codes returned by `lk_ind_*` and `lk_env_add_inductive`. */
#define LK_IND_OK                   0u
#define LK_IND_ERR_OOM              1u
#define LK_IND_ERR_INVALID          2u
#define LK_IND_ERR_DUP_UNIV_PARAM   3u
#define LK_IND_ERR_DUP_NAME         4u
#define LK_IND_ERR_HAS_MVAR         5u
#define LK_IND_ERR_RESERVED_NESTED  6u
#define LK_IND_ERR_NON_UNIFORM_OCC  7u
#define LK_IND_ERR_PARAM_MISMATCH   8u
#define LK_IND_ERR_NOT_SORT         9u
#define LK_IND_ERR_UNIV_MISMATCH   10u
#define LK_IND_ERR_UNIV_TOO_BIG    11u
#define LK_IND_ERR_NON_POSITIVE    12u
#define LK_IND_ERR_INVALID_RETURN  13u
#define LK_IND_ERR_TC_FAILED       14u
#define LK_IND_ERR_REC_CHECK       15u
#define LK_IND_ERR_NESTED_LOOSE_BV 16u
#define LK_IND_ERR_NESTED_RESTORE  17u
#define LK_IND_ERR_INVALID_FLAG    18u
#define LK_IND_ERR_LOOSE_BVAR      19u
#define LK_IND_ERR_HAS_FVAR        20u

#define LK_IND_TC_ERR_IDX          0xFFFFFFFFFFFFFFFDULL
#define LK_IND_NOT_FOUND           0xFFFFFFFFFFFFFFFEULL
#define LK_IND_OOM_IDX             0xFFFFFFFFFFFFFFFFULL

/* POD callback table matching TypeChecker's C ABI (<= 6 args per callback). */
using LkIndWhnfFn       = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkIndInferFn      = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkIndCheckFn      = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64, u64);
using LkIndEnsureSortFn = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkIndEnsureTypeFn = u64 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64);
using LkIndIsDefEqFn    = u32 (*)(void *, LkEnv *, LkLocalCtx *, u32, u64, u64);

struct LkIndTcOps {
  LkIndWhnfFn       whnf_fn;
  LkIndInferFn      infer_fn;
  LkIndCheckFn      check_fn;
  LkIndEnsureSortFn ensure_sort_fn;
  LkIndEnsureTypeFn ensure_type_fn;
  LkIndIsDefEqFn    is_def_eq_fn;
  void             *tc_ctx;
};

static_assert(sizeof(LkIndTcOps) == 56ULL, \"LkIndTcOps must be 56 bytes\");
static_assert(offsetof(LkIndTcOps, whnf_fn) == 0ULL, \"LkIndTcOps.whnf_fn\");
static_assert(offsetof(LkIndTcOps, infer_fn) == 8ULL, \"LkIndTcOps.infer_fn\");
static_assert(offsetof(LkIndTcOps, check_fn) == 16ULL, \"LkIndTcOps.check_fn\");
static_assert(offsetof(LkIndTcOps, ensure_sort_fn) == 24ULL, \"LkIndTcOps.ensure_sort_fn\");
static_assert(offsetof(LkIndTcOps, ensure_type_fn) == 32ULL, \"LkIndTcOps.ensure_type_fn\");
static_assert(offsetof(LkIndTcOps, is_def_eq_fn) == 40ULL, \"LkIndTcOps.is_def_eq_fn\");
static_assert(offsetof(LkIndTcOps, tc_ctx) == 48ULL, \"LkIndTcOps.tc_ctx\");

/* Per-inductive recursor info (`add_inductive_fn::rec_info`, 64 bytes). */
struct LkIndRecInfo {
  u64         m_C;
  u64         m_major;
  LkIndObjVec indices;
  LkIndObjVec minors;
};

static_assert(sizeof(LkIndRecInfo) == 64ULL, \"LkIndRecInfo must be 64 bytes\");

/* Heap-allocated `add_inductive_fn` state (288B, zero stackalloc, exact WP-pinned offsets). */
struct LkIndState {
  LkRuntime    *rt;
  BiPool       *pool;
  LkEnv        *env;
  LkIndTcOps   *ops;
  LkNameGen     ngen;
  LkLocalCtx    lctx;
  u64           lparams;
  u64           nparams;
  u32           is_unsafe;
  u32           safety;
  u64           nnested;
  u64           m_levels;
  u64           m_result_level;
  u32           m_is_not_zero;
  u32           m_K_target;
  u64           m_elim_level;
  u64           tmp_fvar;
  u64          *nindices;
  LkIndRecInfo *rec_infos;
  u64           rec_infos_len;
  LkIndObjVec   ind_types;
  LkIndObjVec   params;
  LkIndObjVec   ind_cnsts;
  LkIndObjVec   added_names;
  u32           m_is_impredicative;
  u32           m_has_large_elim;
  u8           *m_has_projs;
  u8           *m_has_eta;
};

static_assert(sizeof(LkIndState) == 288ULL, \"LkIndState must be 288 bytes\");
static_assert(offsetof(LkIndState, lctx) == 48ULL, \"LkIndState.lctx\");
static_assert(offsetof(LkIndState, m_is_not_zero) == 120ULL, \"LkIndState.m_is_not_zero\");
static_assert(offsetof(LkIndState, m_K_target) == 124ULL, \"LkIndState.m_K_target\");
static_assert(offsetof(LkIndState, ind_types) == 168ULL, \"LkIndState.ind_types\");
static_assert(offsetof(LkIndState, added_names) == 240ULL, \"LkIndState.added_names\");
static_assert(offsetof(LkIndState, m_is_impredicative) == 264ULL, \"LkIndState.m_is_impred\");
static_assert(offsetof(LkIndState, m_has_large_elim) == 268ULL, \"LkIndState.m_has_large_elim\");
static_assert(offsetof(LkIndState, m_has_eta) == 280ULL, \"LkIndState.m_has_eta\");

extern \"C\" {
  u64 lk_name_append(LkRuntime *rt, u64 a, u64 b);
  u64 lk_name_append_core(LkRuntime *rt, u64 a, u64 b);
  u32 lk_name_is_prefix_of(BiPool *pool, u64 p, u64 n);
  u64 lk_name_append_after(LkRuntime *rt, u64 n, u64 suffix_str);
  u64 lk_name_append_index_after(LkRuntime *rt, u64 n, u64 idx);
  u64 lk_name_replace_prefix(LkRuntime *rt, BiPool *pool, u64 n, u64 prefix, u64 new_prefix);
  u64 lk_list_cons(LkRuntime *rt, u64 hd, u64 tl);
  u64 lk_list_len(u64 l);
  u64 lk_level_zero(void);
  u64 lk_level_mk_param(LkRuntime *rt, u64 name);
  u32 lk_level_is_never_zero(LkRuntime *rt, u64 u);
  u32 lk_level_normalizes_to_zero(LkRuntime *rt, u64 u);
  u32 lk_level_is_geq(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
  u32 lk_level_is_equivalent(LkRuntime *rt, BiPool *pool, u64 u, u64 v);
  u32 lk_level_list_eq(LkRuntime *rt, BiPool *pool, u64 us, u64 vs);
  u64 lk_level_lparams_to_levels(LkRuntime *rt, u64 lparams);
  u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
  u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
  u32 lk_expr_eqv(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
  u32 lk_expr_equal(LkRuntime *rt, BiPool *pool, u64 a, u64 b);
  u64 lk_expr_instantiate1(LkRuntime *rt, u64 e, u64 v);
  u64 lk_expr_instantiate_rev(LkRuntime *rt, u64 e, u64 n, u64 *subst);
  u64 lk_expr_instantiate_lparams_checked(LkRuntime *rt, BiPool *pool, u64 e, u64 ps, u64 vs);
  u64 lk_expr_infer_implicit(LkRuntime *rt, u64 e, u32 strict);
  u64 lk_cval_mk(LkRuntime *rt, u64 name, u64 lparams, u64 ty);
  u64 lk_ax_val_mk(LkRuntime *rt, u64 cval, u32 is_unsafe);
  u64 lk_induct_val_mk(LkRuntime *rt, u64 cv, u64 np, u64 ni, u64 all, u64 ctors);
  u64 lk_induct_val_finish(LkRuntime *rt, u64 o, u64 nnested, u32 flags);
  u64 lk_ctor_val_mk(LkRuntime *rt, u64 cv, u64 ind, u64 cidx, u64 np, u64 nf);
  u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe);
  u64 lk_rec_rule_mk(LkRuntime *rt, u64 ctor, u64 nfields, u64 rhs);
  u64 lk_rec_val_mk(LkRuntime *rt, u64 cv, u64 all, u64 np, u64 ni, u64 nm);
  u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nmin, u64 rules, u32 flags);
  u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v);
  u64 lk_ctor_decl_mk(LkRuntime *rt, u64 name, u64 ty);
  u64 lk_indtype_mk(LkRuntime *rt, u64 name, u64 ty, u64 ctors);
  u64 lk_indtype_mk_flags(LkRuntime *rt, u64 name, u64 ty, u64 ctors, u32 flags);
  u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
  u64 lk_ctor_decl_name(u64 cd);
  u64 lk_ctor_decl_type(u64 cd);
  u64 lk_mk_rec_name(LkRuntime *rt, u64 decl_name);
  void lk_env_init(LkEnv *env, u32 trust_level);
  void lk_env_destroy(LkRuntime *rt, LkEnv *env);
  u64 lk_env_find_rt(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
  u32 lk_expr_check_structural(LkRuntime *rt, u64 e);
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  void lk_ngen_init(LkNameGen *ng, u64 prefix);
  void lk_ngen_destroy(LkRuntime *rt, LkNameGen *ng);
  void lk_lctx_init(LkLocalCtx *lctx, BiPool *pool);
  void lk_lctx_destroy(LkRuntime *rt, LkLocalCtx *lctx);
  u64 lk_lctx_mk_cdecl_fresh(LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng,
      u64 uname, u64 ty, u32 bi);
  u64 lk_lctx_find_decl(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_lctx_get_type(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_ldecl_user_name(u64 d);
  u32 lk_lctx_validate_fvars(LkLocalCtx *lctx, u64 num, u64 *fvars);
  u64 lk_lctx_mk_lambda(LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars,
      u64 body, u32 remove_dead_let);
  u64 lk_lctx_mk_pi(LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars,
      u64 body, u32 remove_dead_let);
  /* Phase 1 C ABI prototypes (`InductiveProofs` & `InductiveWp*` pinned exports). */
  void lk_ind_objvec_init(LkIndObjVec *v);
  LkIndObjVec * lk_ind_objvec_new(LkRuntime *rt);
  void lk_ind_objvec_destroy(LkRuntime *rt, LkIndObjVec *v);
  void lk_ind_objvec_delete(LkRuntime *rt, LkIndObjVec *v);
  u32 lk_ind_objvec_push_owned(LkRuntime *rt, LkIndObjVec *v, u64 o);
  u32 lk_ind_objvec_push_borrowed(LkRuntime *rt, LkIndObjVec *v, u64 o);
  u64 lk_ind_vec_to_list(LkRuntime *rt, u64 *items, u64 len);
  void lk_ind_lctx_delete(LkRuntime *rt, LkLocalCtx *lctx);
  u64 lk_ind_mk_nested_name(LkRuntime *rt);
  u64 lk_ind_mk_ind_fresh_name(LkRuntime *rt);
  u64 lk_ind_mk_nested_fresh_name(LkRuntime *rt);
  u64 lk_ind_mk_u_name(LkRuntime *rt);
  u64 lk_ind_mk_t_name(LkRuntime *rt);
  u64 lk_ind_mk_motive_name(LkRuntime *rt);
  u64 lk_ind_mk_ih_str(LkRuntime *rt);
  u32 lk_ind_name_in_list(BiPool *pool, u64 xs, u64 target);
  u32 lk_ind_check_dup_lparams(BiPool *pool, u64 lparams);
  u32 lk_ind_check_no_mvar_fvar(u64 e);
  u64 lk_ind_get_app_args(LkRuntime *rt, u64 e, LkIndObjVec *out);
  u64 lk_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u64 lk_ind_mk_app_borrowed(LkRuntime *rt, u64 fn_borrowed, u64 n, u64 *args);
  u32 ind_name_in_vec(BiPool *pool, LkIndObjVec *names, u64 target);
  u32 lk_ind_check_no_nested_aux(LkRuntime *rt, BiPool *pool, u64 e);
  u32 lk_ind_check_uniform_ind_occs(LkRuntime *rt, BiPool *pool, u64 decl);
  u32 lk_ind_precheck_decl(LkRuntime *rt, BiPool *pool, u64 decl);
  u64 lk_ind_mk_local_decl(LkIndState *st, u64 uname, u64 ty, u32 bi);
  u64 lk_ind_mk_local_decl_for(LkIndState *st, u64 pi_expr);
  void lk_ind_state_destroy(LkIndState *st, u32 do_rollback);
  LkIndState * lk_ind_state_new(LkRuntime *rt, BiPool *pool, LkEnv *env,
      u64 decl, u64 nnested, LkIndTcOps *ops);
  u32 lk_ind_is_ind_occ(LkIndState *st, u64 e);
  u32 lk_ind_has_ind_occ(LkIndState *st, u64 t);
  u32 lk_ind_is_valid_ind_app_i(LkIndState *st, u64 t, u64 idx);
  u64 lk_ind_is_valid_ind_app(LkIndState *st, u64 t);
  u32 lk_ind_check_positivity(LkIndState *st, u64 t);
  u64 lk_ind_all_names_list(LkIndState *st);
  u32 lk_ind_init_k_target(LkIndState *st);
  u32 lk_ind_check_large_elim(LkIndState *st);
  u32 lk_ind_init_elim_level(LkIndState *st);
  u64 lk_ind_get_rec_levels(LkIndState *st);
  u64 lk_ind_get_rec_lparams(LkIndState *st);
  u32 lk_ind_collect_cs_minors(LkIndState *st, LkIndObjVec *Cs, LkIndObjVec *minors);
  u32 lk_ind_add_core(LkRuntime *rt, BiPool *pool, LkEnv *env,
      u64 decl, u64 nnested, LkIndTcOps *ops);
}

namespace lean {

/* 8B `.regHandle` adoption helpers in the `LK_IND_ERR_*` space. */
static inline expected<obj_list, KernelErr> adopt_ind_list(u64 raw) {
  if (raw == 0ULL) { return expected<obj_list, KernelErr>::err(LK_IND_ERR_OOM); }
  return expected<obj_list, KernelErr>::ok(obj_list::adopt(raw));
}
static inline expected<constant_info, KernelErr> adopt_ind_cinfo(u64 raw) {
  if (raw == 0ULL) { return expected<constant_info, KernelErr>::err(LK_IND_ERR_OOM); }
  return expected<constant_info, KernelErr>::ok(constant_info::adopt(raw));
}
static inline expected<declaration, KernelErr> adopt_ind_decl(u64 raw) {
  if (raw == 0ULL) { return expected<declaration, KernelErr>::err(LK_IND_ERR_OOM); }
  return expected<declaration, KernelErr>::ok(declaration::adopt(raw));
}
static inline expected<void, KernelErr> wrap_ind_rc(u32 rc) {
  if (rc != LK_IND_OK) { return expected<void, KernelErr>::err(rc); }
  return expected<void, KernelErr>::ok();
}

/* 8B `.regHandle` RAII owner for heap `LkIndObjVec *` (0 inline dtor loops). */
class IndVecBox {
private:
  LkIndObjVec *m_v;
public:
  inline IndVecBox() : m_v(nullptr) {}
  inline IndVecBox(LkIndObjVec *v, u32 _tag) : m_v(v) { (void)_tag; }
  IndVecBox(const IndVecBox &) = delete;
  IndVecBox & operator=(const IndVecBox &) = delete;
  inline IndVecBox(IndVecBox && o) : m_v(o.m_v) { o.m_v = nullptr; }
  inline IndVecBox & operator=(IndVecBox && o) {
    if (this != &o) { lk_ind_objvec_delete(__lk_rt, m_v); m_v = o.m_v; o.m_v = nullptr; }
    return *this;
  }
  inline ~IndVecBox() { lk_ind_objvec_delete(__lk_rt, m_v); }
  static inline expected<IndVecBox, KernelErr> create(void) {
    LkIndObjVec *v = lk_ind_objvec_new(__lk_rt);
    if (v == nullptr) { return expected<IndVecBox, KernelErr>::err(LK_IND_ERR_OOM); }
    return expected<IndVecBox, KernelErr>::ok(IndVecBox(v, 0u));
  }
  inline LkIndObjVec * ptr(void) const { return m_v; }
  inline u64 size(void) const { return m_v->size; }
  inline u64 * data(void) const { return m_v->data; }
  inline u64 get(u64 i) const { return m_v->data[i]; }
  inline expected<void, KernelErr> push_owned(u64 o) const {
    if (lk_ind_objvec_push_owned(__lk_rt, m_v, o) == 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
    }
    return expected<void, KernelErr>::ok();
  }
  inline expected<void, KernelErr> push_borrowed(u64 o) const {
    if (lk_ind_objvec_push_borrowed(__lk_rt, m_v, o) == 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
    }
    return expected<void, KernelErr>::ok();
  }
  inline expected<obj_list, KernelErr> to_list(void) const {
    return adopt_ind_list(lk_ind_vec_to_list(__lk_rt, m_v->data, m_v->size));
  }
};
static_assert(sizeof(IndVecBox) == 8ULL, \"IndVecBox must be 8B .regHandle\");

/* 8B `.regHandle` RAII owner for heap `LkLocalCtx *` (0 inline dtor loops). */
class LctxBox {
private:
  LkLocalCtx *m_lctx;
public:
  inline LctxBox() : m_lctx(nullptr) {}
  inline LctxBox(LkLocalCtx *lctx, u32 _tag) : m_lctx(lctx) { (void)_tag; }
  LctxBox(const LctxBox &) = delete;
  LctxBox & operator=(const LctxBox &) = delete;
  inline LctxBox(LctxBox && o) : m_lctx(o.m_lctx) { o.m_lctx = nullptr; }
  inline LctxBox & operator=(LctxBox && o) {
    if (this != &o) { lk_ind_lctx_delete(__lk_rt, m_lctx); m_lctx = o.m_lctx; o.m_lctx = nullptr; }
    return *this;
  }
  inline ~LctxBox() { lk_ind_lctx_delete(__lk_rt, m_lctx); }
  static inline expected<LctxBox, KernelErr> create(BiPool *pool) {
    u64 raw = c0_mheap_malloc(&__lk_rt->mh, sizeof(LkLocalCtx));
    if (raw == 0ULL) { return expected<LctxBox, KernelErr>::err(LK_IND_ERR_OOM); }
    LkLocalCtx *lc = reinterpret_cast<LkLocalCtx *>(raw);
    lk_lctx_init(lc, pool);
    return expected<LctxBox, KernelErr>::ok(LctxBox(lc, 0u));
  }
  inline LkLocalCtx * ptr(void) const { return m_lctx; }
};
static_assert(sizeof(LctxBox) == 8ULL, \"LctxBox must be 8B .regHandle\");

/* 8B `.regHandle` RAII owner for raw `C0MultiHeap` blocks (0 manual `c0_mheap_free`). */
class RawMemBox {
private:
  u64 m_raw;
public:
  inline RawMemBox() : m_raw(0ULL) {}
  inline RawMemBox(u64 p, u32 _tag) : m_raw(p) { (void)_tag; }
  RawMemBox(const RawMemBox &) = delete;
  RawMemBox & operator=(const RawMemBox &) = delete;
  inline RawMemBox(RawMemBox && o) : m_raw(o.m_raw) { o.m_raw = 0ULL; }
  inline RawMemBox & operator=(RawMemBox && o) {
    if (this != &o) { c0_mheap_free(&__lk_rt->mh, m_raw); m_raw = o.m_raw; o.m_raw = 0ULL; }
    return *this;
  }
  inline ~RawMemBox() { c0_mheap_free(&__lk_rt->mh, m_raw); }
  static inline expected<RawMemBox, KernelErr> alloc(u64 sz) {
    u64 p = c0_mheap_malloc(&__lk_rt->mh, sz);
    if (p == 0ULL) { return expected<RawMemBox, KernelErr>::err(LK_IND_ERR_OOM); }
    return expected<RawMemBox, KernelErr>::ok(RawMemBox(p, 0u));
  }
  inline u64 raw(void) const { return m_raw; }
};
static_assert(sizeof(RawMemBox) == 8ULL, \"RawMemBox must be 8B .regHandle\");

/* 8B `.regHandle` RAII owner for heap `LkIndState *` (u64 handle: zero alias stackalloc). */
class IndStateBox {
private:
  u64 m_raw;
public:
  inline IndStateBox() : m_raw(0ULL) {}
  inline IndStateBox(u64 p, u32 _tag) : m_raw(p) { (void)_tag; }
  IndStateBox(const IndStateBox &) = delete;
  IndStateBox & operator=(const IndStateBox &) = delete;
  inline IndStateBox(IndStateBox && o) : m_raw(o.m_raw) { o.m_raw = 0ULL; }
  inline IndStateBox & operator=(IndStateBox && o) {
    if (this != &o) {
      lk_ind_state_destroy(reinterpret_cast<LkIndState *>(m_raw), 0u);
      m_raw = o.m_raw;
      o.m_raw = 0ULL;
    }
    return *this;
  }
  inline ~IndStateBox() { lk_ind_state_destroy(reinterpret_cast<LkIndState *>(m_raw), 0u); }
  static inline IndStateBox adopt(LkIndState *st) {
    return IndStateBox(reinterpret_cast<u64>(st), 0u);
  }
  inline LkIndState * ptr(void) const { return reinterpret_cast<LkIndState *>(m_raw); }
};
static_assert(sizeof(IndStateBox) == 8ULL, \"IndStateBox must be 8B .regHandle\");

/* Checked `lctx.mk_pi` / `lctx.mk_lambda` (`P2-08`: `remove_dead_let = 0u` matches upstream). */
static inline expected<expr, KernelErr> ind_lctx_mk_pi(
    LkLocalCtx *lctx, u64 num, u64 *fvars, bexpr body) {
  if (lk_lctx_validate_fvars(lctx, num, fvars) == 0u) {
    return expected<expr, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  return adopt_ind_expr(lk_lctx_mk_pi(__lk_rt, lctx, num, fvars, body.raw(), 0u));
}
static inline expected<expr, KernelErr> ind_lctx_mk_lambda(
    LkLocalCtx *lctx, u64 num, u64 *fvars, bexpr body) {
  if (lk_lctx_validate_fvars(lctx, num, fvars) == 0u) {
    return expected<expr, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  return adopt_ind_expr(lk_lctx_mk_lambda(__lk_rt, lctx, num, fvars, body.raw(), 0u));
}
static inline expected<void, KernelErr> ind_check_struct(u64 e) {
  u32 r = lk_expr_check_structural(__lk_rt, e);
  if (r == 0u) { return expected<void, KernelErr>::ok(); }
  u32 err = (r == 15u) ? LK_IND_ERR_OOM
    : ((r == 4u) ? LK_IND_ERR_HAS_MVAR
    : ((r == 5u) ? LK_IND_ERR_HAS_FVAR : LK_IND_ERR_INVALID));
  return expected<void, KernelErr>::err(err);
}

/* Pre-checks (`inductive.cpp:119-149, 1222-1250`). */
expected<void, KernelErr> check_uniform_ind_occs(BiPool *pool, bdecl decl);
expected<void, KernelErr> precheck_decl(BiPool *pool, bdecl decl);

/* Upstream `class add_inductive_fn` (`src/kernel/inductive.cpp:152-875 @ 6cb9bf8b09`).
   Standard-layout `.memOnly` view overlaid directly on heap `LkIndState` (0 stackalloc). */
class add_inductive_fn {
public:
  LkIndState m_s;

  /* Upstream: src/kernel/inductive.cpp:205-207 @ 6cb9bf8b09 (get_param_type) */
  inline bexpr get_param_type(u64 i) {
    return bexpr(lk_lctx_get_type(&m_s.lctx, lk_ctor_get(m_s.params.data[i], 0u)));
  }

  /* Upstream: src/kernel/inductive.cpp:209-216 @ 6cb9bf8b09 (mk_local_decl / _for) */
  inline expected<expr, KernelErr> mk_local_decl(bname n, bexpr t, u32 bi) {
    return adopt_ind_expr(lk_ind_mk_local_decl(&m_s, n.raw(), t.raw(), bi));
  }
  inline expected<expr, KernelErr> mk_local_decl_for(bexpr pi_expr) {
    return adopt_ind_expr(lk_ind_mk_local_decl_for(&m_s, pi_expr.raw()));
  }

  /* Upstream: src/kernel/inductive.cpp:218-222 @ 6cb9bf8b09 (tc wrappers as class methods) */
  expected<expr, KernelErr> whnf(bexpr t);
  expected<expr, KernelErr> infer_type(bexpr t);
  expected<expr, KernelErr> tc_check(bexpr t, blist lparams);
  expected<expr, KernelErr> ensure_sort(bexpr t);
  expected<expr, KernelErr> ensure_type(bexpr t);
  expected<bool, KernelErr> is_def_eq(bexpr t1, bexpr t2);

  /* Upstream: src/kernel/inductive.cpp:224-227 @ 6cb9bf8b09 (mk_pi / mk_lambda) */
  inline expected<expr, KernelErr> mk_pi_vec(u64 num, u64 *fvars, bexpr body) {
    return ind_lctx_mk_pi(&m_s.lctx, num, fvars, body);
  }
  inline expected<expr, KernelErr> mk_pi_one(bexpr fvar, bexpr body) {
    m_s.tmp_fvar = fvar.raw();
    return ind_lctx_mk_pi(&m_s.lctx, 1ULL, &m_s.tmp_fvar, body);
  }
  inline expected<expr, KernelErr> mk_lambda_vec(u64 num, u64 *fvars, bexpr body) {
    return ind_lctx_mk_lambda(&m_s.lctx, num, fvars, body);
  }

  /* Upstream: src/kernel/inductive.cpp:244-874 @ 6cb9bf8b09 (12-step pipeline methods) */
  expected<void, KernelErr> add_const_tracked(bcinfo ci, bname nm);
  inline bool is_ind_occ(bexpr e) { return lk_ind_is_ind_occ(&m_s, e.raw()) != 0u; }
  inline expected<bool, KernelErr> has_ind_occ(bexpr t) {
    u32 r = lk_ind_has_ind_occ(&m_s, t.raw());
    if (r == LK_RES_OOM) { return expected<bool, KernelErr>::err(LK_IND_ERR_OOM); }
    return expected<bool, KernelErr>::ok(r != 0u);
  }
  expected<bool, KernelErr> is_valid_ind_app_i(bexpr t, u64 idx);
  inline expected<optional<u64>, KernelErr> is_valid_ind_app(bexpr t) {
    u64 r = lk_ind_is_valid_ind_app(&m_s, t.raw());
    if (r == LK_IND_OOM_IDX) {
      return expected<optional<u64>, KernelErr>::err(LK_IND_ERR_OOM);
    }
    if (r == LK_IND_NOT_FOUND) {
      return expected<optional<u64>, KernelErr>::ok(std::nullopt);
    }
    return expected<optional<u64>, KernelErr>::ok(optional<u64>(r));
  }
  expected<u64, KernelErr> get_I_indices(bexpr t, LkIndObjVec *out_indices);
  expected<optional<u64>, KernelErr> is_rec_argument(bexpr t);
  inline expected<void, KernelErr> check_positivity(bexpr t) {
    return wrap_ind_rc(lk_ind_check_positivity(&m_s, t.raw()));
  }
  expected<void, KernelErr> check_inductive_types(void);
  expected<bool, KernelErr> is_rec(void);
  inline expected<obj_list, KernelErr> get_all_inductive_names(void) {
    return adopt_ind_list(lk_ind_all_names_list(&m_s));
  }
  expected<void, KernelErr> declare_inductive_types(void);
  expected<void, KernelErr> declare_inductive_types_as_axioms(LkIndObjVec *ax_names);
  expected<void, KernelErr> check_constructors(void);
  expected<void, KernelErr> declare_constructors(void);
  inline expected<void, KernelErr> check_large_elim(void) {
    return wrap_ind_rc(lk_ind_check_large_elim(&m_s));
  }
  inline expected<void, KernelErr> init_elim_level(void) {
    return wrap_ind_rc(lk_ind_init_elim_level(&m_s));
  }
  inline expected<void, KernelErr> init_K_target(void) {
    return wrap_ind_rc(lk_ind_init_k_target(&m_s));
  }
  expected<void, KernelErr> init_projs_eta(void);
  expected<void, KernelErr> mk_rec_infos(void);
  inline expected<obj_list, KernelErr> get_rec_levels(void) {
    return adopt_ind_list(lk_ind_get_rec_levels(&m_s));
  }
  inline expected<obj_list, KernelErr> get_rec_lparams(void) {
    return adopt_ind_list(lk_ind_get_rec_lparams(&m_s));
  }
  expected<void, KernelErr> collect_Cs(LkIndObjVec *Cs);
  expected<void, KernelErr> collect_minor_premises(LkIndObjVec *ms);
  expected<obj_list, KernelErr> mk_rec_rules(
      u64 d_idx, LkIndObjVec *Cs, LkIndObjVec *minors, u64 *minor_idx_p);
  expected<void, KernelErr> declare_recursors(void);
  expected<void, KernelErr> check_recursors(void);
  expected<void, KernelErr> run(void);
};

static_assert(sizeof(add_inductive_fn) == 288ULL, \"add_inductive_fn matches LkIndState\");
static_assert(offsetof(add_inductive_fn, m_s) == 0ULL, \"add_inductive_fn.m_s at offset 0\");

expected<void, KernelErr> add_inductive_core(
    BiPool *pool, LkEnv *env, bdecl decl, u64 nnested, LkIndTcOps *ops);

} // namespace lean

#endif
"

/-! ## 1. Base Helpers: Owned-Object Vector, ASCII Names, & App Spines -/

lk_c0pp1! lkIndBaseSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

/* Outlined POD vector lifecycle (`InductiveProofs` & `InductiveWp` pinned C ABI). */
extern \"C\" void lk_ind_objvec_init(LkIndObjVec *v) {
  v->data = (u64 *)0ULL;
  v->size = 0ULL;
  v->cap = 0ULL;
}

extern \"C\" LkIndObjVec * lk_ind_objvec_new(LkRuntime *rt) {
  u64 raw = c0_mheap_malloc(&rt->mh, 24ULL);
  if (raw == 0ULL) {
    return (LkIndObjVec *)0ULL;
  }
  LkIndObjVec *v = (LkIndObjVec *)raw;
  lk_ind_objvec_init(v);
  return v;
}

extern \"C\" void lk_ind_objvec_destroy(LkRuntime *rt, LkIndObjVec *v) {
  if ((u64)v == 0ULL) {
    return;
  }
  if ((u64)v->data != 0ULL) {
    u64 i = 0ULL;
    while (i < v->size) {
      lk_dec(rt, v->data[i]);
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)v->data);
  }
  v->data = (u64 *)0ULL;
  v->size = 0ULL;
  v->cap = 0ULL;
}

/* Outlined destructor backing `lean::IndVecBox` (0 inline dtor loops). */
extern \"C\" void lk_ind_objvec_delete(LkRuntime *rt, LkIndObjVec *v) {
  if ((u64)v == 0ULL) {
    return;
  }
  lk_ind_objvec_destroy(rt, v);
  c0_mheap_free(&rt->mh, (u64)v);
}

/* Outlined destructor backing `lean::LctxBox` (0 inline dtor loops). */
extern \"C\" void lk_ind_lctx_delete(LkRuntime *rt, LkLocalCtx *lctx) {
  if ((u64)lctx == 0ULL) {
    return;
  }
  lk_lctx_destroy(rt, lctx);
  c0_mheap_free(&rt->mh, (u64)lctx);
}

extern \"C\" u32 lk_ind_objvec_push_owned(LkRuntime *rt, LkIndObjVec *v, u64 o) {
  if (v->size == v->cap) {
    u64 ncap = (v->cap == 0ULL) ? 8ULL : (v->cap << 1ULL);
    if (ncap <= v->cap || ncap > 0x01000000ULL) {
      lk_dec(rt, o);
      return 0u;
    }
    u64 raw = ((u64)v->data == 0ULL)
      ? c0_mheap_malloc(&rt->mh, ncap << 3ULL)
      : c0_mheap_realloc(&rt->mh, (u64)v->data, ncap << 3ULL);
    if (raw == 0ULL) {
      lk_dec(rt, o);
      return 0u;
    }
    v->data = (u64 *)raw;
    v->cap = ncap;
  }
  v->data[v->size] = o;
  v->size = v->size + 1ULL;
  return 1u;
}

extern \"C\" u32 lk_ind_objvec_push_borrowed(LkRuntime *rt, LkIndObjVec *v, u64 o) {
  lk_inc(o);
  return lk_ind_objvec_push_owned(rt, v, o);
}

extern \"C\" u64 lk_ind_vec_to_list(LkRuntime *rt, u64 *items, u64 len) {
  u64 acc = lk_list_nil();
  u64 i = len;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 it = items[i];
    lk_inc(it);
    u64 node = lk_list_cons(rt, it, acc);
    if (node == 0ULL) {
      return 0ULL;
    }
    acc = node;
  }
  return acc;
}

/* Upstream: src/kernel/inductive.cpp:1389-1411 @ 6cb9bf8b09 (initialize_inductive)
   [DIV-NOGLOB] Constant ASCII kernel strings/names without mutable globals or `.rodata`. */
extern \"C\" u64 lk_ind_mk_nested_name(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 8ULL, 8ULL, 7ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x5Fu; d[1ULL] = 0x6Eu; d[2ULL] = 0x65u; d[3ULL] = 0x73u;
  d[4ULL] = 0x74u; d[5ULL] = 0x65u; d[6ULL] = 0x64u; d[7ULL] = 0x00u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u64 lk_ind_mk_ind_fresh_name(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 11ULL, 11ULL, 10ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x5Fu; d[1ULL] = 0x69u; d[2ULL] = 0x6Eu; d[3ULL] = 0x64u;
  d[4ULL] = 0x5Fu; d[5ULL] = 0x66u; d[6ULL] = 0x72u; d[7ULL] = 0x65u;
  d[8ULL] = 0x73u; d[9ULL] = 0x68u; d[10ULL] = 0x00u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u64 lk_ind_mk_nested_fresh_name(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 14ULL, 14ULL, 13ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x5Fu; d[1ULL] = 0x6Eu; d[2ULL] = 0x65u; d[3ULL] = 0x73u;
  d[4ULL] = 0x74u; d[5ULL] = 0x65u; d[6ULL] = 0x64u; d[7ULL] = 0x5Fu;
  d[8ULL] = 0x66u; d[9ULL] = 0x72u; d[10ULL] = 0x65u; d[11ULL] = 0x73u;
  d[12ULL] = 0x68u; d[13ULL] = 0x00u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u64 lk_ind_mk_u_name(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x75u; d[1ULL] = 0x00u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u64 lk_ind_mk_t_name(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x74u; d[1ULL] = 0x00u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u64 lk_ind_mk_motive_name(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 7ULL, 7ULL, 6ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x6Du; d[1ULL] = 0x6Fu; d[2ULL] = 0x74u; d[3ULL] = 0x69u;
  d[4ULL] = 0x76u; d[5ULL] = 0x65u; d[6ULL] = 0x00u;
  return lk_name_mk_str(rt, lk_name_anon(), s);
}

extern \"C\" u64 lk_ind_mk_ih_str(LkRuntime *rt) {
  u64 s = lk_alloc_string(rt, 4ULL, 4ULL, 3ULL);
  if (s == 0ULL) { return 0ULL; }
  u8 *d = (u8 *)(s + 32ULL);
  d[0ULL] = 0x5Fu; d[1ULL] = 0x69u; d[2ULL] = 0x68u; d[3ULL] = 0x00u;
  return s;
}

extern \"C\" u32 lk_ind_name_in_list(BiPool *pool, u64 xs, u64 target) {
  while (lk_is_scalar(xs) == 0u) {
    if (lk_name_eq(pool, lk_ctor_get(xs, 0u), target) != 0u) {
      return 1u;
    }
    xs = lk_ctor_get(xs, 1u);
  }
  return 0u;
}

/* Upstream: src/kernel/environment.cpp:115-125 @ 6cb9bf8b09 (check_duplicated_univ_params)
   [DIV-EXN]. */
extern \"C\" u32 lk_ind_check_dup_lparams(BiPool *pool, u64 lparams) {
  u64 cur = lparams;
  while (lk_is_scalar(cur) == 0u) {
    u64 p = lk_ctor_get(cur, 0u);
    u64 tl = lk_ctor_get(cur, 1u);
    if (lk_ind_name_in_list(pool, tl, p) != 0u) {
      return LK_IND_ERR_DUP_UNIV_PARAM;
    }
    cur = tl;
  }
  return LK_IND_OK;
}

/* Upstream: src/kernel/environment.cpp:96-99 @ 6cb9bf8b09 (check_no_metavar_no_fvar) [DIV-EXN].
   P1-2: null/scalar/tag/cs_sz header guards before `Expr.Data` load. */
extern \"C\" u32 lk_ind_check_no_mvar_fvar(u64 e) {
  if (e == 0ULL || (e & LK_SCALAR_MASK) != 0ULL) { return LK_IND_ERR_INVALID; }
  u64 hdr = *(u64 *)e;
  u32 tag = (u32)(hdr >> 56ULL);
  if (tag == LK_EXPR_MVAR) { return LK_IND_ERR_HAS_MVAR; }
  if (tag == LK_EXPR_FVAR) { return LK_IND_ERR_HAS_FVAR; }
  if (tag > LK_EXPR_PROJ) { return LK_IND_ERR_INVALID; }
  u64 cs = (hdr >> 32ULL) & 0xFFFFULL;
  u64 no = (hdr >> 48ULL) & 255ULL;
  if (cs < 16ULL + (no << 3ULL)) { return LK_IND_ERR_INVALID; }
  if (lk_expr_has_mvar(e) != 0u) { return LK_IND_ERR_HAS_MVAR; }
  if (lk_expr_has_fvar(e) != 0u) { return LK_IND_ERR_HAS_FVAR; }
  return LK_IND_OK;
}

/* Collect `App` args left-to-right into `out` (owned refs), returning borrowed head (`0` OOM). */
extern \"C\" u64 lk_ind_get_app_args(LkRuntime *rt, u64 e, LkIndObjVec *out) {
  u64 base = out->size;
  u64 cur = e;
  while (lk_obj_tag(cur) == LK_EXPR_APP) {
    if (lk_ind_objvec_push_borrowed(rt, out, lk_ctor_get(cur, 1u)) == 0u) { return 0ULL; }
    cur = lk_ctor_get(cur, 0u);
  }
  u64 lo = base;
  u64 hi = out->size;
  while (lo + 1ULL < hi) {
    hi = hi - 1ULL;
    u64 tmp = out->data[lo];
    out->data[lo] = out->data[hi];
    out->data[hi] = tmp;
    lo = lo + 1ULL;
  }
  return cur;
}

/* Build `mk_app(fn_owned, args[0..n-1])`; consumes `fn_owned`, borrows `args`, `0` on OOM. */
extern \"C\" u64 lk_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args) {
  if (fn_owned == 0ULL) { return 0ULL; }
  u64 acc = fn_owned;
  u64 i = 0ULL;
  while (i < n) {
    u64 a = args[i];
    lk_inc(a);
    acc = lk_expr_mk_app(rt, acc, a);
    if (acc == 0ULL) { return 0ULL; }
    i = i + 1ULL;
  }
  return acc;
}

extern \"C\" u64 lk_ind_mk_app_borrowed(LkRuntime *rt, u64 fn_borrowed, u64 n, u64 *args) {
  lk_inc(fn_borrowed);
  return lk_ind_mk_app_n(rt, fn_borrowed, n, args);
}
"

/-! ## 2. Pre-Checks: `check_no_nested_aux`, `check_uniform_ind_occs`, & `precheck_decl` -/

lk_c0pp1! lkIndPreCheckSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

extern \"C\" u32 ind_name_in_vec(BiPool *pool, LkIndObjVec *names, u64 target) {
  u64 i = 0ULL;
  while (i < names->size) {
    if (lk_name_eq(pool, names->data[i], target) != 0u) {
      return 1u;
    }
    i = i + 1ULL;
  }
  return 0u;
}

/* Upstream: src/kernel/inductive.cpp:1222-1233 @ 6cb9bf8b09 (check_no_nested_aux)
   [DIV-EXN] [DIV-NOGLOB] (`InductiveWp2`-pinned C ABI). */
extern \"C\" u32 lk_ind_check_no_nested_aux(LkRuntime *rt, BiPool *pool, u64 e) {
  LkRuntime *__lk_rt = rt;
  u64 pfx_raw = lk_ind_mk_nested_name(__lk_rt);
  if (pfx_raw == 0ULL) {
    return LK_IND_ERR_OOM;
  }
  lean::name own_pfx = lean::name::adopt(pfx_raw);
  u64 pfx = own_pfx.raw();
  u64 found = lean::find_tpl(__lk_rt, e, [pool, pfx](u64 cur, u64) -> bool {
    u32 tag = lk_obj_tag(cur);
    if (tag == LK_EXPR_CONST) {
      return lk_name_is_prefix_of(pool, pfx, lk_ctor_get(cur, 0u)) != 0u;
    }
    if (tag == LK_EXPR_PROJ) {
      return lk_name_is_prefix_of(pool, pfx, lk_ctor_get(cur, 0u)) != 0u;
    }
    return false;
  });
  if (found == LK_FIND_OOM) {
    return LK_IND_ERR_OOM;
  }
  return (found != 0ULL) ? LK_IND_ERR_RESERVED_NESTED : LK_IND_OK;
}

namespace lean {

/* Single-pointer capture context keeping `for_each_offset_tpl` at `4 <= 6` C0 ABI slots. */
struct UniformOccCtx {
  BiPool      *pool;
  LkIndObjVec *names;
  u64          nparams;
  u64          lvls;
  u32          err;
  u32          _pad;
};

static_assert(sizeof(UniformOccCtx) == 40ULL, \"UniformOccCtx must be 40 bytes\");

/* Upstream: src/kernel/inductive.cpp:119-149 @ 6cb9bf8b09 (check_uniform_ind_occs)
   [DIV-EXN] [DIV-ALLOC]. */
expected<void, KernelErr> check_uniform_ind_occs(BiPool *pool, bdecl decl) {
  if (decl.kind() != LK_DECL_INDUCT) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  u64 np_obj = decl.induct_nparams_raw();
  if (lk_is_scalar(np_obj) == 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  u64 nparams = lk_unbox(np_obj);
  TRY(obj_list lvls, adopt_ind_list(
    lk_level_lparams_to_levels(__lk_rt, decl.induct_lparams().raw())));
  TRY(IndVecBox ind_names, IndVecBox::create());
  blist it_list = decl.induct_types();
  while (it_list.is_cons()) {
    bind_type it(it_list.head_raw());
    TRY_VOID(ind_names.push_borrowed(it.name().raw()));
    it_list = it_list.tail();
  }
  TRY(RawMemBox ctx_box, RawMemBox::alloc(sizeof(UniformOccCtx)));
  UniformOccCtx *ctx = reinterpret_cast<UniformOccCtx *>(ctx_box.raw());
  ctx->pool = pool;
  ctx->names = ind_names.ptr();
  ctx->nparams = nparams;
  ctx->lvls = lvls.raw();
  ctx->err = LK_IND_OK;
  ctx->_pad = 0u;
  it_list = decl.induct_types();
  while (it_list.is_cons() && ctx->err == LK_IND_OK) {
    bind_type it(it_list.head_raw());
    blist cs = it.ctors();
    while (cs.is_cons() && ctx->err == LK_IND_OK) {
      u64 ct = lk_ctor_decl_type(cs.head_raw());
      u32 fe = for_each_offset_tpl(__lk_rt, ct, [ctx](u64 t, u64 offset) -> bool {
        if (ctx->err != LK_IND_OK) {
          return false;
        }
        bexpr bt(t);
        bexpr fn = bt.get_app_fn();
        if (!fn.is_const() ||
            ind_name_in_vec(ctx->pool, ctx->names, fn.const_name().raw()) == 0u) {
          return true;
        }
        u64 nargs = bt.get_app_num_args();
        if (nargs > ctx->nparams) {
          return true;
        }
        if (nargs != ctx->nparams || offset < ctx->nparams) {
          ctx->err = LK_IND_ERR_NON_UNIFORM_OCC;
          return false;
        }
        u32 leq = lk_level_list_eq(__lk_rt, ctx->pool, fn.const_levels().raw(), ctx->lvls);
        if (leq == LK_RES_OOM) {
          ctx->err = LK_IND_ERR_OOM;
          return false;
        }
        if (leq == 0u) {
          ctx->err = LK_IND_ERR_NON_UNIFORM_OCC;
          return false;
        }
        bexpr cur = bt;
        u64 k = ctx->nparams;
        while (k > 0ULL) {
          bexpr arg = cur.app_arg();
          u64 want = offset - k;
          if (!arg.is_bvar()) {
            ctx->err = LK_IND_ERR_NON_UNIFORM_OCC;
            return false;
          }
          u64 bidx = arg.bvar_idx();
          if (lk_is_scalar(bidx) == 0u || lk_unbox(bidx) != want) {
            ctx->err = LK_IND_ERR_NON_UNIFORM_OCC;
            return false;
          }
          cur = cur.app_fn();
          k = k - 1ULL;
        }
        return false;
      });
      if (fe == LK_RES_OOM && ctx->err == LK_IND_OK) {
        ctx->err = LK_IND_ERR_OOM;
      }
      cs = cs.tail();
    }
    it_list = it_list.tail();
  }
  return wrap_ind_rc(ctx->err);
}

/* Upstream: src/kernel/inductive.cpp:1236-1250 @ 6cb9bf8b09 (environment::add_inductive pre-check)
   [DIV-EXN] Rejects mvar/fvar, loose bvars (`P0-B13`), `_nested` prefix, and non-uniform occs. */
expected<void, KernelErr> precheck_decl(BiPool *pool, bdecl decl) {
  if (decl.kind() != LK_DECL_INDUCT) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  blist it_list = decl.induct_types();
  while (it_list.is_cons()) {
    bind_type it(it_list.head_raw());
    bexpr ity = it.type();
    TRY_VOID(ind_check_struct(ity.raw()));
    TRY_VOID(wrap_ind_rc(lk_ind_check_no_mvar_fvar(ity.raw())));
    if (ity.has_loose_bvars()) {
      return expected<void, KernelErr>::err(LK_IND_ERR_LOOSE_BVAR);
    }
    TRY_VOID(wrap_ind_rc(lk_ind_check_no_nested_aux(__lk_rt, pool, ity.raw())));
    blist cs = it.ctors();
    while (cs.is_cons()) {
      bexpr cty(lk_ctor_decl_type(cs.head_raw()));
      TRY_VOID(ind_check_struct(cty.raw()));
      TRY_VOID(wrap_ind_rc(lk_ind_check_no_mvar_fvar(cty.raw())));
      if (cty.has_loose_bvars()) {
        return expected<void, KernelErr>::err(LK_IND_ERR_LOOSE_BVAR);
      }
      TRY_VOID(wrap_ind_rc(lk_ind_check_no_nested_aux(__lk_rt, pool, cty.raw())));
      cs = cs.tail();
    }
    it_list = it_list.tail();
  }
  return check_uniform_ind_occs(pool, decl);
}

} // namespace lean

extern \"C\" u32 lk_ind_check_uniform_ind_occs(LkRuntime *rt, BiPool *pool, u64 decl) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::check_uniform_ind_occs(pool, lean::bdecl(decl));
  return res.has_value() ? LK_IND_OK : res.error_unchecked();
}

extern \"C\" u32 lk_ind_precheck_decl(LkRuntime *rt, BiPool *pool, u64 decl) {
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res = lean::precheck_decl(pool, lean::bdecl(decl));
  return res.has_value() ? LK_IND_OK : res.error_unchecked();
}
"

/-! ## 3. `LkIndState` Lifecycle, `add_inductive_fn` TC Methods, & Positivity Predicates -/

lk_c0pp1! lkIndStateSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

/* Upstream: src/kernel/inductive.cpp:209-216 @ 6cb9bf8b09 (mk_local_decl / mk_local_decl_for)
   `InductiveWp2`-pinned C ABI exports. */
extern \"C\" u64 lk_ind_mk_local_decl(LkIndState *st, u64 uname, u64 ty, u32 bi) {
  u64 clean = lk_expr_consume_type_annotations(ty);
  return lk_lctx_mk_cdecl_fresh(st->rt, &st->lctx, &st->ngen, uname, clean, bi);
}

extern \"C\" u64 lk_ind_mk_local_decl_for(LkIndState *st, u64 pi_expr) {
  return lk_ind_mk_local_decl(
    st, lk_ctor_get(pi_expr, 0u), lk_ctor_get(pi_expr, 1u), lk_expr_binder_info(pi_expr));
}

/* `InductiveWp3`-pinned state teardown with optional reverse-order env rollback. */
extern \"C\" void lk_ind_state_destroy(LkIndState *st, u32 do_rollback) {
  if ((u64)st == 0ULL) { return; }
  LkRuntime *rt = st->rt;
  if (do_rollback != 0u) {
    u64 k = st->added_names.size;
    while (k > 0ULL) {
      k = k - 1ULL;
      lk_env_erase(rt, st->pool, st->env, st->added_names.data[k]);
    }
  }
  if ((u64)st->rec_infos != 0ULL) {
    u64 i = 0ULL;
    while (i < st->rec_infos_len) {
      lk_dec(rt, st->rec_infos[i].m_C);
      lk_dec(rt, st->rec_infos[i].m_major);
      lk_ind_objvec_destroy(rt, &st->rec_infos[i].indices);
      lk_ind_objvec_destroy(rt, &st->rec_infos[i].minors);
      i = i + 1ULL;
    }
    c0_mheap_free(&rt->mh, (u64)st->rec_infos);
  }
  if ((u64)st->m_has_eta != 0ULL) { c0_mheap_free(&rt->mh, (u64)st->m_has_eta); }
  if ((u64)st->m_has_projs != 0ULL) { c0_mheap_free(&rt->mh, (u64)st->m_has_projs); }
  if ((u64)st->nindices != 0ULL) { c0_mheap_free(&rt->mh, (u64)st->nindices); }
  lk_ind_objvec_destroy(rt, &st->added_names);
  lk_ind_objvec_destroy(rt, &st->ind_cnsts);
  lk_ind_objvec_destroy(rt, &st->params);
  lk_ind_objvec_destroy(rt, &st->ind_types);
  lk_dec(rt, st->m_levels);
  lk_dec(rt, st->m_result_level);
  lk_dec(rt, st->m_elim_level);
  lk_lctx_destroy(rt, &st->lctx);
  lk_ngen_destroy(rt, &st->ngen);
  c0_mheap_free(&rt->mh, (u64)st);
}

/* Upstream: src/kernel/inductive.cpp:193-200 @ 6cb9bf8b09 (add_inductive_fn::add_inductive_fn)
   [DIV-ALLOC] [DIV-NOGLOB]. */
extern \"C\" LkIndState * lk_ind_state_new(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, u64 nnested, LkIndTcOps *ops) {
  LkRuntime *__lk_rt = rt;
  u64 raw = c0_mheap_malloc(&__lk_rt->mh, sizeof(LkIndState));
  if (raw == 0ULL) { return (LkIndState *)0ULL; }
  LkIndState *st = (LkIndState *)raw;
  st->rt = __lk_rt;
  st->pool = pool;
  st->env = env;
  st->ops = ops;
  st->ngen.prefix = LK_NAME_ANON;
  st->ngen.next_idx = 0ULL;
  lk_lctx_init(&st->lctx, pool);
  lean::bdecl bd(decl);
  st->lparams = bd.induct_lparams().raw();
  st->nparams = lk_unbox(bd.induct_nparams_raw());
  st->is_unsafe = bd.is_unsafe_induct() ? 1u : 0u;
  st->safety = (st->is_unsafe != 0u) ? LK_SAFETY_UNSAFE : LK_SAFETY_SAFE;
  st->nnested = nnested;
  st->m_levels = LK_LIST_NIL;
  st->m_result_level = LK_LEVEL_ZERO;
  st->m_is_not_zero = 0u;
  st->m_is_impredicative = 0u;
  st->m_has_large_elim = 0u;
  st->m_K_target = 0u;
  st->m_elim_level = LK_LEVEL_ZERO;
  st->tmp_fvar = LK_LIST_NIL;
  st->nindices = (u64 *)0ULL;
  st->m_has_projs = (u8 *)0ULL;
  st->m_has_eta = (u8 *)0ULL;
  st->rec_infos = (LkIndRecInfo *)0ULL;
  st->rec_infos_len = 0ULL;
  lk_ind_objvec_init(&st->ind_types);
  lk_ind_objvec_init(&st->params);
  lk_ind_objvec_init(&st->ind_cnsts);
  lk_ind_objvec_init(&st->added_names);
  u64 pfx_raw = lk_ind_mk_ind_fresh_name(__lk_rt);
  if (pfx_raw == 0ULL) { lk_ind_state_destroy(st, 0u); return (LkIndState *)0ULL; }
  {
    lean::name pfx = lean::name::adopt(pfx_raw);
    lk_ngen_init(&st->ngen, pfx.raw());
  }
  lean::blist ts = bd.induct_types();
  while (ts.is_cons()) {
    if (lk_ind_objvec_push_borrowed(__lk_rt, &st->ind_types, ts.head_raw()) == 0u) {
      lk_ind_state_destroy(st, 0u);
      return (LkIndState *)0ULL;
    }
    ts = ts.tail();
  }
  if (st->ind_types.size > 0ULL) {
    u64 nraw = c0_mheap_malloc(&__lk_rt->mh, st->ind_types.size << 3ULL);
    u64 praw = c0_mheap_malloc(&__lk_rt->mh, st->ind_types.size);
    u64 eraw = c0_mheap_malloc(&__lk_rt->mh, st->ind_types.size);
    st->nindices = (u64 *)nraw;
    st->m_has_projs = (u8 *)praw;
    st->m_has_eta = (u8 *)eraw;
    if (nraw == 0ULL || praw == 0ULL || eraw == 0ULL) {
      lk_ind_state_destroy(st, 0u);
      return (LkIndState *)0ULL;
    }
    u64 i = 0ULL;
    while (i < st->ind_types.size) {
      st->nindices[i] = 0ULL;
      st->m_has_projs[i] = 0u;
      st->m_has_eta[i] = 0u;
      i = i + 1ULL;
    }
  }
  return st;
}

/* Upstream: src/kernel/inductive.cpp:386-391 @ 6cb9bf8b09 (add_inductive_fn::is_ind_occ)
   `InductiveWp`-pinned C ABI export. */
extern \"C\" u32 lk_ind_is_ind_occ(LkIndState *st, u64 e) {
  if (lk_obj_tag(e) != LK_EXPR_CONST) {
    return 0u;
  }
  u64 nm = lk_ctor_get(e, 0u);
  u64 i = 0ULL;
  while (i < st->ind_cnsts.size) {
    if (lk_name_eq(st->pool, nm, lk_ctor_get(st->ind_cnsts.data[i], 0u)) != 0u) {
      return 1u;
    }
    i = i + 1ULL;
  }
  return 0u;
}

/* Upstream: src/kernel/inductive.cpp:51-57,330-332 @ 6cb9bf8b09 (get_all_inductive_names)
   `InductiveWp`-pinned C ABI export. */
extern \"C\" u64 lk_ind_all_names_list(LkIndState *st) {
  u64 acc = lk_list_nil();
  u64 i = st->ind_types.size;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 nm = lk_indtype_name(st->ind_types.data[i]);
    lk_inc(nm);
    u64 node = lk_list_cons(st->rt, nm, acc);
    if (node == 0ULL) { return 0ULL; }
    acc = node;
  }
  return acc;
}

/* Upstream: src/kernel/inductive.cpp:394-396 @ 6cb9bf8b09 (add_inductive_fn::has_ind_occ). */
extern \"C\" u32 lk_ind_has_ind_occ(LkIndState *st, u64 t) {
  LkRuntime *__lk_rt = st->rt;
  u64 found = lean::find_tpl(__lk_rt, t, [st](u64 cur, u64) -> bool {
    return lk_ind_is_ind_occ(st, cur) != 0u;
  });
  if (found == LK_FIND_OOM) {
    return LK_RES_OOM;
  }
  return (found != 0ULL) ? 1u : 0u;
}
"

lk_c0pp1! lkIndTcPosSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

namespace lean {

expected<void, KernelErr> add_inductive_fn::add_const_tracked(bcinfo ci, bname nm) {
  u32 rc = lk_env_add_const(__lk_rt, m_s.pool, m_s.env, ci.raw());
  if (rc == LK_ENV_DUP) {
    return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
  }
  if (rc != LK_ENV_OK) {
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  if (lk_ind_objvec_push_borrowed(__lk_rt, &m_s.added_names, nm.raw()) == 0u) {
    lk_env_erase(__lk_rt, m_s.pool, m_s.env, nm.raw());
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:218-222 @ 6cb9bf8b09 (add_inductive_fn tc methods)
   [DIV-EXN] Replaces all 6 standalone `lk_ind_tc_*` C wrappers with typed `expected` methods! */
expected<expr, KernelErr> add_inductive_fn::whnf(bexpr t) {
  u64 r = m_s.ops->whnf_fn(
    m_s.ops->tc_ctx, m_s.env, &m_s.lctx, m_s.safety, t.raw());
  if (r == 0ULL) { return expected<expr, KernelErr>::err(LK_IND_ERR_TC_FAILED); }
  return expected<expr, KernelErr>::ok(expr::adopt(r));
}

expected<expr, KernelErr> add_inductive_fn::infer_type(bexpr t) {
  u64 r = m_s.ops->infer_fn(
    m_s.ops->tc_ctx, m_s.env, &m_s.lctx, m_s.safety, t.raw());
  if (r == 0ULL) { return expected<expr, KernelErr>::err(LK_IND_ERR_TC_FAILED); }
  return expected<expr, KernelErr>::ok(expr::adopt(r));
}

expected<expr, KernelErr> add_inductive_fn::tc_check(bexpr t, blist lparams) {
  u64 r = m_s.ops->check_fn(
    m_s.ops->tc_ctx, m_s.env, &m_s.lctx, m_s.safety, t.raw(), lparams.raw());
  if (r == 0ULL) { return expected<expr, KernelErr>::err(LK_IND_ERR_TC_FAILED); }
  return expected<expr, KernelErr>::ok(expr::adopt(r));
}

expected<expr, KernelErr> add_inductive_fn::ensure_sort(bexpr t) {
  u64 r = m_s.ops->ensure_sort_fn(
    m_s.ops->tc_ctx, m_s.env, &m_s.lctx, m_s.safety, t.raw());
  if (r == 0ULL) { return expected<expr, KernelErr>::err(LK_IND_ERR_NOT_SORT); }
  return expected<expr, KernelErr>::ok(expr::adopt(r));
}

expected<expr, KernelErr> add_inductive_fn::ensure_type(bexpr t) {
  u64 r = m_s.ops->ensure_type_fn(
    m_s.ops->tc_ctx, m_s.env, &m_s.lctx, m_s.safety, t.raw());
  if (r == 0ULL) { return expected<expr, KernelErr>::err(LK_IND_ERR_NOT_SORT); }
  return expected<expr, KernelErr>::ok(expr::adopt(r));
}

expected<bool, KernelErr> add_inductive_fn::is_def_eq(bexpr t1, bexpr t2) {
  u32 r = m_s.ops->is_def_eq_fn(
    m_s.ops->tc_ctx, m_s.env, &m_s.lctx, m_s.safety, t1.raw(), t2.raw());
  if (r == 2u) { return expected<bool, KernelErr>::err(LK_IND_ERR_TC_FAILED); }
  return expected<bool, KernelErr>::ok(r == 1u);
}

/* Upstream: src/kernel/inductive.cpp:355-374 @ 6cb9bf8b09 (is_valid_ind_app(t, i))
   [DIV-EXN] Includes Lean 4 issue 2125 check (no ind occs in indices). */
expected<bool, KernelErr> add_inductive_fn::is_valid_ind_app_i(bexpr t, u64 idx) {
  TRY(IndVecBox args, IndVecBox::create());
  u64 head = lk_ind_get_app_args(__lk_rt, t.raw(), args.ptr());
  if (head == 0ULL) { return expected<bool, KernelErr>::err(LK_IND_ERR_OOM); }
  if (args.size() != m_s.nparams + m_s.nindices[idx]) {
    return expected<bool, KernelErr>::ok(false);
  }
  u32 heq = lk_expr_eqv(__lk_rt, m_s.pool, head, m_s.ind_cnsts.data[idx]);
  if (heq == LK_RES_OOM) { return expected<bool, KernelErr>::err(LK_IND_ERR_OOM); }
  if (heq == 0u) { return expected<bool, KernelErr>::ok(false); }
  u64 i = 0ULL;
  while (i < m_s.nparams) {
    u32 peq = lk_expr_eqv(__lk_rt, m_s.pool, m_s.params.data[i], args.get(i));
    if (peq == LK_RES_OOM) { return expected<bool, KernelErr>::err(LK_IND_ERR_OOM); }
    if (peq == 0u) { return expected<bool, KernelErr>::ok(false); }
    i = i + 1ULL;
  }
  while (i < args.size()) {
    TRY(bool ho, has_ind_occ(bexpr(args.get(i))));
    if (ho) { return expected<bool, KernelErr>::ok(false); }
    i = i + 1ULL;
  }
  return expected<bool, KernelErr>::ok(true);
}

} // namespace lean

extern \"C\" u32 lk_ind_is_valid_ind_app_i(LkIndState *st, u64 t, u64 idx) {
  LkRuntime *__lk_rt = st->rt;
  expected<bool, lean::KernelErr> r =
    reinterpret_cast<lean::add_inductive_fn *>(st)->is_valid_ind_app_i(lean::bexpr(t), idx);
  if (!r.has_value()) { return LK_RES_OOM; }
  return r.value_unchecked() ? 1u : 0u;
}

/* `InductiveWp2`-pinned scan loop (`inductive.cpp:377-383`). */
extern \"C\" u64 lk_ind_is_valid_ind_app(LkIndState *st, u64 t) {
  u64 i = 0ULL;
  while (i < st->ind_types.size) {
    u32 ok = lk_ind_is_valid_ind_app_i(st, t, i);
    if (ok == LK_RES_OOM) { return LK_IND_OOM_IDX; }
    if (ok == 1u) { return i; }
    i = i + 1ULL;
  }
  return LK_IND_NOT_FOUND;
}

/* Upstream: src/kernel/inductive.cpp:410-426 @ 6cb9bf8b09 (add_inductive_fn::check_positivity)
   [DIV-EXN] Iterative acyclic loop using `ScopedLctxCtx`, `expr` RAII, and `add_inductive_fn::whnf`
   (`InductiveWp2`-pinned C ABI export). */
extern \"C\" u32 lk_ind_check_positivity(LkIndState *st, u64 t) {
  LkRuntime *__lk_rt = st->rt;
  lean::add_inductive_fn *fn = reinterpret_cast<lean::add_inductive_fn *>(st);
  lean::ScopedLctxCtx guard(&st->lctx);
  lean::expr cur = lean::expr::borrow(t);
  while (1) {
    expected<lean::expr, lean::KernelErr> wr = fn->whnf(cur.ref());
    if (!wr.has_value()) { return wr.error_unchecked(); }
    cur = std::move(wr).value_unchecked();
    u32 ho = lk_ind_has_ind_occ(st, cur.raw());
    if (ho == LK_RES_OOM) { return LK_IND_ERR_OOM; }
    if (ho == 0u) { return LK_IND_OK; }
    if (cur.is_pi()) {
      u32 dho = lk_ind_has_ind_occ(st, cur.binding_domain().raw());
      if (dho == LK_RES_OOM) { return LK_IND_ERR_OOM; }
      if (dho != 0u) { return LK_IND_ERR_NON_POSITIVE; }
      u64 local = lk_ind_mk_local_decl_for(st, cur.raw());
      if (local == 0ULL) { return LK_IND_ERR_OOM; }
      lean::expr own_loc = lean::expr::adopt(local);
      u64 next = lk_expr_instantiate1(__lk_rt, cur.binding_body().raw(), own_loc.raw());
      if (next == 0ULL) { return LK_IND_ERR_OOM; }
      cur.reset_adopt(next);
    } else {
      u64 vid = lk_ind_is_valid_ind_app(st, cur.raw());
      if (vid == LK_IND_OOM_IDX) { return LK_IND_ERR_OOM; }
      return (vid != LK_IND_NOT_FOUND) ? LK_IND_OK : LK_IND_ERR_NON_POSITIVE;
    }
  }
  return LK_IND_OK;
}
"

/-! ## 4. Type Checking & Declaring Inductive Types and Constructors -/

lk_c0pp1! lkIndCheckDeclSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

namespace lean {

/* Upstream: src/kernel/inductive.cpp:612-620 @ 6cb9bf8b09 (get_I_indices) [DIV-EXN]. */
expected<u64, KernelErr> add_inductive_fn::get_I_indices(
    bexpr t, LkIndObjVec *out_indices) {
  TRY(optional<u64> r, is_valid_ind_app(t));
  if (!r.has_value()) {
    return expected<u64, KernelErr>::err(LK_IND_ERR_INVALID_RETURN);
  }
  TRY(IndVecBox all_args, IndVecBox::create());
  if (lk_ind_get_app_args(__lk_rt, t.raw(), all_args.ptr()) == 0ULL) {
    return expected<u64, KernelErr>::err(LK_IND_ERR_OOM);
  }
  u64 i = m_s.nparams;
  while (i < all_args.size()) {
    if (lk_ind_objvec_push_borrowed(__lk_rt, out_indices, all_args.get(i)) == 0u) {
      return expected<u64, KernelErr>::err(LK_IND_ERR_OOM);
    }
    i = i + 1ULL;
  }
  return expected<u64, KernelErr>::ok(r.value_unchecked());
}

/* Upstream: src/kernel/inductive.cpp:400-407 @ 6cb9bf8b09 (is_rec_argument) [DIV-EXN]. */
expected<optional<u64>, KernelErr> add_inductive_fn::is_rec_argument(bexpr t) {
  ScopedLctxCtx guard(&m_s.lctx);
  TRY(expr cur, whnf(t));
  while (cur.is_pi()) {
    TRY(expr local, mk_local_decl_for(cur.ref()));
    TRY(expr inst, adopt_ind_expr(
      lk_expr_instantiate1(__lk_rt, cur.binding_body().raw(), local.raw())));
    TRY(expr nw, whnf(inst.ref()));
    cur = std::move(nw);
  }
  return is_valid_ind_app(cur.ref());
}

/* Upstream: src/kernel/inductive.cpp:244-303 @ 6cb9bf8b09 (add_inductive_fn::check_inductive_types)
   [DIV-EXN] [DIV-ALLOC] Validates types, params, sorts, `is_impredicative`, & `has_large_elim`. */
expected<void, KernelErr> add_inductive_fn::check_inductive_types(void) {
  TRY(obj_list lvls, adopt_ind_list(lk_level_lparams_to_levels(__lk_rt, m_s.lparams)));
  lk_dec(__lk_rt, m_s.m_levels);
  m_s.m_levels = lvls.steal();
  u64 d_idx = 0ULL;
  while (d_idx < m_s.ind_types.size) {
    bind_type ind_type(m_s.ind_types.data[d_idx]);
    bname nm = ind_type.name();
    bexpr orig_ty = ind_type.type();
    if (lk_env_contains(m_s.pool, m_s.env, nm.raw()) != 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
    }
    TRY(name rec_nm, adopt_ind_name(lk_mk_rec_name(__lk_rt, nm.raw())));
    if (lk_env_contains(m_s.pool, m_s.env, rec_nm.raw()) != 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
    }
    TRY_VOID(ind_check_struct(orig_ty.raw()));
    TRY_VOID(wrap_ind_rc(lk_ind_check_no_mvar_fvar(orig_ty.raw())));
    TRY(expr chk, tc_check(orig_ty, blist(m_s.lparams)));
    (void)chk.raw();
    m_s.nindices[d_idx] = 0ULL;
    u64 i = 0ULL;
    TRY(expr type, whnf(orig_ty));
    while (type.is_pi()) {
      if (i < m_s.nparams) {
        if (d_idx == 0ULL) {
          TRY(expr param, mk_local_decl_for(type.ref()));
          u64 p_raw = param.raw();
          if (lk_ind_objvec_push_owned(__lk_rt, &m_s.params, param.steal()) == 0u) {
            return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
          }
          TRY(expr inst, adopt_ind_expr(
            lk_expr_instantiate1(__lk_rt, type.binding_body().raw(), p_raw)));
          type = std::move(inst);
        } else {
          TRY(bool deq, is_def_eq(type.binding_domain(), get_param_type(i)));
          if (!deq) {
            return expected<void, KernelErr>::err(LK_IND_ERR_PARAM_MISMATCH);
          }
          TRY(expr inst, adopt_ind_expr(
            lk_expr_instantiate1(__lk_rt, type.binding_body().raw(), m_s.params.data[i])));
          type = std::move(inst);
        }
        i = i + 1ULL;
      } else {
        TRY(expr local, mk_local_decl_for(type.ref()));
        TRY(expr inst, adopt_ind_expr(
          lk_expr_instantiate1(__lk_rt, type.binding_body().raw(), local.raw())));
        type = std::move(inst);
        m_s.nindices[d_idx] = m_s.nindices[d_idx] + 1ULL;
      }
      TRY(expr nw, whnf(type.ref()));
      type = std::move(nw);
    }
    if (i != m_s.nparams) {
      return expected<void, KernelErr>::err(LK_IND_ERR_PARAM_MISMATCH);
    }
    TRY(expr sort_e, ensure_sort(type.ref()));
    blevel lvl = sort_e.sort_level();
    u32 it_impred = ind_type.is_impredicative() ? 1u : 0u;
    u32 it_le = ind_type.has_large_elim() ? 1u : 0u;
    if (d_idx == 0ULL) {
      u64 lvl_own = lvl.inc_raw();
      lk_dec(__lk_rt, m_s.m_result_level);
      m_s.m_result_level = lvl_own;
      u32 nz = lk_level_is_never_zero(__lk_rt, m_s.m_result_level);
      if (nz == LK_RES_OOM) { return expected<void, KernelErr>::err(LK_IND_ERR_OOM); }
      m_s.m_is_not_zero = nz;
      m_s.m_has_large_elim = it_le;
      m_s.m_is_impredicative = it_impred;
      if (m_s.m_is_impredicative != 0u) {
        u32 z = lk_level_normalizes_to_zero(__lk_rt, m_s.m_result_level);
        if (z == LK_RES_OOM) { return expected<void, KernelErr>::err(LK_IND_ERR_OOM); }
        if (z == 0u) { return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG); }
      }
    } else {
      u32 eq = lk_level_is_equivalent(__lk_rt, m_s.pool, lvl.raw(), m_s.m_result_level);
      if (eq == LK_RES_OOM) { return expected<void, KernelErr>::err(LK_IND_ERR_OOM); }
      if (eq == 0u) { return expected<void, KernelErr>::err(LK_IND_ERR_UNIV_MISMATCH); }
      if (it_impred != m_s.m_is_impredicative || it_le != m_s.m_has_large_elim) {
        return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG);
      }
    }
    lk_inc(m_s.m_levels);
    TRY(expr ic, adopt_ind_expr(lk_expr_mk_const(__lk_rt, nm.inc_raw(), m_s.m_levels)));
    if (lk_ind_objvec_push_owned(__lk_rt, &m_s.ind_cnsts, ic.steal()) == 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
    }
    d_idx = d_idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:306-327 @ 6cb9bf8b09 (add_inductive_fn::is_rec) [DIV-EXN]. */
expected<bool, KernelErr> add_inductive_fn::is_rec(void) {
  u64 idx = 0ULL;
  while (idx < m_s.ind_types.size) {
    blist cs = bind_type(m_s.ind_types.data[idx]).ctors();
    while (cs.is_cons()) {
      bexpr t(lk_ctor_decl_type(cs.head_raw()));
      while (t.is_pi()) {
        TRY(bool ho, has_ind_occ(t.binding_domain()));
        if (ho) { return expected<bool, KernelErr>::ok(true); }
        t = t.binding_body();
      }
      cs = cs.tail();
    }
    idx = idx + 1ULL;
  }
  return expected<bool, KernelErr>::ok(false);
}

/* Upstream: src/kernel/inductive.cpp:335-349 @ 6cb9bf8b09 (declare_inductive_types)
   [DIV-EXN] [DIV-ALLOC] 4.38.0 7-flag `InductiveVal`, declared AFTER `check_constructors`. */
expected<void, KernelErr> add_inductive_fn::declare_inductive_types(void) {
  TRY(bool rec, is_rec());
  TRY(obj_list all, get_all_inductive_names());
  u32 base_flags = (rec ? 1u : 0u) | ((m_s.is_unsafe & 1u) << 1u) |
    ((m_s.m_is_impredicative & 1u) << 2u) | ((m_s.m_K_target & 1u) << 3u) |
    ((m_s.m_has_large_elim & 1u) << 6u);
  u64 idx = 0ULL;
  while (idx < m_s.ind_types.size) {
    bind_type it(m_s.ind_types.data[idx]);
    bname nm = it.name();
    bexpr ty = it.type();
    if (lk_env_contains(m_s.pool, m_s.env, nm.raw()) != 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
    }
    TRY(IndVecBox cn_vec, IndVecBox::create());
    blist cs = it.ctors();
    while (cs.is_cons()) {
      TRY_VOID(cn_vec.push_borrowed(lk_ctor_decl_name(cs.head_raw())));
      cs = cs.tail();
    }
    TRY(obj_list cn_list, cn_vec.to_list());
    lk_inc(m_s.lparams);
    TRY(obj cval, adopt_ind_obj(lk_cval_mk(__lk_rt, nm.inc_raw(), m_s.lparams, ty.inc_raw())));
    u32 flags = base_flags | (((u32)m_s.m_has_projs[idx] & 1u) << 4u) |
      (((u32)m_s.m_has_eta[idx] & 1u) << 5u);
    TRY(obj ival0, adopt_ind_obj(lk_induct_val_mk(
      __lk_rt, cval.steal(), lk_box(m_s.nparams), lk_box(m_s.nindices[idx]),
      all.inc_raw(), cn_list.steal())));
    TRY(obj ival, adopt_ind_obj(lk_induct_val_finish(
      __lk_rt, ival0.steal(), lk_box(m_s.nnested), flags)));
    TRY(constant_info ci, adopt_ind_cinfo(lk_cinfo_mk_induct(__lk_rt, ival.steal())));
    TRY_VOID(add_const_tracked(ci.ref(), nm));
    idx = idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:430-436 @ 6cb9bf8b09 (declare_inductive_types_as_axioms)
   [DIV-EXN] Issue 16649: declares datatypes as temporary axioms tracked in `ax_names`. */
expected<void, KernelErr> add_inductive_fn::declare_inductive_types_as_axioms(
    LkIndObjVec *ax_names) {
  u64 idx = 0ULL;
  while (idx < m_s.ind_types.size) {
    bind_type it(m_s.ind_types.data[idx]);
    bname nm = it.name();
    bexpr ty = it.type();
    if (lk_env_contains(m_s.pool, m_s.env, nm.raw()) != 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
    }
    lk_inc(m_s.lparams);
    TRY(obj cval, adopt_ind_obj(lk_cval_mk(__lk_rt, nm.inc_raw(), m_s.lparams, ty.inc_raw())));
    TRY(obj aval, adopt_ind_obj(lk_ax_val_mk(__lk_rt, cval.steal(), m_s.is_unsafe)));
    TRY(constant_info ci, adopt_ind_cinfo(lk_cinfo_mk_ax(__lk_rt, aval.steal())));
    u32 arc = lk_env_add_const(__lk_rt, m_s.pool, m_s.env, ci.raw());
    if (arc != LK_ENV_OK) {
      return expected<void, KernelErr>::err(
        (arc == LK_ENV_DUP) ? LK_IND_ERR_DUP_NAME : LK_IND_ERR_OOM);
    }
    if (lk_ind_objvec_push_borrowed(__lk_rt, ax_names, nm.raw()) == 0u) {
      lk_env_erase(__lk_rt, m_s.pool, m_s.env, nm.raw());
      return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
    }
    idx = idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:440-484 @ 6cb9bf8b09 (add_inductive_fn::check_constructors)
   [DIV-EXN] [DIV-ALLOC] Runs under `.sroa` `ScopedAxiomDecls` (issue 16649) & `m_is_impredicative
   || is_geq` (`P0-B9`/`P0-B10`). */
expected<void, KernelErr> add_inductive_fn::check_constructors(void) {
  TRY(IndVecBox ax_names, IndVecBox::create());
  ScopedAxiomDecls ax_guard(m_s.pool, m_s.env, ax_names.ptr());
  TRY_VOID(declare_inductive_types_as_axioms(ax_names.ptr()));
  u64 idx = 0ULL;
  while (idx < m_s.ind_types.size) {
    bind_type it(m_s.ind_types.data[idx]);
    TRY(IndVecBox seen, IndVecBox::create());
    blist cs = it.ctors();
    while (cs.is_cons()) {
      u64 cnstr = cs.head_raw();
      bname nm(lk_ctor_decl_name(cnstr));
      bexpr t0(lk_ctor_decl_type(cnstr));
      if (ind_name_in_vec(m_s.pool, seen.ptr(), nm.raw()) != 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
      }
      TRY_VOID(seen.push_borrowed(nm.raw()));
      if (lk_env_contains(m_s.pool, m_s.env, nm.raw()) != 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
      }
      TRY_VOID(ind_check_struct(t0.raw()));
      TRY_VOID(wrap_ind_rc(lk_ind_check_no_mvar_fvar(t0.raw())));
      TRY(expr chk, tc_check(t0, blist(m_s.lparams)));
      (void)chk.raw();
      {
        ScopedLctxCtx guard(&m_s.lctx);
        expr t = t0.to_owned();
        u64 i = 0ULL;
        while (t.is_pi()) {
          bexpr dom = t.binding_domain();
          if (i < m_s.nparams) {
            TRY(bool deq, is_def_eq(dom, get_param_type(i)));
            if (!deq) {
              return expected<void, KernelErr>::err(LK_IND_ERR_PARAM_MISMATCH);
            }
            TRY(expr inst, adopt_ind_expr(
              lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), m_s.params.data[i])));
            t = std::move(inst);
          } else {
            TRY(expr s, ensure_type(dom));
            if (m_s.m_is_impredicative == 0u) {
              u32 geq = lk_level_is_geq(
                __lk_rt, m_s.pool, m_s.m_result_level, s.sort_level().raw());
              if (geq == LK_RES_OOM) { return expected<void, KernelErr>::err(LK_IND_ERR_OOM); }
              if (geq == 0u) { return expected<void, KernelErr>::err(LK_IND_ERR_UNIV_TOO_BIG); }
            }
            if (m_s.is_unsafe == 0u) {
              TRY_VOID(check_positivity(dom));
            }
            TRY(expr local, mk_local_decl_for(t.ref()));
            TRY(expr inst, adopt_ind_expr(
              lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), local.raw())));
            t = std::move(inst);
          }
          i = i + 1ULL;
        }
        TRY(bool ok_ret, is_valid_ind_app_i(t.ref(), idx));
        if (!ok_ret) {
          return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_RETURN);
        }
      }
      cs = cs.tail();
    }
    idx = idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:486-506 @ 6cb9bf8b09 (add_inductive_fn::declare_constructors)
   [DIV-EXN] [DIV-ALLOC]. */
expected<void, KernelErr> add_inductive_fn::declare_constructors(void) {
  u64 idx = 0ULL;
  while (idx < m_s.ind_types.size) {
    bind_type it(m_s.ind_types.data[idx]);
    bname ind_nm = it.name();
    u64 cidx = 0ULL;
    blist cs = it.ctors();
    while (cs.is_cons()) {
      u64 cnstr = cs.head_raw();
      bname nm(lk_ctor_decl_name(cnstr));
      bexpr ty(lk_ctor_decl_type(cnstr));
      u64 arity = 0ULL;
      bexpr cur = ty;
      while (cur.is_pi()) {
        cur = cur.binding_body();
        arity = arity + 1ULL;
      }
      if (arity < m_s.nparams) {
        return expected<void, KernelErr>::err(LK_IND_ERR_PARAM_MISMATCH);
      }
      u64 nfields = arity - m_s.nparams;
      if (lk_env_contains(m_s.pool, m_s.env, nm.raw()) != 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
      }
      lk_inc(m_s.lparams);
      TRY(obj cval, adopt_ind_obj(lk_cval_mk(__lk_rt, nm.inc_raw(), m_s.lparams, ty.inc_raw())));
      TRY(obj ctorv, adopt_ind_obj(lk_ctor_val_mk(
        __lk_rt, cval.steal(), ind_nm.inc_raw(), lk_box(cidx),
        lk_box(m_s.nparams), lk_box(nfields))));
      u64 ctorv_raw = lk_ctor_val_set_unsafe(ctorv.steal(), m_s.is_unsafe);
      TRY(constant_info ci, adopt_ind_cinfo(lk_cinfo_mk_ctor(__lk_rt, ctorv_raw)));
      TRY_VOID(add_const_tracked(ci.ref(), nm));
      cidx = cidx + 1ULL;
      cs = cs.tail();
    }
    idx = idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean
"

/-! ## 5. Elimination Universe, 4.38.0 Flag Validation, & `mk_rec_infos` -/

lk_c0pp1! lkIndElimSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

/* Upstream: src/kernel/inductive.cpp:711-724 @ 6cb9bf8b09 (get_rec_levels / get_rec_lparams)
   `InductiveWp`-pinned C ABI exports. */
extern \"C\" u64 lk_ind_get_rec_levels(LkIndState *st) {
  if (lk_is_scalar(st->m_elim_level) == 0u &&
      lk_obj_tag(st->m_elim_level) == LK_LEVEL_TAG_PARAM) {
    lk_inc(st->m_elim_level);
    lk_inc(st->m_levels);
    return lk_list_cons(st->rt, st->m_elim_level, st->m_levels);
  }
  lk_inc(st->m_levels);
  return st->m_levels;
}

extern \"C\" u64 lk_ind_get_rec_lparams(LkIndState *st) {
  if (lk_is_scalar(st->m_elim_level) == 0u &&
      lk_obj_tag(st->m_elim_level) == LK_LEVEL_TAG_PARAM) {
    u64 pid = lk_ctor_get(st->m_elim_level, 0u);
    lk_inc(pid);
    lk_inc(st->lparams);
    return lk_list_cons(st->rt, pid, st->lparams);
  }
  lk_inc(st->lparams);
  return st->lparams;
}

/* `InductiveWp`-pinned combined Cs + minors collector. */
extern \"C\" u32 lk_ind_collect_cs_minors(
    LkIndState *st, LkIndObjVec *Cs, LkIndObjVec *minors) {
  u64 i = 0ULL;
  while (i < st->rec_infos_len) {
    if (lk_ind_objvec_push_borrowed(st->rt, Cs, st->rec_infos[i].m_C) == 0u) {
      return LK_IND_ERR_OOM;
    }
    u64 j = 0ULL;
    while (j < st->rec_infos[i].minors.size) {
      if (lk_ind_objvec_push_borrowed(st->rt, minors, st->rec_infos[i].minors.data[j]) == 0u) {
        return LK_IND_ERR_OOM;
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return LK_IND_OK;
}

/* Upstream: src/kernel/inductive.cpp:552-578 @ 6cb9bf8b09 (add_inductive_fn::init_K_target)
   [DIV-EXN] `InductiveWp3`-pinned C ABI export (4.38.0 explicit `is_k` validation). */
extern \"C\" u32 lk_ind_init_k_target(LkIndState *st) {
  st->m_K_target = (lk_indtype_is_k(st->ind_types.data[0ULL]) != 0u) ? 1u : 0u;
  if (st->m_K_target == 0u) {
    u64 k = 1ULL;
    while (k < st->ind_types.size) {
      if (lk_indtype_is_k(st->ind_types.data[k]) != 0u) { return LK_IND_ERR_INVALID_FLAG; }
      k = k + 1ULL;
    }
    return LK_IND_OK;
  }
  if (st->ind_types.size != 1ULL) { return LK_IND_ERR_INVALID_FLAG; }
  u32 nz = lk_level_normalizes_to_zero(st->rt, st->m_result_level);
  if (nz == LK_RES_OOM) { return LK_IND_ERR_OOM; }
  if (nz == 0u) { return LK_IND_ERR_INVALID_FLAG; }
  u64 ctors = lk_indtype_ctors(st->ind_types.data[0ULL]);
  if (lk_list_len(ctors) != 1ULL) { return LK_IND_ERR_INVALID_FLAG; }
  u64 it = lk_ctor_decl_type(lk_ctor_get(ctors, 0u));
  u64 i = 0ULL;
  while (lk_obj_tag(it) == LK_EXPR_FORALLE) {
    if (i < st->nparams) {
      it = lk_ctor_get(it, 2u);
    } else {
      return LK_IND_ERR_INVALID_FLAG;
    }
    i = i + 1ULL;
  }
  return LK_IND_OK;
}

/* Upstream: src/kernel/inductive.cpp:512-535 @ 6cb9bf8b09 (add_inductive_fn::check_large_elim)
   [DIV-EXN] `InductiveWp2`/`InductiveWp3`-pinned C ABI export. */
extern \"C\" u32 lk_ind_check_large_elim(LkIndState *st) {
  if (st->m_has_large_elim == 0u) { return LK_IND_OK; }
  if (st->m_is_impredicative != 0u) { return LK_IND_ERR_INVALID_FLAG; }
  if (st->m_is_not_zero != 0u) { return LK_IND_OK; }
  if (st->ind_types.size > 1ULL) { return LK_IND_ERR_INVALID_FLAG; }
  u64 num_intros = lk_list_len(lk_indtype_ctors(st->ind_types.data[0ULL]));
  if (num_intros == 0ULL) { return LK_IND_OK; }
  if (num_intros == 1ULL) {
    if (st->m_has_eta[0ULL] != 0u || st->m_K_target != 0u) { return LK_IND_OK; }
    return LK_IND_ERR_INVALID_FLAG;
  }
  return LK_IND_ERR_INVALID_FLAG;
}

/* Upstream: src/kernel/inductive.cpp:538-550 @ 6cb9bf8b09 (add_inductive_fn::init_elim_level)
   [DIV-EXN] `InductiveWp2`-pinned C ABI export using 8B `lean::name` RAII. */
extern \"C\" u32 lk_ind_init_elim_level(LkIndState *st) {
  LkRuntime *__lk_rt = st->rt;
  if (st->m_has_large_elim == 0u) {
    lk_dec(__lk_rt, st->m_elim_level);
    st->m_elim_level = lk_level_zero();
    return LK_IND_OK;
  }
  u64 u_base_raw = lk_ind_mk_u_name(__lk_rt);
  if (u_base_raw == 0ULL) { return LK_IND_ERR_OOM; }
  lean::name u_base = lean::name::adopt(u_base_raw);
  lean::name u = lean::name::borrow(u_base.raw());
  u64 idx = 1ULL;
  while (lk_ind_name_in_list(st->pool, st->lparams, u.raw()) != 0u) {
    u64 nu = lk_name_append_index_after(__lk_rt, u_base.raw(), idx);
    if (nu == 0ULL) { return LK_IND_ERR_OOM; }
    u.reset_adopt(nu);
    idx = idx + 1ULL;
  }
  u64 lvl = lk_level_mk_param(__lk_rt, u.steal());
  if (lvl == 0ULL) { return LK_IND_ERR_OOM; }
  lk_dec(__lk_rt, st->m_elim_level);
  st->m_elim_level = lvl;
  return LK_IND_OK;
}

namespace lean {

/* Upstream: src/kernel/inductive.cpp:580-607 @ 6cb9bf8b09 (add_inductive_fn::init_projs_eta)
   [DIV-EXN] Validates per-type `has_projections` and `has_eta` flags. */
expected<void, KernelErr> add_inductive_fn::init_projs_eta(void) {
  u64 idx = 0ULL;
  while (idx < m_s.ind_types.size) {
    bind_type it(m_s.ind_types.data[idx]);
    if (!it.has_projections()) {
      if (it.has_eta()) {
        return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG);
      }
      m_s.m_has_projs[idx] = 0u;
      m_s.m_has_eta[idx] = 0u;
    } else {
      if (lk_list_len(it.ctors().raw()) != 1ULL) {
        return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG);
      }
      if (m_s.nindices[idx] != 0ULL) {
        return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG);
      }
      if (m_s.m_is_impredicative != 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG);
      }
      m_s.m_has_projs[idx] = 1u;
      if (it.has_eta()) {
        TRY(bool rec, is_rec());
        if (rec) {
          return expected<void, KernelErr>::err(LK_IND_ERR_INVALID_FLAG);
        }
        m_s.m_has_eta[idx] = 1u;
      } else {
        m_s.m_has_eta[idx] = 0u;
      }
    }
    idx = idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:728-737 @ 6cb9bf8b09 (collect_Cs / collect_minor_premises)
   [DIV-EXN]. */
expected<void, KernelErr> add_inductive_fn::collect_Cs(LkIndObjVec *Cs) {
  u64 i = 0ULL;
  while (i < m_s.rec_infos_len) {
    if (lk_ind_objvec_push_borrowed(__lk_rt, Cs, m_s.rec_infos[i].m_C) == 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
    }
    i = i + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

expected<void, KernelErr> add_inductive_fn::collect_minor_premises(LkIndObjVec *ms) {
  u64 i = 0ULL;
  while (i < m_s.rec_infos_len) {
    u64 j = 0ULL;
    while (j < m_s.rec_infos[i].minors.size) {
      if (lk_ind_objvec_push_borrowed(__lk_rt, ms, m_s.rec_infos[i].minors.data[j]) == 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
      }
      j = j + 1ULL;
    }
    i = i + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:623-708 @ 6cb9bf8b09 (add_inductive_fn::mk_rec_infos)
   [DIV-EXN] [DIV-ALLOC] Closes `P1-14` sites 1-3 & `P1-15` site 1 via `TRY` + `expr` RAII
   and uses `lk_name_replace_prefix` (`Core/Name`). */
expected<void, KernelErr> add_inductive_fn::mk_rec_infos(void) {
  u64 M = m_s.ind_types.size;
  u64 raw = c0_mheap_malloc(&__lk_rt->mh, M * sizeof(LkIndRecInfo));
  if (raw == 0ULL) { return expected<void, KernelErr>::err(LK_IND_ERR_OOM); }
  m_s.rec_infos = reinterpret_cast<LkIndRecInfo *>(raw);
  m_s.rec_infos_len = M;
  u64 k = 0ULL;
  while (k < M) {
    m_s.rec_infos[k].m_C = LK_LIST_NIL;
    m_s.rec_infos[k].m_major = LK_LIST_NIL;
    lk_ind_objvec_init(&m_s.rec_infos[k].indices);
    lk_ind_objvec_init(&m_s.rec_infos[k].minors);
    k = k + 1ULL;
  }
  TRY(name nm_t, adopt_ind_name(lk_ind_mk_t_name(__lk_rt)));
  TRY(name nm_mot, adopt_ind_name(lk_ind_mk_motive_name(__lk_rt)));
  TRY(obj ih_str, adopt_ind_obj(lk_ind_mk_ih_str(__lk_rt)));

  /* Pass 1: m_indices, m_major, m_C */
  u64 d_idx = 0ULL;
  while (d_idx < M) {
    bind_type ind_type(m_s.ind_types.data[d_idx]);
    TRY(expr t, whnf(ind_type.type()));
    u64 i = 0ULL;
    while (t.is_pi()) {
      if (i < m_s.nparams) {
        TRY(expr nxt, adopt_ind_expr(
          lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), m_s.params.data[i])));
        t = std::move(nxt);
      } else {
        TRY(expr fv, mk_local_decl_for(t.ref()));
        u64 fv_raw = fv.raw();
        if (lk_ind_objvec_push_owned(
              __lk_rt, &m_s.rec_infos[d_idx].indices, fv.steal()) == 0u) {
          return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
        }
        TRY(expr nxt, adopt_ind_expr(
          lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), fv_raw)));
        t = std::move(nxt);
      }
      i = i + 1ULL;
      TRY(expr nw, whnf(t.ref()));
      t = std::move(nw);
    }
    TRY(expr mty0, adopt_ind_expr(lk_ind_mk_app_borrowed(
      __lk_rt, m_s.ind_cnsts.data[d_idx], m_s.params.size, m_s.params.data)));
    TRY(expr mty, adopt_ind_expr(lk_ind_mk_app_n(
      __lk_rt, mty0.steal(), m_s.rec_infos[d_idx].indices.size,
      m_s.rec_infos[d_idx].indices.data)));
    TRY(expr maj, mk_local_decl(nm_t.ref(), mty.ref(), LK_BI_DEFAULT));
    u64 maj_raw = maj.raw();
    m_s.rec_infos[d_idx].m_major = maj.steal();
    lk_inc(m_s.m_elim_level);
    TRY(expr cty, adopt_ind_expr(lk_expr_mk_sort(__lk_rt, m_s.m_elim_level)));
    TRY(expr cty1, mk_pi_one(bexpr(maj_raw), cty.ref()));
    TRY(expr cty2, mk_pi_vec(
      m_s.rec_infos[d_idx].indices.size, m_s.rec_infos[d_idx].indices.data, cty1.ref()));
    name cnm;
    if (M > 1ULL) {
      TRY(name cnm_i, adopt_ind_name(
        lk_name_append_index_after(__lk_rt, nm_mot.raw(), d_idx + 1ULL)));
      cnm = std::move(cnm_i);
    } else {
      cnm = nm_mot;
    }
    TRY(expr cfv, mk_local_decl(cnm.ref(), cty2.ref(), LK_BI_DEFAULT));
    m_s.rec_infos[d_idx].m_C = cfv.steal();
    d_idx = d_idx + 1ULL;
  }

  /* Pass 2: m_minors */
  d_idx = 0ULL;
  while (d_idx < M) {
    bind_type it(m_s.ind_types.data[d_idx]);
    bname ind_nm = it.name();
    blist cs = it.ctors();
    while (cs.is_cons()) {
      u64 cnstr = cs.head_raw();
      bname cnm(lk_ctor_decl_name(cnstr));
      expr minor_ty;
      {
        ScopedLctxCtx guard(&m_s.lctx);
        TRY(IndVecBox b_u, IndVecBox::create());
        TRY(IndVecBox u_vec, IndVecBox::create());
        TRY(IndVecBox v_vec, IndVecBox::create());
        expr t = bexpr(lk_ctor_decl_type(cnstr)).to_owned();
        u64 i = 0ULL;
        while (t.is_pi()) {
          if (i < m_s.nparams) {
            TRY(expr nxt, adopt_ind_expr(
              lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), m_s.params.data[i])));
            t = std::move(nxt);
          } else {
            TRY(expr l, mk_local_decl_for(t.ref()));
            u64 l_raw = l.raw();
            TRY_VOID(b_u.push_owned(l.steal()));
            TRY(optional<u64> ridx, is_rec_argument(t.binding_domain()));
            if (ridx.has_value()) {
              TRY_VOID(u_vec.push_borrowed(l_raw));
            }
            TRY(expr nxt, adopt_ind_expr(
              lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), l_raw)));
            t = std::move(nxt);
          }
          i = i + 1ULL;
        }
        TRY(IndVecBox it_idxs, IndVecBox::create());
        TRY(u64 it_idx, get_I_indices(t.ref(), it_idxs.ptr()));
        TRY(expr c_app0, adopt_ind_expr(lk_ind_mk_app_borrowed(
          __lk_rt, m_s.rec_infos[it_idx].m_C, it_idxs.size(), it_idxs.data())));
        lk_inc(m_s.m_levels);
        TRY(expr intro0, adopt_ind_expr(lk_expr_mk_const(__lk_rt, cnm.inc_raw(), m_s.m_levels)));
        TRY(expr intro1, adopt_ind_expr(lk_ind_mk_app_n(
          __lk_rt, intro0.steal(), m_s.params.size, m_s.params.data)));
        TRY(expr intro, adopt_ind_expr(lk_ind_mk_app_n(
          __lk_rt, intro1.steal(), b_u.size(), b_u.data())));
        TRY(expr c_app, adopt_ind_expr(lk_expr_mk_app(__lk_rt, c_app0.steal(), intro.steal())));

        /* Populate inductive hypotheses `v` for each recursive arg in `u` */
        u64 ui = 0ULL;
        while (ui < u_vec.size()) {
          bexpr u_i(u_vec.get(ui));
          TRY(expr u_inf, infer_type(u_i));
          TRY(expr u_ty, whnf(u_inf.ref()));
          expr vi_ty;
          {
            ScopedLctxCtx xguard(&m_s.lctx);
            TRY(IndVecBox xs, IndVecBox::create());
            while (u_ty.is_pi()) {
              TRY(expr x, mk_local_decl_for(u_ty.ref()));
              u64 x_raw = x.raw();
              TRY_VOID(xs.push_owned(x.steal()));
              TRY(expr inst, adopt_ind_expr(
                lk_expr_instantiate1(__lk_rt, u_ty.binding_body().raw(), x_raw)));
              TRY(expr nw, whnf(inst.ref()));
              u_ty = std::move(nw);
            }
            TRY(IndVecBox u_idxs, IndVecBox::create());
            expected<u64, KernelErr> u_it_r = get_I_indices(u_ty.ref(), u_idxs.ptr());
            if (!u_it_r.has_value()) {
              KernelErr ue = u_it_r.error_unchecked();
              return expected<void, KernelErr>::err(
                (ue == LK_IND_ERR_INVALID_RETURN) ? LK_IND_ERR_NON_POSITIVE : ue);
            }
            u64 u_it_idx = u_it_r.value_unchecked();
            TRY(expr uc_app, adopt_ind_expr(lk_ind_mk_app_borrowed(
              __lk_rt, m_s.rec_infos[u_it_idx].m_C, u_idxs.size(), u_idxs.data())));
            TRY(expr u_app, adopt_ind_expr(lk_ind_mk_app_borrowed(
              __lk_rt, u_i.raw(), xs.size(), xs.data())));
            TRY(expr uc2, adopt_ind_expr(lk_expr_mk_app(__lk_rt, uc_app.steal(), u_app.steal())));
            TRY(expr vty_inner, mk_pi_vec(xs.size(), xs.data(), uc2.ref()));
            vi_ty = std::move(vty_inner);
          }
          u64 udecl = lk_lctx_find_decl(&m_s.lctx, u_i.fvar_name().raw());
          TRY(name vnm, adopt_ind_name(
            lk_name_append_after(__lk_rt, lk_ldecl_user_name(udecl), ih_str.raw())));
          TRY(expr v_i, mk_local_decl(vnm.ref(), vi_ty.ref(), LK_BI_DEFAULT));
          TRY_VOID(v_vec.push_owned(v_i.steal()));
          ui = ui + 1ULL;
        }
        TRY(expr mty1, mk_pi_vec(v_vec.size(), v_vec.data(), c_app.ref()));
        TRY(expr mty2, mk_pi_vec(b_u.size(), b_u.data(), mty1.ref()));
        minor_ty = std::move(mty2);
      }
      TRY(name mnm, adopt_ind_name(
        lk_name_replace_prefix(__lk_rt, m_s.pool, cnm.raw(), ind_nm.raw(), lk_name_anon())));
      TRY(expr mfv, mk_local_decl(mnm.ref(), minor_ty.ref(), LK_BI_DEFAULT));
      if (lk_ind_objvec_push_owned(__lk_rt, &m_s.rec_infos[d_idx].minors, mfv.steal()) == 0u) {
        return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
      }
      cs = cs.tail();
    }
    d_idx = d_idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean
"

/-! ## 6. Recursor Rules & Declaration (`mk_rec_rules`, `declare_recursors`) -/

lk_c0pp1! lkIndRecDeclSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

namespace lean {

/* Upstream: src/kernel/inductive.cpp:739-784 @ 6cb9bf8b09 (add_inductive_fn::mk_rec_rules)
   [DIV-EXN] [DIV-ALLOC] Empty rules when `!m_has_large_elim` (`P0-B12`); closes `P1-14` site 4
   & `P1-15` site 2 via `expected<obj_list, KernelErr>` + `TRY` + `expr` RAII. */
expected<obj_list, KernelErr> add_inductive_fn::mk_rec_rules(
    u64 d_idx, LkIndObjVec *Cs, LkIndObjVec *minors, u64 *minor_idx_p) {
  if (m_s.m_has_large_elim == 0u) {
    return expected<obj_list, KernelErr>::ok(obj_list::adopt(lk_list_nil()));
  }
  TRY(obj_list rec_lvls, get_rec_levels());
  TRY(IndVecBox rules, IndVecBox::create());
  blist cs = bind_type(m_s.ind_types.data[d_idx]).ctors();
  while (cs.is_cons()) {
    u64 cnstr = cs.head_raw();
    bname cnm(lk_ctor_decl_name(cnstr));
    expr comp_rhs;
    u64 nfields = 0ULL;
    {
      ScopedLctxCtx guard(&m_s.lctx);
      TRY(IndVecBox b_u, IndVecBox::create());
      TRY(IndVecBox u_vec, IndVecBox::create());
      TRY(IndVecBox v_vec, IndVecBox::create());
      expr t = bexpr(lk_ctor_decl_type(cnstr)).to_owned();
      u64 i = 0ULL;
      while (t.is_pi()) {
        if (i < m_s.nparams) {
          TRY(expr nxt, adopt_ind_expr(
            lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), m_s.params.data[i])));
          t = std::move(nxt);
        } else {
          TRY(expr l, mk_local_decl_for(t.ref()));
          u64 l_raw = l.raw();
          TRY_VOID(b_u.push_owned(l.steal()));
          TRY(optional<u64> ridx, is_rec_argument(t.binding_domain()));
          if (ridx.has_value()) {
            TRY_VOID(u_vec.push_borrowed(l_raw));
          }
          TRY(expr nxt, adopt_ind_expr(
            lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), l_raw)));
          t = std::move(nxt);
        }
        i = i + 1ULL;
      }
      nfields = b_u.size();
      u64 ui = 0ULL;
      while (ui < u_vec.size()) {
        bexpr u_i(u_vec.get(ui));
        TRY(expr u_inf, infer_type(u_i));
        TRY(expr u_ty, whnf(u_inf.ref()));
        expr v_lam;
        {
          ScopedLctxCtx xguard(&m_s.lctx);
          TRY(IndVecBox xs, IndVecBox::create());
          while (u_ty.is_pi()) {
            TRY(expr x, mk_local_decl_for(u_ty.ref()));
            u64 x_raw = x.raw();
            TRY_VOID(xs.push_owned(x.steal()));
            TRY(expr inst, adopt_ind_expr(
              lk_expr_instantiate1(__lk_rt, u_ty.binding_body().raw(), x_raw)));
            TRY(expr nw, whnf(inst.ref()));
            u_ty = std::move(nw);
          }
          TRY(IndVecBox u_idxs, IndVecBox::create());
          expected<u64, KernelErr> u_it_r = get_I_indices(u_ty.ref(), u_idxs.ptr());
          if (!u_it_r.has_value()) {
            KernelErr ue = u_it_r.error_unchecked();
            return expected<obj_list, KernelErr>::err(
              (ue == LK_IND_ERR_INVALID_RETURN) ? LK_IND_ERR_TC_FAILED : ue);
          }
          u64 u_it_idx = u_it_r.value_unchecked();
          TRY(name rnm, adopt_ind_name(
            lk_mk_rec_name(__lk_rt, bind_type(m_s.ind_types.data[u_it_idx]).name().raw())));
          TRY(expr r0, adopt_ind_expr(
            lk_expr_mk_const(__lk_rt, rnm.steal(), rec_lvls.inc_raw())));
          TRY(expr r1, adopt_ind_expr(lk_ind_mk_app_n(
            __lk_rt, r0.steal(), m_s.params.size, m_s.params.data)));
          TRY(expr r2, adopt_ind_expr(lk_ind_mk_app_n(
            __lk_rt, r1.steal(), Cs->size, Cs->data)));
          TRY(expr r3, adopt_ind_expr(lk_ind_mk_app_n(
            __lk_rt, r2.steal(), minors->size, minors->data)));
          TRY(expr rapp, adopt_ind_expr(lk_ind_mk_app_n(
            __lk_rt, r3.steal(), u_idxs.size(), u_idxs.data())));
          TRY(expr u_app, adopt_ind_expr(lk_ind_mk_app_borrowed(
            __lk_rt, u_i.raw(), xs.size(), xs.data())));
          TRY(expr rapp_full, adopt_ind_expr(
            lk_expr_mk_app(__lk_rt, rapp.steal(), u_app.steal())));
          TRY(expr lam_inner, mk_lambda_vec(xs.size(), xs.data(), rapp_full.ref()));
          v_lam = std::move(lam_inner);
        }
        TRY_VOID(v_vec.push_owned(v_lam.steal()));
        ui = ui + 1ULL;
      }
      TRY(expr e0, adopt_ind_expr(lk_ind_mk_app_borrowed(
        __lk_rt, minors->data[*minor_idx_p], b_u.size(), b_u.data())));
      TRY(expr e_app, adopt_ind_expr(lk_ind_mk_app_n(
        __lk_rt, e0.steal(), v_vec.size(), v_vec.data())));
      TRY(expr l1, mk_lambda_vec(b_u.size(), b_u.data(), e_app.ref()));
      TRY(expr l2, mk_lambda_vec(minors->size, minors->data, l1.ref()));
      TRY(expr l3, mk_lambda_vec(Cs->size, Cs->data, l2.ref()));
      TRY(expr l4, mk_lambda_vec(m_s.params.size, m_s.params.data, l3.ref()));
      comp_rhs = std::move(l4);
    }
    TRY(obj rule, adopt_ind_obj(
      lk_rec_rule_mk(__lk_rt, cnm.inc_raw(), lk_box(nfields), comp_rhs.steal())));
    TRY_VOID(rules.push_owned(rule.steal()));
    *minor_idx_p = *minor_idx_p + 1ULL;
    cs = cs.tail();
  }
  return rules.to_list();
}

/* Upstream: src/kernel/inductive.cpp:787-811 @ 6cb9bf8b09 (add_inductive_fn::declare_recursors)
   [DIV-EXN] [DIV-ALLOC]. */
expected<void, KernelErr> add_inductive_fn::declare_recursors(void) {
  TRY(IndVecBox Cs, IndVecBox::create());
  TRY(IndVecBox minors, IndVecBox::create());
  TRY_VOID(collect_Cs(Cs.ptr()));
  TRY_VOID(collect_minor_premises(minors.ptr()));
  TRY(obj_list all, get_all_inductive_names());
  TRY(obj_list rec_lps, get_rec_lparams());
  TRY(RawMemBox midx_box, RawMemBox::alloc(8ULL));
  u64 *midx_p = reinterpret_cast<u64 *>(midx_box.raw());
  *midx_p = 0ULL;
  u32 flags = (m_s.m_K_target & 1u) | ((m_s.is_unsafe & 1u) << 1u);
  u64 d_idx = 0ULL;
  while (d_idx < m_s.ind_types.size) {
    LkIndRecInfo *info = &m_s.rec_infos[d_idx];
    TRY(expr capp0, adopt_ind_expr(lk_ind_mk_app_borrowed(
      __lk_rt, info->m_C, info->indices.size, info->indices.data)));
    lk_inc(info->m_major);
    TRY(expr capp, adopt_ind_expr(lk_expr_mk_app(__lk_rt, capp0.steal(), info->m_major)));
    TRY(expr rt1, mk_pi_one(bexpr(info->m_major), capp.ref()));
    TRY(expr rt2, mk_pi_vec(info->indices.size, info->indices.data, rt1.ref()));
    TRY(expr rt3, mk_pi_vec(minors.size(), minors.data(), rt2.ref()));
    TRY(expr rt4, mk_pi_vec(Cs.size(), Cs.data(), rt3.ref()));
    TRY(expr rt5, mk_pi_vec(m_s.params.size, m_s.params.data, rt4.ref()));
    TRY(expr rec_ty, adopt_ind_expr(lk_expr_infer_implicit(__lk_rt, rt5.raw(), 1u)));
    TRY(obj_list rules, mk_rec_rules(d_idx, Cs.ptr(), minors.ptr(), midx_p));
    TRY(name rnm, adopt_ind_name(
      lk_mk_rec_name(__lk_rt, bind_type(m_s.ind_types.data[d_idx]).name().raw())));
    if (lk_env_contains(m_s.pool, m_s.env, rnm.raw()) != 0u) {
      return expected<void, KernelErr>::err(LK_IND_ERR_DUP_NAME);
    }
    TRY(obj cval, adopt_ind_obj(
      lk_cval_mk(__lk_rt, rnm.inc_raw(), rec_lps.inc_raw(), rec_ty.steal())));
    TRY(obj rval0, adopt_ind_obj(lk_rec_val_mk(
      __lk_rt, cval.steal(), all.inc_raw(), lk_box(m_s.nparams),
      lk_box(m_s.nindices[d_idx]), lk_box(Cs.size()))));
    TRY(obj rval, adopt_ind_obj(lk_rec_val_finish(
      __lk_rt, rval0.steal(), lk_box(minors.size()), rules.steal(), flags)));
    TRY(constant_info ci, adopt_ind_cinfo(lk_cinfo_mk_rec(__lk_rt, rval.steal())));
    TRY_VOID(add_const_tracked(ci.ref(), rnm.ref()));
    d_idx = d_idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

} // namespace lean
"

/-! ## 7. Defensive Recursor Self-Check & Phase 1 Entrypoint (`operator()`, `lk_ind_add_core`) -/

lk_c0pp1! lkIndRecCheckSrc "
#include \"lk_local_ctx.hpp\"
#include \"lk_c0pp1_prelude.hpp\"
#include \"lk_inductive.hpp\"

namespace lean {

/* Upstream: src/kernel/inductive.cpp:821-858 @ 6cb9bf8b09 (add_inductive_fn::check_recursors)
   [DIV-EXN] [DIV-ALLOC] Closes `P1-14` site 5 & `P1-15` site 3 via `TRY` + `expr` RAII. */
expected<void, KernelErr> add_inductive_fn::check_recursors(void) {
  TRY(IndVecBox Cs, IndVecBox::create());
  TRY(IndVecBox minors, IndVecBox::create());
  TRY_VOID(collect_Cs(Cs.ptr()));
  TRY_VOID(collect_minor_premises(minors.ptr()));
  TRY(obj_list rec_lps, get_rec_lparams());
  TRY(obj_list rec_lvls, get_rec_levels());
  u64 d_idx = 0ULL;
  while (d_idx < m_s.ind_types.size) {
    bind_type ind_type(m_s.ind_types.data[d_idx]);
    TRY(name rnm, adopt_ind_name(lk_mk_rec_name(__lk_rt, ind_type.name().raw())));
    bcinfo rec_ci(lk_env_find_rt(__lk_rt, m_s.pool, m_s.env, rnm.raw()));
    if (rec_ci.is_null()) {
      return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK);
    }
    expected<expr, KernelErr> chk_r = tc_check(rec_ci.type(), rec_lps.ref());
    if (!chk_r.has_value()) {
      return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK);
    }
    TRY(expr rp0, adopt_ind_expr(
      lk_expr_mk_const(__lk_rt, rnm.inc_raw(), rec_lvls.inc_raw())));
    TRY(expr rp1, adopt_ind_expr(lk_ind_mk_app_n(
      __lk_rt, rp0.steal(), m_s.params.size, m_s.params.data)));
    TRY(expr rp2, adopt_ind_expr(lk_ind_mk_app_n(__lk_rt, rp1.steal(), Cs.size(), Cs.data())));
    TRY(expr rec_pre, adopt_ind_expr(lk_ind_mk_app_n(
      __lk_rt, rp2.steal(), minors.size(), minors.data())));
    blist cs = ind_type.ctors();
    while (cs.is_cons()) {
      u64 cnstr = cs.head_raw();
      bname cnm(lk_ctor_decl_name(cnstr));
      ScopedLctxCtx guard(&m_s.lctx);
      TRY(IndVecBox b_u, IndVecBox::create());
      expr t = bexpr(lk_ctor_decl_type(cnstr)).to_owned();
      u64 i = 0ULL;
      while (t.is_pi()) {
        if (i < m_s.nparams) {
          TRY(expr nxt, adopt_ind_expr(
            lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), m_s.params.data[i])));
          t = std::move(nxt);
        } else {
          TRY(expr l, mk_local_decl_for(t.ref()));
          u64 l_raw = l.raw();
          TRY_VOID(b_u.push_owned(l.steal()));
          TRY(expr nxt, adopt_ind_expr(
            lk_expr_instantiate1(__lk_rt, t.binding_body().raw(), l_raw)));
          t = std::move(nxt);
        }
        i = i + 1ULL;
      }
      TRY(IndVecBox it_idxs, IndVecBox::create());
      expected<u64, KernelErr> chk_idx_r = get_I_indices(t.ref(), it_idxs.ptr());
      if (!chk_idx_r.has_value()) {
        KernelErr ce = chk_idx_r.error_unchecked();
        return expected<void, KernelErr>::err(
          (ce == LK_IND_ERR_INVALID_RETURN) ? LK_IND_ERR_REC_CHECK : ce);
      }
      lk_inc(m_s.m_levels);
      TRY(expr intro0, adopt_ind_expr(lk_expr_mk_const(__lk_rt, cnm.inc_raw(), m_s.m_levels)));
      TRY(expr intro1, adopt_ind_expr(lk_ind_mk_app_n(
        __lk_rt, intro0.steal(), m_s.params.size, m_s.params.data)));
      TRY(expr intro, adopt_ind_expr(lk_ind_mk_app_n(
        __lk_rt, intro1.steal(), b_u.size(), b_u.data())));
      TRY(expr lhs0, adopt_ind_expr(lk_ind_mk_app_borrowed(
        __lk_rt, rec_pre.raw(), it_idxs.size(), it_idxs.data())));
      TRY(expr lhs, adopt_ind_expr(lk_expr_mk_app(__lk_rt, lhs0.steal(), intro.steal())));
      expected<expr, KernelErr> exp_r = infer_type(lhs.ref());
      if (!exp_r.has_value()) { return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK); }
      expr exp_ty = std::move(exp_r).value_unchecked();
      expected<expr, KernelErr> red_r = whnf(lhs.ref());
      if (!red_r.has_value()) { return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK); }
      expr reduct = std::move(red_r).value_unchecked();
      expected<expr, KernelErr> act_r = infer_type(reduct.ref());
      if (!act_r.has_value()) { return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK); }
      expr act_ty = std::move(act_r).value_unchecked();
      expected<bool, KernelErr> eq_r = is_def_eq(act_ty.ref(), exp_ty.ref());
      if (!eq_r.has_value() || !eq_r.value_unchecked()) {
        return expected<void, KernelErr>::err(LK_IND_ERR_REC_CHECK);
      }
      cs = cs.tail();
    }
    d_idx = d_idx + 1ULL;
  }
  return expected<void, KernelErr>::ok();
}

/* Upstream: src/kernel/inductive.cpp:860-874 @ 6cb9bf8b09 (add_inductive_fn::operator())
   [DIV-EXN] [DIV-ALLOC] Full 12-step 4.38.0 pipeline with `.sroa` `ScopedEnvRollback`. */
expected<void, KernelErr> add_inductive_fn::run(void) {
  if (m_s.ind_types.size == 0ULL) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  ScopedEnvRollback rb(m_s.pool, m_s.env, &m_s.added_names);
  TRY_VOID(wrap_ind_rc(lk_ind_check_dup_lparams(m_s.pool, m_s.lparams)));
  TRY_VOID(check_inductive_types());
  TRY_VOID(init_projs_eta());
  TRY_VOID(init_K_target());
  TRY_VOID(check_large_elim());
  TRY_VOID(init_elim_level());
  TRY_VOID(check_constructors());
  TRY_VOID(declare_inductive_types());
  TRY_VOID(declare_constructors());
  TRY_VOID(mk_rec_infos());
  TRY_VOID(declare_recursors());
  TRY_VOID(check_recursors());
  rb.commit();
  return expected<void, KernelErr>::ok();
}

expected<void, KernelErr> add_inductive_core(
    BiPool *pool, LkEnv *env, bdecl decl, u64 nnested, LkIndTcOps *ops) {
  if (env == nullptr || ops == nullptr || decl.is_null() || lk_is_scalar(decl.raw()) != 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  if (decl.kind() != LK_DECL_INDUCT || lk_is_scalar(decl.induct_nparams_raw()) == 0u) {
    return expected<void, KernelErr>::err(LK_IND_ERR_INVALID);
  }
  LkIndState *st_raw = lk_ind_state_new(__lk_rt, pool, env, decl.raw(), nnested, ops);
  if (st_raw == nullptr) {
    return expected<void, KernelErr>::err(LK_IND_ERR_OOM);
  }
  IndStateBox own_st(reinterpret_cast<u64>(st_raw), 0u);
  add_inductive_fn *fn = reinterpret_cast<add_inductive_fn *>(own_st.ptr());
  TRY_VOID(fn->run());
  return expected<void, KernelErr>::ok();
}

} // namespace lean

extern \"C\" u32 lk_ind_add_core(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, u64 nnested, LkIndTcOps *ops) {
  if ((u64)rt == 0ULL) {
    return LK_IND_ERR_INVALID;
  }
  LkRuntime *__lk_rt = rt;
  expected<void, lean::KernelErr> res =
    lean::add_inductive_core(pool, env, lean::bdecl(decl), nnested, ops);
  return res.has_value() ? LK_IND_OK : res.error_unchecked();
}
"

/-- Base utility functions (`lkIndBaseSrc`, WP-certifiable core helpers). -/
@[expose] def lkIndBase_fns : List Fn :=
  lkIndBaseSrc_fns

/-- All Phase 1 mutual non-nested inductive `c0++1` functions. -/
@[expose] def lkInd_fns : List Fn :=
  lkIndBaseSrc_fns ++ lkIndPreCheckSrc_fns ++ lkIndStateSrc_fns ++
  lkIndTcPosSrc_fns ++ lkIndCheckDeclSrc_fns ++ lkIndElimSrc_fns ++
  lkIndRecDeclSrc_fns ++ lkIndRecCheckSrc_fns

/-- Closed acyclic module combining `lkLocalCtxFullMod`, `Decl`/`UpstreamEnv`/`Environment`,
`lkC0pp1Util_fns` (`lk_env_erase_vec`), and Phase 1 `Inductive` (`lkInd_fns`). -/
@[expose] def lkIndMod : LeanQbe.T.Module :=
  { fns := lkLocalCtxFullMod.fns ++ lkDecl_fns ++ lkUpstreamEnv_fns ++ lkEnv_fns ++ lkEnvRt_fns ++
      lkC0pp1Util_fns ++ lkInd_fns
    externs := []
    exits := [] }

end

#guard lkInd_fns.all Fn.noStackAlloc
#guard lkInd_fns.all (fun f => f.as.length <= 6)
#guard lkInd_fns.all (fun f => f.checkCallsOk f.callees [])
#guard (lkIndMod.fns.map Fn.name).eraseDups.length == lkIndMod.fns.length
#guard lkIndMod.checkAcyclicTrie == true

public section

theorem lkIndMod_checkAcyclicTrie : lkIndMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkIndBase_fns_wf : ∀ f ∈ lkIndBase_fns, f.Wf :=
  lkIndBaseSrc_fns_wf

theorem lkInd_fns_wf : ∀ f ∈ lkInd_fns, f.Wf := by
  intro f hf
  simp only [lkInd_fns, List.mem_append] at hf
  rcases hf with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
  · exact lkIndBaseSrc_fns_wf f h1
  · exact lkIndPreCheckSrc_fns_wf f h2
  · exact lkIndStateSrc_fns_wf f h3
  · exact lkIndTcPosSrc_fns_wf f h4
  · exact lkIndCheckDeclSrc_fns_wf f h5
  · exact lkIndElimSrc_fns_wf f h6
  · exact lkIndRecDeclSrc_fns_wf f h7
  · exact lkIndRecCheckSrc_fns_wf f h8

end

#assert_std3 lkIndMod_checkAcyclicTrie
#assert_std3 lkInd_fns_wf

end LeanQbe.T.Examples.LeanKernel.Env.Inductive
