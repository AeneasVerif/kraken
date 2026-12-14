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
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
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
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
meta import LeanQbe.T.Native.Std3Guard

/-!
# Phase 1 Mutual Non-Nested Inductives (`Env/Inductive`, `LK-3b.2`)

Architecture-isolated (`0` ISA imports, `0` `Accel/` imports, `0` `stackalloc`, acyclic, `<= 6`
args, `<= std3`) C++0 port of upstream Lean `4.38.0` `src/kernel/inductive.cpp` lines `122-874`
and `1222-1250`:
1. **Clean POD TypeChecker Callback Table (`LkIndTcOps`, `sizeof == 56`)**:
   - `whnf_fn`, `infer_fn`, `check_fn`, `ensure_sort_fn`, `ensure_type_fn`, `is_def_eq_fn`
     (each taking `(void *tc_ctx, LkEnv *env, LkLocalCtx *lctx, u32 safety, ...)`), plus
     `void *tc_ctx`.
2. **Pre-Checks (`inductive.cpp:122-152, 1222-1250`)**:
   - `lk_ind_check_no_nested_aux`: rejects any `Const` or `Proj` whose name has prefix `_nested`.
   - `lk_ind_precheck_decl`: checks no mvars/fvars, no loose bvars, no `_nested`, uniform occs.
3. **Full 12-Step 4.38.0 Mutual Non-Nested Pipeline (`lk_ind_add_core`, `inductive.cpp:154-874`)**:
   - `check_dup_lparams` -> `check_inductive_types` (validating `is_impredicative` & mutual
     agreement on `is_impredicative`/`has_large_elim`) -> `init_projs_eta` (per-type
     `m_has_projs`/`m_has_eta`) -> `init_k_target` (explicit `is_k`) -> `check_large_elim` ->
     `init_elim_level` -> `check_constructors` (under temporary `axInfo` decls per issue 16649 and
     `m_is_impredicative || is_geq`) -> `declare_inductive_types` (7-flag `InductiveVal`) ->
     `declare_constructors` -> `mk_rec_infos` -> `declare_recursors` (empty `rules` when
     `!m_has_large_elim`) -> `check_recursors`, with transactional rollback on any error/OOM.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Inductive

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

#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_object_ref.hpp\"
#include \"lk_name.h\"
#include \"lk_level.h\"
#include \"lk_expr.h\"
#include \"lk_decl.h\"
#include \"lk_env.h\"
#include \"lk_local_ctx.hpp\"
#define LK_CORE_CPP_HPP
#include \"lk_for_each.hpp\"

/* Error / status codes returned by `lk_ind_*` and `lk_env_add_inductive`. */
#define LK_IND_OK                   0u
#define LK_IND_ERR_OOM              1u
#define LK_IND_ERR_INVALID          2u
#define LK_IND_ERR_DUP_UNIV_PARAM   3u
#define LK_IND_ERR_DUP_NAME         4u
#define LK_IND_ERR_HAS_MVAR_FVAR    5u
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

#define LK_IND_TC_ERR_IDX          0xFFFFFFFFFFFFFFFDULL
#define LK_IND_NOT_FOUND           0xFFFFFFFFFFFFFFFEULL
#define LK_IND_OOM_IDX             0xFFFFFFFFFFFFFFFFULL
#define LK_IND_RULES_TC_ERR        2ULL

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

#ifndef LK_OBJ_VEC_POD_DEFINED
#define LK_OBJ_VEC_POD_DEFINED
/* Heap-backed owned-object dynamic vector (24 bytes, zero inline arrays -> 0 stackalloc). */
struct LkIndObjVec {
  u64 *data;
  u64  size;
  u64  cap;
};

static_assert(sizeof(LkIndObjVec) == 24ULL, \"LkIndObjVec must be 24 bytes\");
#endif

/* Per-inductive recursor info (`add_inductive_fn::rec_info`, 64 bytes). */
struct LkIndRecInfo {
  u64         m_C;
  u64         m_major;
  LkIndObjVec indices;
  LkIndObjVec minors;
};

static_assert(sizeof(LkIndRecInfo) == 64ULL, \"LkIndRecInfo must be 64 bytes\");

/* Heap-allocated `add_inductive_fn` state (zero stackalloc, transactional rollback list). */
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

extern \"C\" {
  u64 lk_unbox(u64 o);
  u64 lk_nat_to_u64_sat(u64 o);
  u64 lk_name_append(LkRuntime *rt, u64 a, u64 b);
  u32 lk_name_is_prefix_of(BiPool *pool, u64 p, u64 n);
  u64 lk_name_append_after(LkRuntime *rt, u64 n, u64 suffix_str);
  u64 lk_name_append_index_after(LkRuntime *rt, u64 n, u64 idx);
  u64 lk_list_nil(void);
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
  u32 lk_expr_has_fvar(u64 e);
  u32 lk_expr_has_mvar(u64 e);
  u32 lk_expr_has_loose_bvars(u64 e);
  u32 lk_expr_binder_info(u64 e);
  u64 lk_expr_mk_sort(LkRuntime *rt, u64 u);
  u64 lk_expr_mk_const(LkRuntime *rt, u64 name, u64 us);
  u64 lk_expr_mk_app(LkRuntime *rt, u64 fn, u64 arg);
  u64 lk_expr_get_app_fn(u64 e);
  u64 lk_expr_get_app_num_args(u64 e);
  u64 lk_expr_consume_type_annotations(u64 e);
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
  u64 lk_induct_val_nparams(u64 v);
  u64 lk_induct_val_nindices(u64 v);
  u64 lk_induct_val_all(u64 v);
  u64 lk_induct_val_ctors(u64 v);
  u64 lk_induct_val_nnested(u64 v);
  u32 lk_induct_val_is_rec(u64 v);
  u32 lk_induct_val_is_unsafe(u64 v);
  u32 lk_induct_val_is_impredicative(u64 v);
  u32 lk_induct_val_is_k(u64 v);
  u32 lk_induct_val_has_projections(u64 v);
  u32 lk_induct_val_has_eta(u64 v);
  u32 lk_induct_val_has_large_elim(u64 v);
  u64 lk_ctor_val_mk(LkRuntime *rt, u64 cv, u64 ind, u64 cidx, u64 np, u64 nf);
  u64 lk_ctor_val_set_unsafe(u64 o, u32 is_unsafe);
  u64 lk_ctor_val_induct(u64 v);
  u64 lk_ctor_val_cidx(u64 v);
  u64 lk_ctor_val_nparams(u64 v);
  u64 lk_ctor_val_nfields(u64 v);
  u32 lk_ctor_val_is_unsafe(u64 v);
  u64 lk_rec_rule_mk(LkRuntime *rt, u64 ctor, u64 nfields, u64 rhs);
  u64 lk_rec_rule_ctor(u64 r);
  u64 lk_rec_rule_nfields(u64 r);
  u64 lk_rec_rule_rhs(u64 r);
  u64 lk_rec_val_mk(LkRuntime *rt, u64 cv, u64 all, u64 np, u64 ni, u64 nm);
  u64 lk_rec_val_finish(LkRuntime *rt, u64 o, u64 nmin, u64 rules, u32 flags);
  u64 lk_rec_val_nparams(u64 v);
  u64 lk_rec_val_nindices(u64 v);
  u64 lk_rec_val_nmotives(u64 v);
  u64 lk_rec_val_nminors(u64 v);
  u64 lk_rec_val_rules(u64 v);
  u32 lk_rec_val_k(u64 v);
  u32 lk_rec_val_is_unsafe(u64 v);
  u64 lk_cinfo_mk_ax(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_induct(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_ctor(LkRuntime *rt, u64 v);
  u64 lk_cinfo_mk_rec(LkRuntime *rt, u64 v);
  u32 lk_cinfo_kind(u64 ci);
  u64 lk_cinfo_val(u64 ci);
  u64 lk_cinfo_name(u64 ci);
  u64 lk_cinfo_lparams(u64 ci);
  u64 lk_cinfo_type(u64 ci);
  u64 lk_ctor_decl_mk(LkRuntime *rt, u64 name, u64 ty);
  u64 lk_indtype_mk(LkRuntime *rt, u64 name, u64 ty, u64 ctors);
  u64 lk_indtype_mk_flags(LkRuntime *rt, u64 name, u64 ty, u64 ctors, u32 flags);
  u64 lk_decl_mk_induct(LkRuntime *rt, u64 lparams, u64 nparams, u64 types, u32 is_unsafe);
  u32 lk_decl_kind(u64 d);
  u64 lk_decl_induct_lparams(u64 d);
  u64 lk_decl_induct_nparams(u64 d);
  u64 lk_decl_induct_types(u64 d);
  u32 lk_decl_is_unsafe_induct(u64 d);
  u64 lk_indtype_name(u64 it);
  u64 lk_indtype_type(u64 it);
  u64 lk_indtype_ctors(u64 it);
  u32 lk_indtype_is_impredicative(u64 it);
  u32 lk_indtype_is_k(u64 it);
  u32 lk_indtype_has_projections(u64 it);
  u32 lk_indtype_has_eta(u64 it);
  u32 lk_indtype_has_large_elim(u64 it);
  u64 lk_ctor_decl_name(u64 cd);
  u64 lk_ctor_decl_type(u64 cd);
  u64 lk_mk_rec_name(LkRuntime *rt, u64 decl_name);
  void lk_env_init(LkEnv *env, u32 trust_level);
  void lk_env_destroy(LkRuntime *rt, LkEnv *env);
  u64 lk_env_find(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_contains(BiPool *pool, LkEnv *env, u64 name);
  u32 lk_env_add_const(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 cinfo);
  u32 lk_env_erase(LkRuntime *rt, BiPool *pool, LkEnv *env, u64 name);
  void lk_ngen_init(LkNameGen *ng, u64 prefix);
  void lk_ngen_destroy(LkRuntime *rt, LkNameGen *ng);
  void lk_lctx_init(LkLocalCtx *lctx, BiPool *pool);
  void lk_lctx_destroy(LkRuntime *rt, LkLocalCtx *lctx);
  u64 lk_lctx_mk_cdecl_fresh(LkRuntime *rt, LkLocalCtx *lctx, LkNameGen *ng,
      u64 uname, u64 ty, u32 bi);
  u64 lk_lctx_find_decl(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_lctx_get_type(LkLocalCtx *lctx, u64 fvar_name);
  u64 lk_ldecl_user_name(u64 d);
  u64 lk_lctx_mk_lambda(LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars,
      u64 body, u32 remove_dead_let);
  u64 lk_lctx_mk_pi(LkRuntime *rt, LkLocalCtx *lctx, u64 num, u64 *fvars,
      u64 body, u32 remove_dead_let);
  /* Phase 1 internal & public `Env/Inductive` C ABI prototypes. */
  void lk_ind_objvec_init(LkIndObjVec *v);
  LkIndObjVec * lk_ind_objvec_new(LkRuntime *rt);
  void lk_ind_objvec_destroy(LkRuntime *rt, LkIndObjVec *v);
  u32 lk_ind_objvec_push_owned(LkRuntime *rt, LkIndObjVec *v, u64 o);
  u32 lk_ind_objvec_push_borrowed(LkRuntime *rt, LkIndObjVec *v, u64 o);
  u64 lk_ind_vec_to_list(LkRuntime *rt, u64 *items, u64 len);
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
  u64 lk_ind_name_replace_prefix(LkRuntime *rt, BiPool *pool, u64 n, u64 pfx, u64 npfx);
  u64 lk_ind_get_app_args(LkRuntime *rt, u64 e, LkIndObjVec *out);
  u64 lk_ind_mk_app_n(LkRuntime *rt, u64 fn_owned, u64 n, u64 *args);
  u64 lk_ind_mk_app_borrowed(LkRuntime *rt, u64 fn_borrowed, u64 n, u64 *args);
  u32 lk_ind_check_no_nested_aux(LkRuntime *rt, BiPool *pool, u64 e);
  u32 lk_ind_check_uniform_ind_occs(LkRuntime *rt, BiPool *pool, u64 decl);
  u32 lk_ind_precheck_decl(LkRuntime *rt, BiPool *pool, u64 decl);
  u64 lk_ind_tc_whnf(LkIndState *st, u64 e);
  u64 lk_ind_tc_infer(LkIndState *st, u64 e);
  u64 lk_ind_tc_check(LkIndState *st, u64 e, u64 lparams);
  u64 lk_ind_tc_ensure_sort(LkIndState *st, u64 e);
  u64 lk_ind_tc_ensure_type(LkIndState *st, u64 e);
  u32 lk_ind_tc_is_def_eq(LkIndState *st, u64 a, u64 b);
  u64 lk_ind_mk_local_decl(LkIndState *st, u64 uname, u64 ty, u32 bi);
  u64 lk_ind_mk_local_decl_for(LkIndState *st, u64 pi_expr);
  void lk_ind_state_destroy(LkIndState *st, u32 do_rollback);
  LkIndState * lk_ind_state_new(LkRuntime *rt, BiPool *pool, LkEnv *env,
      u64 decl, u64 nnested, LkIndTcOps *ops);
  u32 lk_ind_is_ind_occ(LkIndState *st, u64 e);
  u32 lk_ind_has_ind_occ(LkIndState *st, u64 t);
  u32 lk_ind_is_valid_ind_app_i(LkIndState *st, u64 t, u64 idx);
  u64 lk_ind_is_valid_ind_app(LkIndState *st, u64 t);
  u64 lk_ind_get_I_indices(LkIndState *st, u64 t, LkIndObjVec *out_indices);
  u64 lk_ind_is_rec_argument(LkIndState *st, u64 t);
  u32 lk_ind_check_positivity(LkIndState *st, u64 t);
  u32 lk_ind_check_inductive_types(LkIndState *st);
  u32 lk_ind_compute_is_rec(LkIndState *st);
  u64 lk_ind_all_names_list(LkIndState *st);
  u32 lk_ind_declare_inductive_types(LkIndState *st);
  u32 lk_ind_check_constructors(LkIndState *st);
  u32 lk_ind_declare_constructors(LkIndState *st);
  u32 lk_ind_init_projs_eta(LkIndState *st);
  u32 lk_ind_init_k_target(LkIndState *st);
  u32 lk_ind_check_large_elim(LkIndState *st);
  u32 lk_ind_init_elim_level(LkIndState *st);
  u64 lk_ind_get_rec_levels(LkIndState *st);
  u64 lk_ind_get_rec_lparams(LkIndState *st);
  u32 lk_ind_collect_cs_minors(LkIndState *st, LkIndObjVec *Cs, LkIndObjVec *minors);
  u32 lk_ind_mk_rec_infos(LkIndState *st);
  u64 lk_ind_mk_rec_rules(LkIndState *st, u64 d_idx, LkIndObjVec *Cs,
      LkIndObjVec *minors, u64 *minor_idx_p);
  u32 lk_ind_declare_recursors(LkIndState *st);
  u32 lk_ind_check_recursors(LkIndState *st);
  u32 lk_ind_add_core(LkRuntime *rt, BiPool *pool, LkEnv *env,
      u64 decl, u64 nnested, LkIndTcOps *ops);
}

namespace lean {

#ifndef LK_C0PP1_PRELUDE_HPP
#define LK_SCOPED_OBJ_VEC_DEFINED
/* Zero-stackalloc RAII handle for heap-allocated `LkIndObjVec` (`sizeof == 16`, .sroa). */
class ScopedObjVec {
private:
  LkRuntime   *m_rt;
  LkIndObjVec *m_v;
public:
  inline ScopedObjVec(LkRuntime *rt, LkIndObjVec *v) : m_rt(rt), m_v(v) {}
  ScopedObjVec(const ScopedObjVec &) = delete;
  ScopedObjVec & operator=(const ScopedObjVec &) = delete;
  inline ~ScopedObjVec() {
    if (m_v != nullptr) {
      if (m_v->data != nullptr) {
        u64 i = 0ULL;
        while (i < m_v->size) {
          lk_dec(m_rt, m_v->data[i]);
          i = i + 1ULL;
        }
        c0_mheap_free(&m_rt->mh, reinterpret_cast<u64>(m_v->data));
      }
      c0_mheap_free(&m_rt->mh, reinterpret_cast<u64>(m_v));
    }
  }
  inline LkIndObjVec * ptr(void) const { return m_v; }
};

static_assert(sizeof(ScopedObjVec) == 16ULL, \"ScopedObjVec must be 16 bytes\");
#endif

} // namespace lean

#endif
"

/-! ## 1. Base Helpers: Owned-Object Vector, ASCII Names, `replace_prefix`, & App Spines -/

lk_cpp0! lkIndBaseSrc "
#include \"lk_inductive.hpp\"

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

/* Allocate constant ASCII kernel strings/names without `.rodata` or `stackalloc`. */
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

extern \"C\" u32 lk_ind_check_no_mvar_fvar(u64 e) {
  if (lk_expr_has_mvar(e) != 0u || lk_expr_has_fvar(e) != 0u) {
    return LK_IND_ERR_HAS_MVAR_FVAR;
  }
  return LK_IND_OK;
}

/* Upstream `name::replace_prefix(prefix, new_prefix)` (`util/name.cpp:199-211`), iterative. */
extern \"C\" u64 lk_ind_name_replace_prefix(
    LkRuntime *rt, BiPool *pool, u64 n, u64 prefix, u64 new_prefix) {
  if (lk_name_eq(pool, n, prefix) != 0u) {
    lk_inc(new_prefix);
    return new_prefix;
  }
  if (lk_is_scalar(n) != 0u) {
    lk_inc(n);
    return n;
  }
  u64 cap = 16ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap << 3ULL);
  if (raw == 0ULL) {
    return 0ULL;
  }
  u64 *stk = (u64 *)raw;
  u64 top = 0ULL;
  u64 cur = n;
  u32 matched = 0u;
  while (1) {
    if (lk_name_eq(pool, cur, prefix) != 0u) {
      matched = 1u;
      break;
    }
    if (lk_is_scalar(cur) != 0u) {
      break;
    }
    if (top == cap) {
      u64 ncap = cap << 1ULL;
      if (ncap <= cap || ncap > 0x01000000ULL) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0ULL;
      }
      u64 np = c0_mheap_realloc(&rt->mh, (u64)stk, ncap << 3ULL);
      if (np == 0ULL) {
        c0_mheap_free(&rt->mh, (u64)stk);
        return 0ULL;
      }
      stk = (u64 *)np;
      cap = ncap;
    }
    stk[top] = cur;
    top = top + 1ULL;
    cur = lk_ctor_get(cur, 0u);
  }
  if (matched == 0u) {
    c0_mheap_free(&rt->mh, (u64)stk);
    lk_inc(n);
    return n;
  }
  lk_inc(new_prefix);
  u64 acc = new_prefix;
  while (top > 0ULL) {
    top = top - 1ULL;
    u64 node = stk[top];
    u64 part = lk_ctor_get(node, 1u);
    lk_inc(part);
    u64 nxt = (lk_obj_tag(node) == LK_NAME_TAG_STR)
      ? lk_name_mk_str(rt, acc, part)
      : lk_name_mk_num(rt, acc, part);
    if (nxt == 0ULL) {
      c0_mheap_free(&rt->mh, (u64)stk);
      return 0ULL;
    }
    acc = nxt;
  }
  c0_mheap_free(&rt->mh, (u64)stk);
  return acc;
}

/* Collect `App` args left-to-right into `out` (owned refs), returning borrowed head (`0` OOM). */
extern \"C\" u64 lk_ind_get_app_args(LkRuntime *rt, u64 e, LkIndObjVec *out) {
  u64 base = out->size;
  u64 cur = e;
  while (lk_obj_tag(cur) == LK_EXPR_APP) {
    if (lk_ind_objvec_push_borrowed(rt, out, lk_ctor_get(cur, 1u)) == 0u) {
      return 0ULL;
    }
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
  if (fn_owned == 0ULL) {
    return 0ULL;
  }
  u64 acc = fn_owned;
  u64 i = 0ULL;
  while (i < n) {
    u64 a = args[i];
    lk_inc(a);
    acc = lk_expr_mk_app(rt, acc, a);
    if (acc == 0ULL) {
      return 0ULL;
    }
    i = i + 1ULL;
  }
  return acc;
}

extern \"C\" u64 lk_ind_mk_app_borrowed(LkRuntime *rt, u64 fn_borrowed, u64 n, u64 *args) {
  lk_inc(fn_borrowed);
  return lk_ind_mk_app_n(rt, fn_borrowed, n, args);
}
"

/-! ## 2. Pre-Checks: `check_no_nested_aux` & `check_uniform_ind_occs` -/

lk_cpp0! lkIndPreCheckSrc "
#include \"lk_inductive.hpp\"

/* Upstream `check_no_nested_aux` (`inductive.cpp:1210-1221`). */
extern \"C\" u32 lk_ind_check_no_nested_aux(LkRuntime *rt, BiPool *pool, u64 e) {
  u64 pfx = lk_ind_mk_nested_name(rt);
  if (pfx == 0ULL) {
    return LK_IND_ERR_OOM;
  }
  lean::scoped_obj_ref own_pfx(rt, pfx);
  u64 found = lean::find_tpl(rt, e, [pool, pfx](u64 cur, u64) -> bool {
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

static u32 ind_name_in_vec(BiPool *pool, LkIndObjVec *names, u64 target) {
  u64 i = 0ULL;
  while (i < names->size) {
    if (lk_name_eq(pool, names->data[i], target) != 0u) {
      return 1u;
    }
    i = i + 1ULL;
  }
  return 0u;
}

/* Upstream `check_uniform_ind_occs` (`inductive.cpp:122-152`). */
extern \"C\" u32 lk_ind_check_uniform_ind_occs(LkRuntime *rt, BiPool *pool, u64 decl) {
  if (lk_decl_kind(decl) != LK_DECL_INDUCT) {
    return LK_IND_ERR_INVALID;
  }
  u64 np_obj = lk_decl_induct_nparams(decl);
  if (lk_is_scalar(np_obj) == 0u) {
    return LK_IND_ERR_INVALID;
  }
  u64 nparams = lk_unbox(np_obj);
  u64 lvls = lk_level_lparams_to_levels(rt, lk_decl_induct_lparams(decl));
  if (lvls == 0ULL) {
    return LK_IND_ERR_OOM;
  }
  lean::scoped_obj_ref own_lvls(rt, lvls);
  LkIndObjVec *ind_names_raw = lk_ind_objvec_new(rt);
  if ((u64)ind_names_raw == 0ULL) {
    return LK_IND_ERR_OOM;
  }
  lean::ScopedObjVec ind_names(rt, ind_names_raw);
  u64 it_list = lk_decl_induct_types(decl);
  while (lk_is_scalar(it_list) == 0u) {
    u64 it = lk_ctor_get(it_list, 0u);
    if (lk_ind_objvec_push_borrowed(rt, ind_names.ptr(), lk_indtype_name(it)) == 0u) {
      return LK_IND_ERR_OOM;
    }
    it_list = lk_ctor_get(it_list, 1u);
  }
  u64 err_raw = c0_mheap_malloc(&rt->mh, 8ULL);
  if (err_raw == 0ULL) {
    return LK_IND_ERR_OOM;
  }
  u32 *err_p = (u32 *)err_raw;
  *err_p = LK_IND_OK;
  LkIndObjVec *names_p = ind_names.ptr();
  it_list = lk_decl_induct_types(decl);
  while (lk_is_scalar(it_list) == 0u && *err_p == LK_IND_OK) {
    u64 it = lk_ctor_get(it_list, 0u);
    u64 cs = lk_indtype_ctors(it);
    while (lk_is_scalar(cs) == 0u && *err_p == LK_IND_OK) {
      u64 ct = lk_ctor_decl_type(lk_ctor_get(cs, 0u));
      u32 fe = lean::for_each_offset_tpl(rt, ct,
          [rt, pool, names_p, nparams, lvls, err_p](u64 t, u64 offset) -> bool {
            if (*err_p != LK_IND_OK) {
              return false;
            }
            u64 fn = lk_expr_get_app_fn(t);
            if (lk_obj_tag(fn) != LK_EXPR_CONST ||
                ind_name_in_vec(pool, names_p, lk_ctor_get(fn, 0u)) == 0u) {
              return true;
            }
            u64 nargs = lk_expr_get_app_num_args(t);
            if (nargs > nparams) {
              return true;
            }
            if (nargs != nparams || offset < nparams) {
              *err_p = LK_IND_ERR_NON_UNIFORM_OCC;
              return false;
            }
            u32 leq = lk_level_list_eq(rt, pool, lk_ctor_get(fn, 1u), lvls);
            if (leq == LK_RES_OOM) {
              *err_p = LK_IND_ERR_OOM;
              return false;
            }
            if (leq == 0u) {
              *err_p = LK_IND_ERR_NON_UNIFORM_OCC;
              return false;
            }
            u64 cur = t;
            u64 k = nparams;
            while (k > 0ULL) {
              u64 arg = lk_ctor_get(cur, 1u);
              u64 want = offset - k;
              if (lk_obj_tag(arg) != LK_EXPR_BVAR) {
                *err_p = LK_IND_ERR_NON_UNIFORM_OCC;
                return false;
              }
              u64 bidx = lk_ctor_get(arg, 0u);
              if (lk_is_scalar(bidx) == 0u || lk_unbox(bidx) != want) {
                *err_p = LK_IND_ERR_NON_UNIFORM_OCC;
                return false;
              }
              cur = lk_ctor_get(cur, 0u);
              k = k - 1ULL;
            }
            return false;
          });
      if (fe == LK_RES_OOM && *err_p == LK_IND_OK) {
        *err_p = LK_IND_ERR_OOM;
      }
      cs = lk_ctor_get(cs, 1u);
    }
    it_list = lk_ctor_get(it_list, 1u);
  }
  u32 out_err = *err_p;
  c0_mheap_free(&rt->mh, err_raw);
  return out_err;
}

/* Full pre-check (`inductive.cpp:1236-1250`): mvar/fvar, loose bvar, `_nested`, uniform occs. */
extern \"C\" u32 lk_ind_precheck_decl(LkRuntime *rt, BiPool *pool, u64 decl) {
  if (lk_decl_kind(decl) != LK_DECL_INDUCT) { return LK_IND_ERR_INVALID; }
  u64 it_list = lk_decl_induct_types(decl);
  while (lk_is_scalar(it_list) == 0u) {
    u64 it = lk_ctor_get(it_list, 0u);
    u64 ity = lk_indtype_type(it);
    u32 rc = lk_ind_check_no_mvar_fvar(ity);
    if (rc != LK_IND_OK) { return rc; }
    if (lk_expr_has_loose_bvars(ity) != 0u) { return LK_IND_ERR_LOOSE_BVAR; }
    rc = lk_ind_check_no_nested_aux(rt, pool, ity);
    if (rc != LK_IND_OK) { return rc; }
    u64 cs = lk_indtype_ctors(it);
    while (lk_is_scalar(cs) == 0u) {
      u64 cty = lk_ctor_decl_type(lk_ctor_get(cs, 0u));
      rc = lk_ind_check_no_mvar_fvar(cty);
      if (rc != LK_IND_OK) { return rc; }
      if (lk_expr_has_loose_bvars(cty) != 0u) { return LK_IND_ERR_LOOSE_BVAR; }
      rc = lk_ind_check_no_nested_aux(rt, pool, cty);
      if (rc != LK_IND_OK) { return rc; }
      cs = lk_ctor_get(cs, 1u);
    }
    it_list = lk_ctor_get(it_list, 1u);
  }
  return lk_ind_check_uniform_ind_occs(rt, pool, decl);
}
"

/-! ## 3. `LkIndState` Lifecycle, TC Callback Wrappers, & Positivity / Occurrence Predicates -/

lk_cpp0! lkIndStateSrc "
#include \"lk_inductive.hpp\"

extern \"C\" u64 lk_ind_tc_whnf(LkIndState *st, u64 e) {
  return st->ops->whnf_fn(st->ops->tc_ctx, st->env, &st->lctx, st->safety, e);
}

extern \"C\" u64 lk_ind_tc_infer(LkIndState *st, u64 e) {
  return st->ops->infer_fn(st->ops->tc_ctx, st->env, &st->lctx, st->safety, e);
}

extern \"C\" u64 lk_ind_tc_check(LkIndState *st, u64 e, u64 lparams) {
  return st->ops->check_fn(st->ops->tc_ctx, st->env, &st->lctx, st->safety, e, lparams);
}

extern \"C\" u64 lk_ind_tc_ensure_sort(LkIndState *st, u64 e) {
  return st->ops->ensure_sort_fn(st->ops->tc_ctx, st->env, &st->lctx, st->safety, e);
}

extern \"C\" u64 lk_ind_tc_ensure_type(LkIndState *st, u64 e) {
  return st->ops->ensure_type_fn(st->ops->tc_ctx, st->env, &st->lctx, st->safety, e);
}

extern \"C\" u32 lk_ind_tc_is_def_eq(LkIndState *st, u64 a, u64 b) {
  return st->ops->is_def_eq_fn(st->ops->tc_ctx, st->env, &st->lctx, st->safety, a, b);
}

extern \"C\" u64 lk_ind_mk_local_decl(LkIndState *st, u64 uname, u64 ty, u32 bi) {
  u64 clean = lk_expr_consume_type_annotations(ty);
  return lk_lctx_mk_cdecl_fresh(st->rt, &st->lctx, &st->ngen, uname, clean, bi);
}

extern \"C\" u64 lk_ind_mk_local_decl_for(LkIndState *st, u64 pi_expr) {
  return lk_ind_mk_local_decl(
    st, lk_ctor_get(pi_expr, 0u), lk_ctor_get(pi_expr, 1u), lk_expr_binder_info(pi_expr));
}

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

extern \"C\" LkIndState * lk_ind_state_new(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, u64 nnested, LkIndTcOps *ops) {
  u64 raw = c0_mheap_malloc(&rt->mh, sizeof(LkIndState));
  if (raw == 0ULL) { return (LkIndState *)0ULL; }
  LkIndState *st = (LkIndState *)raw;
  st->rt = rt;
  st->pool = pool;
  st->env = env;
  st->ops = ops;
  st->ngen.prefix = LK_NAME_ANON;
  st->ngen.next_idx = 0ULL;
  lk_lctx_init(&st->lctx, pool);
  st->lparams = lk_decl_induct_lparams(decl);
  st->nparams = lk_unbox(lk_decl_induct_nparams(decl));
  st->is_unsafe = (lk_decl_is_unsafe_induct(decl) != 0u) ? 1u : 0u;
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
  u64 pfx = lk_ind_mk_ind_fresh_name(rt);
  if (pfx == 0ULL) { lk_ind_state_destroy(st, 0u); return (LkIndState *)0ULL; }
  lk_ngen_init(&st->ngen, pfx);
  lk_dec(rt, pfx);
  u64 ts = lk_decl_induct_types(decl);
  while (lk_is_scalar(ts) == 0u) {
    if (lk_ind_objvec_push_borrowed(rt, &st->ind_types, lk_ctor_get(ts, 0u)) == 0u) {
      lk_ind_state_destroy(st, 0u);
      return (LkIndState *)0ULL;
    }
    ts = lk_ctor_get(ts, 1u);
  }
  if (st->ind_types.size > 0ULL) {
    u64 nraw = c0_mheap_malloc(&rt->mh, st->ind_types.size << 3ULL);
    u64 praw = c0_mheap_malloc(&rt->mh, st->ind_types.size);
    u64 eraw = c0_mheap_malloc(&rt->mh, st->ind_types.size);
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

extern \"C\" u32 lk_ind_has_ind_occ(LkIndState *st, u64 t) {
  u64 found = lean::find_tpl(st->rt, t, [st](u64 cur, u64) -> bool {
    return lk_ind_is_ind_occ(st, cur) != 0u;
  });
  if (found == LK_FIND_OOM) {
    return LK_RES_OOM;
  }
  return (found != 0ULL) ? 1u : 0u;
}

/* Upstream `is_valid_ind_app(t, i)` (`inductive.cpp:369-388`), incl. Lean4 issue 2125 check! */
extern \"C\" u32 lk_ind_is_valid_ind_app_i(LkIndState *st, u64 t, u64 idx) {
  LkIndObjVec *args_raw = lk_ind_objvec_new(st->rt);
  if ((u64)args_raw == 0ULL) {
    return LK_RES_OOM;
  }
  lean::ScopedObjVec args(st->rt, args_raw);
  u64 head = lk_ind_get_app_args(st->rt, t, args.ptr());
  if (head == 0ULL) {
    return LK_RES_OOM;
  }
  if (args.ptr()->size != st->nparams + st->nindices[idx]) {
    return 0u;
  }
  u32 heq = lk_expr_eqv(st->rt, st->pool, head, st->ind_cnsts.data[idx]);
  if (heq != 1u) {
    return heq;
  }
  u64 i = 0ULL;
  while (i < st->nparams) {
    u32 peq = lk_expr_eqv(st->rt, st->pool, st->params.data[i], args.ptr()->data[i]);
    if (peq != 1u) {
      return peq;
    }
    i = i + 1ULL;
  }
  while (i < args.ptr()->size) {
    u32 ho = lk_ind_has_ind_occ(st, args.ptr()->data[i]);
    if (ho == LK_RES_OOM) {
      return LK_RES_OOM;
    }
    if (ho != 0u) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return 1u;
}

extern \"C\" u64 lk_ind_is_valid_ind_app(LkIndState *st, u64 t) {
  u64 i = 0ULL;
  while (i < st->ind_types.size) {
    u32 ok = lk_ind_is_valid_ind_app_i(st, t, i);
    if (ok == LK_RES_OOM) {
      return LK_IND_OOM_IDX;
    }
    if (ok == 1u) {
      return i;
    }
    i = i + 1ULL;
  }
  return LK_IND_NOT_FOUND;
}

extern \"C\" u64 lk_ind_get_I_indices(LkIndState *st, u64 t, LkIndObjVec *out_indices) {
  u64 idx = lk_ind_is_valid_ind_app(st, t);
  if (idx == LK_IND_OOM_IDX || idx == LK_IND_NOT_FOUND) {
    return idx;
  }
  LkIndObjVec *all_raw = lk_ind_objvec_new(st->rt);
  if ((u64)all_raw == 0ULL) {
    return LK_IND_OOM_IDX;
  }
  lean::ScopedObjVec all_args(st->rt, all_raw);
  if (lk_ind_get_app_args(st->rt, t, all_args.ptr()) == 0ULL) {
    return LK_IND_OOM_IDX;
  }
  u64 i = st->nparams;
  while (i < all_args.ptr()->size) {
    if (lk_ind_objvec_push_borrowed(st->rt, out_indices, all_args.ptr()->data[i]) == 0u) {
      return LK_IND_OOM_IDX;
    }
    i = i + 1ULL;
  }
  return idx;
}

/* Upstream `is_rec_argument` (`inductive.cpp:414-421`). */
extern \"C\" u64 lk_ind_is_rec_argument(LkIndState *st, u64 t) {
  lean::ScopedLctx guard(st->rt, &st->lctx);
  u64 cur = lk_ind_tc_whnf(st, t);
  if (cur == 0ULL) { return LK_IND_TC_ERR_IDX; }
  lean::scoped_obj_ref own_cur(st->rt, cur);
  while (lk_obj_tag(own_cur.raw()) == LK_EXPR_FORALLE) {
    u64 local = lk_ind_mk_local_decl_for(st, own_cur.raw());
    if (local == 0ULL) { return LK_IND_OOM_IDX; }
    lean::scoped_obj_ref own_loc(st->rt, local);
    u64 inst = lk_expr_instantiate1(st->rt, lk_ctor_get(own_cur.raw(), 2u), own_loc.raw());
    if (inst == 0ULL) { return LK_IND_OOM_IDX; }
    lean::scoped_obj_ref own_inst(st->rt, inst);
    u64 nw = lk_ind_tc_whnf(st, own_inst.raw());
    if (nw == 0ULL) { return LK_IND_TC_ERR_IDX; }
    own_cur.reset(nw);
  }
  return lk_ind_is_valid_ind_app(st, own_cur.raw());
}

/* Upstream `check_positivity` (`inductive.cpp:424-440`), iterative (acyclic). */
extern \"C\" u32 lk_ind_check_positivity(LkIndState *st, u64 t) {
  lean::ScopedLctx guard(st->rt, &st->lctx);
  lk_inc(t);
  lean::scoped_obj_ref own_cur(st->rt, t);
  while (1) {
    u64 w = lk_ind_tc_whnf(st, own_cur.raw());
    if (w == 0ULL) { return LK_IND_ERR_TC_FAILED; }
    own_cur.reset(w);
    u32 ho = lk_ind_has_ind_occ(st, own_cur.raw());
    if (ho == LK_RES_OOM) { return LK_IND_ERR_OOM; }
    if (ho == 0u) { return LK_IND_OK; }
    if (lk_obj_tag(own_cur.raw()) == LK_EXPR_FORALLE) {
      u32 dho = lk_ind_has_ind_occ(st, lk_ctor_get(own_cur.raw(), 1u));
      if (dho == LK_RES_OOM) { return LK_IND_ERR_OOM; }
      if (dho != 0u) { return LK_IND_ERR_NON_POSITIVE; }
      u64 local = lk_ind_mk_local_decl_for(st, own_cur.raw());
      if (local == 0ULL) { return LK_IND_ERR_OOM; }
      lean::scoped_obj_ref own_loc(st->rt, local);
      u64 next = lk_expr_instantiate1(st->rt, lk_ctor_get(own_cur.raw(), 2u), own_loc.raw());
      if (next == 0ULL) { return LK_IND_ERR_OOM; }
      own_cur.reset(next);
    } else {
      u64 vid = lk_ind_is_valid_ind_app(st, own_cur.raw());
      if (vid == LK_IND_OOM_IDX) { return LK_IND_ERR_OOM; }
      return (vid != LK_IND_NOT_FOUND) ? LK_IND_OK : LK_IND_ERR_NON_POSITIVE;
    }
  }
  return LK_IND_OK;
}
"

/-! ## 4. Type Checking & Declaring Inductive Types and Constructors -/

lk_cpp0! lkIndCheckDeclSrc "
#include \"lk_inductive.hpp\"

static u32 add_const_tracked(LkIndState *st, u64 cinfo, u64 name_borrowed) {
  u32 rc = lk_env_add_const(st->rt, st->pool, st->env, cinfo);
  if (rc == LK_ENV_DUP) {
    return LK_IND_ERR_DUP_NAME;
  }
  if (rc != LK_ENV_OK) {
    return LK_IND_ERR_OOM;
  }
  if (lk_ind_objvec_push_borrowed(st->rt, &st->added_names, name_borrowed) == 0u) {
    lk_env_erase(st->rt, st->pool, st->env, name_borrowed);
    return LK_IND_ERR_OOM;
  }
  return LK_IND_OK;
}

/* Upstream `check_inductive_types` (`inductive.cpp:242-303`). */
extern \"C\" u32 lk_ind_check_inductive_types(LkIndState *st) {
  u64 lvls = lk_level_lparams_to_levels(st->rt, st->lparams);
  if (lvls == 0ULL) { return LK_IND_ERR_OOM; }
  lk_dec(st->rt, st->m_levels);
  st->m_levels = lvls;
  u64 d_idx = 0ULL;
  while (d_idx < st->ind_types.size) {
    u64 ind_type = st->ind_types.data[d_idx];
    u64 nm = lk_indtype_name(ind_type);
    u64 orig_ty = lk_indtype_type(ind_type);
    if (lk_env_contains(st->pool, st->env, nm) != 0u) { return LK_IND_ERR_DUP_NAME; }
    u64 rec_nm = lk_mk_rec_name(st->rt, nm);
    if (rec_nm == 0ULL) { return LK_IND_ERR_OOM; }
    u32 rec_exists = lk_env_contains(st->pool, st->env, rec_nm);
    lk_dec(st->rt, rec_nm);
    if (rec_exists != 0u) { return LK_IND_ERR_DUP_NAME; }
    u32 mfrc = lk_ind_check_no_mvar_fvar(orig_ty);
    if (mfrc != LK_IND_OK) { return mfrc; }
    u64 chk = lk_ind_tc_check(st, orig_ty, st->lparams);
    if (chk == 0ULL) { return LK_IND_ERR_TC_FAILED; }
    lk_dec(st->rt, chk);
    st->nindices[d_idx] = 0ULL;
    u64 i = 0ULL;
    u64 w0 = lk_ind_tc_whnf(st, orig_ty);
    if (w0 == 0ULL) { return LK_IND_ERR_TC_FAILED; }
    lean::scoped_obj_ref own_ty(st->rt, w0);
    while (lk_obj_tag(own_ty.raw()) == LK_EXPR_FORALLE) {
      if (i < st->nparams) {
        if (d_idx == 0ULL) {
          u64 param = lk_ind_mk_local_decl_for(st, own_ty.raw());
          if (param == 0ULL) { return LK_IND_ERR_OOM; }
          if (lk_ind_objvec_push_owned(st->rt, &st->params, param) == 0u) {
            return LK_IND_ERR_OOM;
          }
          u64 inst = lk_expr_instantiate1(
            st->rt, lk_ctor_get(own_ty.raw(), 2u), st->params.data[i]);
          if (inst == 0ULL) { return LK_IND_ERR_OOM; }
          own_ty.reset(inst);
        } else {
          u64 pt = lk_lctx_get_type(&st->lctx, lk_ctor_get(st->params.data[i], 0u));
          u32 deq = lk_ind_tc_is_def_eq(st, lk_ctor_get(own_ty.raw(), 1u), pt);
          if (deq != 1u) {
            return (deq == 2u) ? LK_IND_ERR_TC_FAILED : LK_IND_ERR_PARAM_MISMATCH;
          }
          u64 inst = lk_expr_instantiate1(
            st->rt, lk_ctor_get(own_ty.raw(), 2u), st->params.data[i]);
          if (inst == 0ULL) { return LK_IND_ERR_OOM; }
          own_ty.reset(inst);
        }
        i = i + 1ULL;
      } else {
        u64 local = lk_ind_mk_local_decl_for(st, own_ty.raw());
        if (local == 0ULL) { return LK_IND_ERR_OOM; }
        lean::scoped_obj_ref own_loc(st->rt, local);
        u64 inst = lk_expr_instantiate1(st->rt, lk_ctor_get(own_ty.raw(), 2u), own_loc.raw());
        if (inst == 0ULL) { return LK_IND_ERR_OOM; }
        own_ty.reset(inst);
        st->nindices[d_idx] = st->nindices[d_idx] + 1ULL;
      }
      u64 nw = lk_ind_tc_whnf(st, own_ty.raw());
      if (nw == 0ULL) { return LK_IND_ERR_TC_FAILED; }
      own_ty.reset(nw);
    }
    if (i != st->nparams) { return LK_IND_ERR_PARAM_MISMATCH; }
    u64 sort_e = lk_ind_tc_ensure_sort(st, own_ty.raw());
    if (sort_e == 0ULL) { return LK_IND_ERR_NOT_SORT; }
    lean::scoped_obj_ref own_sort(st->rt, sort_e);
    u64 lvl = lk_ctor_get(own_sort.raw(), 0u);
    u32 it_impred = (lk_indtype_is_impredicative(ind_type) != 0u) ? 1u : 0u;
    u32 it_le = (lk_indtype_has_large_elim(ind_type) != 0u) ? 1u : 0u;
    if (d_idx == 0ULL) {
      lk_inc(lvl);
      lk_dec(st->rt, st->m_result_level);
      st->m_result_level = lvl;
      u32 nz = lk_level_is_never_zero(st->rt, st->m_result_level);
      if (nz == LK_RES_OOM) { return LK_IND_ERR_OOM; }
      st->m_is_not_zero = nz;
      st->m_has_large_elim = it_le;
      st->m_is_impredicative = it_impred;
      if (st->m_is_impredicative != 0u) {
        u32 z = lk_level_normalizes_to_zero(st->rt, st->m_result_level);
        if (z == LK_RES_OOM) { return LK_IND_ERR_OOM; }
        if (z == 0u) { return LK_IND_ERR_INVALID_FLAG; }
      }
    } else {
      u32 eq = lk_level_is_equivalent(st->rt, st->pool, lvl, st->m_result_level);
      if (eq == LK_RES_OOM) { return LK_IND_ERR_OOM; }
      if (eq == 0u) { return LK_IND_ERR_UNIV_MISMATCH; }
      if (it_impred != st->m_is_impredicative || it_le != st->m_has_large_elim) {
        return LK_IND_ERR_INVALID_FLAG;
      }
    }
    lk_inc(nm);
    lk_inc(st->m_levels);
    u64 ic = lk_expr_mk_const(st->rt, nm, st->m_levels);
    if (ic == 0ULL) { return LK_IND_ERR_OOM; }
    if (lk_ind_objvec_push_owned(st->rt, &st->ind_cnsts, ic) == 0u) { return LK_IND_ERR_OOM; }
    d_idx = d_idx + 1ULL;
  }
  return LK_IND_OK;
}

extern \"C\" u32 lk_ind_compute_is_rec(LkIndState *st) {
  u64 idx = 0ULL;
  while (idx < st->ind_types.size) {
    u64 cs = lk_indtype_ctors(st->ind_types.data[idx]);
    while (lk_is_scalar(cs) == 0u) {
      u64 t = lk_ctor_decl_type(lk_ctor_get(cs, 0u));
      while (lk_obj_tag(t) == LK_EXPR_FORALLE) {
        u32 ho = lk_ind_has_ind_occ(st, lk_ctor_get(t, 1u));
        if (ho != 0u) { return ho; }
        t = lk_ctor_get(t, 2u);
      }
      cs = lk_ctor_get(cs, 1u);
    }
    idx = idx + 1ULL;
  }
  return 0u;
}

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

/* Upstream `declare_inductive_types` (`inductive.cpp:335-349`), 4.38.0 7-flag `InductiveVal`. */
extern \"C\" u32 lk_ind_declare_inductive_types(LkIndState *st) {
  u32 rec = lk_ind_compute_is_rec(st);
  if (rec == LK_RES_OOM) { return LK_IND_ERR_OOM; }
  u64 all = lk_ind_all_names_list(st);
  if (all == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_all(st->rt, all);
  u32 base_flags = (rec & 1u) | ((st->is_unsafe & 1u) << 1u) |
    ((st->m_is_impredicative & 1u) << 2u) | ((st->m_K_target & 1u) << 3u) |
    ((st->m_has_large_elim & 1u) << 6u);
  u64 idx = 0ULL;
  while (idx < st->ind_types.size) {
    u64 it = st->ind_types.data[idx];
    u64 nm = lk_indtype_name(it);
    u64 ty = lk_indtype_type(it);
    if (lk_env_contains(st->pool, st->env, nm) != 0u) { return LK_IND_ERR_DUP_NAME; }
    LkIndObjVec *cn_raw = lk_ind_objvec_new(st->rt);
    if ((u64)cn_raw == 0ULL) { return LK_IND_ERR_OOM; }
    lean::ScopedObjVec cn_vec(st->rt, cn_raw);
    u64 cs = lk_indtype_ctors(it);
    while (lk_is_scalar(cs) == 0u) {
      u64 cnm = lk_ctor_decl_name(lk_ctor_get(cs, 0u));
      if (lk_ind_objvec_push_borrowed(st->rt, cn_vec.ptr(), cnm) == 0u) {
        return LK_IND_ERR_OOM;
      }
      cs = lk_ctor_get(cs, 1u);
    }
    u64 cn_list = lk_ind_vec_to_list(st->rt, cn_vec.ptr()->data, cn_vec.ptr()->size);
    if (cn_list == 0ULL) { return LK_IND_ERR_OOM; }
    lk_inc(nm); lk_inc(st->lparams); lk_inc(ty);
    u64 cval = lk_cval_mk(st->rt, nm, st->lparams, ty);
    if (cval == 0ULL) { lk_dec(st->rt, cn_list); return LK_IND_ERR_OOM; }
    u32 flags = base_flags | (((u32)st->m_has_projs[idx] & 1u) << 4u) |
      (((u32)st->m_has_eta[idx] & 1u) << 5u);
    lk_inc(own_all.raw());
    u64 ival = lk_induct_val_mk(
      st->rt, cval, lk_box(st->nparams), lk_box(st->nindices[idx]), own_all.raw(), cn_list);
    ival = lk_induct_val_finish(st->rt, ival, lk_box(st->nnested), flags);
    if (ival == 0ULL) { return LK_IND_ERR_OOM; }
    u64 ci = lk_cinfo_mk_induct(st->rt, ival);
    if (ci == 0ULL) { return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_ci(st->rt, ci);
    u32 rc = add_const_tracked(st, own_ci.raw(), nm);
    if (rc != LK_IND_OK) { return rc; }
    idx = idx + 1ULL;
  }
  return LK_IND_OK;
}

static u32 check_constructors_body(LkIndState *st) {
  u64 idx = 0ULL;
  while (idx < st->ind_types.size) {
    u64 it = st->ind_types.data[idx];
    LkIndObjVec *seen_raw = lk_ind_objvec_new(st->rt);
    if ((u64)seen_raw == 0ULL) { return LK_IND_ERR_OOM; }
    lean::ScopedObjVec seen(st->rt, seen_raw);
    u64 cs = lk_indtype_ctors(it);
    while (lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u);
      u64 nm = lk_ctor_decl_name(cnstr);
      u64 t0 = lk_ctor_decl_type(cnstr);
      u64 si = 0ULL;
      while (si < seen.ptr()->size) {
        if (lk_name_eq(st->pool, seen.ptr()->data[si], nm) != 0u) { return LK_IND_ERR_DUP_NAME; }
        si = si + 1ULL;
      }
      if (lk_ind_objvec_push_borrowed(st->rt, seen.ptr(), nm) == 0u) { return LK_IND_ERR_OOM; }
      if (lk_env_contains(st->pool, st->env, nm) != 0u) { return LK_IND_ERR_DUP_NAME; }
      u32 mfrc = lk_ind_check_no_mvar_fvar(t0);
      if (mfrc != LK_IND_OK) { return mfrc; }
      u64 chk = lk_ind_tc_check(st, t0, st->lparams);
      if (chk == 0ULL) { return LK_IND_ERR_TC_FAILED; }
      lk_dec(st->rt, chk);
      {
        lean::ScopedLctx guard(st->rt, &st->lctx);
        lk_inc(t0);
        lean::scoped_obj_ref own_t(st->rt, t0);
        u64 i = 0ULL;
        while (lk_obj_tag(own_t.raw()) == LK_EXPR_FORALLE) {
          u64 dom = lk_ctor_get(own_t.raw(), 1u);
          if (i < st->nparams) {
            u64 pt = lk_lctx_get_type(&st->lctx, lk_ctor_get(st->params.data[i], 0u));
            u32 deq = lk_ind_tc_is_def_eq(st, dom, pt);
            if (deq != 1u) {
              return (deq == 2u) ? LK_IND_ERR_TC_FAILED : LK_IND_ERR_PARAM_MISMATCH;
            }
            u64 inst = lk_expr_instantiate1(
              st->rt, lk_ctor_get(own_t.raw(), 2u), st->params.data[i]);
            if (inst == 0ULL) { return LK_IND_ERR_OOM; }
            own_t.reset(inst);
          } else {
            u64 s = lk_ind_tc_ensure_type(st, dom);
            if (s == 0ULL) { return LK_IND_ERR_NOT_SORT; }
            lean::scoped_obj_ref own_s(st->rt, s);
            if (st->m_is_impredicative == 0u) {
              u64 sl = lk_ctor_get(own_s.raw(), 0u);
              u32 geq = lk_level_is_geq(st->rt, st->pool, st->m_result_level, sl);
              if (geq == LK_RES_OOM) { return LK_IND_ERR_OOM; }
              if (geq == 0u) { return LK_IND_ERR_UNIV_TOO_BIG; }
            }
            if (st->is_unsafe == 0u) {
              u32 pos = lk_ind_check_positivity(st, dom);
              if (pos != LK_IND_OK) { return pos; }
            }
            u64 local = lk_ind_mk_local_decl_for(st, own_t.raw());
            if (local == 0ULL) { return LK_IND_ERR_OOM; }
            lean::scoped_obj_ref own_loc(st->rt, local);
            u64 inst = lk_expr_instantiate1(
              st->rt, lk_ctor_get(own_t.raw(), 2u), own_loc.raw());
            if (inst == 0ULL) { return LK_IND_ERR_OOM; }
            own_t.reset(inst);
          }
          i = i + 1ULL;
        }
        u32 ok_ret = lk_ind_is_valid_ind_app_i(st, own_t.raw(), idx);
        if (ok_ret == LK_RES_OOM) { return LK_IND_ERR_OOM; }
        if (ok_ret == 0u) { return LK_IND_ERR_INVALID_RETURN; }
      }
      cs = lk_ctor_get(cs, 1u);
    }
    idx = idx + 1ULL;
  }
  return LK_IND_OK;
}

/* Upstream `check_constructors` (`inductive.cpp:428-484`) under temp `axInfo` (issue 16649). */
extern \"C\" u32 lk_ind_check_constructors(LkIndState *st) {
  u64 n_added = 0ULL;
  u32 rc = LK_IND_OK;
  while (n_added < st->ind_types.size) {
    u64 it = st->ind_types.data[n_added];
    u64 nm = lk_indtype_name(it);
    u64 ty = lk_indtype_type(it);
    lk_inc(nm); lk_inc(st->lparams); lk_inc(ty);
    u64 cval = lk_cval_mk(st->rt, nm, st->lparams, ty);
    if (cval == 0ULL) { rc = LK_IND_ERR_OOM; break; }
    u64 aval = lk_ax_val_mk(st->rt, cval, st->is_unsafe);
    if (aval == 0ULL) { rc = LK_IND_ERR_OOM; break; }
    u64 ci = lk_cinfo_mk_ax(st->rt, aval);
    if (ci == 0ULL) { rc = LK_IND_ERR_OOM; break; }
    u32 arc = lk_env_add_const(st->rt, st->pool, st->env, ci);
    lk_dec(st->rt, ci);
    if (arc != LK_ENV_OK) {
      rc = (arc == LK_ENV_DUP) ? LK_IND_ERR_DUP_NAME : LK_IND_ERR_OOM;
      break;
    }
    n_added = n_added + 1ULL;
  }
  if (rc == LK_IND_OK) { rc = check_constructors_body(st); }
  while (n_added > 0ULL) {
    n_added = n_added - 1ULL;
    lk_env_erase(st->rt, st->pool, st->env, lk_indtype_name(st->ind_types.data[n_added]));
  }
  return rc;
}

/* Upstream `declare_constructors` (`inductive.cpp:487-507`). */
extern \"C\" u32 lk_ind_declare_constructors(LkIndState *st) {
  u64 idx = 0ULL;
  while (idx < st->ind_types.size) {
    u64 it = st->ind_types.data[idx];
    u64 ind_nm = lk_indtype_name(it);
    u64 cidx = 0ULL;
    u64 cs = lk_indtype_ctors(it);
    while (lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u);
      u64 nm = lk_ctor_decl_name(cnstr);
      u64 ty = lk_ctor_decl_type(cnstr);
      u64 arity = 0ULL;
      u64 cur = ty;
      while (lk_obj_tag(cur) == LK_EXPR_FORALLE) {
        cur = lk_ctor_get(cur, 2u);
        arity = arity + 1ULL;
      }
      if (arity < st->nparams) {
        return LK_IND_ERR_PARAM_MISMATCH;
      }
      u64 nfields = arity - st->nparams;
      if (lk_env_contains(st->pool, st->env, nm) != 0u) {
        return LK_IND_ERR_DUP_NAME;
      }
      lk_inc(nm);
      lk_inc(st->lparams);
      lk_inc(ty);
      u64 cval = lk_cval_mk(st->rt, nm, st->lparams, ty);
      if (cval == 0ULL) { return LK_IND_ERR_OOM; }
      lk_inc(ind_nm);
      u64 ctorv = lk_ctor_val_mk(
        st->rt, cval, ind_nm, lk_box(cidx), lk_box(st->nparams), lk_box(nfields));
      ctorv = lk_ctor_val_set_unsafe(ctorv, st->is_unsafe);
      if (ctorv == 0ULL) { return LK_IND_ERR_OOM; }
      u64 ci = lk_cinfo_mk_ctor(st->rt, ctorv);
      if (ci == 0ULL) { return LK_IND_ERR_OOM; }
      lean::scoped_obj_ref own_ci(st->rt, ci);
      u32 rc = add_const_tracked(st, own_ci.raw(), nm);
      if (rc != LK_IND_OK) { return rc; }
      cidx = cidx + 1ULL;
      cs = lk_ctor_get(cs, 1u);
    }
    idx = idx + 1ULL;
  }
  return LK_IND_OK;
}
"

/-! ## 5. Elimination Universe, K-Target, & `mk_rec_infos` -/

lk_cpp0! lkIndElimSrc "
#include \"lk_inductive.hpp\"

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

/* Upstream `init_projs_eta` (`inductive.cpp:580-607`). */
extern \"C\" u32 lk_ind_init_projs_eta(LkIndState *st) {
  u64 idx = 0ULL;
  while (idx < st->ind_types.size) {
    u64 it = st->ind_types.data[idx];
    u32 hp = (lk_indtype_has_projections(it) != 0u) ? 1u : 0u;
    u32 he = (lk_indtype_has_eta(it) != 0u) ? 1u : 0u;
    if (hp == 0u) {
      if (he != 0u) { return LK_IND_ERR_INVALID_FLAG; }
      st->m_has_projs[idx] = 0u;
      st->m_has_eta[idx] = 0u;
    } else {
      if (lk_list_len(lk_indtype_ctors(it)) != 1ULL) { return LK_IND_ERR_INVALID_FLAG; }
      if (st->nindices[idx] != 0ULL) { return LK_IND_ERR_INVALID_FLAG; }
      if (st->m_is_impredicative != 0u) { return LK_IND_ERR_INVALID_FLAG; }
      st->m_has_projs[idx] = 1u;
      if (he != 0u) {
        u32 rec = lk_ind_compute_is_rec(st);
        if (rec == LK_RES_OOM) { return LK_IND_ERR_OOM; }
        if (rec != 0u) { return LK_IND_ERR_INVALID_FLAG; }
        st->m_has_eta[idx] = 1u;
      } else {
        st->m_has_eta[idx] = 0u;
      }
    }
    idx = idx + 1ULL;
  }
  return LK_IND_OK;
}

/* Upstream `init_K_target` (`inductive.cpp:552-578`). */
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

/* Upstream `check_large_elim` (`inductive.cpp:512-535`). */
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

/* Upstream `init_elim_level` (`inductive.cpp:538-550`). */
extern \"C\" u32 lk_ind_init_elim_level(LkIndState *st) {
  if (st->m_has_large_elim == 0u) {
    lk_dec(st->rt, st->m_elim_level);
    st->m_elim_level = lk_level_zero();
    return LK_IND_OK;
  }
  u64 u_base = lk_ind_mk_u_name(st->rt);
  if (u_base == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_base(st->rt, u_base);
  lk_inc(own_base.raw());
  lean::scoped_obj_ref own_u(st->rt, own_base.raw());
  u64 idx = 1ULL;
  while (lk_ind_name_in_list(st->pool, st->lparams, own_u.raw()) != 0u) {
    u64 nu = lk_name_append_index_after(st->rt, own_base.raw(), idx);
    if (nu == 0ULL) { return LK_IND_ERR_OOM; }
    own_u.reset(nu);
    idx = idx + 1ULL;
  }
  u64 lvl = lk_level_mk_param(st->rt, own_u.steal());
  if (lvl == 0ULL) { return LK_IND_ERR_OOM; }
  lk_dec(st->rt, st->m_elim_level);
  st->m_elim_level = lvl;
  return LK_IND_OK;
}

/* Upstream `mk_rec_infos` (`inductive.cpp:620-705`). */
extern \"C\" u32 lk_ind_mk_rec_infos(LkIndState *st) {
  u64 M = st->ind_types.size;
  u64 raw = c0_mheap_malloc(&st->rt->mh, M * sizeof(LkIndRecInfo));
  if (raw == 0ULL) { return LK_IND_ERR_OOM; }
  st->rec_infos = (LkIndRecInfo *)raw;
  st->rec_infos_len = M;
  u64 k = 0ULL;
  while (k < M) {
    st->rec_infos[k].m_C = LK_LIST_NIL;
    st->rec_infos[k].m_major = LK_LIST_NIL;
    lk_ind_objvec_init(&st->rec_infos[k].indices);
    lk_ind_objvec_init(&st->rec_infos[k].minors);
    k = k + 1ULL;
  }
  u64 nm_t = lk_ind_mk_t_name(st->rt);
  if (nm_t == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_t_nm(st->rt, nm_t);
  u64 nm_mot = lk_ind_mk_motive_name(st->rt);
  if (nm_mot == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_mot(st->rt, nm_mot);
  u64 ih_str = lk_ind_mk_ih_str(st->rt);
  if (ih_str == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_ih(st->rt, ih_str);

  /* Pass 1: m_indices, m_major, m_C */
  u64 d_idx = 0ULL;
  while (d_idx < M) {
    u64 w0 = lk_ind_tc_whnf(st, lk_indtype_type(st->ind_types.data[d_idx]));
    if (w0 == 0ULL) { return LK_IND_ERR_TC_FAILED; }
    lean::scoped_obj_ref own_t(st->rt, w0);
    u64 i = 0ULL;
    while (lk_obj_tag(own_t.raw()) == LK_EXPR_FORALLE) {
      if (i < st->nparams) {
        u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_t.raw(), 2u), st->params.data[i]);
        if (nxt == 0ULL) { return LK_IND_ERR_OOM; }
        own_t.reset(nxt);
      } else {
        u64 fv = lk_ind_mk_local_decl_for(st, own_t.raw());
        if (fv == 0ULL) { return LK_IND_ERR_OOM; }
        if (lk_ind_objvec_push_owned(st->rt, &st->rec_infos[d_idx].indices, fv) == 0u) {
          return LK_IND_ERR_OOM;
        }
        u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_t.raw(), 2u), fv);
        if (nxt == 0ULL) { return LK_IND_ERR_OOM; }
        own_t.reset(nxt);
      }
      i = i + 1ULL;
      u64 nw = lk_ind_tc_whnf(st, own_t.raw());
      if (nw == 0ULL) { return LK_IND_ERR_TC_FAILED; }
      own_t.reset(nw);
    }
    u64 mty = lk_ind_mk_app_borrowed(
      st->rt, st->ind_cnsts.data[d_idx], st->params.size, st->params.data);
    mty = lk_ind_mk_app_n(
      st->rt, mty, st->rec_infos[d_idx].indices.size, st->rec_infos[d_idx].indices.data);
    if (mty == 0ULL) { return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_mty(st->rt, mty);
    u64 maj = lk_ind_mk_local_decl(st, own_t_nm.raw(), own_mty.raw(), LK_BI_DEFAULT);
    if (maj == 0ULL) { return LK_IND_ERR_OOM; }
    st->rec_infos[d_idx].m_major = maj;
    lk_inc(st->m_elim_level);
    u64 cty0 = lk_expr_mk_sort(st->rt, st->m_elim_level);
    if (cty0 == 0ULL) { return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_cty(st->rt, cty0);
    st->tmp_fvar = maj;
    u64 cty1 = lk_lctx_mk_pi(st->rt, &st->lctx, 1ULL, &st->tmp_fvar, own_cty.raw(), 1u);
    if (cty1 == 0ULL) { return LK_IND_ERR_OOM; }
    own_cty.reset(cty1);
    u64 cty2 = lk_lctx_mk_pi(
      st->rt, &st->lctx, st->rec_infos[d_idx].indices.size,
      st->rec_infos[d_idx].indices.data, own_cty.raw(), 1u);
    if (cty2 == 0ULL) { return LK_IND_ERR_OOM; }
    own_cty.reset(cty2);
    u64 cnm = 0ULL;
    if (M > 1ULL) {
      cnm = lk_name_append_index_after(st->rt, own_mot.raw(), d_idx + 1ULL);
    } else {
      lk_inc(own_mot.raw());
      cnm = own_mot.raw();
    }
    if (cnm == 0ULL) { return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_cnm(st->rt, cnm);
    u64 cfv = lk_ind_mk_local_decl(st, own_cnm.raw(), own_cty.raw(), LK_BI_DEFAULT);
    if (cfv == 0ULL) { return LK_IND_ERR_OOM; }
    st->rec_infos[d_idx].m_C = cfv;
    d_idx = d_idx + 1ULL;
  }

  /* Pass 2: m_minors */
  d_idx = 0ULL;
  while (d_idx < M) {
    u64 it = st->ind_types.data[d_idx];
    u64 ind_nm = lk_indtype_name(it);
    u64 cs = lk_indtype_ctors(it);
    while (lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u);
      u64 cnm = lk_ctor_decl_name(cnstr);
      u64 minor_ty = 0ULL;
      {
        lean::ScopedLctx guard(st->rt, &st->lctx);
        LkIndObjVec *bu_raw = lk_ind_objvec_new(st->rt);
        LkIndObjVec *u_raw = lk_ind_objvec_new(st->rt);
        LkIndObjVec *v_raw = lk_ind_objvec_new(st->rt);
        if ((u64)bu_raw == 0ULL || (u64)u_raw == 0ULL || (u64)v_raw == 0ULL) {
          if ((u64)bu_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)bu_raw); }
          if ((u64)u_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)u_raw); }
          if ((u64)v_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)v_raw); }
          return LK_IND_ERR_OOM;
        }
        lean::ScopedObjVec b_u(st->rt, bu_raw);
        lean::ScopedObjVec u_vec(st->rt, u_raw);
        lean::ScopedObjVec v_vec(st->rt, v_raw);
        u64 t0 = lk_ctor_decl_type(cnstr);
        lk_inc(t0);
        lean::scoped_obj_ref own_t(st->rt, t0);
        u64 i = 0ULL;
        while (lk_obj_tag(own_t.raw()) == LK_EXPR_FORALLE) {
          if (i < st->nparams) {
            u64 nxt = lk_expr_instantiate1(
              st->rt, lk_ctor_get(own_t.raw(), 2u), st->params.data[i]);
            if (nxt == 0ULL) { return LK_IND_ERR_OOM; }
            own_t.reset(nxt);
          } else {
            u64 l = lk_ind_mk_local_decl_for(st, own_t.raw());
            if (l == 0ULL) { return LK_IND_ERR_OOM; }
            if (lk_ind_objvec_push_owned(st->rt, b_u.ptr(), l) == 0u) {
              return LK_IND_ERR_OOM;
            }
            u64 ridx = lk_ind_is_rec_argument(st, lk_ctor_get(own_t.raw(), 1u));
            if (ridx == LK_IND_OOM_IDX) { return LK_IND_ERR_OOM; }
            if (ridx == LK_IND_TC_ERR_IDX) { return LK_IND_ERR_TC_FAILED; }
            if (ridx != LK_IND_NOT_FOUND) {
              if (lk_ind_objvec_push_borrowed(st->rt, u_vec.ptr(), l) == 0u) {
                return LK_IND_ERR_OOM;
              }
            }
            u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_t.raw(), 2u), l);
            if (nxt == 0ULL) { return LK_IND_ERR_OOM; }
            own_t.reset(nxt);
          }
          i = i + 1ULL;
        }
        LkIndObjVec *id_raw = lk_ind_objvec_new(st->rt);
        if ((u64)id_raw == 0ULL) { return LK_IND_ERR_OOM; }
        lean::ScopedObjVec it_idxs(st->rt, id_raw);
        u64 it_idx = lk_ind_get_I_indices(st, own_t.raw(), it_idxs.ptr());
        if (it_idx == LK_IND_OOM_IDX) { return LK_IND_ERR_OOM; }
        if (it_idx >= M) { return LK_IND_ERR_INVALID_RETURN; }
        u64 c_app = lk_ind_mk_app_borrowed(
          st->rt, st->rec_infos[it_idx].m_C, it_idxs.ptr()->size, it_idxs.ptr()->data);
        if (c_app == 0ULL) { return LK_IND_ERR_OOM; }
        lean::scoped_obj_ref own_capp(st->rt, c_app);
        lk_inc(cnm);
        lk_inc(st->m_levels);
        u64 intro = lk_expr_mk_const(st->rt, cnm, st->m_levels);
        intro = lk_ind_mk_app_n(st->rt, intro, st->params.size, st->params.data);
        intro = lk_ind_mk_app_n(st->rt, intro, b_u.ptr()->size, b_u.ptr()->data);
        if (intro == 0ULL) { return LK_IND_ERR_OOM; }
        u64 capp2 = lk_expr_mk_app(st->rt, own_capp.steal(), intro);
        if (capp2 == 0ULL) { return LK_IND_ERR_OOM; }
        own_capp.reset(capp2);

        /* Populate inductive hypotheses `v` for each recursive arg in `u` */
        u64 ui = 0ULL;
        while (ui < u_vec.ptr()->size) {
          u64 u_i = u_vec.ptr()->data[ui];
          u64 u_inf = lk_ind_tc_infer(st, u_i);
          if (u_inf == 0ULL) { return LK_IND_ERR_TC_FAILED; }
          lean::scoped_obj_ref own_uinf(st->rt, u_inf);
          u64 u_ty = lk_ind_tc_whnf(st, own_uinf.raw());
          if (u_ty == 0ULL) { return LK_IND_ERR_TC_FAILED; }
          lean::scoped_obj_ref own_uty(st->rt, u_ty);
          u64 vi_ty = 0ULL;
          {
            lean::ScopedLctx xguard(st->rt, &st->lctx);
            LkIndObjVec *xs_raw = lk_ind_objvec_new(st->rt);
            if ((u64)xs_raw == 0ULL) { return LK_IND_ERR_OOM; }
            lean::ScopedObjVec xs(st->rt, xs_raw);
            while (lk_obj_tag(own_uty.raw()) == LK_EXPR_FORALLE) {
              u64 x = lk_ind_mk_local_decl_for(st, own_uty.raw());
              if (x == 0ULL) { return LK_IND_ERR_OOM; }
              if (lk_ind_objvec_push_owned(st->rt, xs.ptr(), x) == 0u) {
                return LK_IND_ERR_OOM;
              }
              u64 inst = lk_expr_instantiate1(st->rt, lk_ctor_get(own_uty.raw(), 2u), x);
              if (inst == 0ULL) { return LK_IND_ERR_OOM; }
              lean::scoped_obj_ref own_inst(st->rt, inst);
              u64 nw = lk_ind_tc_whnf(st, own_inst.raw());
              if (nw == 0ULL) { return LK_IND_ERR_TC_FAILED; }
              own_uty.reset(nw);
            }
            LkIndObjVec *uid_raw = lk_ind_objvec_new(st->rt);
            if ((u64)uid_raw == 0ULL) { return LK_IND_ERR_OOM; }
            lean::ScopedObjVec u_idxs(st->rt, uid_raw);
            u64 u_it_idx = lk_ind_get_I_indices(st, own_uty.raw(), u_idxs.ptr());
            if (u_it_idx == LK_IND_OOM_IDX) { return LK_IND_ERR_OOM; }
            if (u_it_idx >= M) { return LK_IND_ERR_NON_POSITIVE; }
            u64 uc_app = lk_ind_mk_app_borrowed(
              st->rt, st->rec_infos[u_it_idx].m_C, u_idxs.ptr()->size, u_idxs.ptr()->data);
            u64 u_app = lk_ind_mk_app_borrowed(st->rt, u_i, xs.ptr()->size, xs.ptr()->data);
            if (uc_app == 0ULL || u_app == 0ULL) {
              if (uc_app != 0ULL) { lk_dec(st->rt, uc_app); }
              if (u_app != 0ULL) { lk_dec(st->rt, u_app); }
              return LK_IND_ERR_OOM;
            }
            u64 uc2 = lk_expr_mk_app(st->rt, uc_app, u_app);
            if (uc2 == 0ULL) { return LK_IND_ERR_OOM; }
            lean::scoped_obj_ref own_uc2(st->rt, uc2);
            vi_ty = lk_lctx_mk_pi(
              st->rt, &st->lctx, xs.ptr()->size, xs.ptr()->data, own_uc2.raw(), 1u);
            if (vi_ty == 0ULL) { return LK_IND_ERR_OOM; }
          }
          lean::scoped_obj_ref own_vity(st->rt, vi_ty);
          u64 udecl = lk_lctx_find_decl(&st->lctx, lk_ctor_get(u_i, 0u));
          u64 vnm = lk_name_append_after(st->rt, lk_ldecl_user_name(udecl), own_ih.raw());
          if (vnm == 0ULL) { return LK_IND_ERR_OOM; }
          lean::scoped_obj_ref own_vnm(st->rt, vnm);
          u64 v_i = lk_ind_mk_local_decl(st, own_vnm.raw(), own_vity.raw(), LK_BI_DEFAULT);
          if (v_i == 0ULL) { return LK_IND_ERR_OOM; }
          if (lk_ind_objvec_push_owned(st->rt, v_vec.ptr(), v_i) == 0u) {
            return LK_IND_ERR_OOM;
          }
          ui = ui + 1ULL;
        }
        u64 mty1 = lk_lctx_mk_pi(
          st->rt, &st->lctx, v_vec.ptr()->size, v_vec.ptr()->data, own_capp.raw(), 1u);
        if (mty1 == 0ULL) { return LK_IND_ERR_OOM; }
        lean::scoped_obj_ref own_mty1(st->rt, mty1);
        minor_ty = lk_lctx_mk_pi(
          st->rt, &st->lctx, b_u.ptr()->size, b_u.ptr()->data, own_mty1.raw(), 1u);
        if (minor_ty == 0ULL) { return LK_IND_ERR_OOM; }
      }
      lean::scoped_obj_ref own_mty(st->rt, minor_ty);
      u64 mnm = lk_ind_name_replace_prefix(st->rt, st->pool, cnm, ind_nm, lk_name_anon());
      if (mnm == 0ULL) { return LK_IND_ERR_OOM; }
      lean::scoped_obj_ref own_mnm(st->rt, mnm);
      u64 mfv = lk_ind_mk_local_decl(st, own_mnm.raw(), own_mty.raw(), LK_BI_DEFAULT);
      if (mfv == 0ULL) { return LK_IND_ERR_OOM; }
      if (lk_ind_objvec_push_owned(st->rt, &st->rec_infos[d_idx].minors, mfv) == 0u) {
        return LK_IND_ERR_OOM;
      }
      cs = lk_ctor_get(cs, 1u);
    }
    d_idx = d_idx + 1ULL;
  }
  return LK_IND_OK;
}

/* Upstream `mk_rec_rules` (`inductive.cpp:736-780`). */
"

/-! ## 6. Recursor Rules & Declaration (`mk_rec_rules`, `declare_recursors`) -/

lk_cpp0! lkIndRecDeclSrc "
#include \"lk_inductive.hpp\"

extern \"C\" u64 lk_ind_mk_rec_rules(
    LkIndState *st, u64 d_idx, LkIndObjVec *Cs, LkIndObjVec *minors, u64 *minor_idx_p) {
  if (st->m_has_large_elim == 0u) { return lk_list_nil(); }
  u64 M = st->ind_types.size;
  u64 rec_lvls = lk_ind_get_rec_levels(st);
  if (rec_lvls == 0ULL) { return 0ULL; }
  lean::scoped_obj_ref own_rlvls(st->rt, rec_lvls);
  LkIndObjVec *rules_raw = lk_ind_objvec_new(st->rt);
  if ((u64)rules_raw == 0ULL) { return 0ULL; }
  lean::ScopedObjVec rules(st->rt, rules_raw);
  u64 cs = lk_indtype_ctors(st->ind_types.data[d_idx]);
  while (lk_is_scalar(cs) == 0u) {
    u64 cnstr = lk_ctor_get(cs, 0u);
    u64 cnm = lk_ctor_decl_name(cnstr);
    u64 comp_rhs = 0ULL;
    u64 nfields = 0ULL;
    {
      lean::ScopedLctx guard(st->rt, &st->lctx);
      LkIndObjVec *bu_raw = lk_ind_objvec_new(st->rt);
      LkIndObjVec *u_raw = lk_ind_objvec_new(st->rt);
      LkIndObjVec *v_raw = lk_ind_objvec_new(st->rt);
      if ((u64)bu_raw == 0ULL || (u64)u_raw == 0ULL || (u64)v_raw == 0ULL) {
        if ((u64)bu_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)bu_raw); }
        if ((u64)u_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)u_raw); }
        if ((u64)v_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)v_raw); }
        return 0ULL;
      }
      lean::ScopedObjVec b_u(st->rt, bu_raw);
      lean::ScopedObjVec u_vec(st->rt, u_raw);
      lean::ScopedObjVec v_vec(st->rt, v_raw);
      u64 t0 = lk_ctor_decl_type(cnstr);
      lk_inc(t0);
      lean::scoped_obj_ref own_t(st->rt, t0);
      u64 i = 0ULL;
      while (lk_obj_tag(own_t.raw()) == LK_EXPR_FORALLE) {
        if (i < st->nparams) {
          u64 nxt = lk_expr_instantiate1(
            st->rt, lk_ctor_get(own_t.raw(), 2u), st->params.data[i]);
          if (nxt == 0ULL) { return 0ULL; }
          own_t.reset(nxt);
        } else {
          u64 l = lk_ind_mk_local_decl_for(st, own_t.raw());
          if (l == 0ULL) { return 0ULL; }
          if (lk_ind_objvec_push_owned(st->rt, b_u.ptr(), l) == 0u) { return 0ULL; }
          u64 ridx = lk_ind_is_rec_argument(st, lk_ctor_get(own_t.raw(), 1u));
          if (ridx == LK_IND_OOM_IDX) { return 0ULL; }
          if (ridx == LK_IND_TC_ERR_IDX) { return LK_IND_RULES_TC_ERR; }
          if (ridx != LK_IND_NOT_FOUND) {
            if (lk_ind_objvec_push_borrowed(st->rt, u_vec.ptr(), l) == 0u) { return 0ULL; }
          }
          u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_t.raw(), 2u), l);
          if (nxt == 0ULL) { return 0ULL; }
          own_t.reset(nxt);
        }
        i = i + 1ULL;
      }
      nfields = b_u.ptr()->size;
      u64 ui = 0ULL;
      while (ui < u_vec.ptr()->size) {
        u64 u_i = u_vec.ptr()->data[ui];
        u64 u_inf = lk_ind_tc_infer(st, u_i);
        if (u_inf == 0ULL) { return LK_IND_RULES_TC_ERR; }
        lean::scoped_obj_ref own_uinf(st->rt, u_inf);
        u64 u_ty = lk_ind_tc_whnf(st, own_uinf.raw());
        if (u_ty == 0ULL) { return LK_IND_RULES_TC_ERR; }
        lean::scoped_obj_ref own_uty(st->rt, u_ty);
        u64 v_lam = 0ULL;
        {
          lean::ScopedLctx xguard(st->rt, &st->lctx);
          LkIndObjVec *xs_raw = lk_ind_objvec_new(st->rt);
          if ((u64)xs_raw == 0ULL) { return 0ULL; }
          lean::ScopedObjVec xs(st->rt, xs_raw);
          while (lk_obj_tag(own_uty.raw()) == LK_EXPR_FORALLE) {
            u64 x = lk_ind_mk_local_decl_for(st, own_uty.raw());
            if (x == 0ULL) { return 0ULL; }
            if (lk_ind_objvec_push_owned(st->rt, xs.ptr(), x) == 0u) { return 0ULL; }
            u64 inst = lk_expr_instantiate1(st->rt, lk_ctor_get(own_uty.raw(), 2u), x);
            if (inst == 0ULL) { return 0ULL; }
            lean::scoped_obj_ref own_inst(st->rt, inst);
            u64 nw = lk_ind_tc_whnf(st, own_inst.raw());
            if (nw == 0ULL) { return LK_IND_RULES_TC_ERR; }
            own_uty.reset(nw);
          }
          LkIndObjVec *uid_raw = lk_ind_objvec_new(st->rt);
          if ((u64)uid_raw == 0ULL) { return 0ULL; }
          lean::ScopedObjVec u_idxs(st->rt, uid_raw);
          u64 u_it_idx = lk_ind_get_I_indices(st, own_uty.raw(), u_idxs.ptr());
          if (u_it_idx == LK_IND_OOM_IDX) { return 0ULL; }
          if (u_it_idx >= M) { return LK_IND_RULES_TC_ERR; }
          u64 rnm = lk_mk_rec_name(st->rt, lk_indtype_name(st->ind_types.data[u_it_idx]));
          if (rnm == 0ULL) { return 0ULL; }
          lk_inc(own_rlvls.raw());
          u64 rapp = lk_expr_mk_const(st->rt, rnm, own_rlvls.raw());
          rapp = lk_ind_mk_app_n(st->rt, rapp, st->params.size, st->params.data);
          rapp = lk_ind_mk_app_n(st->rt, rapp, Cs->size, Cs->data);
          rapp = lk_ind_mk_app_n(st->rt, rapp, minors->size, minors->data);
          rapp = lk_ind_mk_app_n(st->rt, rapp, u_idxs.ptr()->size, u_idxs.ptr()->data);
          u64 u_app = lk_ind_mk_app_borrowed(st->rt, u_i, xs.ptr()->size, xs.ptr()->data);
          if (rapp == 0ULL || u_app == 0ULL) {
            if (rapp != 0ULL) { lk_dec(st->rt, rapp); }
            if (u_app != 0ULL) { lk_dec(st->rt, u_app); }
            return 0ULL;
          }
          rapp = lk_expr_mk_app(st->rt, rapp, u_app);
          if (rapp == 0ULL) { return 0ULL; }
          lean::scoped_obj_ref own_rapp(st->rt, rapp);
          v_lam = lk_lctx_mk_lambda(
            st->rt, &st->lctx, xs.ptr()->size, xs.ptr()->data, own_rapp.raw(), 1u);
          if (v_lam == 0ULL) { return 0ULL; }
        }
        if (lk_ind_objvec_push_owned(st->rt, v_vec.ptr(), v_lam) == 0u) { return 0ULL; }
        ui = ui + 1ULL;
      }
      u64 e_app = lk_ind_mk_app_borrowed(
        st->rt, minors->data[*minor_idx_p], b_u.ptr()->size, b_u.ptr()->data);
      e_app = lk_ind_mk_app_n(st->rt, e_app, v_vec.ptr()->size, v_vec.ptr()->data);
      if (e_app == 0ULL) { return 0ULL; }
      lean::scoped_obj_ref own_rhs(st->rt, e_app);
      u64 r1 = lk_lctx_mk_lambda(
        st->rt, &st->lctx, b_u.ptr()->size, b_u.ptr()->data, own_rhs.raw(), 1u);
      if (r1 == 0ULL) { return 0ULL; }
      own_rhs.reset(r1);
      u64 r2 = lk_lctx_mk_lambda(st->rt, &st->lctx, minors->size, minors->data, own_rhs.raw(), 1u);
      if (r2 == 0ULL) { return 0ULL; }
      own_rhs.reset(r2);
      u64 r3 = lk_lctx_mk_lambda(st->rt, &st->lctx, Cs->size, Cs->data, own_rhs.raw(), 1u);
      if (r3 == 0ULL) { return 0ULL; }
      own_rhs.reset(r3);
      comp_rhs = lk_lctx_mk_lambda(
        st->rt, &st->lctx, st->params.size, st->params.data, own_rhs.raw(), 1u);
      if (comp_rhs == 0ULL) { return 0ULL; }
    }
    lk_inc(cnm);
    u64 rule = lk_rec_rule_mk(st->rt, cnm, lk_box(nfields), comp_rhs);
    if (rule == 0ULL) { return 0ULL; }
    if (lk_ind_objvec_push_owned(st->rt, rules.ptr(), rule) == 0u) { return 0ULL; }
    *minor_idx_p = *minor_idx_p + 1ULL;
    cs = lk_ctor_get(cs, 1u);
  }
  return lk_ind_vec_to_list(st->rt, rules.ptr()->data, rules.ptr()->size);
}

/* Upstream `declare_recursors` (`inductive.cpp:783-807`). */
extern \"C\" u32 lk_ind_declare_recursors(LkIndState *st) {
  LkIndObjVec *cs_raw = lk_ind_objvec_new(st->rt);
  LkIndObjVec *ms_raw = lk_ind_objvec_new(st->rt);
  if ((u64)cs_raw == 0ULL || (u64)ms_raw == 0ULL) {
    if ((u64)cs_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)cs_raw); }
    if ((u64)ms_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)ms_raw); }
    return LK_IND_ERR_OOM;
  }
  lean::ScopedObjVec Cs(st->rt, cs_raw);
  lean::ScopedObjVec minors(st->rt, ms_raw);
  u32 crc = lk_ind_collect_cs_minors(st, Cs.ptr(), minors.ptr());
  if (crc != LK_IND_OK) { return crc; }
  u64 all = lk_ind_all_names_list(st);
  if (all == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_all(st->rt, all);
  u64 rec_lps = lk_ind_get_rec_lparams(st);
  if (rec_lps == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_rlps(st->rt, rec_lps);
  u64 midx_raw = c0_mheap_malloc(&st->rt->mh, 8ULL);
  if (midx_raw == 0ULL) { return LK_IND_ERR_OOM; }
  u64 *midx_p = (u64 *)midx_raw;
  *midx_p = 0ULL;
  u32 flags = (st->m_K_target & 1u) | ((st->is_unsafe & 1u) << 1u);
  u64 d_idx = 0ULL;
  while (d_idx < st->ind_types.size) {
    LkIndRecInfo *info = &st->rec_infos[d_idx];
    u64 capp = lk_ind_mk_app_borrowed(st->rt, info->m_C, info->indices.size, info->indices.data);
    if (capp == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    lk_inc(info->m_major);
    capp = lk_expr_mk_app(st->rt, capp, info->m_major);
    if (capp == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_rty(st->rt, capp);
    st->tmp_fvar = info->m_major;
    u64 rt1 = lk_lctx_mk_pi(st->rt, &st->lctx, 1ULL, &st->tmp_fvar, own_rty.raw(), 1u);
    if (rt1 == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    own_rty.reset(rt1);
    u64 rt2 = lk_lctx_mk_pi(
      st->rt, &st->lctx, info->indices.size, info->indices.data, own_rty.raw(), 1u);
    if (rt2 == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    own_rty.reset(rt2);
    u64 rt3 = lk_lctx_mk_pi(
      st->rt, &st->lctx, minors.ptr()->size, minors.ptr()->data, own_rty.raw(), 1u);
    if (rt3 == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    own_rty.reset(rt3);
    u64 rt4 = lk_lctx_mk_pi(st->rt, &st->lctx, Cs.ptr()->size, Cs.ptr()->data, own_rty.raw(), 1u);
    if (rt4 == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    own_rty.reset(rt4);
    u64 rt5 = lk_lctx_mk_pi(
      st->rt, &st->lctx, st->params.size, st->params.data, own_rty.raw(), 1u);
    if (rt5 == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    own_rty.reset(rt5);
    u64 rt6 = lk_expr_infer_implicit(st->rt, own_rty.raw(), 1u);
    if (rt6 == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    own_rty.reset(rt6);
    u64 rules = lk_ind_mk_rec_rules(st, d_idx, Cs.ptr(), minors.ptr(), midx_p);
    if (rules == 0ULL || rules == LK_IND_RULES_TC_ERR) {
      c0_mheap_free(&st->rt->mh, midx_raw);
      return (rules == 0ULL) ? LK_IND_ERR_OOM : LK_IND_ERR_TC_FAILED;
    }
    lean::scoped_obj_ref own_rules(st->rt, rules);
    u64 rnm = lk_mk_rec_name(st->rt, lk_indtype_name(st->ind_types.data[d_idx]));
    if (rnm == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_rnm(st->rt, rnm);
    if (lk_env_contains(st->pool, st->env, own_rnm.raw()) != 0u) {
      c0_mheap_free(&st->rt->mh, midx_raw);
      return LK_IND_ERR_DUP_NAME;
    }
    lk_inc(own_rnm.raw());
    lk_inc(own_rlps.raw());
    u64 cval = lk_cval_mk(st->rt, own_rnm.raw(), own_rlps.raw(), own_rty.steal());
    if (cval == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    lk_inc(own_all.raw());
    u64 rval = lk_rec_val_mk(
      st->rt, cval, own_all.raw(), lk_box(st->nparams),
      lk_box(st->nindices[d_idx]), lk_box(Cs.ptr()->size));
    rval = lk_rec_val_finish(
      st->rt, rval, lk_box(minors.ptr()->size), own_rules.steal(), flags);
    if (rval == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    u64 ci = lk_cinfo_mk_rec(st->rt, rval);
    if (ci == 0ULL) { c0_mheap_free(&st->rt->mh, midx_raw); return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_ci(st->rt, ci);
    u32 add_rc = lk_env_add_const(st->rt, st->pool, st->env, own_ci.raw());
    if (add_rc != LK_ENV_OK) {
      c0_mheap_free(&st->rt->mh, midx_raw);
      return (add_rc == LK_ENV_DUP) ? LK_IND_ERR_DUP_NAME : LK_IND_ERR_OOM;
    }
    if (lk_ind_objvec_push_borrowed(st->rt, &st->added_names, own_rnm.raw()) == 0u) {
      lk_env_erase(st->rt, st->pool, st->env, own_rnm.raw());
      c0_mheap_free(&st->rt->mh, midx_raw);
      return LK_IND_ERR_OOM;
    }
    d_idx = d_idx + 1ULL;
  }
  c0_mheap_free(&st->rt->mh, midx_raw);
  return LK_IND_OK;
}

/* Upstream defensive self-check `check_recursors` (`inductive.cpp:817-854`). */
"

/-! ## 7. Defensive Recursor Self-Check & Phase 1 Entrypoint (`lk_ind_add_core`) -/

lk_cpp0! lkIndRecCheckSrc "
#include \"lk_inductive.hpp\"

extern \"C\" u32 lk_ind_check_recursors(LkIndState *st) {
  LkIndObjVec *cs_raw = lk_ind_objvec_new(st->rt);
  LkIndObjVec *ms_raw = lk_ind_objvec_new(st->rt);
  if ((u64)cs_raw == 0ULL || (u64)ms_raw == 0ULL) {
    if ((u64)cs_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)cs_raw); }
    if ((u64)ms_raw != 0ULL) { c0_mheap_free(&st->rt->mh, (u64)ms_raw); }
    return LK_IND_ERR_OOM;
  }
  lean::ScopedObjVec Cs(st->rt, cs_raw);
  lean::ScopedObjVec minors(st->rt, ms_raw);
  u32 crc = lk_ind_collect_cs_minors(st, Cs.ptr(), minors.ptr());
  if (crc != LK_IND_OK) { return crc; }
  u64 rec_lps = lk_ind_get_rec_lparams(st);
  if (rec_lps == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_rlps(st->rt, rec_lps);
  u64 rec_lvls = lk_ind_get_rec_levels(st);
  if (rec_lvls == 0ULL) { return LK_IND_ERR_OOM; }
  lean::scoped_obj_ref own_rlvls(st->rt, rec_lvls);
  u64 d_idx = 0ULL;
  while (d_idx < st->ind_types.size) {
    u64 rnm = lk_mk_rec_name(st->rt, lk_indtype_name(st->ind_types.data[d_idx]));
    if (rnm == 0ULL) { return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_rnm(st->rt, rnm);
    u64 rec_ci = lk_env_find(st->pool, st->env, own_rnm.raw());
    if (rec_ci == 0ULL) { return LK_IND_ERR_REC_CHECK; }
    u64 chk = lk_ind_tc_check(st, lk_cinfo_type(rec_ci), own_rlps.raw());
    if (chk == 0ULL) { return LK_IND_ERR_REC_CHECK; }
    lk_dec(st->rt, chk);
    lk_inc(own_rnm.raw());
    lk_inc(own_rlvls.raw());
    u64 rec_pre = lk_expr_mk_const(st->rt, own_rnm.raw(), own_rlvls.raw());
    rec_pre = lk_ind_mk_app_n(st->rt, rec_pre, st->params.size, st->params.data);
    rec_pre = lk_ind_mk_app_n(st->rt, rec_pre, Cs.ptr()->size, Cs.ptr()->data);
    rec_pre = lk_ind_mk_app_n(st->rt, rec_pre, minors.ptr()->size, minors.ptr()->data);
    if (rec_pre == 0ULL) { return LK_IND_ERR_OOM; }
    lean::scoped_obj_ref own_rpre(st->rt, rec_pre);
    u64 cs = lk_indtype_ctors(st->ind_types.data[d_idx]);
    while (lk_is_scalar(cs) == 0u) {
      u64 cnstr = lk_ctor_get(cs, 0u);
      u64 cnm = lk_ctor_decl_name(cnstr);
      lean::ScopedLctx guard(st->rt, &st->lctx);
      LkIndObjVec *bu_raw = lk_ind_objvec_new(st->rt);
      if ((u64)bu_raw == 0ULL) { return LK_IND_ERR_OOM; }
      lean::ScopedObjVec b_u(st->rt, bu_raw);
      u64 t0 = lk_ctor_decl_type(cnstr);
      lk_inc(t0);
      lean::scoped_obj_ref own_t(st->rt, t0);
      u64 i = 0ULL;
      while (lk_obj_tag(own_t.raw()) == LK_EXPR_FORALLE) {
        if (i < st->nparams) {
          u64 nxt = lk_expr_instantiate1(
            st->rt, lk_ctor_get(own_t.raw(), 2u), st->params.data[i]);
          if (nxt == 0ULL) { return LK_IND_ERR_OOM; }
          own_t.reset(nxt);
        } else {
          u64 l = lk_ind_mk_local_decl_for(st, own_t.raw());
          if (l == 0ULL) { return LK_IND_ERR_OOM; }
          if (lk_ind_objvec_push_owned(st->rt, b_u.ptr(), l) == 0u) {
            return LK_IND_ERR_OOM;
          }
          u64 nxt = lk_expr_instantiate1(st->rt, lk_ctor_get(own_t.raw(), 2u), l);
          if (nxt == 0ULL) { return LK_IND_ERR_OOM; }
          own_t.reset(nxt);
        }
        i = i + 1ULL;
      }
      LkIndObjVec *id_raw = lk_ind_objvec_new(st->rt);
      if ((u64)id_raw == 0ULL) { return LK_IND_ERR_OOM; }
      lean::ScopedObjVec it_idxs(st->rt, id_raw);
      u64 chk_idx = lk_ind_get_I_indices(st, own_t.raw(), it_idxs.ptr());
      if (chk_idx == LK_IND_OOM_IDX) { return LK_IND_ERR_OOM; }
      if (chk_idx >= st->ind_types.size) { return LK_IND_ERR_REC_CHECK; }
      lk_inc(cnm);
      lk_inc(st->m_levels);
      u64 intro = lk_expr_mk_const(st->rt, cnm, st->m_levels);
      intro = lk_ind_mk_app_n(st->rt, intro, st->params.size, st->params.data);
      intro = lk_ind_mk_app_n(st->rt, intro, b_u.ptr()->size, b_u.ptr()->data);
      u64 lhs = lk_ind_mk_app_borrowed(
        st->rt, own_rpre.raw(), it_idxs.ptr()->size, it_idxs.ptr()->data);
      if (intro == 0ULL || lhs == 0ULL) {
        if (intro != 0ULL) { lk_dec(st->rt, intro); }
        if (lhs != 0ULL) { lk_dec(st->rt, lhs); }
        return LK_IND_ERR_OOM;
      }
      lhs = lk_expr_mk_app(st->rt, lhs, intro);
      if (lhs == 0ULL) { return LK_IND_ERR_OOM; }
      lean::scoped_obj_ref own_lhs(st->rt, lhs);
      u64 expected = lk_ind_tc_infer(st, own_lhs.raw());
      if (expected == 0ULL) { return LK_IND_ERR_REC_CHECK; }
      lean::scoped_obj_ref own_exp(st->rt, expected);
      u64 reduct = lk_ind_tc_whnf(st, own_lhs.raw());
      if (reduct == 0ULL) { return LK_IND_ERR_REC_CHECK; }
      lean::scoped_obj_ref own_red(st->rt, reduct);
      u64 actual = lk_ind_tc_infer(st, own_red.raw());
      if (actual == 0ULL) { return LK_IND_ERR_REC_CHECK; }
      lean::scoped_obj_ref own_act(st->rt, actual);
      if (lk_ind_tc_is_def_eq(st, own_act.raw(), own_exp.raw()) != 1u) {
        return LK_IND_ERR_REC_CHECK;
      }
      cs = lk_ctor_get(cs, 1u);
    }
    d_idx = d_idx + 1ULL;
  }
  return LK_IND_OK;
}

/* Phase 1 Entrypoint (`add_inductive_fn::operator()`, `inductive.cpp:856-868`) with rollback. */
extern \"C\" u32 lk_ind_add_core(
    LkRuntime *rt, BiPool *pool, LkEnv *env, u64 decl, u64 nnested, LkIndTcOps *ops) {
  if ((u64)rt == 0ULL || (u64)env == 0ULL || (u64)ops == 0ULL || decl == 0ULL) {
    return LK_IND_ERR_INVALID;
  }
  if (lk_decl_kind(decl) != LK_DECL_INDUCT) {
    return LK_IND_ERR_INVALID;
  }
  if (lk_is_scalar(lk_decl_induct_nparams(decl)) == 0u) {
    return LK_IND_ERR_INVALID;
  }
  u32 drc = lk_ind_check_dup_lparams(pool, lk_decl_induct_lparams(decl));
  if (drc != LK_IND_OK) { return drc; }
  LkIndState *st = lk_ind_state_new(rt, pool, env, decl, nnested, ops);
  if ((u64)st == 0ULL) { return LK_IND_ERR_OOM; }
  if (st->ind_types.size == 0ULL) {
    lk_ind_state_destroy(st, 0u);
    return LK_IND_ERR_INVALID;
  }
  u32 rc = lk_ind_check_inductive_types(st);
  if (rc == LK_IND_OK) { rc = lk_ind_init_projs_eta(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_init_k_target(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_check_large_elim(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_init_elim_level(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_check_constructors(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_declare_inductive_types(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_declare_constructors(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_mk_rec_infos(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_declare_recursors(st); }
  if (rc == LK_IND_OK) { rc = lk_ind_check_recursors(st); }
  lk_ind_state_destroy(st, (rc != LK_IND_OK) ? 1u : 0u);
  return rc;
}
"

/-- Base utility functions (`lkIndBaseSrc`, WP-certifiable core helpers). -/
@[expose] def lkIndBase_fns : List Fn :=
  lkIndBaseSrc_fns

/-- All Phase 1 mutual non-nested inductive C++0 functions. -/
@[expose] def lkInd_fns : List Fn :=
  lkIndBaseSrc_fns ++ lkIndPreCheckSrc_fns ++ lkIndStateSrc_fns ++
  lkIndCheckDeclSrc_fns ++ lkIndElimSrc_fns ++ lkIndRecDeclSrc_fns ++
  lkIndRecCheckSrc_fns

/-- Closed acyclic module combining `lkLocalCtxFullMod`, `Decl`/`UpstreamEnv`/`Environment`,
and Phase 1 `Inductive` (`lkInd_fns`). -/
@[expose] def lkIndMod : LeanQbe.T.Module :=
  { fns := lkLocalCtxFullMod.fns ++ lkDecl_fns ++ lkUpstreamEnv_fns ++ lkEnv_fns ++ lkInd_fns
    externs := []
    exits := [] }

end

#guard lkInd_fns.all (fun f => f.as.length <= 6)
#guard (lkIndMod.fns.map Fn.name).eraseDups.length == lkIndMod.fns.length
#guard lkIndMod.checkAcyclicTrie == true

public section

theorem lkIndMod_checkAcyclicTrie : lkIndMod.checkAcyclicTrie = true := by t_kernel_rfl

theorem lkIndBase_fns_wf : ∀ f ∈ lkIndBase_fns, f.Wf :=
  lkIndBaseSrc_fns_wf

theorem lkInd_fns_wf : ∀ f ∈ lkInd_fns, f.Wf := by
  intro f hf
  simp only [lkInd_fns, List.mem_append] at hf
  rcases hf with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact lkIndBaseSrc_fns_wf f h1
  · exact lkIndPreCheckSrc_fns_wf f h2
  · exact lkIndStateSrc_fns_wf f h3
  · exact lkIndCheckDeclSrc_fns_wf f h4
  · exact lkIndElimSrc_fns_wf f h5
  · exact lkIndRecDeclSrc_fns_wf f h6
  · exact lkIndRecCheckSrc_fns_wf f h7

end

end LeanQbe.T.Examples.LeanKernel.Env.Inductive
