/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Closed Whole-Module Certificate for `LK-2c` Env/Decl/Whnf (`Env/Cert.lean`)

Assembles the closed whole-module soundness certificate for `lkEnvCertMod` (`102` acyclic C0
functions, `0` externs, `0` exits, `XPost := False`, `<= std3`):
- `35` `C0MultiHeap` growable slab+buddy allocator functions (`c0MultiHeapCert`),
- `14` `LeanObj` core runtime, ctor, and `Expr.Data` primitives (`lkEnvLeanObjSegCert`),
- `43` `ReducibilityHints`, `ConstantVal`/`*Val`/`ConstantInfo`/`Declaration`, `lk_list_length`,
  and `Environment` core operations (`lkEnvDeclSegCert`),
- `10` `WhnfCore` groundness, `Prop` sort, unfold eligibility, `LkWhnfCache`, and `LkWhnfCtx`
  operations (`lkEnvWhnfSegCert`).

Exports:
- `lkEnvCert : SegCert [] lkEnvCertMod.fns lkEnvCertSpecs`
- `lkEnvCertEnv`, `lkEnvCertEnv_sat`, `lkEnvCertMod_moduleOk`, `lkEnvCertMod_fn_sound`
- Closed `<fn>_sound` theorems + `lk_whnf_cache_lookup_twoZone_cert`
- Concrete `Mem 64` non-vacuity witnesses (`nv_lk_decl_cinfo_hints`, `nv_lk_env_and_whnf_cache`)
- `#assert_std3` axiom hygiene guards on all exported `LK-2c` theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf

/-! ## 1. Certified Function Lists, Specification Tables, & Closed `ModuleOk` -/

public section

@[expose] def lkEnvLeanObj_fns : List Fn :=
  [ lk_box, lk_unbox, lk_is_scalar, lk_obj_tag, lk_alloc_ctor
  , lk_ctor_get, lk_ctor_set
  , lk_ctor_get_uint8, lk_ctor_set_uint8
  , lk_ctor_get_uint32, lk_ctor_set_uint32
  , lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_expr_data ]

@[expose] def lkEnvDeclCert_fns : List Fn :=
  [ lk_rh_opaque, lk_rh_abbrev, lk_rh_mk_regular, lk_rh_get_height
  , lk_rh_is_opaque, lk_rh_is_abbrev, lk_rh_is_regular, lk_rh_compare, lk_rh_lt
  , lk_cval_name, lk_cval_lparams, lk_cval_type
  , lk_defn_val_value, lk_defn_val_hints, lk_defn_val_safety
  , lk_thm_val_value, lk_opaque_val_value
  , lk_ax_val_is_unsafe, lk_quot_val_kind
  , lk_ctor_val_nparams, lk_ctor_val_nfields
  , lk_cinfo_kind, lk_cinfo_val, lk_cinfo_to_cval
  , lk_cinfo_name, lk_cinfo_lparams, lk_cinfo_type
  , lk_list_length, lk_cinfo_num_lparams
  , lk_cinfo_has_value, lk_cinfo_value_or_null, lk_cinfo_hints, lk_cinfo_is_partial
  , lk_cinfo_is_defn, lk_cinfo_is_ctor, lk_cinfo_is_thm
  , lk_decl_quot, lk_decl_is_unsafe_induct
  , lk_env_init, lk_env_len, lk_env_mark_quot_init, lk_env_is_quot_init, lk_env_trust_level ]

@[expose] def lkEnvWhnfCert_fns : List Fn :=
  [ lk_hash_u64, lk_pset_init
  , lk_expr_is_ground, lk_is_prop_sort, lk_cinfo_can_unfold
  , lk_whnf_cache_init, lk_whnf_cache_lookup
  , lk_whnf_ctx_init, lk_whnf_ctx_set_fuel, lk_whnf_ctx_last_err ]

@[expose] def lkEnvLeanObjSpecs : List SpecEntry :=
  [ ⟨"lk_box", [i64], [i64], lkBoxSpec, false⟩
  , ⟨"lk_unbox", [i64], [i64], lkUnboxSpec, false⟩
  , ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩
  , ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorRegionSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_ctor_set_uint8", [i64, i32, i32], [], lkCtorSetU8Spec, false⟩
  , ⟨"lk_ctor_get_uint32", [i64, i32], [i32], lkCtorGetU32Spec, false⟩
  , ⟨"lk_ctor_set_uint32", [i64, i32, i32], [], lkCtorSetU32Spec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩ ]

@[expose] def lkEnvDeclCertSpecs : List SpecEntry :=
  [ ⟨"lk_rh_opaque", [], [i64], lkRhOpaqueSpec, false⟩
  , ⟨"lk_rh_abbrev", [], [i64], lkRhAbbrevSpec, false⟩
  , ⟨"lk_rh_mk_regular", [i64, i32], [i64], lkRhMkRegularSpec, false⟩
  , ⟨"lk_rh_get_height", [i64], [i32], lkRhGetHeightSpec, false⟩
  , ⟨"lk_rh_is_opaque", [i64], [i32], lkRhIsTagSpec 0#32, false⟩
  , ⟨"lk_rh_is_abbrev", [i64], [i32], lkRhIsTagSpec 1#32, false⟩
  , ⟨"lk_rh_is_regular", [i64], [i32], lkRhIsTagSpec 2#32, false⟩
  , ⟨"lk_rh_compare", [i64, i64], [i32], lkRhCompareSpec, false⟩
  , ⟨"lk_rh_lt", [i64, i64], [i32], lkRhLtSpec, false⟩
  , ⟨"lk_cval_name", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_cval_lparams", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_cval_type", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_defn_val_value", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_defn_val_hints", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_defn_val_safety", [i64], [i32], lkScalarU8GetSpec 32, false⟩
  , ⟨"lk_thm_val_value", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_opaque_val_value", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_ax_val_is_unsafe", [i64], [i32], lkScalarU8GetSpec 8, false⟩
  , ⟨"lk_quot_val_kind", [i64], [i32], lkScalarU8GetSpec 8, false⟩
  , ⟨"lk_ctor_val_nparams", [i64], [i64], lkFieldGetSpec 3, false⟩
  , ⟨"lk_ctor_val_nfields", [i64], [i64], lkFieldGetSpec 4, false⟩
  , ⟨"lk_cinfo_kind", [i64], [i32], lkCinfoKindSpec, false⟩
  , ⟨"lk_cinfo_val", [i64], [i64], lkCinfoValSpec, false⟩
  , ⟨"lk_cinfo_to_cval", [i64], [i64], lkCinfoToCValSpec, false⟩
  , ⟨"lk_cinfo_name", [i64], [i64], lkCinfoCValFieldSpec 0, false⟩
  , ⟨"lk_cinfo_lparams", [i64], [i64], lkCinfoCValFieldSpec 1, false⟩
  , ⟨"lk_cinfo_type", [i64], [i64], lkCinfoCValFieldSpec 2, false⟩
  , ⟨"lk_list_length", [i64], [i64], lkListLengthSpec, false⟩
  , ⟨"lk_cinfo_num_lparams", [i64], [i64], lkCinfoNumLParamsSpec, false⟩
  , ⟨"lk_cinfo_has_value", [i64, i32], [i32], lkCinfoHasValueSpec, false⟩
  , ⟨"lk_cinfo_value_or_null", [i64, i32], [i64], lkCinfoValueOrNullSpec, false⟩
  , ⟨"lk_cinfo_hints", [i64], [i64], lkCinfoHintsSpec, false⟩
  , ⟨"lk_cinfo_is_partial", [i64], [i32], lkCinfoIsPartialSpec, false⟩
  , ⟨"lk_cinfo_is_defn", [i64], [i32], lkCinfoIsKindSpec 1#32, false⟩
  , ⟨"lk_cinfo_is_ctor", [i64], [i32], lkCinfoIsKindSpec 6#32, false⟩
  , ⟨"lk_cinfo_is_thm", [i64], [i32], lkCinfoIsKindSpec 2#32, false⟩
  , ⟨"lk_decl_quot", [], [i64], lkDeclQuotSpec, false⟩
  , ⟨"lk_decl_is_unsafe_induct", [i64], [i32], lkDeclIsUnsafeInductSpec, false⟩
  , ⟨"lk_env_init", [i64, i32], [], lkEnvInitSpec, false⟩
  , ⟨"lk_env_len", [i64], [i64], lkEnvLenSpec, false⟩
  , ⟨"lk_env_mark_quot_init", [i64], [], lkEnvMarkQuotInitSpec, false⟩
  , ⟨"lk_env_is_quot_init", [i64], [i32], lkEnvIsQuotInitSpec, false⟩
  , ⟨"lk_env_trust_level", [i64], [i32], lkEnvTrustLevelSpec, false⟩ ]

@[expose] def lkEnvWhnfCertSpecs : List SpecEntry :=
  [ ⟨"lk_hash_u64", [i64], [i64], lkHashU64Spec, false⟩
  , ⟨"lk_pset_init", [i64], [], lkPsetInitSpec, false⟩
  , ⟨"lk_expr_is_ground", [i64], [i32], lkExprIsGroundSpec, false⟩
  , ⟨"lk_is_prop_sort", [i64], [i32], lkIsPropSortSpec, false⟩
  , ⟨"lk_cinfo_can_unfold", [i64, i64], [i32], lkCinfoCanUnfoldSpec, false⟩
  , ⟨"lk_whnf_cache_init", [i64], [], lkWhnfCacheInitSpec, false⟩
  , ⟨"lk_whnf_cache_lookup", [i64, i64], [i64], lkWhnfCacheLookupSpec, false⟩
  , ⟨"lk_whnf_ctx_init", [i64, i64, i64], [], lkWhnfCtxInitSpec, false⟩
  , ⟨"lk_whnf_ctx_set_fuel", [i64, i64], [], lkWhnfCtxSetFuelSpec, false⟩
  , ⟨"lk_whnf_ctx_last_err", [i64], [i32], lkWhnfCtxLastErrSpec, false⟩ ]

@[expose] def lkEnvCertSpecs : List SpecEntry :=
  multiHeapSpecs ++ lkEnvLeanObjSpecs ++ lkEnvDeclCertSpecs ++ lkEnvWhnfCertSpecs

@[expose] def lkEnvCertMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ lkEnvLeanObj_fns ++ lkEnvDeclCert_fns ++ lkEnvWhnfCert_fns
    externs := []
    exits := [] }

abbrev lkEnvCertEnv : Env :=
  Env.ofTable lkEnvCertSpecs

end

private theorem tableImpl_append {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil =>
    cases ss1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons _ _ ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons _ _ => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem sat_append_split {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

public section

theorem lkEnvCertMod_checkAcyclicTrie : lkEnvCertMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkEnvCertSpecs_sigs :
    lkEnvCertSpecs.map SpecEntry.sig = lkEnvCertMod.fns.map Fn.sig := by
  simp only [lkEnvCertSpecs, lkEnvCertMod, List.map_append]
  rw [multiHeapSpecs_sigs]
  rfl

theorem lkEnvCertSpecs_nodup : (lkEnvCertSpecs.map SpecEntry.name).Nodup := by
  have hnames : lkEnvCertSpecs.map SpecEntry.name = lkEnvCertMod.fns.map Fn.name := by
    have h := congrArg (List.map Prod.fst) lkEnvCertSpecs_sigs
    simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
  exact nodup_of_checkAcyclicTrie lkEnvCertMod_checkAcyclicTrie hnames

theorem lkEnvLeanObjSegCert :
    SegCert multiHeapSpecs lkEnvLeanObj_fns lkEnvLeanObjSpecs := by
  intro Γ hMh _hOwn
  have hMalloc := has_c0_mheap_malloc hMh.right
  simp only [TableImpl, lkEnvLeanObj_fns, lkEnvLeanObjSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, env_lk_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_unbox_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_is_scalar_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_alloc_ctor_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_expr_data_wp Γ⟩,
    trivial⟩

theorem lkEnvDeclSegCert :
    SegCert lkEnvLeanObjSpecs lkEnvDeclCert_fns lkEnvDeclCertSpecs := by
  intro Γ hObj hOwn
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetU32 : Γ.Has "lk_ctor_get_uint32" lkCtorGetU32Spec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSetU32 : Γ.Has "lk_ctor_set_uint32" lkCtorSetU32Spec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGetH : Γ.Has "lk_rh_get_height" lkRhGetHeightSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCmp : Γ.Has "lk_rh_compare" lkRhCompareSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCVName : Γ.Has "lk_cval_name" (lkFieldGetSpec 0) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCVLp : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hCVTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hDefH : Γ.Has "lk_defn_val_hints" (lkFieldGetSpec 2) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hSaf : Γ.Has "lk_defn_val_safety" (lkScalarU8GetSpec 32) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hOpqV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hToCV : Γ.Has "lk_cinfo_to_cval" lkCinfoToCValSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLps : Γ.Has "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLen : Γ.Has "lk_list_length" lkListLengthSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkEnvDeclCert_fns, lkEnvDeclCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_rh_opaque_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_abbrev_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_mk_regular_wp Γ hAlloc hSetU32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_get_height_wp Γ hTag hGetU32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_is_opaque_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_is_abbrev_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_is_regular_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_compare_wp Γ hTag hGetH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_lt_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_name_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_lparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_type_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_value_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_hints_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_safety_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_thm_val_value_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_opaque_val_value_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ax_val_is_unsafe_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_quot_val_kind_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_nparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_nfields_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_kind_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_val_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_to_cval_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_name_wp Γ hToCV hCVName⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_lparams_wp Γ hToCV hCVLp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_type_wp Γ hToCV hCVTy⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_list_length_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_num_lparams_wp Γ hLps hLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_has_value_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_value_or_null_wp Γ hTag hGet hDefV hThmV hOpqV⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_hints_wp Γ hTag hGet hDefH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_partial_wp Γ hTag hGet hSaf⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_defn_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_ctor_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_thm_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_quot_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_is_unsafe_induct_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_mark_quot_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_is_quot_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_trust_level_wp Γ⟩,
    trivial⟩

theorem lkEnvWhnfSegCert :
    SegCert (lkEnvLeanObjSpecs ++ lkEnvDeclCertSpecs) lkEnvWhnfCert_fns lkEnvWhnfCertSpecs := by
  intro Γ hDep hOwn
  obtain ⟨hObj, hDecl⟩ := sat_append_split hDep
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hED : Γ.Has "lk_expr_data" lkExprDataSpec := has_of_sat_mem hObj (by
    dsimp only [lkEnvLeanObjSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hKind : Γ.Has "lk_cinfo_kind" lkCinfoKindSpec := has_of_sat_mem hDecl (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hNumLp : Γ.Has "lk_cinfo_num_lparams" lkCinfoNumLParamsSpec := has_of_sat_mem hDecl (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hLen : Γ.Has "lk_list_length" lkListLengthSpec := has_of_sat_mem hDecl (by
    dsimp only [lkEnvDeclCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hHash : Γ.Has "lk_hash_u64" lkHashU64Spec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvWhnfCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hPs : Γ.Has "lk_pset_init" lkPsetInitSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvWhnfCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvWhnfCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hWc : Γ.Has "lk_whnf_cache_init" lkWhnfCacheInitSpec := has_of_sat_mem hOwn (by
    dsimp only [lkEnvWhnfCertSpecs]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [TableImpl, lkEnvWhnfCert_fns, lkEnvWhnfCertSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_hash_u64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_pset_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_expr_is_ground_wp Γ hED⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_is_prop_sort_wp Γ hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_can_unfold_wp Γ hKind hNumLp hLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_cache_lookup_wp Γ hGnd hHash⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_init_wp Γ hWc hPs⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_set_fuel_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_whnf_ctx_last_err_wp Γ⟩,
    trivial⟩

/-- Whole-module segment certificate for all `102` certified acyclic functions of `lkEnvCertMod`. -/
theorem lkEnvCert : SegCert [] lkEnvCertMod.fns lkEnvCertSpecs := by
  intro Γ _ hOwn
  obtain ⟨h0, hWhnf⟩ := sat_append_split hOwn
  obtain ⟨h1, hDecl⟩ := sat_append_split h0
  obtain ⟨hMh, hObj⟩ := sat_append_split h1
  have hMhImpl := c0MultiHeapCert Γ (Env.Sat.nil Γ) hMh
  have hObjImpl := lkEnvLeanObjSegCert Γ hMh hObj
  have hDeclImpl := lkEnvDeclSegCert Γ hObj hDecl
  have hWhnfImpl := lkEnvWhnfSegCert Γ (fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact hObj e h
    · exact hDecl e h) hWhnf
  exact tableImpl_append (by decide)
    (tableImpl_append (by decide)
      (tableImpl_append (by decide) hMhImpl hObjImpl) hDeclImpl) hWhnfImpl

theorem lkEnvCertEnv_sat : lkEnvCertEnv.Sat lkEnvCertSpecs :=
  Env.Sat.ofTable_self lkEnvCertSpecs_nodup

theorem lkEnvCertMod_allFns_wf : AllFns Fn.Wf lkEnvCertMod.fns := by
  have hObjWf : AllFns Fn.Wf lkEnvLeanObj_fns := by
    simp only [AllFns, lkEnvLeanObj_fns]
    exact ⟨lk_box_wf, lk_unbox_wf, lk_is_scalar_wf, lk_obj_tag_wf, lk_alloc_ctor_wf,
      lk_ctor_get_wf, lk_ctor_set_wf, lk_ctor_get_uint8_wf, lk_ctor_set_uint8_wf,
      lk_ctor_get_uint32_wf, lk_ctor_set_uint32_wf, lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf,
      lk_expr_data_wf, trivial⟩
  have hDeclWf : AllFns Fn.Wf lkEnvDeclCert_fns := by
    simp only [AllFns, lkEnvDeclCert_fns]
    exact ⟨lk_rh_opaque_wf, lk_rh_abbrev_wf, lk_rh_mk_regular_wf, lk_rh_get_height_wf,
      lk_rh_is_opaque_wf, lk_rh_is_abbrev_wf, lk_rh_is_regular_wf, lk_rh_compare_wf, lk_rh_lt_wf,
      lk_cval_name_wf, lk_cval_lparams_wf, lk_cval_type_wf,
      lk_defn_val_value_wf, lk_defn_val_hints_wf, lk_defn_val_safety_wf,
      lk_thm_val_value_wf, lk_opaque_val_value_wf,
      lk_ax_val_is_unsafe_wf, lk_quot_val_kind_wf,
      lk_ctor_val_nparams_wf, lk_ctor_val_nfields_wf,
      lk_cinfo_kind_wf, lk_cinfo_val_wf, lk_cinfo_to_cval_wf,
      lk_cinfo_name_wf, lk_cinfo_lparams_wf, lk_cinfo_type_wf,
      lk_list_length_wf, lk_cinfo_num_lparams_wf,
      lk_cinfo_has_value_wf, lk_cinfo_value_or_null_wf, lk_cinfo_hints_wf, lk_cinfo_is_partial_wf,
      lk_cinfo_is_defn_wf, lk_cinfo_is_ctor_wf, lk_cinfo_is_thm_wf,
      lk_decl_quot_wf, lk_decl_is_unsafe_induct_wf,
      lk_env_init_wf, lk_env_len_wf, lk_env_mark_quot_init_wf, lk_env_is_quot_init_wf,
      lk_env_trust_level_wf, trivial⟩
  have hWhnfWf : AllFns Fn.Wf lkEnvWhnfCert_fns := by
    simp only [AllFns, lkEnvWhnfCert_fns]
    exact ⟨lk_hash_u64_wf, lk_pset_init_wf, lk_expr_is_ground_wf, lk_is_prop_sort_wf,
      lk_cinfo_can_unfold_wf, lk_whnf_cache_init_wf, lk_whnf_cache_lookup_wf,
      lk_whnf_ctx_init_wf, lk_whnf_ctx_set_fuel_wf, lk_whnf_ctx_last_err_wf, trivial⟩
  exact allFns_append
    (allFns_append (allFns_append c0MultiHeapMod_allFns_wf hObjWf) hDeclWf) hWhnfWf

theorem lkEnvCertMod_tableImpl :
    TableImpl lkEnvCertEnv lkEnvCertMod.fns lkEnvCertSpecs :=
  lkEnvCert lkEnvCertEnv (Env.Sat.nil lkEnvCertEnv) lkEnvCertEnv_sat

/-- Closed whole-module soundness proof for `lkEnvCertMod` (`102` acyclic fns). -/
theorem lkEnvCertMod_moduleOk : ModuleOk lkEnvCertEnv lkEnvCertMod :=
  ModuleOk.ofCanonicalTrie lkEnvCertMod_checkAcyclicTrie lkEnvCertMod_allFns_wf
    (by have h := congrArg (List.map Prod.fst) lkEnvCertSpecs_sigs
        simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h)
    (fun Γ hOwn => lkEnvCert Γ (Env.Sat.nil Γ) hOwn)

theorem lkEnvCertMod_fn_sound {fn : Fn} (hfn : fn ∈ lkEnvCertMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : lkEnvCertEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp lkEnvCertEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie lkEnvCertMod_checkAcyclicTrie)
    lkEnvCertMod_tableImpl fn hfn xs m Q X hspec

end

/-! ## 2. Closed Public API Soundness Corollaries under `lkEnvCertEnv` -/

private theorem env_sat_all :
    lkEnvCertEnv.Sat multiHeapSpecs ∧
    lkEnvCertEnv.Sat lkEnvLeanObjSpecs ∧
    lkEnvCertEnv.Sat lkEnvDeclCertSpecs ∧
    lkEnvCertEnv.Sat lkEnvWhnfCertSpecs := by
  obtain ⟨h0, hWhnf⟩ := sat_append_split lkEnvCertEnv_sat
  obtain ⟨h1, hDecl⟩ := sat_append_split h0
  obtain ⟨hMh, hObj⟩ := sat_append_split h1
  exact ⟨hMh, hObj, hDecl, hWhnf⟩

private theorem has_obj {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvLeanObjSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.1 h

private theorem has_decl {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclCertSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.1 h

private theorem has_whnf {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (h : ⟨nm, as, bs, S, false⟩ ∈ lkEnvWhnfCertSpecs) : lkEnvCertEnv.Has nm S :=
  has_of_sat_mem env_sat_all.2.2.2 h

public section

theorem lk_rh_mk_regular_sound :
    ∀ xs m Q X, lkRhMkRegularSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rh_mk_regular.body xs m Q X :=
  lk_rh_mk_regular_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rh_compare_sound :
    ∀ xs m Q X, lkRhCompareSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rh_compare.body xs m Q X :=
  lk_rh_compare_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_rh_lt_sound :
    ∀ xs m Q X, lkRhLtSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_rh_lt.body xs m Q X :=
  lk_rh_lt_wp lkEnvCertEnv
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_cinfo_has_value_sound :
    ∀ xs m Q X, lkCinfoHasValueSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_has_value.body xs m Q X :=
  lk_cinfo_has_value_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_cinfo_hints_sound :
    ∀ xs m Q X, lkCinfoHintsSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_hints.body xs m Q X :=
  lk_cinfo_hints_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_cinfo_is_partial_sound :
    ∀ xs m Q X, lkCinfoIsPartialSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_is_partial.body xs m Q X :=
  lk_cinfo_is_partial_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_cinfo_can_unfold_sound :
    ∀ xs m Q X, lkCinfoCanUnfoldSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_cinfo_can_unfold.body xs m Q X :=
  lk_cinfo_can_unfold_wp lkEnvCertEnv
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_decl (by dsimp only [lkEnvDeclCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_expr_is_ground_sound :
    ∀ xs m Q X, lkExprIsGroundSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_expr_is_ground.body xs m Q X :=
  lk_expr_is_ground_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_is_prop_sort_sound :
    ∀ xs m Q X, lkIsPropSortSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_is_prop_sort.body xs m Q X :=
  lk_is_prop_sort_wp lkEnvCertEnv
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_obj (by dsimp only [lkEnvLeanObjSpecs]
                 repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_env_init_sound :
    ∀ xs m Q X, lkEnvInitSpec xs m Q X → Func.wp lkEnvCertEnv lk_env_init.body xs m Q X :=
  lk_env_init_wp lkEnvCertEnv

theorem lk_env_mark_quot_init_sound :
    ∀ xs m Q X, lkEnvMarkQuotInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_mark_quot_init.body xs m Q X :=
  lk_env_mark_quot_init_wp lkEnvCertEnv

theorem lk_env_is_quot_init_sound :
    ∀ xs m Q X, lkEnvIsQuotInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_is_quot_init.body xs m Q X :=
  lk_env_is_quot_init_wp lkEnvCertEnv

theorem lk_env_trust_level_sound :
    ∀ xs m Q X, lkEnvTrustLevelSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_env_trust_level.body xs m Q X :=
  lk_env_trust_level_wp lkEnvCertEnv

theorem lk_whnf_ctx_init_sound :
    ∀ xs m Q X, lkWhnfCtxInitSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_whnf_ctx_init.body xs m Q X :=
  lk_whnf_ctx_init_wp lkEnvCertEnv
    (has_whnf (by dsimp only [lkEnvWhnfCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_whnf (by dsimp only [lkEnvWhnfCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_whnf_cache_lookup_sound :
    ∀ xs m Q X, lkWhnfCacheLookupSpec xs m Q X →
      Func.wp lkEnvCertEnv lk_whnf_cache_lookup.body xs m Q X :=
  lk_whnf_cache_lookup_wp lkEnvCertEnv
    (has_whnf (by dsimp only [lkEnvWhnfCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_whnf (by dsimp only [lkEnvWhnfCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

theorem lk_whnf_cache_lookup_twoZone_cert
    {rt c key es cap len : BitVec 64} {env : LkEnv}
    {H_in H_out : LkHeapMap} {P : LkPersistMap}
    {slots : List LkWhnfEntryVal} {e : LkExpr} {hdr : LeanObjHdr} {d : BitVec 64}
    {R : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_out P slots)
    (hreal : e.Realizes H_in P key)
    (hobj : lkExprObjDataAt key hdr d m)
    (hcap_eq : cap.toNat = slots.length) (hlen_lt : slots.length < 2 ^ 64)
    (hm : (lkWhnfCacheMem c es cap len ⋆ lkWhnfEntriesMem es slots ⋆ R) m) :
    Func.wp lkEnvCertEnv lk_whnf_cache_lookup.body (c, key, ()) m
      (fun (r, ()) m' => m' = m ∧
        (r ≠ 0#64 → lkExprIsGround e = true ∧
          ∃ e' : LkExpr, e'.Realizes H_out P r ∧ LkWhnfRel env e e'))
      (fun _ _ _ _ => False) :=
  lk_whnf_cache_lookup_twoZone_sound lkEnvCertEnv
    (has_whnf (by dsimp only [lkEnvWhnfCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (has_whnf (by dsimp only [lkEnvWhnfCertSpecs]
                  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    htz hinv hreal hobj hcap_eq hlen_lt hm

/-! ## 3. Concrete `Mem 64` Non-Vacuity Witnesses (`XPost := False`, `<= std3`) -/

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
On a concrete `96`-byte `Mem 64` containing two `regular` `ReducibilityHints` (`height = 7` and
`height = 3`), a `DefinitionVal` (`safety = partial (2)`, `hints = pH7`), and a `defnInfo`
`ConstantInfo` (`tag = 1`), verifies:
1. `lk_rh_compare(pH7, pH3) = 0#32` (`LT`: higher height unfolds first!) & `lk_rh_lt = 1#32`,
2. `lk_cinfo_hints(pCI) = pH7`,
3. `lk_cinfo_is_partial(pCI) = 1#32`,
4. `lk_cinfo_has_value(pCI, 0#32) = 1#32`. -/
theorem nv_lk_decl_cinfo_hints :
    let pH7 : BitVec 64 := 0x2000#64
    let pH3 : BitVec 64 := 0x2010#64
    let pDV : BitVec 64 := 0x2020#64
    let pCI : BitVec 64 := 0x2050#64
    let hdrRH : LeanObjHdr := lkMkCtorHdr 2 0 4
    let hdrDV : LeanObjHdr := lkMkCtorHdr 0 4 1
    let hdrCI : LeanObjHdr := lkMkCtorHdr 1 1 0
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdrRH.toWord.toInt ++ Int.toBytes 4 (7#32 : BitVec 32).toInt ++
       List.replicate 4 (0 : UInt8) ++
       Int.toBytes 8 hdrRH.toWord.toInt ++ Int.toBytes 4 (3#32 : BitVec 32).toInt ++
       List.replicate 4 (0 : UInt8) ++
       Int.toBytes 8 hdrDV.toWord.toInt ++ List.replicate 16 (0 : UInt8) ++
       Int.toBytes 8 pH7.toInt ++ List.replicate 8 (0 : UInt8) ++
       Int.toBytes 1 (2#8 : BitVec 8).toInt ++ List.replicate 7 (0 : UInt8) ++
       Int.toBytes 8 hdrCI.toWord.toInt ++ Int.toBytes 8 pDV.toInt).At pH7
    Func.wp lkEnvCertEnv lk_rh_compare.body (pH7, pH3, ()) m0
      (fun (ord, ()) m1 =>
        ord = 0#32 ∧
        Func.wp lkEnvCertEnv lk_rh_lt.body (pH7, pH3, ()) m1
          (fun (lt, ()) m2 =>
            lt = 1#32 ∧
            Func.wp lkEnvCertEnv lk_cinfo_hints.body (pCI, ()) m2
              (fun (hp, ()) m3 =>
                hp = pH7 ∧
                Func.wp lkEnvCertEnv lk_cinfo_is_partial.body (pCI, ()) m3
                  (fun (isp, ()) m4 =>
                    isp = 1#32 ∧
                    Func.wp lkEnvCertEnv lk_cinfo_has_value.body (pCI, 0#32, ()) m4
                      (fun (hv, ()) _ => hv = 1#32)
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pH7 : BitVec 64 := 0x2000#64
  let pH3 : BitVec 64 := 0x2010#64
  let pDV : BitVec 64 := 0x2020#64
  let pCI : BitVec 64 := 0x2050#64
  let hdrRH : LeanObjHdr := lkMkCtorHdr 2 0 4
  let hdrDV : LeanObjHdr := lkMkCtorHdr 0 4 1
  let hdrCI : LeanObjHdr := lkMkCtorHdr 1 1 0
  let b1 := Int.toBytes 8 hdrRH.toWord.toInt
  let b2 := Int.toBytes 4 (7#32 : BitVec 32).toInt
  let g1 := List.replicate 4 (0 : UInt8)
  let b3 := Int.toBytes 8 hdrRH.toWord.toInt
  let b4 := Int.toBytes 4 (3#32 : BitVec 32).toInt
  let g2 := List.replicate 4 (0 : UInt8)
  let b5 := Int.toBytes 8 hdrDV.toWord.toInt
  let g3 := List.replicate 16 (0 : UInt8)
  let b6 := Int.toBytes 8 pH7.toInt
  let g4 := List.replicate 8 (0 : UInt8)
  let b7 := Int.toBytes 1 (2#8 : BitVec 8).toInt
  let g5 := List.replicate 7 (0 : UInt8)
  let b8 := Int.toBytes 8 hdrCI.toWord.toInt
  let b9 := Int.toBytes 8 pDV.toInt
  let m0 : Mem 64 :=
    (b1 ++ b2 ++ g1 ++ b3 ++ b4 ++ g2 ++ b5 ++ g3 ++ b6 ++ g4 ++ b7 ++ g5 ++ b8 ++ b9).At pH7
  have hm0 :
      (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
       LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
       cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
       LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆
       (Eq (g1.At (pH7 + 12#64)) ⋆ Eq (g2.At (pH3 + 12#64)) ⋆
        Eq (b5.At pDV) ⋆ Eq (g3.At (pDV + 8#64)) ⋆
        Eq (g4.At (pDV + 32#64)) ⋆ Eq (g5.At (pDV + 41#64)))) m0 := by
    have l1 : b1.length = 8 := Int.toBytes_length 8 _
    have l2 : b2.length = 4 := Int.toBytes_length 4 _
    have lg1 : g1.length = 4 := List.length_replicate
    have l3 : b3.length = 8 := Int.toBytes_length 8 _
    have l4 : b4.length = 4 := Int.toBytes_length 4 _
    have lg2 : g2.length = 4 := List.length_replicate
    have l5 : b5.length = 8 := Int.toBytes_length 8 _
    have lg3 : g3.length = 16 := List.length_replicate
    have l6 : b6.length = 8 := Int.toBytes_length 8 _
    have lg4 : g4.length = 8 := List.length_replicate
    have l7 : b7.length = 1 := Int.toBytes_length 1 _
    have lg5 : g5.length = 7 := List.length_replicate
    have l8 : b8.length = 8 := Int.toBytes_length 8 _
    have l9 : b9.length = 8 := Int.toBytes_length 8 _
    have h0 : Eq ((b1 ++ (b2 ++ (g1 ++ (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))))))).At pH7) m0 := by
      simp only [m0, List.append_assoc]
    have hlen1 : (b1 ++ (b2 ++ (g1 ++ (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l1, l2, lg1, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]
      omega
    have hl2 : b2.length + (g1 ++ (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l2, lg1, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]
      omega
    have hl3 : g1.length + (b3 ++ (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg1, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl4 : b3.length + (b4 ++ (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l3, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl5 : b4.length + (g2 ++ (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l4, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl6 : g2.length + (b5 ++ (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg2, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl7 : b5.length + (g3 ++
        (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l5, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl8 : g3.length + (b6 ++ (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9))))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg3, l6, lg4, l7, lg5, l8, l9]; omega
    have hl9 : b6.length + (g4 ++ (b7 ++ (g5 ++ (b8 ++ b9)))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l6, lg4, l7, lg5, l8, l9]; omega
    have hl10 : g4.length + (b7 ++ (g5 ++ (b8 ++ b9))).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg4, l7, lg5, l8, l9]; omega
    have hl11 : b7.length + (g5 ++ (b8 ++ b9)).length ≤ 2 ^ 64 := by
      simp only [List.length_append, l7, lg5, l8, l9]; omega
    have hl12 : g5.length + (b8 ++ b9).length ≤ 2 ^ 64 := by
      simp only [List.length_append, lg5, l8, l9]; omega
    have hl13 : b8.length + b9.length ≤ 2 ^ 64 := by simp only [l8, l9]; omega
    rw [eq_append_At pH7 b1 _ (by simpa [List.length_append] using hlen1), l1] at h0
    rw [eq_append_At (pH7 + 8#64) b2 _ hl2, l2,
      show pH7 + 8#64 + 4#64 = pH7 + 12#64 from rfl] at h0
    rw [eq_append_At (pH7 + 12#64) g1 _ hl3, lg1,
      show pH7 + 12#64 + 4#64 = pH3 from rfl] at h0
    rw [eq_append_At pH3 b3 _ hl4, l3] at h0
    rw [eq_append_At (pH3 + 8#64) b4 _ hl5, l4,
      show pH3 + 8#64 + 4#64 = pH3 + 12#64 from rfl] at h0
    rw [eq_append_At (pH3 + 12#64) g2 _ hl6, lg2,
      show pH3 + 12#64 + 4#64 = pDV from rfl] at h0
    rw [eq_append_At pDV b5 _ hl7, l5] at h0
    rw [eq_append_At (pDV + 8#64) g3 _ hl8, lg3,
      show pDV + 8#64 + 16#64 = pDV + 24#64 from rfl] at h0
    rw [eq_append_At (pDV + 24#64) b6 _ hl9, l6,
      show pDV + 24#64 + 8#64 = pDV + 32#64 from rfl] at h0
    rw [eq_append_At (pDV + 32#64) g4 _ hl10, lg4,
      show pDV + 32#64 + 8#64 = pDV + 40#64 from rfl] at h0
    rw [eq_append_At (pDV + 40#64) b7 _ hl11, l7,
      show pDV + 40#64 + 1#64 = pDV + 41#64 from rfl] at h0
    rw [eq_append_At (pDV + 41#64) g5 _ hl12, lg5,
      show pDV + 41#64 + 7#64 = pCI from rfl] at h0
    rw [eq_append_At pCI b8 _ hl13, l8] at h0
    have h1 : (LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆
        (cell (t := i32) (pH7 + 8#64) 7#32 ⋆
         (Eq (g1.At (pH7 + 12#64)) ⋆
          (LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆
           (cell (t := i32) (pH3 + 8#64) 3#32 ⋆
            (Eq (g2.At (pH3 + 12#64)) ⋆
             (Eq (b5.At pDV) ⋆
              (Eq (g3.At (pDV + 8#64)) ⋆
               (cell64 (pDV + 24#64) pH7 ⋆
                (Eq (g4.At (pDV + 32#64)) ⋆
                 (cell (t := i8) (pDV + 40#64) 2#8 ⋆
                  (Eq (g5.At (pDV + 41#64)) ⋆
                   (LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV))))))))))))) m0 :=
      h0
    sep_ac h1
  let FRest := Eq (g1.At (pH7 + 12#64)) ⋆ Eq (g2.At (pH3 + 12#64)) ⋆ Eq (b5.At pDV) ⋆
    Eq (g3.At (pDV + 8#64)) ⋆ Eq (g4.At (pDV + 32#64)) ⋆ Eq (g5.At (pDV + 41#64))
  have hrH7 : lkRhValAt pH7 (.regularHint 7#32) m0 :=
    ⟨by decide, hdrRH, LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
      cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
      LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆ FRest,
      by decide, by dsimp only [FRest]; sep_ac hm0⟩
  have hrH3 : lkRhValAt pH3 (.regularHint 3#32) m0 :=
    ⟨by decide, hdrRH, LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
      cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
      LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ cell64 (pCI + 8#64) pDV ⋆ FRest,
      by decide, by dsimp only [FRest]; sep_ac hm0⟩
  let FNoCIHdr := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆ cell64 (pCI + 8#64) pDV ⋆ FRest
  let FNoCIVal := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell64 (pDV + 24#64) pH7 ⋆ cell (t := i8) (pDV + 40#64) 2#8 ⋆
    LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆ FRest
  let FNoDVH := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell (t := i8) (pDV + 40#64) 2#8 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
    cell64 (pCI + 8#64) pDV ⋆ FRest
  let FNoDVS := LeanObjHdr.bytesRep.atPtr pH7 hdrRH ⋆ cell (t := i32) (pH7 + 8#64) 7#32 ⋆
    LeanObjHdr.bytesRep.atPtr pH3 hdrRH ⋆ cell (t := i32) (pH3 + 8#64) 3#32 ⋆
    cell64 (pDV + 24#64) pH7 ⋆ LeanObjHdr.bytesRep.atPtr pCI hdrCI ⋆
    cell64 (pCI + 8#64) pDV ⋆ FRest
  apply lk_rh_compare_sound
  refine ⟨.regularHint 7#32, .regularHint 3#32, hrH7, hrH3, by decide, ?_⟩
  apply lk_rh_lt_sound
  refine ⟨.regularHint 7#32, .regularHint 3#32, hrH7, hrH3, by decide, ?_⟩
  apply lk_cinfo_hints_sound
  refine ⟨by decide, hdrCI, FNoCIHdr, by dsimp only [FNoCIHdr, FRest]; sep_ac hm0, ?_⟩
  rw [ite_eq_left (by decide : hdrCI.tag = 1#8)]
  refine ⟨pDV, pH7, FNoCIVal, FNoDVH,
    by dsimp only [FNoCIVal, FRest]; sep_ac hm0,
    by dsimp only [FNoDVH, FRest]; sep_ac hm0, rfl, ?_⟩
  apply lk_cinfo_is_partial_sound
  refine ⟨by decide, hdrCI, FNoCIHdr, by dsimp only [FNoCIHdr, FRest]; sep_ac hm0, ?_⟩
  rw [ite_eq_left (by decide : hdrCI.tag = 1#8)]
  refine ⟨pDV, 2#8, FNoCIVal, FNoDVS,
    by dsimp only [FNoCIVal, FRest]; sep_ac hm0,
    by dsimp only [FNoDVS, FRest]; sep_ac hm0, by decide, ?_⟩
  apply lk_cinfo_has_value_sound
  dsimp only [lkCinfoHasValueSpec, lkObjTagSpec]
  rw [ite_eq_right (by decide : isTaggedScalar pCI ≠ true)]
  exact ⟨hdrCI, FNoCIHdr, by dsimp only [FNoCIHdr, FRest]; sep_ac hm0, by decide⟩

/-- Non-vacuity witness (`XPost := False`, `<= std3`):
On a concrete contiguous `184`-byte `Mem 64` containing a ground `Sort 0` (`Prop`) `Expr`, a
`64`-byte `LkEnv`, and a `96`-byte `LkWhnfCtx`, verifies:
1. `lk_expr_is_ground(pSort) = 1#32` (`NON_GROUND_MASK == 0`) & `lk_is_prop_sort(pSort) = 1#32`,
2. `lk_env_init(pEnv, 2#32)` → `lk_env_mark_quot_init(pEnv)` → `lk_env_is_quot_init = 1#32` &
   `lk_env_trust_level = 2#32`,
3. `lk_whnf_ctx_init(pCtx, pEnv, 1000#64)` → `lk_whnf_cache_lookup(pCtx + 8, pSort) = 0#64`. -/
theorem nv_lk_env_and_whnf_cache :
    let pS : BitVec 64 := 0x3000#64
    let pEnv : BitVec 64 := 0x3018#64
    let pCtx : BitVec 64 := 0x3058#64
    let hdrS : LeanObjHdr := lkMkCtorHdr 3 1 8
    let edS : BitVec 64 := (LkExpr.sort .zero).data
    let m0 : Mem 64 :=
      (Int.toBytes 8 hdrS.toWord.toInt ++
       Int.toBytes 8 (1#64 : BitVec 64).toInt ++
       Int.toBytes 8 edS.toInt ++
       List.replicate 40 (0 : UInt8) ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       Int.toBytes 8 (0#64 : BitVec 64).toInt ++
       List.replicate 96 (0 : UInt8)).At pS
    Func.wp lkEnvCertEnv lk_expr_is_ground.body (pS, ()) m0
      (fun (gnd, ()) m1 =>
        gnd = 1#32 ∧
        Func.wp lkEnvCertEnv lk_is_prop_sort.body (pS, ()) m1
          (fun (ip, ()) m2 =>
            ip = 1#32 ∧
            Func.wp lkEnvCertEnv lk_env_init.body (pEnv, 2#32, ()) m2
              (fun () m3 =>
                Func.wp lkEnvCertEnv lk_env_mark_quot_init.body (pEnv, ()) m3
                  (fun () m4 =>
                    Func.wp lkEnvCertEnv lk_env_is_quot_init.body (pEnv, ()) m4
                      (fun (qi, ()) m5 =>
                        qi = 1#32 ∧
                        Func.wp lkEnvCertEnv lk_env_trust_level.body (pEnv, ()) m5
                          (fun (tl, ()) m6 =>
                            tl = 2#32 ∧
                            Func.wp lkEnvCertEnv lk_whnf_ctx_init.body (pCtx, pEnv, 1000#64, ()) m6
                              (fun () m7 =>
                                Func.wp lkEnvCertEnv lk_whnf_cache_lookup.body
                                  (pCtx + 8#64, pS, ()) m7
                                  (fun (hit, ()) _ => hit = 0#64)
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pS : BitVec 64 := 0x3000#64
  let pEnv : BitVec 64 := 0x3018#64
  let pCtx : BitVec 64 := 0x3058#64
  let hdrS : LeanObjHdr := lkMkCtorHdr 3 1 8
  let edS : BitVec 64 := (LkExpr.sort .zero).data
  let bH := Int.toBytes 8 hdrS.toWord.toInt
  let bU := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let bD := Int.toBytes 8 edS.toInt
  let bE := List.replicate 40 (0 : UInt8)
  let bV := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bUp := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bGen := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bC := List.replicate 96 (0 : UInt8)
  let m0 : Mem 64 := (bH ++ bU ++ bD ++ bE ++ bV ++ bUp ++ bGen ++ bC).At pS
  have hm0 :
      (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64) 1#64 ⋆
       cell64 (pS + 16#64) edS ⋆ region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
       cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64 ⋆
       region pCtx 96) m0 := by
    have lH : bH.length = 8 := Int.toBytes_length 8 _
    have lU : bU.length = 8 := Int.toBytes_length 8 _
    have lD : bD.length = 8 := Int.toBytes_length 8 _
    have lE : bE.length = 40 := List.length_replicate
    have lV : bV.length = 8 := Int.toBytes_length 8 _
    have lUp : bUp.length = 8 := Int.toBytes_length 8 _
    have lGen : bGen.length = 8 := Int.toBytes_length 8 _
    have lC : bC.length = 96 := List.length_replicate
    have h0 : Eq ((bH ++ (bU ++ (bD ++ (bE ++ (bV ++ (bUp ++ (bGen ++ bC))))))).At pS) m0 := by
      simp only [m0, List.append_assoc]
    rw [eq_append_At pS bH _
        (by simp only [List.length_append, lH, lU, lD, lE, lV, lUp, lGen, lC]; omega),
      lH] at h0
    rw [eq_append_At (pS + 8#64) bU _
        (by simp only [List.length_append, lU, lD, lE, lV, lUp, lGen, lC]; omega),
      lU, show pS + 8#64 + 8#64 = pS + 16#64 from rfl] at h0
    rw [eq_append_At (pS + 16#64) bD _
        (by simp only [List.length_append, lD, lE, lV, lUp, lGen, lC]; omega),
      lD, show pS + 16#64 + 8#64 = pEnv from rfl] at h0
    rw [eq_append_At pEnv bE _
        (by simp only [List.length_append, lE, lV, lUp, lGen, lC]; omega), lE] at h0
    rw [eq_append_At (pEnv + 40#64) bV _
        (by simp only [List.length_append, lV, lUp, lGen, lC]; omega), lV,
      show pEnv + 40#64 + 8#64 = pEnv + 48#64 from rfl] at h0
    rw [eq_append_At (pEnv + 48#64) bUp _
        (by simp only [List.length_append, lUp, lGen, lC]; omega), lUp,
      show pEnv + 48#64 + 8#64 = pEnv + 56#64 from rfl] at h0
    rw [eq_append_At (pEnv + 56#64) bGen _ (by simp only [lGen, lC]; omega), lGen,
      show pEnv + 56#64 + 8#64 = pCtx from rfl] at h0
    have h1 : (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ (cell64 (pS + 8#64) 1#64 ⋆
        (cell64 (pS + 16#64) edS ⋆ (Eq (bE.At pEnv) ⋆
        (cell64 (pEnv + 40#64) 0#64 ⋆ (cell64 (pEnv + 48#64) 0#64 ⋆
        (cell64 (pEnv + 56#64) 0#64 ⋆ Eq (bC.At pCtx)))))))) m0 := h0
    have h2 := sep_mono (P' := region pEnv 40) (fun _ hx => ⟨bE, lE, hx.symm⟩)
      (sep_cast h1 (by ac_rfl) : (Eq (bE.At pEnv) ⋆ (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆
        cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
        cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64 ⋆ Eq (bC.At pCtx))) m0)
    have h3 := sep_mono (P' := region pCtx 96) (fun _ hx => ⟨bC, lC, hx.symm⟩)
      (sep_cast h2 (by ac_rfl) : (Eq (bC.At pCtx) ⋆ (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆
        cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆ region pEnv 40 ⋆
        cell64 (pEnv + 40#64) 0#64 ⋆ cell64 (pEnv + 48#64) 0#64 ⋆
        cell64 (pEnv + 56#64) 0#64)) m0)
    sep_ac h3
  let FSort := LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 8#64) 1#64 ⋆
    cell64 (pS + 16#64) edS
  let FEnvExt := cell64 (pEnv + 48#64) 0#64 ⋆ cell64 (pEnv + 56#64) 0#64
  apply lk_expr_is_ground_sound
  dsimp only [lkExprIsGroundSpec, lkExprDataSpec]
  refine ⟨hdrS, edS, cell64 (pS + 8#64) 1#64 ⋆ region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
    FEnvExt ⋆ region pCtx 96, ?_, ?_⟩
  · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆ _) m0
    dsimp only [FEnvExt]; sep_ac hm0
  · refine ⟨by decide, ?_⟩
    apply lk_is_prop_sort_sound
    dsimp only [lkIsPropSortSpec]
    rw [ite_eq_right (by decide : ¬ (pS = 0#64 ∨ isTaggedScalar pS = true))]
    refine ⟨hdrS, cell64 (pS + 8#64) 1#64 ⋆ cell64 (pS + 16#64) edS ⋆
      region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvExt ⋆ region pCtx 96,
      by dsimp only [FEnvExt]; sep_ac hm0, ?_⟩
    rw [ite_eq_left (by decide : hdrS.tag = 3#8)]
    refine ⟨1#64, LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆
      region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvExt ⋆ region pCtx 96, ?_, by decide, ?_⟩
    · change (cell64 (pS + 8#64) 1#64 ⋆
        (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆
         region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvExt ⋆ region pCtx 96)) m0
      dsimp only [FEnvExt]; sep_ac hm0
    apply lk_env_init_sound
    refine ⟨0#64, 0#64, 0#64, FSort ⋆ region pCtx 96, ?_, fun m3 hm3 => ?_⟩
    · change (region pEnv 40 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ cell64 (pEnv + 48#64) 0#64 ⋆
        cell64 (pEnv + 56#64) 0#64 ⋆ (FSort ⋆ region pCtx 96)) m0
      dsimp only [FSort]; sep_ac hm0
    unfold lkEnvStructMem at hm3
    let FSortExt := FEnvExt ⋆ FSort
    have hm3 : (cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
        cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) 0#32 ⋆
        cell (t := i32) (pEnv + 36#64) 2#32 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆
        (FSortExt ⋆ region pCtx 96)) m3 := by
      dsimp only [FSortExt, FEnvExt]; sep_ac hm3
    let FEnvRest := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
      cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 36#64) 2#32 ⋆ FSortExt ⋆
      region pCtx 96
    apply lk_env_mark_quot_init_sound
    refine ⟨0#32, 0#64, FEnvRest, ?_, fun m4 hm4 => ?_⟩
    · change (cell (t := i32) (pEnv + 32#64) 0#32 ⋆ cell64 (pEnv + 40#64) 0#64 ⋆ FEnvRest) m3
      dsimp only [FEnvRest]; sep_ac hm3
    change (cell (t := i32) (pEnv + 32#64) 1#32 ⋆ cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆
      FEnvRest) m4 at hm4
    apply lk_env_is_quot_init_sound
    refine ⟨1#32, cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvRest, ?_, by decide, ?_⟩
    · change (cell (t := i32) (pEnv + 32#64) 1#32 ⋆
        (cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvRest)) m4
      sep_ac hm4
    let FEnvNoTL := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
      cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) 1#32 ⋆
      cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FSortExt ⋆ region pCtx 96
    apply lk_env_trust_level_sound
    refine ⟨2#32, FEnvNoTL, ?_, rfl, ?_⟩
    · change (cell (t := i32) (pEnv + 36#64) 2#32 ⋆ FEnvNoTL) m4
      dsimp only [FEnvNoTL, FEnvRest] at hm4 ⊢; sep_ac hm4
    let FEnvAll := cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
      cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) 1#32 ⋆
      cell (t := i32) (pEnv + 36#64) 2#32 ⋆ cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FSortExt
    apply lk_whnf_ctx_init_sound
    refine ⟨FEnvAll, ?_, fun m7 hm7 => ?_⟩
    · change (region pCtx 96 ⋆ FEnvAll) m4
      dsimp only [FEnvAll, FEnvRest] at hm4 ⊢; sep_ac hm4
    unfold lkWhnfCtxMem at hm7
    change (cell64 pCtx pEnv ⋆ lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆
      lkPtrPairSetMem (pCtx + 32#64) 0#64 0#64 0#64 ⋆ cell64 (pCtx + 56#64) 1000#64 ⋆
      cell (t := i32) (pCtx + 64#64) 0#32 ⋆ cell (t := i32) (pCtx + 68#64) 1#32 ⋆
      cell (t := i32) (pCtx + 72#64) 1#32 ⋆ cell (t := i32) (pCtx + 76#64) 0xFFFFFFFF#32 ⋆
      cell64 (pCtx + 80#64) 0#64 ⋆ cell64 (pCtx + 88#64) 0#64 ⋆ FEnvAll) m7 at hm7
    let FCtxRest := cell64 pCtx pEnv ⋆ lkPtrPairSetMem (pCtx + 32#64) 0#64 0#64 0#64 ⋆
      cell64 (pCtx + 56#64) 1000#64 ⋆ cell (t := i32) (pCtx + 64#64) 0#32 ⋆
      cell (t := i32) (pCtx + 68#64) 1#32 ⋆ cell (t := i32) (pCtx + 72#64) 1#32 ⋆
      cell (t := i32) (pCtx + 76#64) 0xFFFFFFFF#32 ⋆ cell64 (pCtx + 80#64) 0#64 ⋆
      cell64 (pCtx + 88#64) 0#64
    apply lk_whnf_cache_lookup_sound
    dsimp only [lkWhnfCacheLookupSpec]
    rw [ite_eq_right (by decide : ¬ (pS = 0#64 ∨ isTaggedScalar pS = true))]
    refine ⟨hdrS, edS, ⟨cell64 (pS + 8#64) 1#64 ⋆
      cell64 pEnv 0#64 ⋆ cell64 (pEnv + 8#64) 0#64 ⋆ cell64 (pEnv + 16#64) 0#64 ⋆
      cell64 (pEnv + 24#64) 0#64 ⋆ cell (t := i32) (pEnv + 32#64) 1#32 ⋆
      cell (t := i32) (pEnv + 36#64) 2#32 ⋆ cell64 (pEnv + 40#64) (0#64 + 1#64) ⋆ FEnvExt ⋆
      lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆ FCtxRest, ?_⟩, ?_⟩
    · change (LeanObjHdr.bytesRep.atPtr pS hdrS ⋆ cell64 (pS + 16#64) edS ⋆ _) m7
      dsimp only [FCtxRest, FEnvAll, FSortExt, FEnvExt, FSort] at hm7 ⊢; sep_ac hm7
    · rw [ite_eq_right (by decide : lkDataIsGround edS ≠ false)]
      refine ⟨0#64, 0#64, 0#64, FEnvAll ⋆ FCtxRest, ?_⟩
      rw [ite_eq_left (Or.inl rfl)]
      refine ⟨?_, rfl⟩
      change (lkWhnfCacheMem (pCtx + 8#64) 0#64 0#64 0#64 ⋆ (FEnvAll ⋆ FCtxRest)) m7
      dsimp only [FCtxRest] at hm7 ⊢; sep_ac hm7

end

/-! ## 4. `<= std3` Axiom Hygiene Guards -/

#assert_std3 lkDeclMod_checkAcyclic
#assert_std3 lkEnvMod_checkAcyclic
#assert_std3 lkEnvFullMod_checkAcyclic
#assert_std3 lkReducibilityHints_realizes_det
#assert_std3 lkReducibilityHints_realizes_mono
#assert_std3 lkConstantVal_realizes_det
#assert_std3 lkConstantVal_realizes_mono
#assert_std3 lkConstInfo_realizes_det
#assert_std3 lkConstInfo_realizes_mono
#assert_std3 lkDecl_realizes_det
#assert_std3 lkDataIsGround_iff
#assert_std3 lkExpr_data_isGround_iff
#assert_std3 lkExpr_isGround_fixed_points
#assert_std3 lkWhnfRel_trans
#assert_std3 lkWhnfPure_sound
#assert_std3 lkDefEqRel_of_whnf
#assert_std3 lkWhnfProbeLookup_sound
#assert_std3 whnfCacheInv_empty
#assert_std3 whnfCacheInv_mono
#assert_std3 whnfCacheInv_set_ground
#assert_std3 lkEnvTableInv_empty
#assert_std3 lkEnvTableInv_mono
#assert_std3 lkEnvTableInv_find_sound
#assert_std3 lkEnvLeanObjSegCert
#assert_std3 lkEnvDeclSegCert
#assert_std3 lkEnvWhnfSegCert
#assert_std3 lkEnvCert
#assert_std3 lkEnvCertMod_checkAcyclicTrie
#assert_std3 lkEnvCertMod_allFns_wf
#assert_std3 lkEnvCertMod_moduleOk
#assert_std3 lk_rh_mk_regular_sound
#assert_std3 lk_rh_compare_sound
#assert_std3 lk_rh_lt_sound
#assert_std3 lk_cinfo_has_value_sound
#assert_std3 lk_cinfo_hints_sound
#assert_std3 lk_cinfo_is_partial_sound
#assert_std3 lk_cinfo_can_unfold_sound
#assert_std3 lk_expr_is_ground_sound
#assert_std3 lk_is_prop_sort_sound
#assert_std3 lk_env_init_sound
#assert_std3 lk_whnf_ctx_init_sound
#assert_std3 lk_whnf_cache_lookup_sound
#assert_std3 lk_whnf_cache_lookup_twoZone_cert
#assert_std3 nv_lk_decl_cinfo_hints
#assert_std3 nv_lk_env_and_whnf_cache

end LeanQbe.T.Examples.LeanKernel.Env.Cert
