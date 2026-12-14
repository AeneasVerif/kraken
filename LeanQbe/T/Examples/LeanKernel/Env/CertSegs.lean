/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
import LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters

/-!
# Segment Certificates for `Env/` Full Coverage (`Env/CertSegs.lean`)

Zero-`sorry`, `0`-`Accel/`-import, `XPost := False`, `<= std3` segment certificates imported by
`Env/Cert.lean`:
- `lkEnvRuntimeSegCert` (`34` Runtime/Core prerequisites over `multiHeapSpecs`),
- `lkEnvDeclFullSegCert` (`119/119 = 100%` of `Env/Decl.lean`),
- `lkEnvUpstreamSegCert` (`15/15 = 100%` of read-only `Env/UpstreamEnv.lean`),
- `lkEnvTableFullSegCert` (`22/22 = 100%` of `Env/Environment.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.CertSegs

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstream
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut

private theorem has_of_sat_mem {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    (nm : Sym) {as bs : List Ty} (S : Spec as bs)
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec" tbl:ident : tactic =>
  `(tactic|
    dsimp only [$tbl:ident] <;>
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, allFns_of_forall fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

public section

/-! ## 1. Runtime & Core Prerequisites (`34` fns) -/

@[expose] def lkEnvRuntime_fns : List Fn :=
  [ lk_box, lk_unbox, lk_is_scalar, lk_obj_tag, lk_ctor_num_objs, lk_array_size
  , lk_inc_n, lk_inc, lk_del_push, lk_dec_child, lk_drop_children, lk_dec
  , lk_alloc_ctor, lk_alloc_string
  , lk_ctor_get, lk_ctor_set
  , lk_ctor_get_uint8, lk_ctor_set_uint8
  , lk_ctor_get_uint32, lk_ctor_set_uint32
  , lk_ctor_get_uint64, lk_ctor_set_uint64
  , lk_expr_data, lk_string_size, lk_string_byte_at
  , lk_nat_to_u64_sat, lk_nat_beq
  , lk_mix_hash, lk_hash_str_bytes, lk_string_hash, lk_string_eq
  , lk_name_hash, lk_name_mk_str, lk_name_eq ]

@[expose] def lkEnvRuntimeSpecs : List SpecEntry :=
  [ ⟨"lk_box", [i64], [i64], lkBoxSpec, false⟩
  , ⟨"lk_unbox", [i64], [i64], lkUnboxSpec, false⟩
  , ⟨"lk_is_scalar", [i64], [i32], lkIsScalarSpec, false⟩
  , ⟨"lk_obj_tag", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_ctor_num_objs", [i64], [i32], lkCtorNumObjsSpec, false⟩
  , ⟨"lk_array_size", [i64], [i64], lkArraySizeSpec, false⟩
  , ⟨"lk_inc_n", [i64, i64], [], lkIncNSpec, false⟩
  , ⟨"lk_inc", [i64], [], lkIncSpec, false⟩
  , ⟨"lk_del_push", [i64, i64], [i64], lkDelPushSpec, false⟩
  , ⟨"lk_dec_child", [i64, i64], [i64], lkDecChildFullSpec, false⟩
  , ⟨"lk_drop_children", [i64, i64], [i64], lkDropChildrenFullSpec, false⟩
  , ⟨"lk_dec", [i64, i64], [i32], lkDecCoreSpec, false⟩
  , ⟨"lk_alloc_ctor", [i64, i32, i32, i32], [i64], lkAllocCtorRegionSpec, false⟩
  , ⟨"lk_alloc_string", [i64, i64, i64, i64], [i64], lkAllocStringRegionSpec, false⟩
  , ⟨"lk_ctor_get", [i64, i32], [i64], lkCtorGetSpec, false⟩
  , ⟨"lk_ctor_set", [i64, i32, i64], [], lkCtorSetSpec, false⟩
  , ⟨"lk_ctor_get_uint8", [i64, i32], [i32], lkCtorGetU8Spec, false⟩
  , ⟨"lk_ctor_set_uint8", [i64, i32, i32], [], lkCtorSetU8Spec, false⟩
  , ⟨"lk_ctor_get_uint32", [i64, i32], [i32], lkCtorGetU32Spec, false⟩
  , ⟨"lk_ctor_set_uint32", [i64, i32, i32], [], lkCtorSetU32Spec, false⟩
  , ⟨"lk_ctor_get_uint64", [i64, i32], [i64], lkCtorGetU64Spec, false⟩
  , ⟨"lk_ctor_set_uint64", [i64, i32, i64], [], lkCtorSetU64Spec, false⟩
  , ⟨"lk_expr_data", [i64], [i64], lkExprDataSpec, false⟩
  , ⟨"lk_string_size", [i64], [i64], lkStringSizeSpec, false⟩
  , ⟨"lk_string_byte_at", [i64, i64], [i32], lkStringByteAtSpec, false⟩
  , ⟨"lk_nat_to_u64_sat", [i64], [i64], lkNatToU64SatSpec, false⟩
  , ⟨"lk_nat_beq", [i64, i64, i64], [i64], lkNatBeqRoSpec, false⟩
  , ⟨"lk_mix_hash", [i64, i64], [i64], lkMixHashSpec, false⟩
  , ⟨"lk_hash_str_bytes", [i64, i64, i64], [i64], lkHashStrBytesSpec, false⟩
  , ⟨"lk_string_hash", [i64], [i64], lkStringHashSpec, false⟩
  , ⟨"lk_string_eq", [i64, i64], [i32], lkStringEqSpec, false⟩
  , ⟨"lk_name_hash", [i64], [i64], lkNameHashSpec, false⟩
  , ⟨"lk_name_mk_str", [i64, i64, i64], [i64], lkNameMkStrSpec, false⟩
  , ⟨"lk_name_eq", [i64, i64, i64], [i32], lkNameEqSpec, false⟩ ]

theorem lkEnvRuntime_allFns_wf : AllFns Fn.Wf lkEnvRuntime_fns := by
  simp only [AllFns, lkEnvRuntime_fns]
  exact ⟨lk_box_wf, lk_unbox_wf, lk_is_scalar_wf, lk_obj_tag_wf, lk_ctor_num_objs_wf,
    lk_array_size_wf, lk_inc_n_wf, lk_inc_wf, lk_del_push_wf, lk_dec_child_wf,
    lk_drop_children_wf, lk_dec_wf, lk_alloc_ctor_wf, lk_alloc_string_wf,
    lk_ctor_get_wf, lk_ctor_set_wf, lk_ctor_get_uint8_wf, lk_ctor_set_uint8_wf,
    lk_ctor_get_uint32_wf, lk_ctor_set_uint32_wf, lk_ctor_get_uint64_wf, lk_ctor_set_uint64_wf,
    lk_expr_data_wf, lk_string_size_wf, lk_string_byte_at_wf, lk_nat_to_u64_sat_wf,
    lk_nat_beq_wf, lk_mix_hash_wf, lk_hash_str_bytes_wf, lk_string_hash_wf, lk_string_eq_wf,
    lk_name_hash_wf, lk_name_mk_str_wf, lk_name_eq_wf, trivial⟩

theorem lkEnvRuntimeSegCert :
    SegCert multiHeapSpecs lkEnvRuntime_fns lkEnvRuntimeSpecs := by
  intro Γ hMh hOwn
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hRealloc := has_c0_mheap_realloc hMh.right
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs)
  have hIncN := hasR "lk_inc_n" lkIncNSpec (by mem_spec lkEnvRuntimeSpecs)
  have hDelPush := hasR "lk_del_push" lkDelPushSpec (by mem_spec lkEnvRuntimeSpecs)
  have hDecChild := hasR "lk_dec_child" lkDecChildFullSpec (by mem_spec lkEnvRuntimeSpecs)
  have hDropCh := hasR "lk_drop_children" lkDropChildrenFullSpec (by mem_spec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mem_spec lkEnvRuntimeSpecs)
  have hAlloc := hasR "lk_alloc_ctor" lkAllocCtorRegionSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs)
  have hSet := hasR "lk_ctor_set" lkCtorSetSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGetU64 := hasR "lk_ctor_get_uint64" lkCtorGetU64Spec (by mem_spec lkEnvRuntimeSpecs)
  have hSetU64 := hasR "lk_ctor_set_uint64" lkCtorSetU64Spec (by mem_spec lkEnvRuntimeSpecs)
  have hStrSz := hasR "lk_string_size" lkStringSizeSpec (by mem_spec lkEnvRuntimeSpecs)
  have hStrAt := hasR "lk_string_byte_at" lkStringByteAtSpec (by mem_spec lkEnvRuntimeSpecs)
  have hNatBeq := hasR "lk_nat_beq" lkNatBeqRoSpec (by mem_spec lkEnvRuntimeSpecs)
  have hMix := hasR "lk_mix_hash" lkMixHashSpec (by mem_spec lkEnvRuntimeSpecs)
  have hHsb := hasR "lk_hash_str_bytes" lkHashStrBytesSpec (by mem_spec lkEnvRuntimeSpecs)
  have hStrH := hasR "lk_string_hash" lkStringHashSpec (by mem_spec lkEnvRuntimeSpecs)
  have hStrEq := hasR "lk_string_eq" lkStringEqSpec (by mem_spec lkEnvRuntimeSpecs)
  have hNH := hasR "lk_name_hash" lkNameHashSpec (by mem_spec lkEnvRuntimeSpecs)
  simp only [TableImpl, lkEnvRuntime_fns, lkEnvRuntimeSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, env_lk_box_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_unbox_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_is_scalar_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_obj_tag_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_num_objs_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_array_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_n_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_inc_wp Γ hIncN⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_del_push_wp Γ hRealloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_child_full_wp Γ hDelPush⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_drop_children_full_wp Γ hDecChild hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_dec_core_wp Γ hDropCh hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_alloc_ctor_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_alloc_string_region_wp Γ hMalloc⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint8_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_get_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_ctor_set_uint64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, env_lk_expr_data_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_size_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_byte_at_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_to_u64_sat_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_nat_beq_ro_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mix_hash_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_hash_str_bytes_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_hash_wp Γ hStrSz hHsb⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_string_eq_wp Γ hStrSz hStrAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_hash_wp Γ hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_mk_str_wp Γ hDec hAlloc hSet hSetU64 hMix hNH hStrH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_name_eq_wp Γ hNH hTag hGet hStrEq hNatBeq⟩,
    trivial⟩

/-! ## 2. Full `Env/Decl.lean` Segment Certificate (`119/119 = 100%`) -/

@[expose] def lkEnvDeclFull_fns : List Fn := lkDecl_fns

@[expose] def lkEnvDeclFullSpecs : List SpecEntry :=
  [ ⟨"lk_rh_opaque", [], [i64], lkRhOpaqueSpec, false⟩
  , ⟨"lk_rh_abbrev", [], [i64], lkRhAbbrevSpec, false⟩
  , ⟨"lk_rh_mk_regular", [i64, i32], [i64], lkRhMkRegularSpec, false⟩
  , ⟨"lk_rh_get_height", [i64], [i32], lkRhGetHeightSpec, false⟩
  , ⟨"lk_rh_is_opaque", [i64], [i32], lkRhIsTagSpec 0#32, false⟩
  , ⟨"lk_rh_is_abbrev", [i64], [i32], lkRhIsTagSpec 1#32, false⟩
  , ⟨"lk_rh_is_regular", [i64], [i32], lkRhIsTagSpec 2#32, false⟩
  , ⟨"lk_rh_compare", [i64, i64], [i32], lkRhCompareSpec, false⟩
  , ⟨"lk_rh_lt", [i64, i64], [i32], lkRhLtSpec, false⟩
  , ⟨"lk_cval_mk", [i64, i64, i64, i64], [i64], lkCvalMkSpec, false⟩
  , ⟨"lk_cval_name", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_cval_lparams", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_cval_type", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_ax_val_mk", [i64, i64, i32], [i64], lkAxValMkSpec, false⟩
  , ⟨"lk_ax_val_is_unsafe", [i64], [i32], lkScalarU8GetSpec 8, false⟩
  , ⟨"lk_defn_val_mk", [i64, i64, i64, i64, i32, i64], [i64], lkDefnValMkSpec, false⟩
  , ⟨"lk_defn_val_value", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_defn_val_hints", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_defn_val_all", [i64], [i64], lkFieldGetSpec 3, false⟩
  , ⟨"lk_defn_val_safety", [i64], [i32], lkScalarU8GetSpec 32, false⟩
  , ⟨"lk_thm_val_mk", [i64, i64, i64, i64], [i64], lkThmValMkSpec, false⟩
  , ⟨"lk_thm_val_value", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_thm_val_all", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_opaque_val_mk", [i64, i64, i64, i64, i32], [i64], lkOpaqueValMkSpec, false⟩
  , ⟨"lk_opaque_val_value", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_opaque_val_all", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_opaque_val_is_unsafe", [i64], [i32], lkScalarU8GetSpec 24, false⟩
  , ⟨"lk_quot_val_mk", [i64, i64, i32], [i64], lkQuotValMkSpec, false⟩
  , ⟨"lk_quot_val_kind", [i64], [i32], lkScalarU8GetSpec 8, false⟩
  , ⟨"lk_induct_val_mk", [i64, i64, i64, i64, i64, i64], [i64], lkInductValMkSpec, false⟩
  , ⟨"lk_induct_val_finish", [i64, i64, i64, i32], [i64], lkInductValFinishSpec, false⟩
  , ⟨"lk_induct_val_nparams", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_induct_val_nindices", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_induct_val_all", [i64], [i64], lkFieldGetSpec 3, false⟩
  , ⟨"lk_induct_val_ctors", [i64], [i64], lkFieldGetSpec 4, false⟩
  , ⟨"lk_induct_val_nnested", [i64], [i64], lkFieldGetSpec 5, false⟩
  , ⟨"lk_induct_val_is_rec", [i64], [i32], lkScalarU8GetSpec 48, false⟩
  , ⟨"lk_induct_val_is_unsafe", [i64], [i32], lkScalarU8GetSpec 49, false⟩
  , ⟨"lk_induct_val_is_impredicative", [i64], [i32], lkScalarU8GetSpec 50, false⟩
  , ⟨"lk_induct_val_is_k", [i64], [i32], lkScalarU8GetSpec 51, false⟩
  , ⟨"lk_induct_val_has_projections", [i64], [i32], lkScalarU8GetSpec 52, false⟩
  , ⟨"lk_induct_val_has_eta", [i64], [i32], lkScalarU8GetSpec 53, false⟩
  , ⟨"lk_induct_val_has_large_elim", [i64], [i32], lkScalarU8GetSpec 54, false⟩
  , ⟨"lk_ctor_val_mk", [i64, i64, i64, i64, i64, i64], [i64], lkCtorValMkSpec, false⟩
  , ⟨"lk_ctor_val_set_unsafe", [i64, i32], [i64], lkCtorValSetUnsafeSpec, false⟩
  , ⟨"lk_ctor_val_induct", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_ctor_val_cidx", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_ctor_val_nparams", [i64], [i64], lkFieldGetSpec 3, false⟩
  , ⟨"lk_ctor_val_nfields", [i64], [i64], lkFieldGetSpec 4, false⟩
  , ⟨"lk_ctor_val_is_unsafe", [i64], [i32], lkScalarU8GetSpec 40, false⟩
  , ⟨"lk_rec_rule_mk", [i64, i64, i64, i64], [i64], lkRecRuleMkSpec, false⟩
  , ⟨"lk_rec_rule_ctor", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_rec_rule_nfields", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_rec_rule_rhs", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_rec_val_mk", [i64, i64, i64, i64, i64, i64], [i64], lkRecValMkSpec, false⟩
  , ⟨"lk_rec_val_finish", [i64, i64, i64, i64, i32], [i64], lkRecValFinishSpec, false⟩
  , ⟨"lk_rec_val_all", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_rec_val_nparams", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_rec_val_nindices", [i64], [i64], lkFieldGetSpec 3, false⟩
  , ⟨"lk_rec_val_nmotives", [i64], [i64], lkFieldGetSpec 4, false⟩
  , ⟨"lk_rec_val_nminors", [i64], [i64], lkFieldGetSpec 5, false⟩
  , ⟨"lk_rec_val_rules", [i64], [i64], lkFieldGetSpec 6, false⟩
  , ⟨"lk_rec_val_k", [i64], [i32], lkScalarU8GetSpec 56, false⟩
  , ⟨"lk_rec_val_is_unsafe", [i64], [i32], lkScalarU8GetSpec 57, false⟩
  , ⟨"lk_rec_val_get_first_minor_idx", [i64], [i64], lkRecValFirstMinorIdxSpec, false⟩
  , ⟨"lk_rec_val_get_first_index_idx", [i64], [i64], lkRecValFirstIndexIdxSpec, false⟩
  , ⟨"lk_rec_val_get_major_idx", [i64], [i64], lkRecValMajorIdxSpec, false⟩
  , ⟨"lk_rec_val_get_major_induct", [i64], [i64], lkRecValMajorInductSpec, false⟩
  , ⟨"lk_cinfo_mk_tag", [i64, i32, i64], [i64], lkCinfoMkTagSpec, false⟩
  , ⟨"lk_cinfo_mk_ax", [i64, i64], [i64], lkWrap1Spec 0, false⟩
  , ⟨"lk_cinfo_mk_defn", [i64, i64], [i64], lkWrap1Spec 1, false⟩
  , ⟨"lk_cinfo_mk_thm", [i64, i64], [i64], lkWrap1Spec 2, false⟩
  , ⟨"lk_cinfo_mk_opaque", [i64, i64], [i64], lkWrap1Spec 3, false⟩
  , ⟨"lk_cinfo_mk_quot", [i64, i64], [i64], lkWrap1Spec 4, false⟩
  , ⟨"lk_cinfo_mk_induct", [i64, i64], [i64], lkWrap1Spec 5, false⟩
  , ⟨"lk_cinfo_mk_ctor", [i64, i64], [i64], lkWrap1Spec 6, false⟩
  , ⟨"lk_cinfo_mk_rec", [i64, i64], [i64], lkWrap1Spec 7, false⟩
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
  , ⟨"lk_cinfo_is_unsafe", [i64], [i32], lkCinfoIsUnsafeSpec, false⟩
  , ⟨"lk_cinfo_is_partial", [i64], [i32], lkCinfoIsPartialSpec, false⟩
  , ⟨"lk_cinfo_is_defn", [i64], [i32], lkCinfoIsKindSpec 1#32, false⟩
  , ⟨"lk_cinfo_is_ctor", [i64], [i32], lkCinfoIsKindSpec 6#32, false⟩
  , ⟨"lk_cinfo_is_induct", [i64], [i32], lkCinfoIsKindSpec 5#32, false⟩
  , ⟨"lk_cinfo_is_thm", [i64], [i32], lkCinfoIsKindSpec 2#32, false⟩
  , ⟨"lk_cinfo_is_ax", [i64], [i32], lkCinfoIsKindSpec 0#32, false⟩
  , ⟨"lk_cinfo_is_rec", [i64], [i32], lkCinfoIsKindSpec 7#32, false⟩
  , ⟨"lk_cinfo_is_opaque", [i64], [i32], lkCinfoIsKindSpec 3#32, false⟩
  , ⟨"lk_cinfo_is_quot", [i64], [i32], lkCinfoIsKindSpec 4#32, false⟩
  , ⟨"lk_ctor_decl_mk", [i64, i64, i64], [i64], lkCtorDeclMkSpec, false⟩
  , ⟨"lk_indtype_mk", [i64, i64, i64, i64], [i64], lkIndtypeMkSpec, false⟩
  , ⟨"lk_indtype_mk_flags", [i64, i64, i64, i64, i32], [i64], lkIndtypeMkFlagsSpec, false⟩
  , ⟨"lk_decl_mk_wrap", [i64, i32, i64], [i64], lkDeclMkWrapSpec, false⟩
  , ⟨"lk_decl_mk_ax", [i64, i64], [i64], lkWrap1Spec 0, false⟩
  , ⟨"lk_decl_mk_defn", [i64, i64], [i64], lkWrap1Spec 1, false⟩
  , ⟨"lk_decl_mk_thm", [i64, i64], [i64], lkWrap1Spec 2, false⟩
  , ⟨"lk_decl_mk_opaque", [i64, i64], [i64], lkWrap1Spec 3, false⟩
  , ⟨"lk_decl_quot", [], [i64], lkDeclQuotSpec, false⟩
  , ⟨"lk_decl_mk_mutual_defn", [i64, i64], [i64], lkWrap1Spec 5, false⟩
  , ⟨"lk_decl_mk_induct", [i64, i64, i64, i64, i32], [i64], lkDeclMkInductSpec, false⟩
  , ⟨"lk_decl_is_unsafe_induct", [i64], [i32], lkDeclIsUnsafeInductSpec, false⟩
  , ⟨"lk_decl_kind", [i64], [i32], lkObjTagSpec, false⟩
  , ⟨"lk_decl_val", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_decl_induct_lparams", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_decl_induct_nparams", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_decl_induct_types", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_indtype_name", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_indtype_type", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_indtype_ctors", [i64], [i64], lkFieldGetSpec 2, false⟩
  , ⟨"lk_indtype_is_impredicative", [i64], [i32], lkScalarU8GetSpec 24, false⟩
  , ⟨"lk_indtype_is_k", [i64], [i32], lkScalarU8GetSpec 25, false⟩
  , ⟨"lk_indtype_has_projections", [i64], [i32], lkScalarU8GetSpec 26, false⟩
  , ⟨"lk_indtype_has_eta", [i64], [i32], lkScalarU8GetSpec 27, false⟩
  , ⟨"lk_indtype_has_large_elim", [i64], [i32], lkScalarU8GetSpec 28, false⟩
  , ⟨"lk_ctor_decl_name", [i64], [i64], lkFieldGetSpec 0, false⟩
  , ⟨"lk_ctor_decl_type", [i64], [i64], lkFieldGetSpec 1, false⟩
  , ⟨"lk_decl_is_unsafe", [i64], [i32], lkDeclIsUnsafeSpec, false⟩
  , ⟨"lk_induct_val_num_ctors", [i64], [i64], lkInductValNumCtorsSpec, false⟩
  , ⟨"lk_induct_val_is_non_rec_structure", [i64], [i32], lkInductValIsNonRecStructSpec, false⟩
  , ⟨"lk_mk_rec_name", [i64, i64], [i64], lkMkRecNameSpec, false⟩ ]

theorem lkEnvDeclFull_allFns_wf : AllFns Fn.Wf lkEnvDeclFull_fns :=
  allFns_of_forall lkDecl_fns_wf

theorem lkEnvDeclFullSegCert :
    SegCert lkEnvRuntimeSpecs lkEnvDeclFull_fns lkEnvDeclFullSpecs := by
  intro Γ hRt hOwn
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasD : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs)
  have hInc := hasR "lk_inc" lkIncSpec (by mem_spec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mem_spec lkEnvRuntimeSpecs)
  have hAlloc := hasR "lk_alloc_ctor" lkAllocCtorRegionSpec (by mem_spec lkEnvRuntimeSpecs)
  have hAllocStr := hasR "lk_alloc_string" lkAllocStringRegionSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs)
  have hSet := hasR "lk_ctor_set" lkCtorSetSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGetU8 := hasR "lk_ctor_get_uint8" lkCtorGetU8Spec (by mem_spec lkEnvRuntimeSpecs)
  have hSetU8 := hasR "lk_ctor_set_uint8" lkCtorSetU8Spec (by mem_spec lkEnvRuntimeSpecs)
  have hGetU32 := hasR "lk_ctor_get_uint32" lkCtorGetU32Spec (by mem_spec lkEnvRuntimeSpecs)
  have hSetU32 := hasR "lk_ctor_set_uint32" lkCtorSetU32Spec (by mem_spec lkEnvRuntimeSpecs)
  have hSat := hasR "lk_nat_to_u64_sat" lkNatToU64SatSpec (by mem_spec lkEnvRuntimeSpecs)
  have hMkStr := hasR "lk_name_mk_str" lkNameMkStrSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGetH := hasD "lk_rh_get_height" lkRhGetHeightSpec (by mem_spec lkEnvDeclFullSpecs)
  have hCmp := hasD "lk_rh_compare" lkRhCompareSpec (by mem_spec lkEnvDeclFullSpecs)
  have hCVName := hasD "lk_cval_name" (lkFieldGetSpec 0) (by mem_spec lkEnvDeclFullSpecs)
  have hCVLp := hasD "lk_cval_lparams" (lkFieldGetSpec 1) (by mem_spec lkEnvDeclFullSpecs)
  have hCVTy := hasD "lk_cval_type" (lkFieldGetSpec 2) (by mem_spec lkEnvDeclFullSpecs)
  have hAxU := hasD "lk_ax_val_is_unsafe" (lkScalarU8GetSpec 8) (by mem_spec lkEnvDeclFullSpecs)
  have hDefV := hasD "lk_defn_val_value" (lkFieldGetSpec 1) (by mem_spec lkEnvDeclFullSpecs)
  have hDefH := hasD "lk_defn_val_hints" (lkFieldGetSpec 2) (by mem_spec lkEnvDeclFullSpecs)
  have hSaf := hasD "lk_defn_val_safety" (lkScalarU8GetSpec 32) (by mem_spec lkEnvDeclFullSpecs)
  have hThmV := hasD "lk_thm_val_value" (lkFieldGetSpec 1) (by mem_spec lkEnvDeclFullSpecs)
  have hOpqV := hasD "lk_opaque_val_value" (lkFieldGetSpec 1) (by mem_spec lkEnvDeclFullSpecs)
  have hOpqU := hasD "lk_opaque_val_is_unsafe" (lkScalarU8GetSpec 24)
    (by mem_spec lkEnvDeclFullSpecs)
  have hIndNi := hasD "lk_induct_val_nindices" (lkFieldGetSpec 2) (by mem_spec lkEnvDeclFullSpecs)
  have hIndCt := hasD "lk_induct_val_ctors" (lkFieldGetSpec 4) (by mem_spec lkEnvDeclFullSpecs)
  have hIndRec := hasD "lk_induct_val_is_rec" (lkScalarU8GetSpec 48)
    (by mem_spec lkEnvDeclFullSpecs)
  have hIndU := hasD "lk_induct_val_is_unsafe" (lkScalarU8GetSpec 49)
    (by mem_spec lkEnvDeclFullSpecs)
  have hCtrU := hasD "lk_ctor_val_is_unsafe" (lkScalarU8GetSpec 40)
    (by mem_spec lkEnvDeclFullSpecs)
  have hRecNp := hasD "lk_rec_val_nparams" (lkFieldGetSpec 2) (by mem_spec lkEnvDeclFullSpecs)
  have hRecNi := hasD "lk_rec_val_nindices" (lkFieldGetSpec 3) (by mem_spec lkEnvDeclFullSpecs)
  have hRecNm := hasD "lk_rec_val_nmotives" (lkFieldGetSpec 4) (by mem_spec lkEnvDeclFullSpecs)
  have hRecNmin := hasD "lk_rec_val_nminors" (lkFieldGetSpec 5) (by mem_spec lkEnvDeclFullSpecs)
  have hRecU := hasD "lk_rec_val_is_unsafe" (lkScalarU8GetSpec 57) (by mem_spec lkEnvDeclFullSpecs)
  have hRecFm := hasD "lk_rec_val_get_first_minor_idx" lkRecValFirstMinorIdxSpec
    (by mem_spec lkEnvDeclFullSpecs)
  have hRecFi := hasD "lk_rec_val_get_first_index_idx" lkRecValFirstIndexIdxSpec
    (by mem_spec lkEnvDeclFullSpecs)
  have hRecMaj := hasD "lk_rec_val_get_major_idx" lkRecValMajorIdxSpec
    (by mem_spec lkEnvDeclFullSpecs)
  have hCiMk := hasD "lk_cinfo_mk_tag" lkCinfoMkTagSpec (by mem_spec lkEnvDeclFullSpecs)
  have hToCV := hasD "lk_cinfo_to_cval" lkCinfoToCValSpec (by mem_spec lkEnvDeclFullSpecs)
  have hLps := hasD "lk_cinfo_lparams" (lkCinfoCValFieldSpec 1) (by mem_spec lkEnvDeclFullSpecs)
  have hLen := hasD "lk_list_length" lkListLengthSpec (by mem_spec lkEnvDeclFullSpecs)
  have hDeclW := hasD "lk_decl_mk_wrap" lkDeclMkWrapSpec (by mem_spec lkEnvDeclFullSpecs)
  have hNumCt := hasD "lk_induct_val_num_ctors" lkInductValNumCtorsSpec
    (by mem_spec lkEnvDeclFullSpecs)
  simp only [TableImpl, lkEnvDeclFull_fns, lkDecl_fns, lkDeclHints_fns, lkDeclVals_fns,
    lkDeclCInfo_fns, lkEnvDeclFullSpecs, List.cons_append, List.nil_append]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_rh_opaque_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_abbrev_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_mk_regular_wp Γ hAlloc hSetU32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_get_height_wp Γ hTag hGetU32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_is_opaque_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_is_abbrev_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_is_regular_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_compare_wp Γ hTag hGetH⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rh_lt_wp Γ hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_mk_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_name_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_lparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cval_type_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ax_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ax_val_is_unsafe_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_value_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_hints_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_all_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_defn_val_safety_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_thm_val_mk_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_thm_val_value_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_thm_val_all_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_opaque_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_opaque_val_value_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_opaque_val_all_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_opaque_val_is_unsafe_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_quot_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_quot_val_kind_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_finish_wp Γ hDec hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_nparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_nindices_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_all_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_ctors_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_nnested_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_is_rec_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_is_unsafe_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_is_impredicative_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_is_k_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_has_projections_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_has_eta_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_has_large_elim_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_set_unsafe_wp Γ hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_induct_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_cidx_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_nparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_nfields_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_val_is_unsafe_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_rule_mk_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_rule_ctor_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_rule_nfields_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_rule_rhs_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_finish_wp Γ hDec hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_all_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_nparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_nindices_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_nmotives_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_nminors_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_rules_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_k_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_is_unsafe_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_get_first_minor_idx_wp Γ hRecNp hRecNm hSat⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_get_first_index_idx_wp Γ hRecFm hRecNmin hSat⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_get_major_idx_wp Γ hRecFi hRecNi hSat⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_rec_val_get_major_induct_wp Γ hTag hGet hCVTy hRecMaj⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_tag_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_ax_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_defn_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_thm_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_opaque_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_quot_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_induct_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_ctor_wp Γ hCiMk⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_mk_rec_wp Γ hCiMk⟩,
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
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_unsafe_wp Γ hTag hGet hAxU hSaf hOpqU hIndU hCtrU hRecU⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_partial_wp Γ hTag hGet hSaf⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_defn_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_ctor_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_induct_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_thm_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_ax_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_rec_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_opaque_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_cinfo_is_quot_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_decl_mk_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_mk_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_mk_flags_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_wrap_wp Γ hDec hAlloc hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_ax_wp Γ hDeclW⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_defn_wp Γ hDeclW⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_thm_wp Γ hDeclW⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_opaque_wp Γ hDeclW⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_quot_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_mutual_defn_wp Γ hDeclW⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_mk_induct_wp Γ hDec hAlloc hSet hSetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_is_unsafe_induct_wp Γ hTag hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_kind_wp Γ hTag⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_val_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_induct_lparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_induct_nparams_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_induct_types_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_name_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_type_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_ctors_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_is_impredicative_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_is_k_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_has_projections_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_has_eta_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_indtype_has_large_elim_wp Γ hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_decl_name_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_ctor_decl_type_wp Γ hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_decl_is_unsafe_wp Γ hTag hGet hGetU8 hAxU hSaf hOpqU⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_num_ctors_wp Γ hIndCt hLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_induct_val_is_non_rec_structure_wp Γ hIndRec hIndNi hNumCt⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_mk_rec_name_wp Γ hAllocStr hInc hMkStr⟩,
    trivial⟩

/-! ## 3. Read-Only `Env/UpstreamEnv.lean` Segment Certificate (`15/15 = 100%`) -/

@[expose] def lkEnvUpstreamCert_fns : List Fn :=
  lkUpEnvLookup_fns ++ [lk_up_node_has_children]

@[expose] def lkEnvUpstreamCertSpecs : List SpecEntry :=
  [ ⟨"lk_up_is_ptr", [i64], [i32], lkUpIsPtrSpec, false⟩
  , ⟨"lk_up_name_hash", [i64], [i64], lkUpNameHashSpec, false⟩
  , ⟨"lk_up_name_last_part_eq", [i64, i64, i64], [i32], lkUpNameLastPartEqSpec, false⟩
  , ⟨"lk_up_phashmap_find", [i64, i64, i64], [i64], lkUpPHashMapFindSpec, false⟩
  , ⟨"lk_up_trie_elem_key", [i64, i32], [i64], lkUpTrieElemKeySpec, false⟩
  , ⟨"lk_up_trie_find_child", [i64, i64, i64, i32], [i64], lkUpTrieFindChildSpec, false⟩
  , ⟨"lk_up_ctrie_find", [i64, i64, i64, i64], [i64], lkUpCTrieFindSpec, false⟩
  , ⟨"lk_up_itree_find", [i64, i64, i64, i64], [i64], lkUpITreeFindSpec, false⟩
  , ⟨"lk_up_name_ancestor", [i64, i64], [i64], lkUpNameAncestorSpec, false⟩
  , ⟨"lk_up_ctrie_find_noalloc", [i64, i64, i64, i64], [i64], lkUpCTrieFindNoallocSpec, false⟩
  , ⟨"lk_up_itree_find_noalloc", [i64, i64, i64, i64], [i64], lkUpITreeFindNoallocSpec, false⟩
  , ⟨"lk_up_env_find", [i64, i64, i64], [i64], lkUpEnvFindSpec, false⟩
  , ⟨"lk_up_env_is_quot_init", [i64], [i32], lkUpEnvIsQuotInitSpec, false⟩
  , ⟨"lk_up_env_trust_level", [i64], [i32], lkUpEnvTrustLevelSpec, false⟩
  , ⟨"lk_up_node_has_children", [i64], [i32], lkUpNodeHasChildrenSpec, false⟩ ]

theorem lkEnvUpstreamCert_allFns_wf : AllFns Fn.Wf lkEnvUpstreamCert_fns := by
  apply allFns_of_forall; intro f hf
  simp only [lkEnvUpstreamCert_fns, List.mem_append, List.mem_singleton] at hf
  rcases hf with hl | rfl
  · exact lkUpEnvLookup_fns_wf f hl
  · exact lk_up_node_has_children_wf

theorem lkEnvUpstreamSegCert :
    SegCert lkEnvRuntimeSpecs lkEnvUpstreamCert_fns lkEnvUpstreamCertSpecs := by
  intro Γ hRt hOwn
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasU : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvUpstreamCertSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hTag := hasR "lk_obj_tag" lkObjTagSpec (by mem_spec lkEnvRuntimeSpecs)
  have hNum := hasR "lk_ctor_num_objs" lkCtorNumObjsSpec (by mem_spec lkEnvRuntimeSpecs)
  have hArrSz := hasR "lk_array_size" lkArraySizeSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGet := hasR "lk_ctor_get" lkCtorGetSpec (by mem_spec lkEnvRuntimeSpecs)
  have hGetU8 := hasR "lk_ctor_get_uint8" lkCtorGetU8Spec (by mem_spec lkEnvRuntimeSpecs)
  have hGetU32 := hasR "lk_ctor_get_uint32" lkCtorGetU32Spec (by mem_spec lkEnvRuntimeSpecs)
  have hGetU64 := hasR "lk_ctor_get_uint64" lkCtorGetU64Spec (by mem_spec lkEnvRuntimeSpecs)
  have hNatBeq := hasR "lk_nat_beq" lkNatBeqRoSpec (by mem_spec lkEnvRuntimeSpecs)
  have hStrEq := hasR "lk_string_eq" lkStringEqSpec (by mem_spec lkEnvRuntimeSpecs)
  have hNameEq := hasR "lk_name_eq" lkNameEqSpec (by mem_spec lkEnvRuntimeSpecs)
  have hPtr := hasU "lk_up_is_ptr" lkUpIsPtrSpec (by mem_spec lkEnvUpstreamCertSpecs)
  have hUHash := hasU "lk_up_name_hash" lkUpNameHashSpec (by mem_spec lkEnvUpstreamCertSpecs)
  have hLastEq := hasU "lk_up_name_last_part_eq" lkUpNameLastPartEqSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hPhm := hasU "lk_up_phashmap_find" lkUpPHashMapFindSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hElemKey := hasU "lk_up_trie_elem_key" lkUpTrieElemKeySpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hFindCh := hasU "lk_up_trie_find_child" lkUpTrieFindChildSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hCTrie := hasU "lk_up_ctrie_find" lkUpCTrieFindSpec (by mem_spec lkEnvUpstreamCertSpecs)
  have hITree := hasU "lk_up_itree_find" lkUpITreeFindSpec (by mem_spec lkEnvUpstreamCertSpecs)
  have hAnc := hasU "lk_up_name_ancestor" lkUpNameAncestorSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hCTrieNo := hasU "lk_up_ctrie_find_noalloc" lkUpCTrieFindNoallocSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hITreeNo := hasU "lk_up_itree_find_noalloc" lkUpITreeFindNoallocSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  simp only [TableImpl, lkEnvUpstreamCert_fns, lkUpEnvLookup_fns, lkEnvUpstreamCertSpecs,
    List.cons_append, List.nil_append]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_up_is_ptr_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_name_hash_wp Γ hPtr hGetU64⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_name_last_part_eq_wp Γ hPtr hTag hGet hStrEq hNatBeq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_phashmap_find_wp Γ hPtr hTag hGet hUHash hNameEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_trie_elem_key_wp Γ hPtr hTag hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_trie_find_child_wp Γ hPtr hTag hUHash hElemKey hLastEq⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_ctrie_find_wp Γ hPtr hTag hGet hFindCh⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_itree_find_wp Γ hPtr hTag hGet hFindCh hCTrie⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_name_ancestor_wp Γ hPtr hGet⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_ctrie_find_noalloc_wp Γ hPtr hTag hGet hAnc hFindCh⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_itree_find_noalloc_wp Γ hPtr hTag hGet hAnc hFindCh hCTrieNo⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_env_find_wp Γ hPtr hGet hPhm hITree hITreeNo⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_env_is_quot_init_wp Γ hPtr hGetU8⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_env_trust_level_wp Γ hPtr hGet hGetU32⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_up_node_has_children_wp Γ hTag hNum hArrSz⟩,
    trivial⟩

/-! ## 4. Full `Env/Environment.lean` Segment Certificate (`22/22 = 100%`) -/

@[expose] def lkEnvTableFull_fns : List Fn := lkEnv_fns

@[expose] def lkEnvTableFullSpecs : List SpecEntry :=
  [ ⟨"lk_env_init", [i64, i32], [], lkEnvInitSpec, false⟩
  , ⟨"lk_env_attach_upstream", [i64, i64, i64], [], lkEnvAttachUpstreamSpec, false⟩
  , ⟨"lk_env_detach_upstream", [i64], [], lkEnvDetachUpstreamSpec, false⟩
  , ⟨"lk_env_len", [i64], [i64], lkEnvLenSpec, false⟩
  , ⟨"lk_env_mark_quot_init", [i64], [], lkEnvMarkQuotInitSpec, false⟩
  , ⟨"lk_env_is_quot_init", [i64], [i32], lkEnvIsQuotInitSpec, false⟩
  , ⟨"lk_env_trust_level", [i64], [i32], lkEnvTrustLevelSpec, false⟩
  , ⟨"lk_env_destroy", [i64, i64], [], lkEnvDestroySpec, false⟩
  , ⟨"lk_env_rehash", [i64, i64, i64], [i64], lkEnvRehashSpec, false⟩
  , ⟨"lk_env_find_raw", [i64, i64, i64], [i64], lkEnvFindRawSpec, false⟩
  , ⟨"lk_env_find", [i64, i64, i64], [i64], lkEnvFindSpec, false⟩
  , ⟨"lk_env_contains", [i64, i64, i64], [i32], lkEnvContainsSpec, false⟩
  , ⟨"lk_env_find_kind", [i64, i64, i64, i32], [i64], lkEnvFindKindSpec, false⟩
  , ⟨"lk_env_find_defn", [i64, i64, i64], [i64], lkEnvFindTagSpec 1#32, false⟩
  , ⟨"lk_env_find_delta", [i64, i64, i64], [i64], lkEnvFindDeltaSpec, false⟩
  , ⟨"lk_env_find_ctor", [i64, i64, i64], [i64], lkEnvFindTagSpec 6#32, false⟩
  , ⟨"lk_env_find_induct", [i64, i64, i64], [i64], lkEnvFindTagSpec 5#32, false⟩
  , ⟨"lk_env_find_rec", [i64, i64, i64], [i64], lkEnvFindTagSpec 7#32, false⟩
  , ⟨"lk_env_insert_slot", [i64, i64, i64, i64], [i32], lkEnvInsertSlotSpec, false⟩
  , ⟨"lk_env_insert_core", [i64, i64, i64, i64, i32], [i32], lkEnvInsertCoreSpec, false⟩
  , ⟨"lk_env_add_const", [i64, i64, i64, i64], [i32],
      fun (rt, pool, env, ci, ()) m Q X => lkEnvInsertCoreSpec (rt, pool, env, ci, 0#32, ()) m Q X,
      false⟩
  , ⟨"lk_env_set_const", [i64, i64, i64, i64], [i32],
      fun (rt, pool, env, ci, ()) m Q X => lkEnvInsertCoreSpec (rt, pool, env, ci, 1#32, ()) m Q X,
      false⟩
  , ⟨"lk_env_erase", [i64, i64, i64, i64], [i32], lkEnvEraseSpec, false⟩ ]

theorem lkEnvTableFull_allFns_wf : AllFns Fn.Wf lkEnvTableFull_fns :=
  allFns_of_forall lkEnv_fns_wf

theorem lkEnvTableFullSegCert :
    SegCert (multiHeapSpecs ++ lkEnvRuntimeSpecs ++ lkEnvDeclFullSpecs ++ lkEnvUpstreamCertSpecs)
      lkEnvTableFull_fns lkEnvTableFullSpecs := by
  intro Γ hDep hOwn
  have hMh : Γ.Sat multiHeapSpecs := fun e he => hDep e (by simp [he])
  have hRt : Γ.Sat lkEnvRuntimeSpecs := fun e he => hDep e (by simp [he])
  have hDecl : Γ.Sat lkEnvDeclFullSpecs := fun e he => hDep e (by simp [he])
  have hUp : Γ.Sat lkEnvUpstreamCertSpecs := fun e he => hDep e (by simp [he])
  have hMalloc := has_c0_mheap_malloc hMh.right
  have hFree := has_c0_mheap_free hMh.right
  have hasR : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hRt nm S h
  have hasD : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hDecl nm S h
  have hasU : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvUpstreamCertSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hUp nm S h
  have hasE : ∀ {as bs} (nm : Sym) (S : Spec as bs),
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvTableFullSpecs → Γ.Has nm S :=
    fun nm S h => has_of_sat_mem hOwn nm S h
  have hInc := hasR "lk_inc" lkIncSpec (by mem_spec lkEnvRuntimeSpecs)
  have hDec := hasR "lk_dec" lkDecCoreSpec (by mem_spec lkEnvRuntimeSpecs)
  have hNH := hasR "lk_name_hash" lkNameHashSpec (by mem_spec lkEnvRuntimeSpecs)
  have hNEq := hasR "lk_name_eq" lkNameEqSpec (by mem_spec lkEnvRuntimeSpecs)
  have hKind := hasD "lk_cinfo_kind" lkCinfoKindSpec (by mem_spec lkEnvDeclFullSpecs)
  have hName := hasD "lk_cinfo_name" (lkCinfoCValFieldSpec 0) (by mem_spec lkEnvDeclFullSpecs)
  have hUpFind := hasU "lk_up_env_find" lkUpEnvFindSpec (by mem_spec lkEnvUpstreamCertSpecs)
  have hUpQ := hasU "lk_up_env_is_quot_init" lkUpEnvIsQuotInitSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hUpTL := hasU "lk_up_env_trust_level" lkUpEnvTrustLevelSpec
    (by mem_spec lkEnvUpstreamCertSpecs)
  have hRehash := hasE "lk_env_rehash" lkEnvRehashSpec (by mem_spec lkEnvTableFullSpecs)
  have hFindRaw := hasE "lk_env_find_raw" lkEnvFindRawSpec (by mem_spec lkEnvTableFullSpecs)
  have hFind := hasE "lk_env_find" lkEnvFindSpec (by mem_spec lkEnvTableFullSpecs)
  have hFK := hasE "lk_env_find_kind" lkEnvFindKindSpec (by mem_spec lkEnvTableFullSpecs)
  have hSlot := hasE "lk_env_insert_slot" lkEnvInsertSlotSpec (by mem_spec lkEnvTableFullSpecs)
  have hCore := hasE "lk_env_insert_core" lkEnvInsertCoreSpec (by mem_spec lkEnvTableFullSpecs)
  simp only [TableImpl, lkEnvTableFull_fns, lkEnv_fns, lkEnvCore_fns, lkEnvTableFullSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, lk_env_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_attach_upstream_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_detach_upstream_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_len_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_mark_quot_init_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_is_quot_init_wp Γ hUpQ⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_trust_level_wp Γ hUpTL⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_destroy_wp Γ hDec hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_rehash_wp Γ hMalloc hFree⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_raw_wp Γ hNH hNEq hUpFind⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_wp Γ hFindRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_contains_wp Γ hFindRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_kind_wp Γ hFind hKind⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_defn_wp Γ hFK⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_delta_wp Γ hFind hKind⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_ctor_wp Γ hFK⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_induct_wp Γ hFK⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_find_rec_wp Γ hFK⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_insert_slot_wp Γ hInc⟩,
    ⟨⟨rfl, rfl, rfl⟩,
      lk_env_insert_core_wp Γ hKind hName hNH hNEq hUpFind hRehash hSlot hInc hDec⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_add_const_wp Γ hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_set_const_wp Γ hCore⟩,
    ⟨⟨rfl, rfl, rfl⟩, lk_env_erase_wp Γ hNH hNEq hDec⟩,
    trivial⟩

end

end LeanQbe.T.Examples.LeanKernel.Env.CertSegs
