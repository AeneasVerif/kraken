/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_inc_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_dec_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_mem_copy_bytes
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_cmp_byte_slices
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_oob
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_sarray
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_ba
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_empty
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_mk_empty
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_mk
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_get
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_set
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_push
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_ba_cmp_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_alloc_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.r2_ensure_excl_array
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_mk_empty
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_get
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_set
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_push
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_pop
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.lcnf_array_swap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_mark_persistent
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Containers` (`Runtime.Spec.Containers`)

Re-exports all `22` per-function R2 `Containers` contracts and defines `specs` (`noExit = false`),
`specs_nodup`, `specs_noExit_false`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs` (via
`Env.Sat.has_of_noExit_false`), plus the `4` R0 extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-- Canonical `22`-row `SpecEntry` table (`noExit = false`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩
  , ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩
  , ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩
  , ⟨"lcnf_oob", [i64, i64], [i64], lcnfOobSpec, false⟩
  , ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩
  , ⟨"r2_ensure_excl_ba", [i64, i64, i64], [i64], r2EnsureExclBaSpec, false⟩
  , ⟨"lcnf_ba_empty", [i64], [i64], lcnfBaEmptySpec, false⟩
  , ⟨"lcnf_ba_mk_empty", [i64, i64], [i64], lcnfBaMkEmptySpec, false⟩
  , ⟨"lcnf_ba_mk", [i64, i64], [i64], lcnfBaMkSpec, false⟩
  , ⟨"lcnf_ba_get", [i64, i64, i64, i64], [i64], lcnfBaGetSpec, false⟩
  , ⟨"lcnf_ba_set", [i64, i64, i64, i64, i64], [i64], lcnfBaSetSpec, false⟩
  , ⟨"lcnf_ba_push", [i64, i64, i64], [i64], lcnfBaPushSpec, false⟩
  , ⟨"lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64], lcnfBaCmpOpSpec, false⟩
  , ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩
  , ⟨"r2_ensure_excl_array", [i64, i64, i64], [i64], r2EnsureExclArraySpec, false⟩
  , ⟨"lcnf_array_mk_empty", [i64, i64], [i64], lcnfArrayMkEmptySpec, false⟩
  , ⟨"lcnf_array_get", [i64, i64, i64, i64, i64], [i64], lcnfArrayGetSpec, false⟩
  , ⟨"lcnf_array_set", [i64, i64, i64, i64, i64], [i64], lcnfArraySetSpec, false⟩
  , ⟨"lcnf_array_push", [i64, i64, i64], [i64], lcnfArrayPushSpec, false⟩
  , ⟨"lcnf_array_pop", [i64, i64], [i64], lcnfArrayPopSpec, false⟩
  , ⟨"lcnf_array_swap", [i64, i64, i64, i64, i64], [i64], lcnfArraySwapSpec, false⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

public theorem mem_r2_inc_obj :
    ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_r2_inc_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_inc_obj" r2IncObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_inc_obj rfl

public theorem mem_r2_dec_obj :
    ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_r2_dec_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_dec_obj" r2DecObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_dec_obj rfl

public theorem mem_r2_mem_copy_bytes :
    ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_mem_copy_bytes rfl

public theorem mem_r2_cmp_byte_slices :
    ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_r2_cmp_byte_slices {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_cmp_byte_slices rfl

public theorem mem_lcnf_oob :
    ⟨"lcnf_oob", [i64, i64], [i64], lcnfOobSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_lcnf_oob {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_oob" lcnfOobSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_oob rfl

public theorem mem_r2_alloc_sarray :
    ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_r2_alloc_sarray {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_alloc_sarray" r2AllocSarraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_sarray rfl

public theorem mem_r2_ensure_excl_ba :
    ⟨"r2_ensure_excl_ba", [i64, i64, i64], [i64], r2EnsureExclBaSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_r2_ensure_excl_ba {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_ensure_excl_ba" r2EnsureExclBaSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_ensure_excl_ba rfl

public theorem mem_lcnf_ba_empty :
    ⟨"lcnf_ba_empty", [i64], [i64], lcnfBaEmptySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_lcnf_ba_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_empty" lcnfBaEmptySpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_empty rfl

public theorem mem_lcnf_ba_mk_empty :
    ⟨"lcnf_ba_mk_empty", [i64, i64], [i64], lcnfBaMkEmptySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_lcnf_ba_mk_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_mk_empty" lcnfBaMkEmptySpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_mk_empty rfl

public theorem mem_lcnf_ba_mk :
    ⟨"lcnf_ba_mk", [i64, i64], [i64], lcnfBaMkSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_lcnf_ba_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_mk" lcnfBaMkSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_mk rfl

public theorem mem_lcnf_ba_get :
    ⟨"lcnf_ba_get", [i64, i64, i64, i64], [i64], lcnfBaGetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem has_lcnf_ba_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_get" lcnfBaGetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_get rfl

public theorem mem_lcnf_ba_set :
    ⟨"lcnf_ba_set", [i64, i64, i64, i64, i64], [i64], lcnfBaSetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem has_lcnf_ba_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_set" lcnfBaSetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_set rfl

public theorem mem_lcnf_ba_push :
    ⟨"lcnf_ba_push", [i64, i64, i64], [i64], lcnfBaPushSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem has_lcnf_ba_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_push" lcnfBaPushSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_push rfl

public theorem mem_lcnf_ba_cmp_op :
    ⟨"lcnf_ba_cmp_op", [i64, i64, i64, i64], [i64], lcnfBaCmpOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

public theorem has_lcnf_ba_cmp_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_cmp_op" lcnfBaCmpOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_cmp_op rfl

public theorem mem_r2_alloc_array :
    ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

public theorem has_r2_alloc_array {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_alloc_array" r2AllocArraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_array rfl

public theorem mem_r2_ensure_excl_array :
    ⟨"r2_ensure_excl_array", [i64, i64, i64], [i64], r2EnsureExclArraySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 15) rfl

public theorem has_r2_ensure_excl_array {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2_ensure_excl_array" r2EnsureExclArraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_ensure_excl_array rfl

public theorem mem_lcnf_array_mk_empty :
    ⟨"lcnf_array_mk_empty", [i64, i64], [i64], lcnfArrayMkEmptySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 16) rfl

public theorem has_lcnf_array_mk_empty {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_mk_empty" lcnfArrayMkEmptySpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_mk_empty rfl

public theorem mem_lcnf_array_get :
    ⟨"lcnf_array_get", [i64, i64, i64, i64, i64], [i64], lcnfArrayGetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 17) rfl

public theorem has_lcnf_array_get {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_get" lcnfArrayGetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_get rfl

public theorem mem_lcnf_array_set :
    ⟨"lcnf_array_set", [i64, i64, i64, i64, i64], [i64], lcnfArraySetSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 18) rfl

public theorem has_lcnf_array_set {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_set" lcnfArraySetSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_set rfl

public theorem mem_lcnf_array_push :
    ⟨"lcnf_array_push", [i64, i64, i64], [i64], lcnfArrayPushSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 19) rfl

public theorem has_lcnf_array_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_push" lcnfArrayPushSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_push rfl

public theorem mem_lcnf_array_pop :
    ⟨"lcnf_array_pop", [i64, i64], [i64], lcnfArrayPopSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 20) rfl

public theorem has_lcnf_array_pop {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_pop" lcnfArrayPopSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_pop rfl

public theorem mem_lcnf_array_swap :
    ⟨"lcnf_array_swap", [i64, i64, i64, i64, i64], [i64], lcnfArraySwapSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 21) rfl

public theorem has_lcnf_array_swap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_swap" lcnfArraySwapSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_swap rfl

/-- The `4` extern rows required by `Containers` (`noExit = false`). -/
@[expose] public def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ]

public theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

public theorem mem_lcnf_free_obj :
    ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_free_obj rfl

public theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

public theorem mem_lcnf_mark_persistent :
    ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_lcnf_mark_persistent {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_mark_persistent rfl

/-- Complete `26`-row `Containers` specification table (`specs ++ externSpecs`). -/
@[expose] public def allSpecs : List SpecEntry := specs ++ externSpecs

public theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
