/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0Containers
public import LeanQbe.T.LeanLCNF.LcnfC0RtSpec
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers

/-!
# Legacy Compatibility Shell for `LcnfC0ContainersSpec`

Re-exports `Runtime.Spec.Containers` (all `22` per-function R2 contracts + `Base` predicates) and
the representation lemmas from `Runtime.Proofs.Lib.Containers`, and derives legacy closed
`rtR2SpecEntries` / `rtR2Env`, `rtR2Env_sat : rtR2Env.Sat Runtime.Spec.Containers.specs`, and all
`26` `rtR2Env_*` lookup lemmas from the canonical name-keyed `Runtime.Spec.Containers.has_*`
theorems. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Spec.Containers (
  baMaxCap arrMaxCap panicCapCode panicOobCode baAllocBytes arrAllocBytes
  baEnsureCap arrEnsureCap baHeaderWord arrHeaderWord mkBaObj mkArrObj
  incRcVal decNonExclRc cmpByteSlices baCmpOpVal baGetVal
  HandlesRcSound DecObjRel incChildrenObjs EnsureExclArrayOutcome
  r2IncObjSpec r2DecObjSpec r2MemCopyBytesSpec r2CmpByteSlicesSpec lcnfOobSpec
  r2AllocSarraySpec r2EnsureExclBaSpec lcnfBaEmptySpec lcnfBaMkEmptySpec lcnfBaMkSpec
  lcnfBaGetSpec lcnfBaSetSpec lcnfBaPushSpec lcnfBaCmpOpSpec
  r2AllocArraySpec r2EnsureExclArraySpec lcnfArrayMkEmptySpec lcnfArrayGetSpec
  lcnfArraySetSpec lcnfArrayPushSpec lcnfArrayPopSpec lcnfArraySwapSpec)

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  mkBaObj_canon mkArrObj_canon mkBaObj_header mkArrObj_header handlesRcSound_singleton_iff)

/-- Combined specification table for `rtR2Mod` (22 defined functions + 4 R0 externs). -/
@[expose] def rtR2SpecEntries : List SpecEntry :=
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
  , ⟨"lcnf_array_swap", [i64, i64, i64, i64, i64], [i64], lcnfArraySwapSpec, false⟩
  , ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ]

theorem rtR2SpecEntries_names_nodup : (rtR2SpecEntries.map SpecEntry.name).Nodup :=
  Runtime.Spec.Containers.allSpecs_nodup

/-- Closed specification environment for `rtR2Mod`. -/
@[expose] def rtR2Env : Env := Env.ofTable rtR2SpecEntries

/-- Closed `rtR2Env` satisfies the full `26`-row canonical `Runtime.Spec.Containers.allSpecs`. -/
theorem rtR2Env_sat_all : rtR2Env.Sat Runtime.Spec.Containers.allSpecs :=
  Env.Sat.ofTable_self rtR2SpecEntries_names_nodup

/-- Closed `rtR2Env` satisfies all `22` canonical `Runtime.Spec.Containers.specs` rows. -/
theorem rtR2Env_sat : rtR2Env.Sat Runtime.Spec.Containers.specs :=
  rtR2Env_sat_all.left

/-- Closed `rtR2Env` satisfies the `4` R0 extern rows `Runtime.Spec.Containers.externSpecs`. -/
theorem rtR2Env_sat_extern : rtR2Env.Sat Runtime.Spec.Containers.externSpecs :=
  rtR2Env_sat_all.right

theorem rtR2Env_r2_inc_obj {xs : Tup Val [i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : r2IncObjSpec xs m Q X) : rtR2Env "r2_inc_obj" [i64] [] xs m Q X :=
  Runtime.Spec.Containers.has_r2_inc_obj rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_dec_obj {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : r2DecObjSpec xs m Q X) : rtR2Env "r2_dec_obj" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Containers.has_r2_dec_obj rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_mem_copy_bytes {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post []}
    {X : XPost} (h : r2MemCopyBytesSpec xs m Q X) :
    rtR2Env "r2_mem_copy_bytes" [i64, i64, i64] [] xs m Q X :=
  Runtime.Spec.Containers.has_r2_mem_copy_bytes rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_cmp_byte_slices {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : r2CmpByteSlicesSpec xs m Q X) :
    rtR2Env "r2_cmp_byte_slices" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_r2_cmp_byte_slices rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_oob {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfOobSpec xs m Q X) : rtR2Env "lcnf_oob" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_oob rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_alloc_sarray {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : r2AllocSarraySpec xs m Q X) :
    rtR2Env "r2_alloc_sarray" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_r2_alloc_sarray rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_ensure_excl_ba {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : r2EnsureExclBaSpec xs m Q X) :
    rtR2Env "r2_ensure_excl_ba" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_r2_ensure_excl_ba rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_empty {xs : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfBaEmptySpec xs m Q X) : rtR2Env "lcnf_ba_empty" [i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_empty rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_mk_empty {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfBaMkEmptySpec xs m Q X) :
    rtR2Env "lcnf_ba_mk_empty" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_mk_empty rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_mk {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfBaMkSpec xs m Q X) : rtR2Env "lcnf_ba_mk" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_mk rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_get {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfBaGetSpec xs m Q X) :
    rtR2Env "lcnf_ba_get" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_get rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_set {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfBaSetSpec xs m Q X) :
    rtR2Env "lcnf_ba_set" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_set rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_push {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfBaPushSpec xs m Q X) :
    rtR2Env "lcnf_ba_push" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_push rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_ba_cmp_op {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfBaCmpOpSpec xs m Q X) :
    rtR2Env "lcnf_ba_cmp_op" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_ba_cmp_op rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_alloc_array {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : r2AllocArraySpec xs m Q X) :
    rtR2Env "r2_alloc_array" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_r2_alloc_array rtR2Env_sat xs m Q X h

theorem rtR2Env_r2_ensure_excl_array {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : r2EnsureExclArraySpec xs m Q X) :
    rtR2Env "r2_ensure_excl_array" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_r2_ensure_excl_array rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_array_mk_empty {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfArrayMkEmptySpec xs m Q X) :
    rtR2Env "lcnf_array_mk_empty" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_array_mk_empty rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_array_get {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfArrayGetSpec xs m Q X) :
    rtR2Env "lcnf_array_get" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_array_get rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_array_set {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfArraySetSpec xs m Q X) :
    rtR2Env "lcnf_array_set" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_array_set rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_array_push {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfArrayPushSpec xs m Q X) :
    rtR2Env "lcnf_array_push" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_array_push rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_array_pop {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfArrayPopSpec xs m Q X) :
    rtR2Env "lcnf_array_pop" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_array_pop rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_array_swap {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfArraySwapSpec xs m Q X) :
    rtR2Env "lcnf_array_swap" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_array_swap rtR2Env_sat xs m Q X h

theorem rtR2Env_lcnf_alloc {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfAllocRemSpec xs m Q X) : rtR2Env "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_alloc rtR2Env_sat_extern xs m Q X h

theorem rtR2Env_lcnf_free_obj {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lcnfFreeObjSpec xs m Q X) : rtR2Env "lcnf_free_obj" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_free_obj rtR2Env_sat_extern xs m Q X h

theorem rtR2Env_lcnf_dec_ref_cold {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []}
    {X : XPost} (h : lcnfDecRefColdSpec xs m Q X) :
    rtR2Env "lcnf_dec_ref_cold" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_dec_ref_cold rtR2Env_sat_extern xs m Q X h

theorem rtR2Env_lcnf_mark_persistent {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []}
    {X : XPost} (h : lcnfMarkPersistentSpec xs m Q X) :
    rtR2Env "lcnf_mark_persistent" [i64, i64] [] xs m Q X :=
  Runtime.Spec.Containers.has_lcnf_mark_persistent rtR2Env_sat_extern xs m Q X h

end LeanQbe.T.LeanLCNF

end
