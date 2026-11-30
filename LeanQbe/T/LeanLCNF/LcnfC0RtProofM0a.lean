/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0RtProofCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_alloc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_free_obj
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_clo_under

/-!
# Legacy Compatibility Shell for `LcnfC0RtProofM0a`
Delegates M0a WP theorems to `Runtime.Proofs.Rt.*` and keeps `rtC0M0a*`/`rtR0ModM0a_ok`.
Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false
public section
namespace LeanQbe.T.LeanLCNF
open LeanQbe.T

theorem lcnf_alloc_rem_wp (Γ : Env) :
    ∀ xs m Q X, lcnfAllocRemSpec xs m Q X → Func.wp Γ lcnf_alloc_body xs m Q X :=
  Runtime.Proofs.Rt.lcnf_alloc_rem_wp Γ
theorem lcnf_alloc_wp (Γ : Env) :
    ∀ xs m Q X, lcnfAllocSpec xs m Q X → Func.wp Γ lcnf_alloc_body xs m Q X :=
  Runtime.Proofs.Rt.lcnf_alloc_wp Γ
theorem lcnf_free_obj_wp (Γ : Env) :
    ∀ (xs : Tup Val lcnf_free_obj.as) (m : Mem 64) (Q : Post lcnf_free_obj.rs) (X : XPost),
    lcnfFreeObjSpec xs m Q X → Func.wp Γ lcnf_free_obj.body xs m Q X :=
  Runtime.Proofs.Rt.lcnf_free_obj_wp Γ
theorem lcnf_clo_under_wp (Γ : Env)
    (hAlloc : ∀ xs m Q X, lcnfAllocSpec xs m Q X → Γ "lcnf_alloc" [i64, i64] [i64] xs m Q X)
    (hFree : ∀ xs m Q X, lcnfFreeObjSpec xs m Q X → Γ "lcnf_free_obj" [i64, i64] [] xs m Q X) :
    ∀ (xs : Tup Val lcnf_clo_under.as) (m : Mem 64) (Q : Post lcnf_clo_under.rs) (X : XPost),
    lcnfCloUnderSpec xs m Q X → Func.wp Γ lcnf_clo_under.body xs m Q X :=
  Runtime.Proofs.Rt.lcnf_clo_under_wp Γ hAlloc hFree

@[expose] def rtC0M0aSpecEntries : List SpecEntry :=
  [ SpecEntry.ofFn lcnf_alloc lcnfAllocSpec true, SpecEntry.ofFn lcnf_free_obj lcnfFreeObjSpec true
  , SpecEntry.ofFn lcnf_clo_under lcnfCloUnderSpec true ]
theorem rtC0M0aSpecEntries_nodup : (rtC0M0aSpecEntries.map SpecEntry.name).Nodup := by decide
@[expose] def rtC0M0aEnv : Env := Env.ofTable rtC0M0aSpecEntries
theorem rtC0M0aEnv_alloc : ∀ xs m Q X,
    lcnfAllocSpec xs m Q X → rtC0M0aEnv "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := SpecEntry.ofFn lcnf_alloc lcnfAllocSpec true)
    (by simp [rtC0M0aSpecEntries]) rtC0M0aSpecEntries_nodup h
theorem rtC0M0aEnv_free_obj : ∀ xs m Q X,
    lcnfFreeObjSpec xs m Q X → rtC0M0aEnv "lcnf_free_obj" [i64, i64] [] xs m Q X :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := SpecEntry.ofFn lcnf_free_obj lcnfFreeObjSpec true)
    (by simp [rtC0M0aSpecEntries]) rtC0M0aSpecEntries_nodup h
theorem rtC0M0aEnv_clo_under : ∀ xs m Q X,
    lcnfCloUnderSpec xs m Q X → rtC0M0aEnv "lcnf_clo_under" [i64, i64, i64] [i64] xs m Q X :=
  fun _ _ _ _ h => Env.ofTable_of_mem (e := SpecEntry.ofFn lcnf_clo_under lcnfCloUnderSpec true)
    (by simp [rtC0M0aSpecEntries]) rtC0M0aSpecEntries_nodup h
@[expose] def rtR0ModM0a : Module :=
  { fns := [lcnf_alloc, lcnf_free_obj, lcnf_clo_under], exits := ["lcnf_panic"] }
theorem rtR0ModM0a_checkAcyclic : rtR0ModM0a.checkAcyclic = true := by decide
theorem rtR0ModM0a_ok : ModuleOk rtC0M0aEnv rtR0ModM0a := by
  refine Env.ofTable_moduleOk rtR0ModM0a_checkAcyclic
    ⟨lcnf_alloc_wf, lcnf_free_obj_wf, lcnf_clo_under_wf, trivial⟩ ?_
  exact ⟨⟨⟨rfl, rfl, rfl⟩, lcnf_alloc_wp rtC0M0aEnv⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_free_obj_wp rtC0M0aEnv⟩,
    ⟨⟨rfl, rfl, rfl⟩, lcnf_clo_under_wp rtC0M0aEnv rtC0M0aEnv_alloc rtC0M0aEnv_free_obj⟩, trivial⟩
theorem rtC0Env_clo_under_wp : ∀ xs m Q X,
    lcnfCloUnderSpec xs m Q X → Func.wp rtC0Env lcnf_clo_under.body xs m Q X :=
  lcnf_clo_under_wp rtC0Env rtC0Env_alloc rtC0Env_free_obj

end LeanQbe.T.LeanLCNF
