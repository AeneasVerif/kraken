/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0RtProofCommon
import LeanQbe.T.LeanLCNF.LcnfC0RtProofM0a
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_mark_persistent
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Rt.lcnf_dec_ref_cold

/-!
# Legacy Compatibility Shell for `LcnfC0RtProofM0b`

Delegates `lcnf_mark_persistent_wp` and `lcnf_dec_ref_cold_wp` to `Runtime.Proofs.Rt.*`,
preserving `rtC0Env_*_wp` and `rtR0Mod_ok`. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

theorem lcnf_mark_persistent_wp (Γ : Env) :
    ∀ (xs : Tup Val lcnf_mark_persistent.as) (m : Mem 64)
      (Q : Post lcnf_mark_persistent.rs) (X : XPost),
    lcnfMarkPersistentSpec xs m Q X → Func.wp Γ lcnf_mark_persistent.body xs m Q X :=
  Runtime.Proofs.Rt.lcnf_mark_persistent_wp Γ

theorem rtC0Env_mark_persistent_wp : ∀ xs m Q X,
    lcnfMarkPersistentSpec xs m Q X → Func.wp rtC0Env lcnf_mark_persistent.body xs m Q X :=
  lcnf_mark_persistent_wp rtC0Env

theorem lcnf_dec_ref_cold_wp (Γ : Env)
    (hFree : ∀ xs m Q X, lcnfFreeObjSpec xs m Q X → Γ "lcnf_free_obj" [i64, i64] [] xs m Q X) :
    ∀ (xs : Tup Val lcnf_dec_ref_cold.as) (m : Mem 64)
      (Q : Post lcnf_dec_ref_cold.rs) (X : XPost),
    lcnfDecRefColdSpec xs m Q X → Func.wp Γ lcnf_dec_ref_cold.body xs m Q X :=
  Runtime.Proofs.Rt.lcnf_dec_ref_cold_wp Γ hFree

theorem rtC0Env_dec_ref_cold_wp : ∀ xs m Q X,
    lcnfDecRefColdSpec xs m Q X → Func.wp rtC0Env lcnf_dec_ref_cold.body xs m Q X :=
  lcnf_dec_ref_cold_wp rtC0Env rtC0Env_free_obj

/-- Whole-module soundness proof for the Phase R0 runtime module `rtR0Mod` under `rtC0Env`. -/
theorem rtR0Mod_ok : ModuleOk rtC0Env rtR0Mod := by
  refine Module.moduleOk_of_checkAcyclic rtR0Mod_checkAcyclic rtR0Mod_wf ?_
  intro fn hfn xs m Q X hspec; dsimp only [rtC0Env, rtC0SpecEntries] at hspec
  simp only [rtR0Mod, rtR0_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl <;> (
    try simp (disch := decide) only [Env.ofTable_cons_ne] at hspec
    rw [Env.ofTable_cons_self] at hspec; dsimp only [SpecEntry.ofFn] at hspec)
  · exact lcnf_alloc_wp rtC0Env xs m Q X hspec
  · exact lcnf_free_obj_wp rtC0Env xs m Q X hspec
  · exact rtC0Env_dec_ref_cold_wp xs m Q X hspec
  · exact rtC0Env_mark_persistent_wp xs m Q X hspec
  · exact lcnf_clo_under_wp rtC0Env rtC0Env_alloc rtC0Env_free_obj xs m Q X hspec

end LeanQbe.T.LeanLCNF
