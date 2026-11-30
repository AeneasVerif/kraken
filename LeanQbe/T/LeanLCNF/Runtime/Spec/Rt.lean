/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.RtState
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_free_obj
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_mark_persistent
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_clo_under
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Rt` (`Runtime.Spec.Rt`)

Re-exports all `5` per-function R0 runtime contracts (`lcnf_alloc`, `lcnf_free_obj`,
`lcnf_dec_ref_cold`, `lcnf_mark_persistent`, `lcnf_clo_under`) and defines `specs`
(unified `noExit = false`, matching `rtC0R0SpecEntries`), `specs_nodup`, `specs_xfree`,
`mem_*`, and name-keyed `has_*` over `Γ.Sat specs` via `Env.Sat.has_of_noExit_false`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib

/-- Canonical `5`-row unified `SpecEntry` table for `rtR0Mod` (`noExit = false`, progress-aware
`lcnfAllocRemSpec`). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩
  , ⟨"lcnf_clo_under", [i64, i64, i64], [i64], lcnfCloUnderSpec, false⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact lcnfAllocRemSpec_xfree
  · exact lcnfFreeObjSpec_xfree
  · exact lcnfDecRefColdSpec_xfree
  · exact lcnfMarkPersistentSpec_xfree
  · exact lcnfCloUnderSpec_xfree

theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ specs :=
  List.mem_cons_self

theorem mem_lcnf_free_obj :
    ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩ ∈ specs :=
  .tail _ List.mem_cons_self

theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ specs :=
  .tail _ (.tail _ List.mem_cons_self)

theorem mem_lcnf_mark_persistent :
    ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ List.mem_cons_self))

theorem mem_lcnf_clo_under :
    ⟨"lcnf_clo_under", [i64, i64, i64], [i64], lcnfCloUnderSpec, false⟩ ∈ specs :=
  .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

theorem has_lcnf_alloc_basic {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_alloc" lcnfAllocSpec :=
  (has_lcnf_alloc h).of_le lcnfAllocSpec_le_rem

theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_free_obj rfl

theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

theorem has_lcnf_mark_persistent {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_mark_persistent rfl

theorem has_lcnf_clo_under {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_clo_under" lcnfCloUnderSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_clo_under rfl

end LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

end
