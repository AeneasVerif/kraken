/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Compact
import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap_sift
import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact_heap
import LeanQbe.T.Examples.Kissat.Src.Compact
import LeanQbe.T.Examples.Kissat.Proof.Compact.Spec
import LeanQbe.T.Examples.Kissat.Proof.Compact.ShimA
import LeanQbe.T.Examples.Kissat.Proof.Compact.Cert
import LeanQbe.T.Examples.Kissat.Proofs.CompactA
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_variables
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_queue
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap_sift
import LeanQbe.T.Examples.Kissat.Proofs.Compact.kissat_compact_heap

/-!
# Canonical `Compact-A` Certificate & Bridge Verification (`KissatCompactASpecTest`)

Verifies:
1. Canonical `FrameCalc` hub `Proofs.CompactA`: `5`-function segment length,
   `specsA_sigs`, `specsA_nodup`, `specsA_noExit`, `specsA_xfree`, `specsA_subset`,
   `fnsA_subset`, `deps = []`, and `Proofs.CompactA.certA : SegCert deps fnsA specsA`.
2. Rewired legacy segment certificate `Proof.Compact.cert` and all `5` thin
   `Proof.Compact.ShimA.kissat_compact_*_wp` bridges.
3. Non-vacuous witnesses for `CompactQueueOk`, `CompactHeapOk`, and
   `compactVarsUpdHdr` shrink/keep behavior.
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatCompactASpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-! ## 1. Canonical Hub & Certificate Parity (`5` Functions) -/

theorem compactA_deps_empty : Proofs.Compact.deps = [] := rfl

theorem compactA_fns_length : Proofs.CompactA.fnsA.length = 5 := rfl

theorem compactA_specs_length : Proofs.CompactA.specsA.length = 5 := rfl

theorem compactA_specs_sigs :
    Proofs.CompactA.specsA.map SpecEntry.sig = Proofs.CompactA.fnsA.map Fn.sig :=
  Proofs.CompactA.specsA_sigs

theorem compactA_fns_subset : Proofs.CompactA.fnsA ⊆ Src.Compact.fns :=
  Proofs.CompactA.fnsA_subset

theorem compactA_specs_nodup : (Proofs.CompactA.specsA.map SpecEntry.name).Nodup :=
  Proofs.CompactA.specsA_nodup

theorem compactA_specs_noExit :
    Proofs.CompactA.specsA.all SpecEntry.noExit = true :=
  Proofs.CompactA.specsA_noExit

theorem compactA_specs_xfree (e : SpecEntry)
    (he : e ∈ Proofs.CompactA.specsA) : e.spec.XFree :=
  Proofs.CompactA.specsA_xfree e he

theorem compactA_specs_subset : Proofs.CompactA.specsA ⊆ Spec.Compact.specs :=
  Proofs.CompactA.specsA_subset

theorem compactA_cert :
    SegCert Proofs.Compact.deps Proofs.CompactA.fnsA Proofs.CompactA.specsA :=
  Proofs.CompactA.certA

theorem compact_legacy_cert :
    SegCert Proof.Compact.deps Src.Compact.fns Proof.Compact.Spec.specs :=
  Proof.Compact.cert

/-! ## 2. Canonical WP & ShimA Bridge Signatures -/

theorem compact_variables_wp_ok (Γ : Env) :
    ∀ a m Q X, compactVarsSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_variables_body a m Q X :=
  Proofs.Compact.kissat_compact_variables_wp Γ

theorem compact_queue_sift_wp_ok (Γ : Env) :
    ∀ a m Q X, compactSiftQSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_queue_sift_body a m Q X :=
  Proofs.Compact.kissat_compact_queue_sift_wp Γ

theorem compact_queue_wp_ok (Γ : Env)
    (hSiftQ : Γ.Has "kissat_compact_queue_sift" compactSiftQSpec) :
    ∀ a m Q X, compactQueueSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_queue_body a m Q X :=
  Proofs.Compact.kissat_compact_queue_wp Γ hSiftQ

theorem compact_heap_sift_wp_ok (Γ : Env) :
    ∀ a m Q X, compactSiftHSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_heap_sift_body a m Q X :=
  Proofs.Compact.kissat_compact_heap_sift_wp Γ

theorem compact_heap_wp_ok (Γ : Env)
    (hSiftH : Γ.Has "kissat_compact_heap_sift" compactSiftHSpec) :
    ∀ a m Q X, compactHeapSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_heap_body a m Q X :=
  Proofs.Compact.kissat_compact_heap_wp Γ hSiftH

theorem shimA_variables_wp_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactVarsSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_variables_body a m Q X :=
  Proof.Compact.ShimA.kissat_compact_variables_impl Γ

theorem shimA_queue_sift_wp_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactSiftQSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_queue_sift_body a m Q X :=
  Proof.Compact.ShimA.kissat_compact_queue_sift_impl Γ

theorem shimA_queue_wp_ok (Γ : Env)
    (hSiftQ : Γ.Has "kissat_compact_queue_sift" Proof.Compact.Spec.compactSiftQSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactHeurSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_queue_body a m Q X :=
  Proof.Compact.ShimA.kissat_compact_queue_impl Γ hSiftQ

theorem shimA_heap_sift_wp_ok (Γ : Env) :
    ∀ a m Q X, Proof.Compact.Spec.compactSiftHSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_heap_sift_body a m Q X :=
  Proof.Compact.ShimA.kissat_compact_heap_sift_impl Γ

theorem shimA_heap_wp_ok (Γ : Env)
    (hSiftH : Γ.Has "kissat_compact_heap_sift" Proof.Compact.Spec.compactSiftHSpec) :
    ∀ a m Q X, Proof.Compact.Spec.compactHeurSpec a m Q X →
      Func.wp Γ Src.Compact.kissat_compact_heap_body a m Q X :=
  Proof.Compact.ShimA.kissat_compact_heap_impl Γ hSiftH

/-! ## 3. Non-Vacuous Domain & Header Update Witnesses -/

theorem compactQueueOk_witness :
    CompactQueueOk 2#64 (List.replicate 4 0#32) (List.replicate 4 0#32)
      (List.replicate 4 0#32) (List.replicate 4 0#32) := by
  exact ⟨by decide, by simp, by simp, by simp, by simp⟩

theorem compactHeapOk_witness :
    CompactHeapOk 2#64 (List.replicate 4 0#64) (List.replicate 4 0#32)
      (List.replicate 4 0#32) := by
  exact ⟨by decide, by simp, by simp, by simp⟩

theorem compactVarsUpdHdr_shrink_witness (h : FullHdr)
    (hmv : h.d.mv = 10#64) (hmax : h.max_vars = 20#64) :
    let h' := compactVarsUpdHdr h 4#64 1#64 2#64
    h'.d.mv = 4#64 ∧ h'.bva_cap = 16#64 ∧ h'.target_assigned = 1#64 := by
  dsimp only [compactVarsUpdHdr]
  rw [hmv]
  simp [hmax]

theorem compactVarsUpdHdr_keep_witness (h : FullHdr)
    (hmv : h.d.mv = 10#64) (hbva : h.bva_cap = 10#64) :
    let h' := compactVarsUpdHdr h 12#64 1#64 2#64
    h'.d.mv = 10#64 ∧ h'.bva_cap = 10#64 ∧ h'.best_assigned = 2#64 := by
  dsimp only [compactVarsUpdHdr]
  rw [hmv]
  simp [hmv, hbva]

/-! ## 4. Single-Line `#print axioms` (`<= std3`) -/

#print axioms compactA_cert
#print axioms compact_legacy_cert
#print axioms compact_variables_wp_ok
#print axioms compact_queue_sift_wp_ok
#print axioms compact_queue_wp_ok
#print axioms compact_heap_sift_wp_ok
#print axioms compact_heap_wp_ok
#print axioms shimA_variables_wp_ok
#print axioms shimA_queue_sift_wp_ok
#print axioms shimA_queue_wp_ok
#print axioms shimA_heap_sift_wp_ok
#print axioms shimA_heap_wp_ok
#print axioms compactQueueOk_witness
#print axioms compactHeapOk_witness
#print axioms compactVarsUpdHdr_shrink_witness
#print axioms compactVarsUpdHdr_keep_witness

end LeanQbeTest.T.KissatCompactASpecTest
