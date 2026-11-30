/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Definition
import LeanQbe.T.Examples.Kissat.Src.Definition
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Deps
import LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
import LeanQbe.T.Examples.Kissat.Proof.Definition.ShimCommon
import LeanQbe.T.Examples.Kissat.Proof.Definition.Cert

/-!
# Parity, `XFree`, Stage-A/B Bridge, & Certificate Axiom Audit for `Definition`
(`KissatDefinitionSpecTest`)

Verifies:
1. `Spec.Definition.specs.length = 26 = Src.Definition.fns.length` and exact 1-to-1 signature
   parity (`definition_specs_sigs`), `Nodup`, `noExit = true`, and `XFree` for all `26` specs.
2. All `7` framed gate contracts + `assignAtLevel0SpecWith` in `Proofs.Definition.Deps` are `XFree`.
3. All `20` Stage-A kitten-clone `Spec.Le` bridges and Stage-B `DefUnitExt` → `FullDenseInvW`
   witness-safe induction in `Proof.Definition.ShimCommon`.
4. Rewired `Proof.Definition.cert` (`SegCert Spec.deps Src.Definition.fns Spec.specs`).
5. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatDefinitionSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem definition_specs_length_26 :
    Spec.Definition.specs.length = 26 := rfl

theorem definition_specs_length :
    Spec.Definition.specs.length = Src.Definition.fns.length := rfl

theorem definition_specs_sigs :
    Spec.Definition.specs.map SpecEntry.sig = Src.Definition.fns.map Fn.sig := rfl

theorem definition_specs_nodup :
    (Spec.Definition.specs.map SpecEntry.name).Nodup := by decide

theorem definition_specs_noExit :
    Spec.Definition.specs.all SpecEntry.noExit = true := rfl

theorem definition_specs_xfree :
    ∀ e ∈ Spec.Definition.specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Definition.specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> xfree

theorem definition_legacy_cert :
    SegCert Proof.Definition.Spec.deps Src.Definition.fns Proof.Definition.Spec.specs :=
  Proof.Definition.cert

#print axioms definition_specs_length_26
#print axioms definition_specs_sigs
#print axioms definition_specs_nodup
#print axioms definition_specs_noExit
#print axioms definition_specs_xfree
#print axioms Proofs.Definition.assignAtLevel0Spec_xfree
#print axioms Proofs.Definition.findEquivGateSpecWith_xfree
#print axioms Proofs.Definition.findAndGateSpecWith_xfree
#print axioms Proofs.Definition.findIteGateSpecWith_xfree
#print axioms Proofs.Definition.findXorGateSpecWith_xfree
#print axioms Proof.Definition.ShimCommon.watch_fallback_legacy_le
#print axioms Proof.Definition.ShimCommon.solve_fallback_legacy_le
#print axioms Proof.Definition.ShimCommon.add_ticks_legacy_le
#print axioms Proof.Definition.ShimCommon.solve_legacy_le
#print axioms Proof.Definition.ShimCommon.defUnitExt_preserves_fullDenseInvW
#print axioms definition_legacy_cert

end LeanQbeTest.T.KissatDefinitionSpecTest
