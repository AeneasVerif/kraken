/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Kitten
import LeanQbe.T.Examples.Kissat.Spec.Kitten.Internal
import LeanQbe.T.Examples.Kissat.Proofs.KittenK1
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Cert
import LeanQbe.T.Examples.Kissat.Src.Kitten

/-!
# K1 Spec, FrameCalc Certificate & Legacy Shim Verification (`KissatKittenK1SpecTest`)

Verifies:
1. `Spec.Kitten.specs` remains untouched at its `4`-row CEC public boundary.
2. `Spec.Kitten.k1Specs` has `9` rows (`Nodup`, `noExit := true`, signature parity with
   `Proofs.Kitten.k1Fns ⊆ Src.Kitten.fns`, and `Spec.XFree` on every row).
3. Both `Proofs.Kitten.cert` (`SegCert [] k1Fns k1Specs`) and `Proof.Kitten.cert`
   (`SegCert Spec.deps Src.Kitten.fns Spec.specs`) typecheck with only standard axioms (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatKittenK1SpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem cec_public_specs_length : Spec.Kitten.specs.length = 4 := rfl

theorem k1Specs_length : Spec.Kitten.k1Specs.length = 9 := rfl

theorem k1Specs_fn_length :
    Spec.Kitten.k1Specs.length = Proofs.KittenK1.k1Fns.length := rfl

theorem k1Specs_sigs :
    Spec.Kitten.k1Specs.map SpecEntry.sig = Proofs.KittenK1.k1Fns.map Fn.sig := rfl

theorem k1Specs_nodup : (Spec.Kitten.k1Specs.map SpecEntry.name).Nodup := by decide

theorem k1Specs_noExit : Spec.Kitten.k1Specs.all SpecEntry.noExit = true := rfl

theorem k1Fns_in_src : ∀ f ∈ Proofs.KittenK1.k1Fns, f ∈ Src.Kitten.fns :=
  Proofs.KittenK1.k1Fns_subset

theorem k1Specs_xfree : ∀ e ∈ Spec.Kitten.k1Specs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Kitten.k1Specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> xfree

theorem k1_cert_ok : SegCert [] Proofs.KittenK1.k1Fns Spec.Kitten.k1Specs :=
  Proofs.KittenK1.cert

theorem legacy_cert_ok :
    SegCert Proof.Kitten.Spec.deps Src.Kitten.fns Proof.Kitten.Spec.specs :=
  Proof.Kitten.cert

#print axioms k1Specs_xfree
#print axioms LeanQbe.T.Examples.Kissat.Proofs.KittenK1.cert
#print axioms LeanQbe.T.Examples.Kissat.Proof.Kitten.cert

end LeanQbeTest.T.KissatKittenK1SpecTest
