/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Kitten
import LeanQbe.T.Examples.Kissat.Spec.Kitten.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Kitten
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Cert
import LeanQbe.T.Examples.Kissat.Src.Kitten

/-!
# K2 Spec, Full `14`-Row FrameCalc Certificate & Legacy Shim Verification (`KissatKittenK2SpecTest`)

Verifies:
1. `Spec.Kitten.specs` remains untouched at its `4`-row CEC public boundary.
2. `Spec.Kitten.allSpecs` has `14` rows (`Nodup`, `noExit := true`, signature parity with
   `Src.Kitten.fns`, and `Spec.XFree` on every row).
3. Both `Proofs.Kitten.cert` (`SegCert [] Src.Kitten.fns Spec.Kitten.allSpecs`) and
   `Proof.Kitten.cert` (`SegCert Spec.deps Src.Kitten.fns Spec.specs`) typecheck with only
   standard axioms (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatKittenK2SpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem cec_public_specs_length : Spec.Kitten.specs.length = 4 := rfl

theorem allSpecs_length : Spec.Kitten.allSpecs.length = 14 := rfl

theorem allSpecs_fn_length :
    Spec.Kitten.allSpecs.length = Src.Kitten.fns.length := rfl

theorem allSpecs_sigs :
    Spec.Kitten.allSpecs.map SpecEntry.sig = Src.Kitten.fns.map Fn.sig := rfl

theorem allSpecs_nodup : (Spec.Kitten.allSpecs.map SpecEntry.name).Nodup := by decide

theorem allSpecs_noExit : Spec.Kitten.allSpecs.all SpecEntry.noExit = true := rfl

theorem allSpecs_xfree : ∀ e ∈ Spec.Kitten.allSpecs, Spec.XFree e.spec := by
  intro e he
  simp only [Spec.Kitten.allSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> xfree

theorem k2_proofs_cert_ok : SegCert [] Src.Kitten.fns Spec.Kitten.allSpecs :=
  Proofs.Kitten.cert

theorem k2_legacy_cert_ok :
    SegCert Proof.Kitten.Spec.deps Src.Kitten.fns Proof.Kitten.Spec.specs :=
  Proof.Kitten.cert

#print axioms allSpecs_xfree
#print axioms LeanQbe.T.Examples.Kissat.Proofs.Kitten.cert
#print axioms LeanQbe.T.Examples.Kissat.Proof.Kitten.cert

end LeanQbeTest.T.KissatKittenK2SpecTest
