/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Gates
import LeanQbe.T.Examples.Kissat.Src.Gates
import LeanQbe.T.Examples.Kissat.Proofs.Gates
import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
import LeanQbe.T.Examples.Kissat.Proof.Gates.ShimG1
import LeanQbe.T.Examples.Kissat.Proof.Gates.ShimG2
import LeanQbe.T.Examples.Kissat.Proof.Gates.Cert

/-!
# Parity, Legacy Entailment & Certificate Axiom Audit for `Gates` (`KissatGatesG2SpecTest`)

Verifies:
1. `Spec.Gates.specs.length = 13 = Src.Gates.fns.length` and full signature parity
   (`gates_specs_sigs`).
2. `gatesG2_specRowsLe : SpecRowsLe (Proof.Gates.specs.drop 8) (Spec.Gates.specs.drop 8)` and
   full `gates_specRowsLe : SpecRowsLe Proof.Gates.specs Spec.Gates.specs` covering all `13/13`
   rows in `Src.Gates.fns`.
3. `Proofs.Gates.cert` (`[] -> Src.Gates.fns -> Spec.Gates.specs`) and
   `Proof.Gates.cert` (`[] -> Src.Gates.fns -> Proof.Gates.specs`).
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatGatesG2SpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem gates_specs_length_13 :
    Spec.Gates.specs.length = 13 := rfl

theorem gates_specs_length :
    Spec.Gates.specs.length = Src.Gates.fns.length := rfl

theorem gates_specs_sigs :
    Spec.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig :=
  Proofs.Gates.specs_sigs

theorem gates_legacy_specs_sigs :
    Proof.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig :=
  Proof.Gates.specs_sigs

theorem gatesG2_specRowsLe :
    SpecRowsLe (Proof.Gates.specs.drop 8) (Spec.Gates.specs.drop 8) :=
  Proof.Gates.ShimG2.g2_specRowsLe

theorem gates_specRowsLe :
    SpecRowsLe Proof.Gates.specs Spec.Gates.specs :=
  Proof.Gates.ShimG2.gates_specRowsLe

theorem gates_proofs_cert :
    SegCert [] Src.Gates.fns Spec.Gates.specs :=
  Proofs.Gates.cert

theorem gates_legacy_cert :
    SegCert [] Src.Gates.fns Proof.Gates.specs :=
  Proof.Gates.cert

#print axioms gates_specs_length_13
#print axioms gates_specs_sigs
#print axioms Proof.Gates.ShimG2.findEquivalenceGate_legacy_le
#print axioms Proof.Gates.ShimG2.findAndGate_legacy_le
#print axioms Proof.Gates.ShimG2.matchTernaryClause_legacy_le
#print axioms Proof.Gates.ShimG2.findIteGateSide_legacy_le
#print axioms Proof.Gates.ShimG2.findIfThenElseGate_legacy_le
#print axioms gatesG2_specRowsLe
#print axioms gates_specRowsLe
#print axioms gates_proofs_cert
#print axioms gates_legacy_cert

end LeanQbeTest.T.KissatGatesG2SpecTest
