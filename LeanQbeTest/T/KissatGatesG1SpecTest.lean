/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.GatesG1
import LeanQbe.T.Examples.Kissat.Src.Gates
import LeanQbe.T.Examples.Kissat.Proofs.GatesG1
import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
import LeanQbe.T.Examples.Kissat.Proof.Gates.ShimG1
import LeanQbe.T.Examples.Kissat.Proof.Gates.Cert

/-!
# Parity, Legacy Entailment & Certificate Axiom Audit for `Gates` G1 (`KissatGatesG1SpecTest`)

Verifies:
1. `Spec.GatesG1.specs.length = 8 = Proofs.GatesG1.g1Fns.length` and signature parity
   (`gatesG1_specs_sigs`).
2. `gatesG1_specRowsLe : SpecRowsLe (Proof.Gates.specs.take 8) Spec.GatesG1.specs` covering all
   `8/8` G1 (`M7`) rows in `Src.Gates.fns.take 8`.
3. `Proofs.GatesG1.cert` (`[] -> g1Fns -> Spec.GatesG1.specs`) and
   `Proof.Gates.cert` (`[] -> Src.Gates.fns -> Proof.Gates.specs`).
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatGatesG1SpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem gatesG1_specs_length_8 :
    Spec.GatesG1.specs.length = 8 := rfl

theorem gatesG1_specs_length :
    Spec.GatesG1.specs.length = Proofs.GatesG1.g1Fns.length := rfl

theorem gatesG1_specs_sigs :
    Spec.GatesG1.specs.map SpecEntry.sig = Proofs.GatesG1.g1Fns.map Fn.sig :=
  Proofs.GatesG1.specs_sigs

theorem gates_legacy_specs_sigs :
    Proof.Gates.specs.map SpecEntry.sig = Src.Gates.fns.map Fn.sig :=
  Proof.Gates.specs_sigs

theorem gatesG1_specRowsLe :
    SpecRowsLe (Proof.Gates.specs.take 8) Spec.GatesG1.specs :=
  Proof.Gates.ShimG1.g1_specRowsLe

theorem gatesG1_proofs_cert :
    SegCert [] Proofs.GatesG1.g1Fns Spec.GatesG1.specs :=
  Proofs.GatesG1.cert

theorem gates_legacy_cert :
    SegCert [] Src.Gates.fns Proof.Gates.specs :=
  Proof.Gates.cert

#print axioms gatesG1_specs_length_8
#print axioms gatesG1_specs_sigs
#print axioms Proof.Gates.ShimG1.findEquivGateFallback_legacy_le
#print axioms Proof.Gates.ShimG1.findAndGateFallback_legacy_le
#print axioms Proof.Gates.ShimG1.getTernaryClause_legacy_le
#print axioms Proof.Gates.ShimG1.matchTernaryClauseFallback_legacy_le
#print axioms Proof.Gates.ShimG1.findIteGateSideFallback_legacy_le
#print axioms Proof.Gates.ShimG1.findIfThenElseGateFallback_legacy_le
#print axioms Proof.Gates.ShimG1.xorGatePattern_legacy_le
#print axioms Proof.Gates.ShimG1.findXorGate_legacy_le
#print axioms gatesG1_specRowsLe
#print axioms gatesG1_proofs_cert
#print axioms gates_legacy_cert

end LeanQbeTest.T.KissatGatesG1SpecTest
