/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Limits
import LeanQbe.T.Examples.Kissat.Src.Limits
import LeanQbe.T.Examples.Kissat.Proofs.Limits
import LeanQbe.T.Examples.Kissat.Proof.Limits.Spec
import LeanQbe.T.Examples.Kissat.Proof.Limits.Shim
import LeanQbe.T.Examples.Kissat.Proof.Limits.Cert

/-!
# Parity, Legacy Entailment & Certificate Axiom Audit for `Limits` (`KissatLimitsSpecTest`)

Verifies:
1. `Spec.Limits.specs.length = 15 = Src.Limits.fns.length` and signature parity
   (`limits_specs_sigs`).
2. `limits_specRowsLe : SpecRowsLe Proof.Limits.Spec.specs Spec.Limits.specs` covering all `15/15`
   rows in `Src.Limits.fns`.
3. `Proofs.Limits.cert` (`Spec.Float64.specs -> Src.Limits.fns -> Spec.Limits.specs`) and
   `Proof.Limits.cert` (`Proof.Float64.Spec.specs -> Src.Limits.fns -> Proof.Limits.Spec.specs`).
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatLimitsSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem limits_specs_length_15 :
    Spec.Limits.specs.length = 15 := rfl

theorem limits_specs_length :
    Spec.Limits.specs.length = Src.Limits.fns.length := rfl

theorem limits_specs_sigs :
    Spec.Limits.specs.map SpecEntry.sig = Src.Limits.fns.map Fn.sig :=
  Proofs.Limits.specs_sigs

theorem limits_legacy_specs_sigs :
    Proof.Limits.Spec.specs.map SpecEntry.sig = Src.Limits.fns.map Fn.sig :=
  Proof.Limits.Spec.specs_sigs

theorem limits_specRowsLe :
    SpecRowsLe Proof.Limits.Spec.specs Spec.Limits.specs :=
  Proof.Limits.Shim.limits_specRowsLe

theorem limits_proofs_cert :
    SegCert Spec.Float64.specs Src.Limits.fns Spec.Limits.specs :=
  Proofs.Limits.cert

theorem limits_legacy_cert :
    SegCert Proof.Float64.Spec.specs Src.Limits.fns Proof.Limits.Spec.specs :=
  Proof.Limits.cert

#print axioms limits_specs_length_15
#print axioms limits_specs_sigs
#print axioms Proof.Limits.Shim.tickReluctant_legacy_le
#print axioms Proof.Limits.Shim.scaleDeltaProbe_legacy_le
#print axioms Proof.Limits.Shim.updateSmooth_legacy_le
#print axioms Proof.Limits.Shim.scaleDelta_legacy_le
#print axioms Proof.Limits.Shim.elimDeltaTicks_legacy_le
#print axioms Proof.Limits.Shim.lcgNext_legacy_le
#print axioms Proof.Limits.Shim.extGet64_legacy_le
#print axioms Proof.Limits.Shim.extSet64_legacy_le
#print axioms Proof.Limits.Shim.modeStateInit_legacy_le
#print axioms Proof.Limits.Shim.swapAverages_legacy_le
#print axioms limits_specRowsLe
#print axioms limits_proofs_cert
#print axioms limits_legacy_cert

end LeanQbeTest.T.KissatLimitsSpecTest
