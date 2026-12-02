/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Backtrack
import LeanQbe.T.Examples.Kissat.Src.Backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backtrack
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Shim
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Cert

/-!
# Parity, Legacy Entailment & Certificate Axiom Audit for `Backtrack` (`KissatBacktrackSpecTest`)

Verifies:
1. `Spec.Backtrack.specs.length = 6 = Src.Backtrack.fns.length` and signature parity
   (`backtrack_specs_sigs`, `backtrack_legacy_specs_sigs`).
2. Legacy-to-canonical entailments in `Proof.Backtrack.Shim`
   (`fullAssignLvlSpec_le`, `fullSaveTargetBestSpec_le`, `fullBacktrackRawSpec_le`).
3. `Proofs.Backtrack.cert` (canonical FrameCalc segment certificate) and
   `Proof.Backtrack.cert` (legacy `FullMem`-bridged segment certificate).
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatBacktrackSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem backtrack_specs_length_6 :
    Spec.Backtrack.specs.length = 6 := rfl

theorem backtrack_specs_length :
    Spec.Backtrack.specs.length = Src.Backtrack.fns.length := rfl

theorem backtrack_specs_sigs :
    Spec.Backtrack.specs.map SpecEntry.sig = Src.Backtrack.fns.map Fn.sig :=
  Proofs.Backtrack.specs_sigs

theorem backtrack_legacy_specs_sigs :
    Proof.Backtrack.Spec.specs.map SpecEntry.sig = Src.Backtrack.fns.map Fn.sig :=
  Proof.Backtrack.Spec.specs_sigs

theorem backtrack_assign_lvl_legacy_le :
    Proof.Spec.fullAssignLvlSpec.Le Spec.Backtrack.assignAtLevelSpec :=
  Proof.Backtrack.Shim.fullAssignLvlSpec_le

theorem backtrack_save_legacy_le :
    Proof.Spec.fullSaveTargetBestSpec.Le Spec.Backtrack.updateTargetAndBestPhasesSpec :=
  Proof.Backtrack.Shim.fullSaveTargetBestSpec_le

theorem backtrack_raw_legacy_le :
    Proof.Backtrack.Spec.fullBacktrackRawSpec.Le
      Spec.Backtrack.backtrackWithoutUpdatingPhasesSpec :=
  Proof.Backtrack.Shim.fullBacktrackRawSpec_le

theorem backtrack_proofs_cert :
    SegCert Proofs.Backtrack.deps Src.Backtrack.fns Spec.Backtrack.specs :=
  Proofs.Backtrack.cert

theorem backtrack_legacy_cert :
    SegCert Proof.Backtrack.Spec.deps Src.Backtrack.fns Proof.Backtrack.Spec.specs :=
  Proof.Backtrack.cert

#print axioms backtrack_specs_length_6
#print axioms backtrack_specs_sigs
#print axioms backtrack_legacy_specs_sigs
#print axioms backtrack_assign_lvl_legacy_le
#print axioms backtrack_save_legacy_le
#print axioms backtrack_raw_legacy_le
#print axioms Proofs.Backtrack.kissat_assign_at_level_wp
#print axioms Proofs.Backtrack.kissat_assign_wp
#print axioms Proofs.Backtrack.kissat_update_target_and_best_phases_wp
#print axioms Proofs.Backtrack.kissat_backtrack_without_updating_phases_wp
#print axioms Proofs.Backtrack.kissat_backtrack_wp
#print axioms Proofs.Backtrack.kissat_backtrack_after_conflict_wp
#print axioms backtrack_proofs_cert
#print axioms backtrack_legacy_cert

end LeanQbeTest.T.KissatBacktrackSpecTest
