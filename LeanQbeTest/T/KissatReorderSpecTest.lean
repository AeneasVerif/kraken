/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Reorder
import LeanQbe.T.Examples.Kissat.Src.Reorder
import LeanQbe.T.Examples.Kissat.Proofs.Reorder
import LeanQbe.T.Examples.Kissat.Proof.Reorder.Spec
import LeanQbe.T.Examples.Kissat.Proof.Reorder.Shim
import LeanQbe.T.Examples.Kissat.Proof.Reorder.Cert

/-!
# Parity, Legacy Entailment & Certificate Axiom Audit for `Reorder` (`KissatReorderSpecTest`)

Verifies:
1. `Spec.Reorder.specs.length = 3 = Src.Reorder.fns.length` and signature parity
   (`reorder_specs_sigs`, `reorder_legacy_specs_sigs`).
2. `Proof.Reorder.Shim.siftSpec_legacy_le` (`Proof.Reorder.Spec.siftSpec.Le` canonical
   `Spec.Reorder.reorderSiftSpec`).
3. `Proofs.Reorder.cert` (canonical FrameCalc segment certificate) and `Proof.Reorder.cert`
   (legacy `FullMem`-bridged segment certificate).
4. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatReorderSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem reorder_specs_length_3 :
    Spec.Reorder.specs.length = 3 := rfl

theorem reorder_specs_length :
    Spec.Reorder.specs.length = Src.Reorder.fns.length := rfl

theorem reorder_specs_sigs :
    Spec.Reorder.specs.map SpecEntry.sig = Src.Reorder.fns.map Fn.sig :=
  Proofs.Reorder.specs_sigs

theorem reorder_legacy_specs_sigs :
    Proof.Reorder.Spec.specs.map SpecEntry.sig = Src.Reorder.fns.map Fn.sig :=
  Proof.Reorder.specs_sigs

theorem reorder_sift_legacy_le :
    Proof.Reorder.Spec.siftSpec.Le Spec.Reorder.reorderSiftSpec :=
  Proof.Reorder.Shim.siftSpec_legacy_le

theorem reorder_proofs_cert :
    SegCert Proofs.Reorder.deps Src.Reorder.fns Spec.Reorder.specs :=
  Proofs.Reorder.cert

theorem reorder_legacy_cert :
    SegCert Proof.Reorder.deps Src.Reorder.fns Proof.Reorder.Spec.specs :=
  Proof.Reorder.cert

#print axioms reorder_specs_length_3
#print axioms reorder_specs_sigs
#print axioms reorder_legacy_specs_sigs
#print axioms reorder_sift_legacy_le
#print axioms Proofs.Reorder.kissat_reorder_sift_wp
#print axioms Proofs.Reorder.kissat_reorder_impl_wp
#print axioms Proofs.Reorder.kissat_reorder_wp
#print axioms reorder_proofs_cert
#print axioms reorder_legacy_cert

end LeanQbeTest.T.KissatReorderSpecTest
