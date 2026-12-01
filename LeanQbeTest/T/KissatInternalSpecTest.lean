/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Internal
import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal
import LeanQbe.T.Examples.Kissat.Proof.Internal.Spec
import LeanQbe.T.Examples.Kissat.Proof.Internal.Shim
import LeanQbe.T.Examples.Kissat.Proof.Internal.Cert

/-!
# Parity, FrameCalc Cert & Legacy Shim Axiom Audit for `Internal` (`KissatInternalSpecTest`)

Verifies:
1. `Spec.Internal.specs.length = 15 = Src.Internal.fns.length` and signature parity
   (`internal_specs_sigs`).
2. `Proofs.Internal.cert` (`Spec.Internal.deps -> Src.Internal.fns -> Spec.Internal.specs`) and
   `Proof.Internal.cert` (`Proof.Internal.Spec.deps -> Src.Internal.fns ->
   Proof.Internal.Spec.specs`).
3. Single-line `#print axioms` (`<= std3`) for all `6` tail shims and both certificates.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatInternalSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem internal_specs_length_15 :
    Spec.Internal.specs.length = 15 := rfl

theorem internal_specs_length :
    Spec.Internal.specs.length = Src.Internal.fns.length := rfl

theorem internal_specs_sigs :
    Spec.Internal.specs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig :=
  Proofs.Internal.specs_sigs

theorem internal_legacy_specs_sigs :
    Proof.Internal.Spec.specs.map SpecEntry.sig = Src.Internal.fns.map Fn.sig :=
  Proof.Internal.Spec.specs_sigs

theorem internal_proofs_cert :
    SegCert Spec.Internal.deps Src.Internal.fns Spec.Internal.specs :=
  Proofs.Internal.cert

theorem internal_legacy_cert :
    SegCert Proof.Internal.Spec.deps Src.Internal.fns Proof.Internal.Spec.specs :=
  Proof.Internal.cert

#print axioms internal_specs_length_15
#print axioms internal_specs_sigs
#print axioms Proof.Internal.Shim.kissat_init_state_impl_shim
#print axioms Proof.Internal.Shim.kissat_init_state_shim
#print axioms Proof.Internal.Shim.kissat_init_workspace_shim
#print axioms Proof.Internal.Shim.kissat_deactivate_variable_shim
#print axioms Proof.Internal.Shim.kissat_init_fresh_variable_shim
#print axioms Proof.Internal.Shim.kissat_classify_shim
#print axioms internal_proofs_cert
#print axioms internal_legacy_cert

end LeanQbeTest.T.KissatInternalSpecTest
