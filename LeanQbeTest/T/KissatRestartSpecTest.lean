/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Restart
import LeanQbe.T.Examples.Kissat.Src.Restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restarting
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_restart
import LeanQbe.T.Examples.Kissat.Proofs.Restart.kissat_switch_search_mode
import LeanQbe.T.Examples.Kissat.Proof.Restart.Spec
import LeanQbe.T.Examples.Kissat.Proof.Restart.Shim
import LeanQbe.T.Examples.Kissat.Proof.Restart.Cert

/-!
# Parity & Certificate Axiom Audit for `Restart` (`KissatRestartSpecTest`)

Verifies:
1. `Spec.Restart.specs.length = 3 = Src.Restart.fns.length`, `Nodup`, and signature parity
   (`restart_specs_sigs`).
2. `Proofs.Restart.cert` (`Proofs.Restart.deps -> Src.Restart.fns -> Spec.Restart.specs`) and
   `Proof.Restart.cert` (`Proof.Restart.deps -> Src.Restart.fns -> Proof.Restart.Spec.specs`).
3. Single-line `#print axioms` (`<= std3`) for all `3` `Proofs.Restart.*_wp`, hub `has_*`,
   legacy `Shim.*_impl`, and both segment certificates.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatRestartSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem restart_specs_length_3 :
    Spec.Restart.specs.length = 3 := rfl

theorem restart_specs_length :
    Spec.Restart.specs.length = Src.Restart.fns.length := rfl

theorem restart_specs_sigs :
    Spec.Restart.specs.map SpecEntry.sig = Src.Restart.fns.map Fn.sig :=
  Proofs.Restart.specs_sigs

theorem restart_specs_nodup :
    (Spec.Restart.specs.map SpecEntry.name).Nodup :=
  Proofs.Restart.specs_nodup

theorem restart_legacy_specs_sigs :
    Proof.Restart.Spec.specs.map SpecEntry.sig = Src.Restart.fns.map Fn.sig :=
  Proof.Restart.specs_sigs

theorem restart_proofs_cert :
    SegCert Proofs.Restart.deps Src.Restart.fns Spec.Restart.specs :=
  Proofs.Restart.cert

theorem restart_legacy_cert :
    SegCert Proof.Restart.deps Src.Restart.fns Proof.Restart.Spec.specs :=
  Proof.Restart.cert

#print axioms restart_specs_length_3
#print axioms restart_specs_sigs
#print axioms restart_specs_nodup
#print axioms Proofs.Restart.kissat_restarting_wp
#print axioms Proofs.Restart.kissat_restart_wp
#print axioms Proofs.Restart.kissat_switch_search_mode_wp
#print axioms Proofs.Restart.has_kissat_restarting
#print axioms Proofs.Restart.has_kissat_restart
#print axioms Proofs.Restart.has_kissat_switch_search_mode
#print axioms restart_proofs_cert
#print axioms Proof.Restart.Shim.restarting_impl
#print axioms Proof.Restart.Shim.restart_impl
#print axioms Proof.Restart.Shim.switchMode_impl
#print axioms restart_legacy_cert

end LeanQbeTest.T.KissatRestartSpecTest
