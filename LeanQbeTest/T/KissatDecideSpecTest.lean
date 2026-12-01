/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Decide
import LeanQbe.T.Examples.Kissat.Src.Decide
import LeanQbe.T.Examples.Kissat.Proofs.Decide
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_decision_variable
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision_level
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_next_random_decision
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide_core
import LeanQbe.T.Examples.Kissat.Proofs.Decide.kissat_decide
import LeanQbe.T.Examples.Kissat.Proof.Decide.Spec
import LeanQbe.T.Examples.Kissat.Proof.Decide.Shim
import LeanQbe.T.Examples.Kissat.Proof.Decide.Cert

/-!
# Parity & Certificate Axiom Audit for `Decide` (`KissatDecideSpecTest`)

Verifies:
1. `Spec.Decide.specs.length = 5 = Src.Decide.fns.length`, `Nodup`, and signature parity
   (`decide_specs_sigs`).
2. `Proofs.Decide.cert` (`Proofs.Decide.deps -> Src.Decide.fns -> Spec.Decide.specs`) and
   `Proof.Decide.cert` (`Proof.Decide.deps -> Src.Decide.fns -> Proof.Decide.Spec.specs`).
3. Single-line `#print axioms` (`<= std3`) for all `5` `Proofs.Decide.*_wp`, hub `has_*`,
   legacy `Shim.*_impl`, and both segment certificates.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatDecideSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem decide_specs_length_5 :
    Spec.Decide.specs.length = 5 := rfl

theorem decide_specs_length :
    Spec.Decide.specs.length = Src.Decide.fns.length := rfl

theorem decide_specs_sigs :
    Spec.Decide.specs.map SpecEntry.sig = Src.Decide.fns.map Fn.sig :=
  Proofs.Decide.specs_sigs

theorem decide_specs_nodup :
    (Spec.Decide.specs.map SpecEntry.name).Nodup :=
  Proofs.Decide.specs_nodup

theorem decide_legacy_specs_sigs :
    Proof.Decide.Spec.specs.map SpecEntry.sig = Src.Decide.fns.map Fn.sig :=
  Proof.Decide.specs_sigs

theorem decide_proofs_cert :
    SegCert Proofs.Decide.deps Src.Decide.fns Spec.Decide.specs :=
  Proofs.Decide.cert

theorem decide_legacy_cert :
    SegCert Proof.Decide.deps Src.Decide.fns Proof.Decide.Spec.specs :=
  Proof.Decide.cert

#print axioms decide_specs_length_5
#print axioms decide_specs_sigs
#print axioms decide_specs_nodup
#print axioms Proofs.Decide.kissat_next_decision_variable_wp
#print axioms Proofs.Decide.kissat_next_random_decision_level_wp
#print axioms Proofs.Decide.kissat_next_random_decision_wp
#print axioms Proofs.Decide.kissat_decide_core_wp
#print axioms Proofs.Decide.kissat_decide_wp
#print axioms Proofs.Decide.has_kissat_next_decision_variable
#print axioms Proofs.Decide.has_kissat_next_random_decision_level
#print axioms Proofs.Decide.has_kissat_next_random_decision
#print axioms Proofs.Decide.has_kissat_decide_core
#print axioms Proofs.Decide.has_kissat_decide
#print axioms decide_proofs_cert
#print axioms Proof.Decide.Shim.nextDecVar_impl
#print axioms Proof.Decide.Shim.randecVarLvl_impl
#print axioms Proof.Decide.Shim.randecVar_impl
#print axioms Proof.Decide.Shim.decideCore_impl
#print axioms Proof.Decide.Shim.decide_impl
#print axioms decide_legacy_cert

end LeanQbeTest.T.KissatDecideSpecTest
