/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Clause
import LeanQbe.T.Examples.Kissat.Src.Clause
import LeanQbe.T.Examples.Kissat.Proofs.Clause
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Shim
import LeanQbe.T.Examples.Kissat.Proof.Clause.Cert

/-!
# Parity, Legacy Entailment & Certificate Axiom Audit for `Clause` (`KissatClauseSpecTest`)

Verifies:
1. `Spec.Clause.specs.length = 4 = Src.Clause.fns.length` and signature parity
   (`clause_specs_sigs`, `clause_legacy_specs_sigs`).
2. `Proofs.Clause.cert` (canonical FrameCalc segment certificate) and `Proof.Clause.cert`
   (legacy `FullMem`-bridged segment certificate via `Proof.Clause.Shim`).
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatClauseSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

theorem clause_specs_length_4 :
    Spec.Clause.specs.length = 4 := rfl

theorem clause_specs_length :
    Spec.Clause.specs.length = Src.Clause.fns.length := rfl

theorem clause_specs_sigs :
    Spec.Clause.specs.map SpecEntry.sig = Src.Clause.fns.map Fn.sig :=
  Proofs.Clause.specs_sigs

theorem clause_legacy_specs_sigs :
    Proof.Clause.Spec.specs.map SpecEntry.sig = Src.Clause.fns.map Fn.sig :=
  Proof.Clause.Spec.specs_sigs

theorem clause_proofs_cert :
    SegCert Proofs.Clause.deps Src.Clause.fns Spec.Clause.specs :=
  Proofs.Clause.cert

theorem clause_legacy_cert :
    SegCert Proof.Clause.Spec.deps Src.Clause.fns Proof.Clause.Spec.specs :=
  Proof.Clause.cert

#print axioms clause_specs_length_4
#print axioms clause_specs_sigs
#print axioms clause_legacy_specs_sigs
#print axioms Proofs.Clause.kissat_new_clause_wp
#print axioms Proofs.Clause.kissat_new_binary_clause_impl_wp
#print axioms Proofs.Clause.kissat_new_binary_clause_wp
#print axioms Proofs.Clause.kissat_assign_unit_wp
#print axioms Proof.Clause.Shim.addClause_legacy_le
#print axioms Proof.Clause.Shim.addBinImpl_legacy_le
#print axioms Proof.Clause.Shim.addBin_legacy_le
#print axioms Proof.Clause.Shim.addUnit_legacy_le
#print axioms clause_proofs_cert
#print axioms clause_legacy_cert

end LeanQbeTest.T.KissatClauseSpecTest
