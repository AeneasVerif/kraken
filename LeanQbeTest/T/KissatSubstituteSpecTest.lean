/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.Substitute
import LeanQbe.T.Examples.Kissat.Spec.Substitute
import LeanQbe.T.Examples.Kissat.Proofs.Substitute
import LeanQbe.T.Examples.Kissat.Proof.Substitute.Spec
import LeanQbe.T.Examples.Kissat.Proof.Substitute.Shim
import LeanQbe.T.Examples.Kissat.Proof.Substitute.Cert

/-!
# Parity & Certificate Tests for `Substitute` (`KissatSubstituteSpecTest`)

Verifies:
1. `Spec.Substitute.specs` and `Proof.Substitute.Spec.specs` match `Src.Substitute.fns` in length
   (`6`) and signatures, with `Nodup` names and `noExit = true`.
2. Both canonical (`Proofs.Substitute.cert`) and legacy (`Proof.Substitute.cert`, backed by
   `Proof.Substitute.Shim.substitute_cert`) `SegCert` certificates.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatSubstituteSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-! ## 1. Table Length, Signature Parity, Uniqueness & `noExit` (`6` Functions) -/

theorem substitute_specs_length :
    Spec.Substitute.specs.length = Src.Substitute.fns.length := rfl

theorem substitute_specs_sigs :
    Spec.Substitute.specs.map SpecEntry.sig = Src.Substitute.fns.map Fn.sig := rfl

theorem substitute_specs_nodup :
    (Spec.Substitute.specs.map SpecEntry.name).Nodup := by decide

theorem substitute_specs_noExit :
    Spec.Substitute.specs.all SpecEntry.noExit = true := rfl

theorem legacy_substitute_specs_length :
    Proof.Substitute.Spec.specs.length = Src.Substitute.fns.length := rfl

theorem legacy_substitute_specs_sigs :
    Proof.Substitute.Spec.specs.map SpecEntry.sig = Src.Substitute.fns.map Fn.sig := rfl

theorem legacy_substitute_specs_nodup :
    (Proof.Substitute.Spec.specs.map SpecEntry.name).Nodup := Proof.Substitute.Spec.specs_nodup

theorem legacy_substitute_specs_noExit :
    Proof.Substitute.Spec.specs.all SpecEntry.noExit = true := Proof.Substitute.Spec.specs_noExit

/-! ## 2. Canonical & Legacy `SegCert` Certificates -/

theorem canon_substitute_cert :
    SegCert Proofs.Substitute.deps Src.Substitute.fns Spec.Substitute.specs :=
  Proofs.Substitute.cert

theorem legacy_substitute_cert :
    SegCert Proof.Substitute.Spec.deps Src.Substitute.fns Proof.Substitute.Spec.specs :=
  Proof.Substitute.cert

/-! ## 3. Single-Line `#print axioms` (`<= std3`) -/

#print axioms substitute_specs_length
#print axioms substitute_specs_sigs
#print axioms substitute_specs_nodup
#print axioms substitute_specs_noExit
#print axioms legacy_substitute_specs_length
#print axioms legacy_substitute_specs_sigs
#print axioms legacy_substitute_specs_nodup
#print axioms legacy_substitute_specs_noExit
#print axioms canon_substitute_cert
#print axioms legacy_substitute_cert

end LeanQbeTest.T.KissatSubstituteSpecTest
