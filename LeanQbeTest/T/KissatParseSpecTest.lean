/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.Parse
import LeanQbe.T.Examples.Kissat.Spec.Parse
import LeanQbe.T.Examples.Kissat.Proofs.Parse
import LeanQbe.T.Examples.Kissat.Proof.Parse.Spec
import LeanQbe.T.Examples.Kissat.Proof.Parse.Shim
import LeanQbe.T.Examples.Kissat.Proof.Parse.Cert

/-!
# Parity & Certificate Tests for `Parse` (`KissatParseSpecTest`)

Verifies:
1. `Spec.Parse.specs` and `Proof.Parse.Spec.specs` match `Src.Parse.fns` in length (`5`) and
   signatures, with `Nodup` names and `noExit = true`.
2. Both canonical (`Proofs.Parse.cert`) and legacy (`Proof.Parse.cert`, backed by
   `Proof.Parse.Shim.parse_cert`) `SegCert` certificates.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatParseSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-! ## 1. Table Length, Signature Parity, Uniqueness & `noExit` (`5` Functions) -/

theorem parse_specs_length :
    Spec.Parse.specs.length = Src.Parse.fns.length := rfl

theorem parse_specs_sigs :
    Spec.Parse.specs.map SpecEntry.sig = Src.Parse.fns.map Fn.sig := by decide

theorem parse_specs_nodup :
    (Spec.Parse.specs.map SpecEntry.name).Nodup := by decide

theorem parse_specs_noExit :
    Spec.Parse.specs.all SpecEntry.noExit = true := rfl

theorem legacy_parse_specs_length :
    Proof.Parse.Spec.specs.length = Src.Parse.fns.length := rfl

theorem legacy_parse_specs_sigs :
    Proof.Parse.Spec.specs.map SpecEntry.sig = Src.Parse.fns.map Fn.sig :=
  Proof.Parse.Spec.specs_sigs

theorem legacy_parse_specs_nodup :
    (Proof.Parse.Spec.specs.map SpecEntry.name).Nodup := Proof.Parse.Spec.specs_nodup

theorem legacy_parse_specs_noExit :
    (Proof.Parse.Spec.specs.all SpecEntry.noExit) = true := by decide

/-! ## 2. Canonical & Legacy `SegCert` Certificates -/

theorem canon_parse_cert :
    SegCert Proofs.Parse.deps Src.Parse.fns Spec.Parse.specs :=
  Proofs.Parse.cert

theorem legacy_parse_cert :
    SegCert Proof.Parse.Spec.deps Src.Parse.fns Proof.Parse.Spec.specs :=
  Proof.Parse.cert

/-! ## 3. Single-Line `#print axioms` (`<= std3`) -/

#print axioms parse_specs_length
#print axioms parse_specs_sigs
#print axioms parse_specs_nodup
#print axioms parse_specs_noExit
#print axioms legacy_parse_specs_length
#print axioms legacy_parse_specs_sigs
#print axioms legacy_parse_specs_nodup
#print axioms legacy_parse_specs_noExit
#print axioms canon_parse_cert
#print axioms legacy_parse_cert

end LeanQbeTest.T.KissatParseSpecTest
