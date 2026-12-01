/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Src.Probe
import LeanQbe.T.Examples.Kissat.Spec.Probe
import LeanQbe.T.Examples.Kissat.Proofs.Probe
import LeanQbe.T.Examples.Kissat.Proof.Probe.Spec
import LeanQbe.T.Examples.Kissat.Proof.Probe.Shim
import LeanQbe.T.Examples.Kissat.Proof.Probe.Cert

/-!
# Parity & Certificate Tests for `Probe` (`KissatProbeSpecTest`)

Verifies:
1. `Spec.Probe.specs` and `Proof.Probe.Spec.specs` match `Src.Probe.fns` in length (`2`) and
   signatures, with `Nodup` names and `noExit = true`.
2. Both canonical (`Proofs.Probe.cert`) and legacy (`Proof.Probe.cert`, backed by
   `Proof.Probe.Shim.probe_cert`) `SegCert` certificates.
3. Single-line `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatProbeSpecTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat

/-! ## 1. Table Length, Signature Parity, Uniqueness & `noExit` (`2` Functions) -/

theorem probe_specs_length :
    Spec.Probe.specs.length = Src.Probe.fns.length := rfl

theorem probe_specs_sigs :
    Spec.Probe.specs.map SpecEntry.sig = Src.Probe.fns.map Fn.sig := rfl

theorem probe_specs_nodup :
    (Spec.Probe.specs.map SpecEntry.name).Nodup := by decide

theorem probe_specs_noExit :
    Spec.Probe.specs.all SpecEntry.noExit = true := rfl

theorem legacy_probe_specs_length :
    Proof.Probe.Spec.specs.length = Src.Probe.fns.length := rfl

theorem legacy_probe_specs_sigs :
    Proof.Probe.Spec.specs.map SpecEntry.sig = Src.Probe.fns.map Fn.sig := rfl

theorem legacy_probe_specs_nodup :
    (Proof.Probe.Spec.specs.map SpecEntry.name).Nodup := Proof.Probe.Spec.specs_nodup

theorem legacy_probe_specs_noExit :
    Proof.Probe.Spec.specs.all SpecEntry.noExit = true := Proof.Probe.Spec.specs_noExit

/-! ## 2. Canonical & Legacy `SegCert` Certificates -/

theorem canon_probe_cert :
    SegCert Proofs.Probe.deps Src.Probe.fns Spec.Probe.specs :=
  Proofs.Probe.cert

theorem legacy_probe_cert :
    SegCert Proof.Probe.Spec.deps Src.Probe.fns Proof.Probe.Spec.specs :=
  Proof.Probe.cert

/-! ## 3. Single-Line `#print axioms` (`<= std3`) -/

#print axioms probe_specs_length
#print axioms probe_specs_sigs
#print axioms probe_specs_nodup
#print axioms probe_specs_noExit
#print axioms legacy_probe_specs_length
#print axioms legacy_probe_specs_sigs
#print axioms legacy_probe_specs_nodup
#print axioms legacy_probe_specs_noExit
#print axioms canon_probe_cert
#print axioms legacy_probe_cert

end LeanQbeTest.T.KissatProbeSpecTest
