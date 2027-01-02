/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.Examples.Arisca.Build.CertCommon
import LeanQbe.T.Arm64.AriscaCert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# ARiSCA AAPCS64 Arm64 `LinkedCert` Smoke, `emitAsm`, & Axiom Audit (`AriscaCertArm64Test`)

Kept separate from `AriscaCertX64Test.lean` so `Kraken.X64.Syntax` and
`Kraken.AArch64.Syntax` remain strictly isolated in separate Lean modules.

Verifies `45`-fn module invariants, executable AArch64 assembly emission (`Driver.emitAsm`)
covering key ARiSCA entry/core labels, kernel `bounds.length = 45`, exact stack bound `688` for
`arisca_check_bytes`, and strict `<= std3` `#print axioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AriscaCertArm64Test

open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.AriscaCert
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.CertCommon

#guard ariscaModule.fns.length == 45
#guard ariscaModule.externs.isEmpty
#guard ariscaModule.exits.isEmpty
#guard ariscaModule.checkAcyclic == true

#guard
  match Driver.compileFns armIsa armLegalTarget ariscaModule.fns with
  | .ok ds =>
    let s := Driver.emitAsm toAsm ariscaModule.fns ds
    s.contains "arisca_check_bytes:" &&
    s.contains "ar_check_main:" &&
    s.contains "ar_apply:" &&
    s.contains "ar_parse_aig:" &&
    s.contains "ar_do_gate:"
  | .error _ => false

section

theorem audit_flat_eq : ariscaFlatMod = ariscaModule :=
  ariscaFlatMod_eq

theorem audit_bounds_len : ariscaArm64Cert.bounds.length = 45 :=
  ariscaArm64_bounds_len

theorem audit_entry_bound : ariscaArm64Cert.bound "arisca_check_bytes" = 688 :=
  ariscaArm64_entry_bound

theorem audit_maxBound_le : ariscaArm64Cert.bound "arisca_check_bytes" ≤ 2048 :=
  ariscaArm64_bound_le_max "arisca_check_bytes"

#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64Cert
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_compileModule
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_checkLit
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_checkCompile
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_supportsSource
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_legalSigAll
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_bounds_len
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_bounds_le
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_entry_bound
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_module_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_host_module_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_entry_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_host_entry_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Arm64.AriscaCert.ariscaArm64_entry_eventually_of_moduleOk

end

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Arm64.AriscaCert.ariscaArm64_entry_run_ret1_of_moduleOk]
end LeanQbeTest.T.AriscaCertArm64Test
