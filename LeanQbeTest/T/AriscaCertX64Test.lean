/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Arisca.Build.Flat
import LeanQbe.T.Examples.Arisca.Build.CertCommon
import LeanQbe.T.Amd64.AriscaCert
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.PrintAsm0
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# ARiSCA SysV x86-64 `LinkedCert` Smoke, `emitAsm`, & Axiom Audit (`AriscaCertX64Test`)

Kept separate from `AriscaCertArm64Test.lean` so `Kraken.X64.Syntax` and
`Kraken.AArch64.Syntax` remain strictly isolated in separate Lean modules.

Verifies `45`-fn module invariants, executable AT&T assembly emission (`Driver.emitAsm`) covering
key ARiSCA entry/core labels, kernel `bounds.length = 45`, exact stack bound `816` for
`arisca_check_bytes`, and strict `<= std3` `#print axioms`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.AriscaCertX64Test

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.AriscaCert
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.CertCommon

#guard ariscaModule.fns.length == 45
#guard ariscaModule.externs.isEmpty
#guard ariscaModule.exits.isEmpty
#guard ariscaModule.checkAcyclic == true

#guard
  match Driver.compileFns x64Isa x64LegalTarget ariscaModule.fns with
  | .ok ds =>
    let s := Driver.emitAsm printAsm0 ariscaModule.fns ds
    s.contains "arisca_check_bytes:" &&
    s.contains "ar_check_main:" &&
    s.contains "ar_apply:" &&
    s.contains "ar_parse_aig:" &&
    s.contains "ar_do_gate:"
  | .error _ => false

section

theorem audit_flat_eq : ariscaFlatMod = ariscaModule :=
  ariscaFlatMod_eq

theorem audit_bounds_len : ariscaX64Cert.bounds.length = 45 :=
  ariscaX64_bounds_len

theorem audit_entry_bound : ariscaX64Cert.bound "arisca_check_bytes" = 784 :=
  ariscaX64_entry_bound

theorem audit_maxBound_le : ariscaX64Cert.bound "arisca_check_bytes" ≤ 2048 :=
  ariscaX64_bound_le_max "arisca_check_bytes"

#assert_std3 LeanQbe.T.Examples.Arisca.Build.ariscaFlatMod_fns_eq
#assert_std3 LeanQbe.T.Examples.Arisca.Build.ariscaFlatMod_eq
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64Cert
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_compileModule
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_checkLit
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_checkCompile
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_supportsSource
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_legalSigAll
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_bounds_len
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_bounds_le
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_entry_bound
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_module_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_host_module_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_entry_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_host_entry_fnSpec_of_moduleOk
#assert_std3 LeanQbe.T.Amd64.AriscaCert.ariscaX64_entry_eventually_of_moduleOk

end

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.Amd64.AriscaCert.ariscaX64_entry_run_ret1_of_moduleOk]
end LeanQbeTest.T.AriscaCertX64Test
