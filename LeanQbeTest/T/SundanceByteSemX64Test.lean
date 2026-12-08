/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Examples.NativeSundanceCheck
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 `byteSem` Sundance Checker Audit & Non-Vacuity Test
(`LeanQbeTest.T.SundanceByteSemX64Test`)

M6 private-import leaf test (`rdeps == 0`, `0` Arm64 imports, `<= std3`) verifying:
1. `#assert_std3` across `sundanceCheckRealX64`, `sundanceCheckX64_spec`,
   `sundanceCheckX64_unsat_sound`, `sundanceCheckX64_consistent`,
   `sundanceCheckX64_exists_returns`, `sundanceCheckX64_returns_accept`,
   `sundanceCheckX64_returns_reject`, and `sundanceCheckX64_nvAccept_unsat`.
2. Arch-isolation guard (`0` `LeanQbe.T.Arm64` / `Kraken.AArch64` modules in loaded environment).
3. Concrete non-vacuity: `sundanceImg.text.size > 0`, `"sundance_check_bytes" ∈ exports`,
   accepting (`1#64`) & rejecting (`0#64`) `ByteSteps` witnesses, and `SundanceUnsat nvAcceptProb`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceByteSemX64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Proofs
open LeanQbe.T.Examples.Sundance.Proofs.DualArchCert
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeSundanceCheck

/-! ## 1. Strict `<= std3` Kernel Axiom Audits -/

#assert_std3 sundanceX64Cert
#assert_std3 sundance_abiClean
#assert_std3 sundance_noBareRelLabel
#assert_std3 sundanceImg_ok
#assert_std3 sundanceCheckRealX64
#assert_std3 sundanceCheckX64_spec
#assert_std3 sundanceCheckX64_unsat_sound
#assert_std3 sundanceCheckX64_consistent
#assert_std3 sundanceCheckX64_exists_returns
#assert_std3 sundanceCheckX64_returns_accept
#assert_std3 sundanceCheckX64_returns_reject
#assert_std3 sundanceProc_x64_returns_accept
#assert_std3 sundanceProc_x64_returns_reject
#assert_std3 sundanceCheckX64_nvAccept_unsat

/-! ## 2. Non-Vacuity & Realization Type Checks -/

private theorem audit_x64_arch : (byteSem : NativeSem).arch = .x86_64 := rfl

private theorem audit_x64_exports : "sundance_check_bytes" ∈ sundanceCheckRealX64.exports :=
  List.mem_cons_self

private theorem audit_x64_nonempty_text : 0 < sundanceImg.text.size := by
  obtain ⟨off, _, hoff⟩ := sundanceImg_ok.entry_ok "sundance_check_bytes" List.mem_cons_self
  omega

private theorem audit_x64_accept_unsat : SundanceUnsat nvAcceptProb :=
  sundanceCheckX64_nvAccept_unsat

private theorem audit_x64_consistent :
    ¬ QbeCallSpec sundanceUnit "sundance_check_bytes" (sundanceAbi nvWorkLen)
        (sundanceDom nvWorkLen) (fun _ _ => False) :=
  sundanceCheckX64_consistent nvWorkLen nvAcceptDom

private theorem audit_x64_gate_sound :
    SundanceUnsat nvAcceptProb :=
  certified_gate_unsat_sound sundanceCheckRealX64 List.mem_cons_self
    (fun _ => nvAcceptCertBytes) nvAcceptDom sundanceCheckX64_returns_accept
    nvAcceptProbBytes_decode

/-! ## 3. Strict Cross-ISA Arch-Isolation Audit (`0` Arm64 Imports) -/

run_meta do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" then
      throwError "arch-isolation leak in SundanceByteSemX64Test: imported {m}"

end LeanQbeTest.T.SundanceByteSemX64Test
