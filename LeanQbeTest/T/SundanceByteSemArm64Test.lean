/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Examples.NativeSundanceCheck
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 `byteSem` Sundance Checker Audit & Non-Vacuity Test
(`LeanQbeTest.T.SundanceByteSemArm64Test`)

M6 private-import leaf test (`rdeps == 0`, `0` x86-64 imports, `<= std3`) verifying:
1. `#assert_std3` across `sundanceCheckRealArm64`, `sundanceCheckArm64_spec`,
   `sundanceCheckArm64_unsat_sound`, `sundanceCheckArm64_consistent`,
   `sundanceCheckArm64_exists_returns`, `sundanceCheckArm64_returns_accept`,
   `sundanceCheckArm64_returns_reject`, and `sundanceCheckArm64_nvAccept_unsat`.
2. Arch-isolation guard (`0` `LeanQbe.T.Amd64` / `Kraken.X64` modules in loaded environment).
3. Concrete non-vacuity: `sundanceImg.image.text.size > 0`, `"sundance_check_bytes" ∈ exports`,
   accepting (`1#64`) & rejecting (`0#64`) `ByteSteps` witnesses, and `SundanceUnsat nvAcceptProb`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceByteSemArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Proofs
open LeanQbe.T.Examples.Sundance.Proofs.DualArchCert
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.Examples.NativeSundanceCheck

/-! ## 1. Strict `<= std3` Kernel Axiom Audits -/

#assert_std3 sundanceArm64Cert
#assert_std3 sundance_abiClean
#assert_std3 sundance_noLitAddr
#assert_std3 sundanceImg_ok
#assert_std3 sundanceCheckRealArm64
#assert_std3 sundanceCheckArm64_spec
#assert_std3 sundanceCheckArm64_unsat_sound
#assert_std3 sundanceCheckArm64_consistent
#assert_std3 sundanceCheckArm64_exists_returns
#assert_std3 sundanceCheckArm64_returns_accept
#assert_std3 sundanceCheckArm64_returns_reject
#assert_std3 sundanceProc_arm64_returns_accept
#assert_std3 sundanceProc_arm64_returns_reject
#assert_std3 sundanceCheckArm64_nvAccept_unsat

/-! ## 2. Non-Vacuity & Realization Type Checks -/

private theorem audit_arm64_arch : (byteSem : NativeSem).arch = .aarch64 := rfl

private theorem audit_arm64_exports : "sundance_check_bytes" ∈ sundanceCheckRealArm64.exports :=
  List.mem_cons_self

private theorem audit_arm64_nonempty_text : 0 < sundanceImg.image.text.size := by
  obtain ⟨off, _, hoff⟩ := sundanceImg_ok.entry_ok "sundance_check_bytes" List.mem_cons_self
  omega

private theorem audit_arm64_accept_unsat : SundanceUnsat nvAcceptProb :=
  sundanceCheckArm64_nvAccept_unsat

private theorem audit_arm64_consistent :
    ¬ QbeCallSpec sundanceUnit "sundance_check_bytes" (sundanceAbi nvWorkLen)
        (sundanceDom nvWorkLen) (fun _ _ => False) :=
  sundanceCheckArm64_consistent nvWorkLen nvAcceptDom

private theorem audit_arm64_gate_sound :
    SundanceUnsat nvAcceptProb :=
  certified_gate_unsat_sound sundanceCheckRealArm64 List.mem_cons_self
    (fun _ => nvAcceptCertBytes) nvAcceptDom sundanceCheckArm64_returns_accept
    nvAcceptProbBytes_decode

/-! ## 3. Strict Cross-ISA Arch-Isolation Audit (`0` x86-64 Imports) -/

run_meta do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "LeanQbe.T.Amd64" || s.startsWith "Kraken.X64" then
      throwError "arch-isolation leak in SundanceByteSemArm64Test: imported {m}"

end LeanQbeTest.T.SundanceByteSemArm64Test
