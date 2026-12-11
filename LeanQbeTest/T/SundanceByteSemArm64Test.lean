/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 `byteSem` `CheckCoreExt` Checker Audit & Non-Vacuity Test
(`LeanQbeTest.T.SundanceByteSemArm64Test`)

M6 private-import leaf test (`rdeps == 0`, `0` x86-64 imports, `<= std3`) verifying:
1. `#assert_std3` across `cceArm64Cert`, `cce_abiClean`, `cce_noLitAddr`, `cceImg_ok`,
   `checkCoreExtRealArm64`, `checkCoreExtArm64_sundance_spec`,
   `checkCoreExtArm64_sundance_unsatDt_sound`, `checkCoreExtArm64_sundance_consistent`, and
   `checkCoreExtArm64_sundance_exists_returns`.
2. Arch-isolation guard (`0` `LeanQbe.T.Amd64` / `Kraken.X64` modules in loaded environment).
3. Concrete non-vacuity: `cceImg.image.text.size > 0`, `"cpc_check_sundance_core_bytes" ∈ exports`,
   and consistency on admitted inputs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceByteSemArm64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.Examples.NativeCheckCoreExt

/-! ## 1. Strict `<= std3` Kernel Axiom Audits -/

#assert_std3 cceArm64Cert
#assert_std3 cce_abiClean
#assert_std3 cce_noLitAddr
#assert_std3 cceImg_ok
#assert_std3 checkCoreExtRealArm64
#assert_std3 checkCoreExtArm64_sundance_spec
#assert_std3 checkCoreExtArm64_sundance_unsatDt_sound
#assert_std3 checkCoreExtArm64_sundance_consistent
#assert_std3 checkCoreExtArm64_sundance_exists_returns
#assert_std3 checkCoreExtArm64_returns_accept
#assert_std3 checkCoreExtArm64_returns_reject

/-! ## 2. Non-Vacuity & Realization Type Checks -/

private theorem audit_arm64_arch : (byteSem : NativeSem).arch = .aarch64 := rfl

private theorem audit_arm64_exports :
    "cpc_check_sundance_core_bytes" ∈ checkCoreExtRealArm64.exports :=
  List.mem_cons_self

private theorem audit_arm64_nonempty_text : 0 < cceImg.image.text.size := by
  obtain ⟨off, _, hoff⟩ := cceImg_ok.entry_ok "cpc_check_sundance_core_bytes" List.mem_cons_self
  omega

private theorem audit_arm64_consistent :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi 65536) (checkCoreExtSundanceDom 65536) (fun _ _ => False) :=
  checkCoreExtArm64_sundance_consistent 65536
    (checkCoreExtSundanceDom_empty (by unfold maxNativeArenaBytes; decide))

private theorem audit_arm64_nvAccept_unsatDt :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf nvAcceptProb ∧ nvAcceptProb.UnsatDt :=
  checkCoreExtArm64_sundance_unsatDt_sound nvAcceptDom checkCoreExtArm64_returns_accept rfl
    nvAcceptProbBytes_splitIn0

/-! ## 3. Strict Cross-ISA Arch-Isolation Audit (`0` x86-64 Imports) -/

run_meta do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "LeanQbe.T.Amd64" || s.startsWith "Kraken.X64" then
      throwError "arch-isolation leak in SundanceByteSemArm64Test: imported {m}"

end LeanQbeTest.T.SundanceByteSemArm64Test
