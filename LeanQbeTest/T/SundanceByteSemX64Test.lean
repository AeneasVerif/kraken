/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed x86-64 `byteSem` `CheckCoreExt` Checker Audit & Non-Vacuity Test
(`LeanQbeTest.T.SundanceByteSemX64Test`)

M6 private-import leaf test (`rdeps == 0`, `0` Arm64 imports, `<= std3`) verifying:
1. `#assert_std3` across `cceX64Cert`, `cce_abiClean`, `cce_noBareRelLabel`, `cceImg_ok`,
   `checkCoreExtRealX64`, `checkCoreExtX64_sundance_spec`,
   `checkCoreExtX64_sundance_unsatDt_sound`, `checkCoreExtX64_sundance_consistent`, and
   `checkCoreExtX64_sundance_exists_returns`.
2. Arch-isolation guard (`0` `LeanQbe.T.Arm64` / `Kraken.AArch64` modules in loaded environment).
3. Concrete non-vacuity: `cceImg.text.size > 0`, `"cpc_check_sundance_core_bytes" ∈ exports`,
   and consistency on admitted inputs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceByteSemX64Test

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

/-! ## 1. Strict `<= std3` Kernel Axiom Audits -/

#assert_std3 cceX64Cert
#assert_std3 cce_abiClean
#assert_std3 cce_noBareRelLabel
#assert_std3 cceImg_ok
#assert_std3 checkCoreExtRealX64
#assert_std3 checkCoreExtX64_sundance_spec
#assert_std3 checkCoreExtX64_sundance_unsatDt_sound
#assert_std3 checkCoreExtX64_sundance_consistent
#assert_std3 checkCoreExtX64_sundance_exists_returns
#assert_std3 checkCoreExtX64_returns_accept
#assert_std3 checkCoreExtX64_returns_reject

/-! ## 2. Non-Vacuity & Realization Type Checks -/

private theorem audit_x64_arch : (byteSem : NativeSem).arch = .x86_64 := rfl

private theorem audit_x64_exports :
    "cpc_check_sundance_core_bytes" ∈ checkCoreExtRealX64.exports :=
  List.mem_cons_self

private theorem audit_x64_nonempty_text : 0 < cceImg.text.size := by
  obtain ⟨off, _, hoff⟩ := cceImg_ok.entry_ok "cpc_check_sundance_core_bytes" List.mem_cons_self
  omega

private theorem audit_x64_consistent :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi 65536) (checkCoreExtSundanceDom 65536) (fun _ _ => False) :=
  checkCoreExtX64_sundance_consistent 65536
    (checkCoreExtSundanceDom_empty (by unfold maxNativeArenaBytes; decide))

private theorem audit_x64_nvAccept_unsatDt :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf nvAcceptProb ∧ nvAcceptProb.UnsatDt :=
  checkCoreExtX64_sundance_unsatDt_sound nvAcceptDom checkCoreExtX64_returns_accept rfl
    nvAcceptProbBytes_splitIn0

/-! ## 3. Strict Cross-ISA Arch-Isolation Audit (`0` Arm64 Imports) -/

run_meta do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "LeanQbe.T.Arm64" || s.startsWith "Kraken.AArch64" then
      throwError "arch-isolation leak in SundanceByteSemX64Test: imported {m}"

end LeanQbeTest.T.SundanceByteSemX64Test
