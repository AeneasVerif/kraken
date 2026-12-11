/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tier1.Host.CheckCoreExtArm64
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import Tier1.Host.CheckCoreExtArm64

/-!
# AArch64 `CheckCoreExt` Native Realization Smoke & `std3` Audit
(`SundanceTacticNativeTest/Arm64Check.lean`)

Cross-host smoke test exercising `Tier1.Host.CheckCoreExtArm64` (`checkCoreExtRealArm64`,
`checkCoreExtArm64_sundance_spec`) on both x86-64 and AArch64 hosts without requiring AArch64
execution:
1. `#assert_std3` across `checkCoreExtRealArm64`, `checkCoreExtArm64_sundance_spec`,
   `cceImg_ok`, `cce_abiClean`, and `cce_noLitAddr`.
2. Non-vacuity and `byteSem` soundness checks (`checkCoreExtArm64_smoke`,
   `checkCoreExtArm64_returns_unsatDt`).
3. `@[native_realization]` registration check for `checkCoreExtUnit` on `.aarch64` and
   strict cross-ISA isolation (`0` `LeanQbe.T.Amd64` / `Kraken.X64` imports).
-/

set_option autoImplicit false

namespace SundanceTacticNativeTest.Arm64Check

open LeanQbe.T.Native
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.Examples.NativeCheckCoreExt
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

/-! ## 1. Strict `<= std3` Audits -/

#assert_std3 checkCoreExtRealArm64
#assert_std3 checkCoreExtArm64_sundance_spec
#assert_std3 cceImg_ok
#assert_std3 cce_abiClean
#assert_std3 cce_noLitAddr

/-! ## 2. Non-Vacuity & `byteSem` UnsatDt Lift (Host-Independent) -/

/-- Non-vacuity of the AArch64 `CheckCoreExt` `byteSem` realization (`arch = .aarch64`,
non-empty text image, and exported entry points). -/
public theorem checkCoreExtArm64_smoke :
    (byteSem : NativeSem).arch = .aarch64 ∧
    0 < cceImg.image.text.size ∧
    "cpc_check_sundance_core_bytes" ∈ checkCoreExtRealArm64.exports ∧
    "cpc_check_phase1_core_bytes" ∈ checkCoreExtRealArm64.exports := by
  obtain ⟨_, _, hsz⟩ := cceImg_ok.entry_ok "cpc_check_sundance_core_bytes" List.mem_cons_self
  exact ⟨rfl, by omega, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- Any AArch64 `byteSem` run of `cceImg.image` returning `1#64` on a valid `(in0, cert)` pair
certifies `Wire.DtDeclsWf p ∧ p.UnsatDt`. -/
public theorem checkCoreExtArm64_returns_unsatDt {workLen : Nat}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {obs : NativeObs}
    (hdom : checkCoreExtSundanceDom workLen #[in0, cert] = true)
    (hret : cceImg.image.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) #[in0, cert] obs)
    (hrc : obs.rc = 1#64) (hsp : splitIn0 in0 = some (p, rom)) :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt := by
  have hp := CodeImage.post_of_returns (checkCoreExtArm64_sundance_spec workLen) hdom hret
  exact checkCoreExt_sundance_post_unsatDt_sound
    ⟨Or.inr rfl, fun _ => hp.2 hrc⟩ (by simp) hsp

#assert_std3 checkCoreExtArm64_smoke
#assert_std3 checkCoreExtArm64_returns_unsatDt

/-! ## 3. Realization Registration & Cross-ISA Isolation Check -/

run_meta do
  let env ← Lean.getEnv
  unless (findNativeRealization? env ``checkCoreExtUnit .aarch64 #[]).isSome do
    throwError "expected Tier1.Host.CheckCoreExtArm64 to register an aarch64 realization for checkCoreExtUnit"
  if (findNativeRealization? env ``checkCoreExtUnit .x86_64 #[]).isSome then
    throwError "unexpected x86_64 realization registered in Arm64Check"
  for m in env.header.moduleNames do
    let s := m.toString
    if s.startsWith "LeanQbe.T.Amd64" || s.startsWith "Kraken.X64" then
      throwError "arch-isolation leak in Arm64Check: imported {m}"

end SundanceTacticNativeTest.Arm64Check
