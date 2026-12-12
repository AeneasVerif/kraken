/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Runtime.Cert

/-!
# End-to-End AAPCS64 AArch64 `byteSem` Native Realization for `LK-2a` (`Lk2aLeanObjArm64Test`)

Strictly arch-isolated leaf test (`0` x86-64 / `Kraken.X64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`): instantiates the shared arch-free verified `QbeUnit`s exported by
`LeanQbe.T.Examples.LeanKernel.Runtime.Cert` (derived directly from `lkRuntimeCertMod_moduleOk`):
1. `lk2aRcUnit` (`13`-fn `lk2aRcNativeMod`): all 5 upstream `lean.h` v4.37.0 RC bands (incl. active
   MT `0xFFFFFFFF <-> 0xFFFFFFFE`, ST overflow freeze `LK_RC_STUCK_ST = 0x80010000u`, persistent
   `m_rc = 0` no-op), `lk_is_exclusive` vs `lk_is_exclusive_obj` on scalars, and `LkSArray` `0x7F`
   mask (`obs.rc = 0x345DB#64`).
2. `lk2aBridgeUnit` (`11`-fn `lk2aBridgeNativeMod`): `2^63 - 1` scalar, `2^63` 1-limb & `2^64 + 7`
   2-limb direct raw-limb `LkMpz` (`pool = NULL`), allocation-free aliasing-safe `lk_nat_beq`/
   `lk_nat_ble`, `RbMap`, and `LkReplaceCache16` (`obs.rc = 0x163#64`).
3. Builds closed, host-free AAPCS64 AArch64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2aLeanObjArm64Test

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert

-- Architecture-isolation guard: 0 x86-64 / Kraken.X64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let x64 := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64"
  if !x64.isEmpty then
    throwError "Lk2aLeanObjArm64Test leaked X64 imports: {x64.toList}"

/-! ## Closed Zero-Hypothesis AAPCS64 AArch64 `byteSem` Realizations (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! lk2aRcArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2aRcNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

open scoped LeanQbe.T in
linked_seg_cert! lk2aBridgeArm64Cert
  armTarget armLayout armLegalTarget armLabelClean lk2aBridgeNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := false)

private def lk2aRcExports : List Sym := ["lk2a_rc_bands_native"]
private def lk2aBridgeExports : List Sym := ["lk2a_bridge_cont_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2aRcArm64Img := (LeanQbe.T.LinkedCert.code lk2aRcArm64Cert)
  exports ["lk2a_rc_bands_native"]

open scoped LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check lk2aBridgeArm64Img := (LeanQbe.T.LinkedCert.code lk2aBridgeArm64Cert)
  exports ["lk2a_bridge_cont_native"]

theorem lk2aRcArm64_abiClean : abiClean lk2aRcArm64Cert.code = true := by t_kernel_rfl
theorem lk2aBridgeArm64_abiClean : abiClean lk2aBridgeArm64Cert.code = true := by t_kernel_rfl

private theorem lk2aRcArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2aRcArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2aRcArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

private theorem lk2aBridgeArm64_noLitAddr :
    ∀ base : Int64,
      base.toUInt64.toNat + lk2aBridgeArm64Img.image.text.size < 2 ^ 64 →
        noLitAddrProg (AsmV2.ImageCheck.imageHostOf lk2aBridgeArm64Img.core base).prog = true := by
  intro base _
  rw [AsmV2.ImageCheck.imageHostOf_prog]
  t_kernel_rfl

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2a` RC bands (active MT). -/
private noncomputable def lk2aRcArm64Real : Realization byteSem lk2aRcUnit :=
  realizeLinked lk2aRcUnit lk2aRcArm64Cert (by decide) lk2aRcArm64Img.image
    lk2aRcExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2aRcArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2aRcArm64Img.core)
    lk2aRcArm64Img.hosts lk2aRcArm64_abiClean lk2aRcArm64_noLitAddr

/-- Closed, host-free AAPCS64 AArch64 `byteSem` realization for `LK-2a` `LkMpz` & containers. -/
private noncomputable def lk2aBridgeArm64Real : Realization byteSem lk2aBridgeUnit :=
  realizeLinked lk2aBridgeUnit lk2aBridgeArm64Cert (by decide) lk2aBridgeArm64Img.image
    lk2aBridgeExports
    (ImageOk.of_checkValidNat (AsmV2.ImageCheck.checkImageCore_validNat lk2aBridgeArm64Img.core))
    (AsmV2.ImageCheck.imageHostOf lk2aBridgeArm64Img.core)
    lk2aBridgeArm64Img.hosts lk2aBridgeArm64_abiClean lk2aBridgeArm64_noLitAddr

theorem lk2a_rc_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : rcDom ins = true)
    (r : lk2aRcArm64Img.image.Returns byteSem "lk2a_rc_bands_native" rcAbi ins obs) :
    obs.rc = 0x345DB#64 :=
  NativeProc.post_of_returns
    (lk2aRcArm64Real.returns (P := rcProc) List.mem_cons_self hdom r)

theorem lk2a_rc_arm64_consistent :
    ¬ QbeCallSpec lk2aRcUnit "lk2a_rc_bands_native" rcAbi rcDom (fun _ _ => False) :=
  lk2aRcArm64Real.consistent (P := rcProc) List.mem_cons_self rcDom_empty

theorem lk2a_rc_arm64_exists_run :
    ∃ obs, lk2aRcArm64Img.image.Returns byteSem "lk2a_rc_bands_native" rcAbi #[] obs ∧
      obs.rc = 0x345DB#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2aRcArm64Real.exists_returns (P := rcProc) List.mem_cons_self rcDom_empty
  exact ⟨obs, hret, hpost⟩

theorem lk2a_bridge_arm64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : bridgeDom ins = true)
    (r : lk2aBridgeArm64Img.image.Returns byteSem "lk2a_bridge_cont_native" bridgeAbi ins obs) :
    obs.rc = 0x163#64 :=
  NativeProc.post_of_returns
    (lk2aBridgeArm64Real.returns (P := bridgeProc) List.mem_cons_self hdom r)

theorem lk2a_bridge_arm64_consistent :
    ¬ QbeCallSpec lk2aBridgeUnit "lk2a_bridge_cont_native" bridgeAbi bridgeDom
        (fun _ _ => False) :=
  lk2aBridgeArm64Real.consistent (P := bridgeProc) List.mem_cons_self bridgeDom_empty

theorem lk2a_bridge_arm64_exists_run :
    ∃ obs, lk2aBridgeArm64Img.image.Returns byteSem "lk2a_bridge_cont_native" bridgeAbi #[] obs ∧
      obs.rc = 0x163#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2aBridgeArm64Real.exists_returns (P := bridgeProc) List.mem_cons_self bridgeDom_empty
  exact ⟨obs, hret, hpost⟩

#assert_std3 lk2aRcNativeMod_moduleOk
#assert_std3 lk2aBridgeNativeMod_moduleOk
#assert_std3 rc_callSpec
#assert_std3 bridge_callSpec

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``lk2aRcArm64_abiClean, ``lk2aBridgeArm64_abiClean
    , ``lk2a_rc_arm64_end_to_end, ``lk2a_rc_arm64_consistent, ``lk2a_rc_arm64_exists_run
    , ``lk2a_bridge_arm64_end_to_end, ``lk2a_bridge_arm64_consistent
    , ``lk2a_bridge_arm64_exists_run ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.Lk2aLeanObjArm64Test
