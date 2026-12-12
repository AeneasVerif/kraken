/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.Amd64.AsmV2.ImageCheck
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Examples.LeanKernel.Runtime.Cert

/-!
# End-to-End SysV x86-64 `byteSem` Native Realization for `LK-2a` (`Lk2aLeanObjX64Test`)

Strictly arch-isolated leaf test (`0` Arm64 / `Kraken.AArch64` imports, `0` `public import`,
`<= std3`, `0` `@[extern]`): instantiates the shared arch-free verified `QbeUnit`s exported by
`LeanQbe.T.Examples.LeanKernel.Runtime.Cert` (derived directly from `lkRuntimeCertMod_moduleOk`):
1. `lk2aRcUnit` (`13`-fn `lk2aRcNativeMod`): all 5 upstream `lean.h` v4.37.0 RC bands (incl. active
   MT `0xFFFFFFFF <-> 0xFFFFFFFE`, ST overflow freeze `LK_RC_STUCK_ST = 0x80010000u`, persistent
   `m_rc = 0` no-op), `lk_is_exclusive` vs `lk_is_exclusive_obj` on scalars, and `LkSArray` `0x7F`
   mask (`obs.rc = 0x345DB#64`).
2. `lk2aBridgeUnit` (`11`-fn `lk2aBridgeNativeMod`): `2^63 - 1` scalar, `2^63` 1-limb & `2^64 + 7`
   2-limb direct raw-limb `LkMpz` (`pool = NULL`), allocation-free aliasing-safe `lk_nat_beq`/
   `lk_nat_ble`, `RbMap`, and `LkReplaceCache16` (`obs.rc = 0x163#64`).
3. Builds closed, host-free SysV x86-64 `byteSem` `Realization`s and proves `end_to_end`,
   `consistent`, `exists_run` plus `#assert_std3` axiom checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2aLeanObjX64Test

open LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert

-- Architecture-isolation guard: 0 Arm64 / Kraken.AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arm := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arm.isEmpty then
    throwError "Lk2aLeanObjX64Test leaked Arm64 imports: {arm.toList}"

/-! ## Closed Zero-Hypothesis SysV x86-64 `byteSem` Realizations (`<= std3`) -/

open scoped LeanQbe.T in
linked_seg_cert! lk2aRcX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lk2aRcNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

open scoped LeanQbe.T in
linked_seg_cert! lk2aBridgeX64Cert
  x64Target x64Layout x64LegalTarget x64LabelClean lk2aBridgeNativeMod
  (hints := live) (chunkSize := 1) (maxBound := 2048) (compile := true)

private def lk2aRcExports : List Sym := ["lk2a_rc_bands_native"]
private def lk2aBridgeExports : List Sym := ["lk2a_bridge_cont_native"]

x64_native_image lk2aRcX64Img := lk2aRcX64Cert.code exports ["lk2a_rc_bands_native"]
x64_native_image lk2aBridgeX64Img := lk2aBridgeX64Cert.code exports ["lk2a_bridge_cont_native"]

theorem lk2aRcX64Img_ok : ImageOk lk2aRcX64Img lk2aRcExports :=
  ImageOk.of_checkValidNat lk2aRcX64Img.valid

theorem lk2aBridgeX64Img_ok : ImageOk lk2aBridgeX64Img lk2aBridgeExports :=
  ImageOk.of_checkValidNat lk2aBridgeX64Img.valid

private theorem lk2aRcX64_abiClean : abiClean lk2aRcX64Cert.code = true := by t_kernel_rfl
private theorem lk2aBridgeX64_abiClean : abiClean lk2aBridgeX64Cert.code = true := by t_kernel_rfl

private theorem lk2aRcX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + lk2aRcX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (lk2aRcX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck lk2aRcX64Img.check base).prog = true
  rw [(checkImage_loaded lk2aRcX64Img.check base hfit).1]
  t_kernel_rfl

private theorem lk2aBridgeX64_noBareRelLabel (base : Int64)
    (hfit : base.toUInt64.toNat + lk2aBridgeX64Img.text.size < 2 ^ 64) :
    noBareRelLabelProg (lk2aBridgeX64Img.hostOf base).prog = true := by
  change noBareRelLabelProg (x64V2HostOfCheck lk2aBridgeX64Img.check base).prog = true
  rw [(checkImage_loaded lk2aBridgeX64Img.check base hfit).1]
  t_kernel_rfl

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LK-2a` RC bands (incl. active MT). -/
private noncomputable def lk2aRcX64Real : Realization byteSem lk2aRcUnit :=
  realizeLinked lk2aRcUnit lk2aRcX64Cert (by decide) lk2aRcX64Img
    lk2aRcExports lk2aRcX64Img_ok lk2aRcX64Img.hostOf lk2aRcX64Img.loaded
    lk2aRcX64_abiClean lk2aRcX64_noBareRelLabel

/-- Closed, host-free SysV x86-64 `byteSem` realization for `LK-2a` `LkMpz` bridge & containers. -/
private noncomputable def lk2aBridgeX64Real : Realization byteSem lk2aBridgeUnit :=
  realizeLinked lk2aBridgeUnit lk2aBridgeX64Cert (by decide) lk2aBridgeX64Img
    lk2aBridgeExports lk2aBridgeX64Img_ok lk2aBridgeX64Img.hostOf lk2aBridgeX64Img.loaded
    lk2aBridgeX64_abiClean lk2aBridgeX64_noBareRelLabel

theorem lk2a_rc_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : rcDom ins = true)
    (r : lk2aRcX64Img.Returns byteSem "lk2a_rc_bands_native" rcAbi ins obs) :
    obs.rc = 0x345DB#64 :=
  NativeProc.post_of_returns
    (lk2aRcX64Real.returns (P := rcProc) List.mem_cons_self hdom r)

theorem lk2a_rc_x64_consistent :
    ¬ QbeCallSpec lk2aRcUnit "lk2a_rc_bands_native" rcAbi rcDom (fun _ _ => False) :=
  lk2aRcX64Real.consistent (P := rcProc) List.mem_cons_self rcDom_empty

theorem lk2a_rc_x64_exists_run :
    ∃ obs, lk2aRcX64Img.Returns byteSem "lk2a_rc_bands_native" rcAbi #[] obs ∧
      obs.rc = 0x345DB#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2aRcX64Real.exists_returns (P := rcProc) List.mem_cons_self rcDom_empty
  exact ⟨obs, hret, hpost⟩

theorem lk2a_bridge_x64_end_to_end {ins : NativeInputs} {obs : NativeObs}
    (hdom : bridgeDom ins = true)
    (r : lk2aBridgeX64Img.Returns byteSem "lk2a_bridge_cont_native" bridgeAbi ins obs) :
    obs.rc = 0x163#64 :=
  NativeProc.post_of_returns
    (lk2aBridgeX64Real.returns (P := bridgeProc) List.mem_cons_self hdom r)

theorem lk2a_bridge_x64_consistent :
    ¬ QbeCallSpec lk2aBridgeUnit "lk2a_bridge_cont_native" bridgeAbi bridgeDom
        (fun _ _ => False) :=
  lk2aBridgeX64Real.consistent (P := bridgeProc) List.mem_cons_self bridgeDom_empty

theorem lk2a_bridge_x64_exists_run :
    ∃ obs, lk2aBridgeX64Img.Returns byteSem "lk2a_bridge_cont_native" bridgeAbi #[] obs ∧
      obs.rc = 0x163#64 := by
  obtain ⟨obs, hret, _, hpost⟩ :=
    lk2aBridgeX64Real.exists_returns (P := bridgeProc) List.mem_cons_self bridgeDom_empty
  exact ⟨obs, hret, hpost⟩

#assert_std3 lk2aRcNativeMod_moduleOk
#assert_std3 lk2aBridgeNativeMod_moduleOk
#assert_std3 rc_callSpec
#assert_std3 bridge_callSpec

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name :=
    [ ``lk2aRcX64Img_ok, ``lk2aBridgeX64Img_ok
    , ``lk2a_rc_x64_end_to_end, ``lk2a_rc_x64_consistent, ``lk2a_rc_x64_exists_run
    , ``lk2a_bridge_x64_end_to_end, ``lk2a_bridge_x64_consistent, ``lk2a_bridge_x64_exists_run ]
  for nm in targets do
    let some ci := env.find? nm | throwError "missing {nm}"
    if ci.isUnsafe then
      throwError "unsafe declaration {nm}"
    let axs ← Lean.collectAxioms nm
    let bad := axs.filter fun a => !allowed.contains a
    if !bad.isEmpty then
      throwError "disallowed axioms in {nm}: {bad.toList}"

end LeanQbeTest.T.Lk2aLeanObjX64Test
