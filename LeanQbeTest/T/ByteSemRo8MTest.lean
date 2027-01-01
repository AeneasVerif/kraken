/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Amd64.Native.ByteSemRo8M
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.ByteSemRo8M
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Smoke & Hygiene Verification for `byteSemRoRel8M` (`LeanQbeTest.T.ByteSemRo8MTest`)

Strictly x86-64-isolated leaf test (`0` `public import`s `[M6]`, `checkEnvNoArm`, `<= std3`,
`0` `sorry`, `0` `admit`, `0` `unsafe`, `0` `maxHeartbeats`):
1. Runs compile-time Arm64-isolation guard (`checkEnvNoArm`).
2. Proves the `0`-hypothesis (`isForall = false`, compile-time `#eval`-verified!) smoke witness
   `byteSemRo8M_smoke_witness` exercising `byteSemRoRel8M`, `maxNativeStack8M`,
   `x64_conformingCallRoRel8M_of_dom`, and `x64_initMemAt_split_bound_8M` at a `512 KiB` stack
   frame (`524288 > maxNativeStack = 32768`, `≤ maxNativeStack8M = 8388608`).
3. Exercises `byteSemRoRel_spec_implies_8M_arena`, `byteSemRoRel_spec_implies_8M`,
   `byteSemRoRel8M_returns_implies_32K`, and `x64_spec_byteSemRoRel8M_of_roBuild`.
4. Audits `<= std3` axioms via both `checkAllowedAxioms` and `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ByteSemRo8MTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "ByteSemRo8MTest"

/-! ## 1. Minimal Concrete x86-64 `RoCodeImage` & `NativeAbi` Fixture -/

/-- Minimal x86-64 code bytes: `MOV EAX, 42; RET` (`6` bytes). -/
private def tinyRetRoBytes : ByteArray :=
  ⟨#[0xB8, 0x2A, 0x00, 0x00, 0x00, 0xC3]⟩

private def tinyRoImg8M : RoCodeImage :=
  { arch := .x86_64
    text := tinyRetRoBytes
    codeSize := 6
    rodataOff := 6
    entries := [("f", 0)]
    roEntries := []
    roRelocs := [] }

private def tinyAbi8M : NativeAbi :=
  NativeAbi.ofArgs #[] #[16] #[(0, 16)]

#guard tinyRoImg8M.nxValid ["f"] = true
#guard nativeArenaDom tinyAbi8M 64 #[] = true

/-! ## 2. `0`-Hypothesis (`isForall = false`) Smoke Witness -/

/-- **Zero-hypothesis (`isForall = false`) `byteSemRoRel8M` smoke witness (`<= std3`):**
simultaneously verifies `byteSemRoRel8M.arch = .x86_64`, the `8 MiB` stack constant
(`8 * 1024 * 1024 > maxNativeStack`), an explicit 4 KiB page-aligned `8 MiB` relocated NX
conforming call site (`x64_conformingCallRoRel8M_of_dom`), and a `512 KiB` (`> 32 KiB`) stack
reservation split (`x64_initMemAt_split_bound_8M`). -/
theorem byteSemRo8M_smoke_witness :
    byteSemRoRel8M.arch = .x86_64 ∧
    maxNativeStack < maxNativeStack8M ∧
    maxNativeStack8M = 8 * 1024 * 1024 ∧
    HostConfExRoRel x64Machine tinyRoImg8M (fun _ => none) "f" tinyAbi8M
      (nativeArenaDom tinyAbi8M 64) maxNativeStack8M ∧
    (x64InitMemAt 0x1000008#64 maxNativeStack8M 0x1234 [1, 2, 3, 4] =⋆
      Eq (([1, 2, 3, 4] : List UInt8).At (0x1000008#64 + 8#64)) ⋆
      (region (0x1000008#64 - BitVec.ofNat 64 524288) 524288 ⋆
        cell64 0x1000008#64 (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack8M).take (maxNativeStack8M - 524288)).At
        (0x1000008#64 - BitVec.ofNat 64 maxNativeStack8M))) := by
  refine ⟨byteSemRoRel8M_arch,
    by unfold maxNativeStack maxNativeStack8M; decide,
    by unfold maxNativeStack8M; decide,
    x64_conformingCallRoRel8M_of_dom
      (by decide) (by decide) (by decide)
      ⟨0, rfl, by decide⟩
      (by unfold maxNativeArenaBytes; decide),
    x64_initMemAt_split_bound_8M 0x1000008#64 0x1234 [1, 2, 3, 4] 524288
      (by unfold maxNativeStack8M; decide)
      (by unfold maxNativeArenaBytes; decide)⟩

/-! ## 3. Monotonicity & Builder Lifting Smoke Checks -/

theorem byteSemRo8M_tiny_spec_mono {Q : NativePost}
    (hspec : tinyRoImg8M.Spec byteSemRoRel (nativeArenaDom tinyAbi8M 64) "f" tinyAbi8M Q) :
    tinyRoImg8M.Spec byteSemRoRel8M (nativeArenaDom tinyAbi8M 64) "f" tinyAbi8M Q :=
  byteSemRoRel_spec_implies_8M_arena (by unfold maxNativeArenaBytes; decide) hspec

theorem byteSemRo8M_tiny_returns_mono {ins : NativeInputs} {obs : NativeObs}
    (hret : tinyRoImg8M.Returns byteSemRoRel8M "f" tinyAbi8M ins obs) :
    tinyRoImg8M.Returns byteSemRoRel "f" tinyAbi8M ins obs :=
  byteSemRoRel8M_returns_implies_32K hret

theorem byteSemRo8M_roBuild_lift_check
    {exports : List Sym} {code : Kraken.X64.Program} {ds : List RodataDef}
    {img : RoCodeImage} {entry : String} {abi : NativeAbi} {Q : NativePost}
    {bound nX : Nat}
    (hbuild : assembleX64RoCodeImage {} exports code ds = .ok img)
    (hbound : bound ≤ maxNativeStack8M)
    (hnoRel : noBareRelLabelProg code = true)
    (hent : ∃ off, img.entry? entry = some off ∧ off < img.codeSize)
    (hscr : abi.scratchWellFormed = true)
    (hspecFn : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} exports code ds img hbuild baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      ∃ spec : Spec (nativeSig abi.args.toList) [i64],
        x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h entry) spec bound nX ∧
        ArenaSpecLiftNoWrap ro.mem abi (nativeArenaDom abi 64) Q spec) :
    img.Spec byteSemRoRel8M (nativeArenaDom abi 64) entry abi Q :=
  x64_spec_byteSemRoRel8M_of_roBuild hbuild hbound hnoRel
    (by unfold maxNativeArenaBytes; decide) hent hscr hspecFn

/-! ## 4. Compile-Time `isForall = false` & Strict `<= std3` Hygiene Verification -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``byteSemRo8M_smoke_witness
  let some info := env.find? nm
    | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``byteSemRo8M_smoke_witness, ``byteSemRo8M_tiny_spec_mono,
   ``byteSemRo8M_tiny_returns_mono, ``byteSemRo8M_roBuild_lift_check]

#assert_std3 byteSemRo8M_smoke_witness
#assert_std3 byteSemRo8M_tiny_spec_mono
#assert_std3 byteSemRo8M_tiny_returns_mono
#assert_std3 byteSemRo8M_roBuild_lift_check

end LeanQbeTest.T.ByteSemRo8MTest
