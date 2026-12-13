/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Ic5StackArgsDualCommon
import LeanQbe.T.Arm64.Native.ByteSemStack
import LeanQbe.T.Asm.Elf64
import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbeTest.T.Ic5StackArgsDualCommon
meta import LeanQbe.T.Main
meta import LeanQbe.T.Rodata
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Native.ByteSemRo
meta import LeanQbe.T.Arm64.Native.ByteSemStack
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arch-Isolated AArch64 BoringSSL Stack-Args + CallTable End-to-End Test (`Ic5StackArgsArm64Test`)

Strictly AArch64 arch-isolated leaf test (`0` Amd64/`Kraken.X64` imports, `0` `public import`,
`<= std3`) instantiating `Ic5StackArgsDualCommon` onto `Arm64.Native.byteSemStack` plus live
AArch64 ELF64 `.o` emission, `armElf_sound`, `readelf` verification, and `ld.lld` shared link check.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Ic5StackArgsArm64

open LeanQbe.T LeanQbe.T.Native
open LeanQbeTest.T.Ic5StackArgs LeanQbeTest.T.Ic5StackArgsDualCommon

/-! ## 0. Architecture-Isolation Guard (`0` `Amd64` / `Kraken.X64` Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from checkEnvNoX64OrVll "Ic5StackArgsArm64Test"
end

/-! ## 1. Compilation, `LinkedCertTablesStack`, & `Ic5EntryLift` (`<= std3`) -/

private abbrev ic5ArmHints : List Arm64.armTarget.toIsa.Hints :=
  by_elab
    let hs : List (Hints Arm64.armIsa.Reg Empty Arm64.ArmCond) :=
      ic5Module.fns.map (buildLinearStackHints Arm64.armTarget.toIsa)
    return Lean.toExpr hs

private def ic5ArmCompileRes :
    Except String (List Arm64.armTarget.Directive × List (Sym × Nat)) :=
  compileModuleTablesStack Arm64.armTarget.toIsa Arm64.armLegalTarget
    Arm64.armTarget.frame.raBytes [] [] 0 ic5Tables ic5Module.fns ic5ArmHints

private def ic5ArmAllCheckFn
    (res : Except String (List Arm64.armTarget.Directive × List (Sym × Nat))) : Bool :=
  match res with
  | .error _ => false
  | .ok (code, bounds) =>
    checkCompileTablesResultWithLabels Arm64.armTarget.frame.label
      Arm64.armLayout.labelsNodup Arm64.armLayout.progSmall
      (.ok (code, bounds)) ic5FnNames ic5TableNames [] 2048 &&
    Arm64.Native.noLitAddrProgRo code

private theorem ic5ArmAllCheck_parts
    {res : Except String (List Arm64.armTarget.Directive × List (Sym × Nat))}
    (h : ic5ArmAllCheckFn res = true) :
    checkCompileTablesResultWithLabels Arm64.armTarget.frame.label
      Arm64.armLayout.labelsNodup Arm64.armLayout.progSmall
      res ic5FnNames ic5TableNames [] 2048 = true ∧
    Arm64.Native.noLitAddrProgRo (extractCode res) = true := by
  cases res with
  | error _ => cases h
  | ok cb =>
    rcases cb with ⟨_, _⟩
    simp only [ic5ArmAllCheckFn, extractCode] at h ⊢
    exact (Bool.and_eq_true _ _).mp h

private theorem ic5ArmAllCheck_ok : ic5ArmAllCheckFn ic5ArmCompileRes = true := by
  t_kernel_rfl

private noncomputable def ic5ArmCert :
    LinkedCertTablesStack Arm64.armTarget Arm64.armLayout Arm64.armLegalTarget
      Arm64.armLabelClean ic5Module ic5Tables [] [] 0 2048 :=
  LinkedCertTablesStack.ofCheckWithLabels ic5ArmHints (ic5ArmAllCheck_parts ic5ArmAllCheck_ok).1

private def ic5ArmCode : List Arm64.armTarget.Directive := extractCode ic5ArmCompileRes

private theorem ic5ArmCode_noLitAddrRo : Arm64.Native.noLitAddrProgRo ic5ArmCode = true :=
  (ic5ArmAllCheck_parts ic5ArmAllCheck_ok).2

private def ic5ArmRoBuilt (img : RoCodeImage) : Prop :=
  ∃ ablob,
    Arm64.Native.assembleArm64RoCodeImage ic5Globals ic5ArmCode ic5Rodata = .ok (img, ablob)

#guard (Arm64.Native.assembleArm64RoCodeImage ic5Globals ic5ArmCode ic5Rodata).isOk

private theorem ic5Arm_entryLift {img : RoCodeImage} (hbuilt : ic5ArmRoBuilt img) :
    Ic5EntryLift Arm64.Native.byteSemStack img := by
  intro f hf abi domOk Q has hrs hscr hstk hdomSub harenaSpec
  rcases hbuilt with ⟨ablob, hbuild⟩
  have hen : f.name ∈ ic5Globals := List.mem_map_of_mem hf
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ic5Globals ic5ArmCode ic5Rodata img ablob hbuild
  have hentOk := (RoImageOk.of_nxValid hnx).entry_ok f.name hen
  have hstk8 : 8 * (abi.args.size - 8) ≤ maxNativeArenaBytes :=
    Nat.le_trans (Nat.mul_le_mul_left 8 (by omega)) hstk
  have hconfBase := Arm64.Native.arm64_conformingCallStack_of_dom (abi := abi)
    (maxBytes := maxNativeArenaBytes) hcr hrt hsz63 hentOk (Nat.le_refl _) hstk8
  have hconfEx : Arm64.Native.Arm64HostConfExStack img f.name abi domOk maxNativeStack :=
    fun ins hdom => hconfBase ins (hdomSub ins hdom)
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true :=
    (Arm64.Native.arm64RoHostOfBuild_loaded ic5Globals ic5ArmCode ic5Rodata img ablob hbuild
      0 rfl (by change 0 + img.text.size < 2 ^ 64; omega)).2.2.1
  refine Arm64.Native.spec_byteSemStack_of_fnSpecRoStack
    (bound := ic5ArmCert.bound f.name) (nX := 0)
    (code := ic5ArmCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ic5Globals ic5ArmCode ic5Rodata img ablob hbuild)
    harch hcr hrt hsz63 (ic5_cert_bound_le ic5ArmCert hf) hscr ic5ArmCode_noLitAddrRo hdo hconfEx
    fun baseAddr halign hfit => ?_
  let h := Arm64.Native.arm64RoHostOfBuild ic5Globals ic5ArmCode ic5Rodata img ablob hbuild
    baseAddr
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, _⟩ :=
    Arm64.Native.arm64RoHostOfBuild_loaded ic5Globals ic5ArmCode ic5Rodata img ablob hbuild
      baseAddr halign hfit
  have hinf : ic5ArmCert.code.IsInfixAt (Arm64.armTarget.mach.prog h) 0 :=
    ⟨Arm64.Native.arm64RoTailDirs ablob, by rw [List.drop_zero]; exact hprog.symm⟩
  obtain ⟨k₀, ⟨tRest, htEq⟩⟩ := ic5_emitTables_infix_of_cert ic5ArmCert
  have hinfTbl : (ic5Tables.flatMap Arm64.armFrame.emitTable).IsInfixAt h.prog k₀ := by
    refine ⟨tRest ++ Arm64.Native.arm64RoTailDirs ablob, ?_⟩
    have hcodeEq : ic5ArmCert.code = ic5ArmCode := rfl
    rw [hcodeEq] at htEq
    have hle : k₀ ≤ ic5ArmCode.length := by
      have hpos : 0 < (emitTables Arm64.armTarget.toIsa ic5Tables).length := by decide
      have hl := congrArg List.length htEq
      rw [List.length_append, List.length_drop] at hl; omega
    rw [hprog, List.drop_append_of_le_length hle, ← List.append_assoc]
    exact congrArg (· ++ Arm64.Native.arm64RoTailDirs ablob) htEq
  have htables : Arm64.armTarget.TablesOk h ic5Tables :=
    Arm64.AsmV2.NativeBridge.arm64_tablesOk_of_v2Layout_flatMap hload.labels_unique hlay hinfTbl
  have hu : Arm64.armTarget.LabelsUnique h := fun i j l hi hj => hload.labels_unique i j l hi hj
  have hfn0 := ic5_fnSpecRoStack_of_cert Arm64.Native.armTarget_frameStackOk rfl ic5ArmCert h
    (img.roStateAt baseAddr) hinf hu htables hf
  rw [has, hrs] at hfn0
  exact ⟨hprog, hlay, hcodeEnd, hload, _, hfn0, fun ins hdom inBufs scrBufs hin hms m hm _ =>
    harenaSpec ins hdom inBufs scrBufs hin hms m hm⟩

private theorem arm64_seal_scatter_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5ArmRoBuilt img)
    (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack Arm64.Native.byteSemStack (sealScatterDom ctxTag)
      "bssl_aead_seal_scatter_dispatch" (sealScatterAbi ctxTag) (sealScatterPost ctxTag) :=
  ic5_seal_scatter_spec_of (ic5Arm_entryLift hbuilt) ctxTag hctx

private theorem arm64_open_gather_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5ArmRoBuilt img)
    (ctxTag : UInt64) (hctx : ctxTag = 0 ∨ ctxTag = 1) :
    img.SpecStack Arm64.Native.byteSemStack (openGatherDom ctxTag)
      "bssl_aead_open_gather_dispatch" (openGatherAbi ctxTag) (openGatherPost ctxTag) :=
  ic5_open_gather_spec_of (ic5Arm_entryLift hbuilt) ctxTag hctx

private theorem arm64_ec_method_mul_dispatch_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5ArmRoBuilt img)
    (vtableTag group gScalar pScalar ctx : UInt64) (hvt : vtableTag = 0 ∨ vtableTag = 1) :
    img.SpecStack Arm64.Native.byteSemStack
      (ecMethodMulDom vtableTag group gScalar pScalar ctx)
      "bssl_ec_method_mul_dispatch"
      (ecMethodMulAbi vtableTag group gScalar pScalar ctx)
      (ecMethodMulPost vtableTag group gScalar pScalar ctx) :=
  ic5_ec_method_mul_spec_of (ic5Arm_entryLift hbuilt) vtableTag group gScalar pScalar ctx hvt

private theorem arm64_ic5_all_returns_byteSemStack
    {img : RoCodeImage} (hbuilt : ic5ArmRoBuilt img) :
    Ic5AllReturnsProp Arm64.Native.byteSemStack img :=
  ic5_all_returns_of (ic5Arm_entryLift hbuilt)

/-! ## 2. Live AArch64 ELF64 `.o` Emission + Soundness + `readelf` Verification -/

private def armElfInput : Asm.Elf64Input :=
  match packRodataImage ic5Rodata,
      Arm64.AsmV2.lowerDirectives ic5Globals ic5ArmCode false with
  | .ok packed, .ok lm => Arm64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

private def armElfBytes : ByteArray :=
  match Asm.serializeElf64 armElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Arm64.AsmV2.lowerDirectives ic5Globals ic5ArmCode false).isOk
#guard (Asm.serializeElf64 armElfInput).isOk

private theorem armElf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 armElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness armElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound armElfInput bs hser

#eval show IO Unit from do
  let armObj := armElfBytes
  if armObj.isEmpty then
    throw <| IO.userError "AArch64 IC-5 ELF64 object is empty"
  IO.FS.withTempDir fun dir => do
    let armPath := dir / "ic5_arm64.o"
    IO.FS.writeBinFile armPath armObj
    let reArm ← IO.Process.output
      { cmd := "readelf", args := #["-W", "-h", "-S", "-s", "-r", armPath.toString] }
    if reArm.exitCode != 0 then
      throw <| IO.userError s!"readelf AArch64 failed:\n{reArm.stderr}"
    for needle in [ "AArch64", ".text", ".rodata", "bssl_ic5_method_desc"
                  , "bssl_aead_seal_scatter_dispatch", "bssl_aead_open_gather_dispatch"
                  , "bssl_ec_method_mul_dispatch", "bssl_aead_seal_scatter_aes"
                  , "bssl_aead_seal_scatter_chacha", "bssl_ec_method_mul_p256" ] do
      if !containsSubstr reArm.stdout needle then
        throw <| IO.userError s!"AArch64 readelf missing '{needle}':\n{reArm.stdout}"
    let lldCheck ← IO.Process.output { cmd := "which", args := #["ld.lld"] }
    if lldCheck.exitCode == 0 then
      let armSo := dir / "ic5_arm64.so"
      let lldArm ← IO.Process.output
        { cmd := "ld.lld"
          args := #["-m", "aarch64linux", "-shared", "-o", armSo.toString, armPath.toString] }
      if lldArm.exitCode != 0 then
        throw <| IO.userError s!"ld.lld AArch64 shared link failed:\n{lldArm.stderr}"

/-! ## 3. `#assert_std3` Guards (`<= std3`, `0` `sorry`, `0` `unsafe`) -/

#assert_std3 arm64_ic5_all_returns_byteSemStack
#assert_std3 armElf_sound
#assert_std3 LeanQbe.T.Arm64.Native.byteSemStack_realize

end LeanQbeTest.T.Ic5StackArgsArm64
