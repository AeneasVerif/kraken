/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.RodataDualArchRo2Common
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Spill
import LeanQbe.T.Rega
import LeanQbe.T.RegaFlat
import LeanQbe.T.RegaFlatLemmas
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.TargLemmas
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Arm64.Native.ByteSemRo
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.RodataDualArchRo2Common
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Rega
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Arm64.Native.ByteSemRo

/-!
# Arch-Isolated AArch64 `.rodata` Lowering, NX `byteSemRo`, & ELF64 Verification (`RO-2`)

Private-imports `LeanQbe.T.Arm64.*` only; exports arch-free `armByteSemRo : RoNativeSem`,
`armBuilt : RoCodeImage → Prop`, `armRoImg_byteSemRo_spec`, `armRoImg_nx_fault`,
`armElfInput`, `armElfBytes`, and `armElf_sound` so `RodataDualArchRo2Test` composes both
architectures with zero `Kraken.X64`/`Kraken.AArch64` collision.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Native

namespace LeanQbeTest.T.RodataDualArchRo2.Arm64

private def armHints : Arm64.armIsa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Arm64.armIsa lookupAndMixFn [])

private def armOrigCode : List _root_.Directive :=
  match Rega.lowerFn Arm64.armIsa armHints {} lookupAndMixFn [] with
  | .ok ds => ds
  | .error _ => []

private def armCode : List _root_.Directive :=
  Arm64.armIsa.postPair armOrigCode

private theorem arm_lower_ok :
    Rega.lowerFn Arm64.armIsa armHints {} lookupAndMixFn [] = .ok armOrigCode := rfl

private def lookupAndMixFlatFn : TFlatFn :=
  ⟨lookupAndMixFn.name, lookupAndMixFn.as, lookupAndMixFn.rs, reifyFunc lookupAndMixFn.body⟩

/-- `Rega.lowerFlatFn` produces the exact same AArch64 directives as `Rega.lowerFn`. -/
private theorem arm_flat_parity :
    Rega.lowerFlatFn Arm64.armIsa armHints {} lookupAndMixFlatFn =
      Rega.lowerFn Arm64.armIsa armHints {} lookupAndMixFn [] := by
  have h1 := Rega.lowerFlatFn_eq_lowerFn Arm64.armIsa armHints {} lookupAndMixFlatFn
  have hfn : lookupAndMixFlatFn.toFn = lookupAndMixFn := by
    unfold lookupAndMixFlatFn TFlatFn.toFn lookupAndMixFn
    congr 1
  rw [hfn] at h1
  exact h1 rfl

private def hasArmAdrp (sym : String) (ds : List _root_.Directive) : Bool :=
  ds.any fun
    | .instr ⟨_, .ADRP _ (.label l)⟩ => l == sym
    | _ => false

private def hasArmAddLo12 (sym : String) (ds : List _root_.Directive) : Bool :=
  ds.any fun
    | .instr ⟨_, .ADD_e _ _ (.imm ⟨.lo12 (.label l), .S0⟩)⟩ => l == sym
    | _ => false

#guard hasArmAdrp "k_mix32" armCode
#guard hasArmAddLo12 "k_mix32" armCode
#guard hasArmAdrp "k_pad_hdr" armCode
#guard hasArmAddLo12 "k_pad_hdr" armCode

/-- Arch-free handle to `Arm64.Native.byteSemRo` (hides `Kraken.AArch64` from importers). -/
public def armByteSemRo : RoNativeSem := Arm64.Native.byteSemRo

public theorem armByteSemRo_arch : armByteSemRo.arch = .aarch64 := by
  unfold armByteSemRo; rfl

/-- Arch-free build predicate: `img` is produced by `assembleArm64RoCodeImage` on `armCode` +
`roDefs` and matches `RoImgMatchesLayout`. -/
public def armBuilt (img : RoCodeImage) : Prop :=
  (∃ ablob, Arm64.Native.assembleArm64RoCodeImage ["lookup_and_mix"] armCode roDefs =
    .ok (img, ablob)) ∧
  RoImgMatchesLayout img

/-- Satisfiability guard: `assembleArm64RoCodeImage` succeeds and matches `roPackedBytes`. -/
private def armBuildOk : Bool :=
  match Arm64.Native.assembleArm64RoCodeImage ["lookup_and_mix"] armCode roDefs with
  | .ok (img, _) => img.nxValid ["lookup_and_mix"] && checkRoImgLayout img
  | .error _ => false

#guard armBuildOk

/-- **Closed, host-free AArch64 NX `RoCodeImage` `byteSemRo` specification (`<= std3`):**
verified directly against the `148` official Arm `ISA_A64_xml` rows with page-aligned
`ADRP + ADD :lo12:` (`Arm64.Native.byteSemRo`). -/
public theorem armRoImg_byteSemRo_spec {img : RoCodeImage} (hbuilt : armBuilt img) :
    img.Spec armByteSemRo lookupDom "lookup_and_mix" lookupAbi lookupPost := by
  rcases hbuilt with ⟨⟨ablob, hbuild⟩, hbytes, he1, he2⟩
  obtain ⟨_, harch, _, _, _, _, hcr, hrt, hsz63, _, _, _, _, _, _, _, hnx⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ["lookup_and_mix"] armCode roDefs
      img ablob hbuild
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "lookup_and_mix" = some off ∧ off < img.codeSize :=
    hok.entry_ok "lookup_and_mix" (by simp)
  have hconfBase := Arm64.Native.arm64_conformingCallRo_of_dom (abi := lookupAbi) (maxBytes := 64)
    hcr hrt hsz63 hentEx (by unfold maxNativeArenaBytes; decide)
  have hconfEx : Arm64.Native.Arm64HostConfExRo img "lookup_and_mix" lookupAbi lookupDom
      maxNativeStack := fun ins hdom =>
    hconfBase ins ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1
  have hdo : Arm64.Native.isDataOnlyArmProg (Arm64.Native.arm64RoTailDirs ablob) = true := by
    have hloaded := Arm64.Native.arm64RoHostOfBuild_loaded ["lookup_and_mix"] armCode roDefs
      img ablob hbuild 0 (by decide) (by change 0 + img.text.size < 2 ^ 64; omega)
    exact hloaded.2.2.1
  change img.Spec Arm64.Native.byteSemRo lookupDom "lookup_and_mix" lookupAbi lookupPost
  refine Arm64.Native.spec_byteSemRo_of_fnSpecRo
    (bound := Rega.effFrame Arm64.armTarget.toIsa armHints {} []) (nX := 0)
    (code := armCode) (tail := Arm64.Native.arm64RoTailDirs ablob)
    (hostOf := Arm64.Native.arm64RoHostOfBuild ["lookup_and_mix"] armCode roDefs
      img ablob hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) (by decide) (by decide) hdo hconfEx ?_
  intro baseAddr halign hfit
  obtain ⟨hprog, hlay, _, hcodeEnd, hload, hroOk⟩ :=
    Arm64.Native.arm64RoHostOfBuild_loaded ["lookup_and_mix"] armCode roDefs
      img ablob hbuild baseAddr halign hfit
  refine ⟨hprog, hlay, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) lookupAndMix, ?_, ?_⟩
  · refine Arm64.armPostPair_lowerFn_tables_ro_correct (k₀ := 0)
      (Arm64.Native.arm64RoHostOfBuild ["lookup_and_mix"] armCode roDefs
        img ablob hbuild baseAddr)
      armHints {} [] (img.roStateAt baseAddr) lookupAndMixFn
      (fun _ _ _ _ _ _ _ => False)
      (Rega.effFrame Arm64.armTarget.toIsa armHints {} []) 0 (fun _ => 0)
      lookupAndMix_wf arm_lower_ok
      ⟨Arm64.Native.arm64RoTailDirs ablob, by
        change armCode ++ Arm64.Native.arm64RoTailDirs ablob = List.drop 0 _
        rw [List.drop_zero]
        exact hprog.symm⟩
      hload.labels_unique (Nat.le_refl _) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm) hroOk
  · exact lookupAndMix_spec_of_roImg hbytes he1 he2

/-- **Formal AArch64 NX Fault Proof:** any instruction fetch from `.rodata`
(`baseAddr + img.rodataOff`) faults (`.unimplemented`, `¬ byteStep1Ro`). -/
private theorem armRoImg_nx_fault {img : RoCodeImage} (hbuilt : armBuilt img)
    (baseAddr : Int64) (s : _root_.MachineData) (Q : _root_.MachineState → Prop)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ¬ Arm64.Native.byteStep1Ro img baseAddr
        ⟨s, baseAddr + Int64.ofNat img.rodataOff⟩ Q := by
  rcases hbuilt with ⟨⟨ablob, hbuild⟩, hbytes, _, _⟩
  obtain ⟨_, _, _, _, _, _, hcr, hrt, _, _, _, _, _, _, _, _, _⟩ :=
    Arm64.Native.assembleArm64RoCodeImage_spec ["lookup_and_mix"] armCode roDefs
      img ablob hbuild
  have hroLt : img.rodataOff < img.text.size := by
    have hlen : img.rodataList.length = 32 := by rw [hbytes]; decide
    simp only [RoCodeImage.rodataList, RoCodeImage.rodataBytes, Array.length_toList] at hlen
    change (img.text.extract img.rodataOff img.text.size).size = 32 at hlen
    rw [ByteArray.size_extract] at hlen
    omega
  have h1 : (baseAddr + Int64.ofNat img.rodataOff).toBitVec.toNat =
      baseAddr.toUInt64.toNat + img.rodataOff := by
    have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    omega
  have hge : baseAddr.toUInt64.toNat + img.codeSize ≤
      (baseAddr + Int64.ofNat img.rodataOff).toUInt64.toNat := by
    change baseAddr.toUInt64.toNat + img.codeSize ≤
      (baseAddr + Int64.ofNat img.rodataOff).toBitVec.toNat
    omega
  have hlt : (baseAddr + Int64.ofNat img.rodataOff).toUInt64.toNat <
      baseAddr.toUInt64.toNat + img.text.size := by
    change (baseAddr + Int64.ofNat img.rodataOff).toBitVec.toNat <
      baseAddr.toUInt64.toNat + img.text.size
    omega
  exact Arm64.Native.stepBRo_nx_fault hge hlt

public def armElfInput : Asm.Elf64Input :=
  match packRodataImage roDefs, Arm64.AsmV2.lowerDirectives ["lookup_and_mix"] armCode false with
  | .ok packed, .ok lm => Arm64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def armElfBytes : ByteArray :=
  match Asm.serializeElf64 armElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Asm.serializeElf64 armElfInput).isOk

public theorem armElf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 armElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness armElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound armElfInput bs hser

#assert_std3 LeanQbeTest.T.RodataDualArchRo2.Arm64.arm_flat_parity
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.Arm64.armRoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.Arm64.armRoImg_nx_fault
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.Arm64.armElf_sound
#assert_std3 LeanQbe.T.Arm64.armPostPair_lowerFn_tables_ro_correct
#assert_std3 LeanQbe.T.Arm64.Native.stepBRo_nx_fault
#assert_std3 LeanQbe.T.Arm64.Native.spec_byteSemRo_of_fnSpecRo

end LeanQbeTest.T.RodataDualArchRo2.Arm64
