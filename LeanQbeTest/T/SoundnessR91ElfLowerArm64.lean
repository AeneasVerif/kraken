/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
public import LeanQbe.T.AsmV2.Elf64Sound
public import LeanQbe.T.Native.Spec
import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.NativeBridge
import LeanQbe.T.Arm64.AsmV2.ElfLower
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.Arm64.AsmV2.Encode
meta import LeanQbe.T.Arm64.AsmV2.CodeImageBridge
meta import LeanQbe.T.Arm64.AsmV2.ImageCheck
meta import LeanQbe.T.Arm64.AsmV2.ElfLower
meta import LeanQbe.T.Native.Std3Guard

/-!
# Audit R91 AArch64 Soundness Witnesses (`P1-9`, `P1-10`, `P1-11`, `P2-7`)

Arch-isolated (`0` `Kraken.X64`) AArch64 regression witnesses composed into
`LeanQbeTest.T.SoundnessR91ElfLowerTest`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR91ElfLowerArm64

open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open LeanQbe.T.Native
open Kraken.AArch64

/-! ## 1. `P1-9`: Mandatory AArch64 4-Byte PC/Base Alignment (`baseAddr % 4 = 0`) -/

private theorem unaligned_0x400001 : (0x400001 : Int64).toUInt64.toNat % 4 ≠ 0 := by decide

private def arm64TrivialProg : Kraken.AArch64.Program :=
  [ .label "f"
  , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]

/-- `P1-9`: `ArmXmlKrakenNoPageDecodeRel` rejects unaligned `baseAddr = 0x400001`. -/
theorem p1_9_noPageDecodeRel_rejects_unaligned :
    ∀ labelsNat poolAddr bs sz ins pc labels,
      ¬ Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel
          0x400001 labelsNat poolAddr bs sz ins pc labels :=
  Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel_rejects_unaligned unaligned_0x400001

/-- `P1-9`: `Arm64V2AlignedCodeLoaded` rejects unaligned `baseAddr = 0x400001`. -/
theorem p1_9_alignedCodeLoaded_rejects_unaligned
    (DecodeRel : Arm64.AsmV2.NativeBridge.Arm64V2DecodeRel)
    (img : CodeImage) (h : _root_.Host) :
    ¬ Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded DecodeRel img 0x400001 h :=
  Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded.rejects_unaligned unaligned_0x400001

/-- `P1-9`: `Arm64V2CodeLoaded ArmXmlKrakenNoPageDecodeRel` rejects `0x400001` on any image with
an instruction directive. -/
theorem p1_9_codeLoaded_noPage_rejects_unaligned
    (img : CodeImage) (h : _root_.Host) {k : Nat} {ins : Kraken.AArch64.Instr}
    (hins : h.prog[k]? = some (.instr ins)) :
    ¬ Arm64.AsmV2.NativeBridge.Arm64V2CodeLoaded
        Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel img 0x400001 h :=
  Arm64.AsmV2.NativeBridge.Arm64V2CodeLoaded_noPage_rejects_unaligned unaligned_0x400001 hins

/-- `P1-9`: Both `arm64V2AlignedHostNativeSem` and `arm64V2AlignedNativeSem` enforce
`baseAddr % 4 = 0` on every operational return witness. -/
theorem p1_9_alignedNativeSems_require_mod4
    (DecodeRel : Arm64.AsmV2.NativeBridge.Arm64V2DecodeRel)
    (hostOf : Int64 → _root_.Host) (maxStack : Nat)
    (img : CodeImage) (entry : String) (abi : NativeAbi) (ins : NativeInputs) (obs : NativeObs) :
    ((Arm64.AsmV2.NativeBridge.arm64V2AlignedHostNativeSem DecodeRel hostOf maxStack).mayReturn
        img entry abi ins obs →
      ∃ b : Int64, b.toUInt64.toNat % 4 = 0 ∧
        Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded DecodeRel img b (hostOf b)) ∧
    ((Arm64.AsmV2.NativeBridge.arm64V2AlignedNativeSem DecodeRel maxStack).mayReturn
        img entry abi ins obs →
      ∃ (b : Int64) (h : _root_.Host), b.toUInt64.toNat % 4 = 0 ∧
        Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded DecodeRel img b h) :=
  ⟨Arm64.AsmV2.NativeBridge.arm64V2AlignedHostNativeSem_mayReturn_aligned4,
   Arm64.AsmV2.NativeBridge.arm64V2AlignedNativeSem_mayReturn_aligned4⟩

/-- `P1-9` positive/negative witness on a concrete assembled AArch64 `CodeImage`: loads under
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel` at `0x400000`, rejected at `0x400001`. -/
theorem p1_9_arm64_aligned_0x400000_ok (img : CodeImage)
    (hbuild : Arm64.AsmV2.NativeBridge.assembleArm64CodeImage {} ["f"] arm64TrivialProg = .ok img) :
    Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded
      Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel img 0x400000
      (Arm64.AsmV2.NativeBridge.arm64V2HostOfBuild {} ["f"] arm64TrivialProg img hbuild 0x400000) ∧
    ¬ Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded
      Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel img 0x400001
      (Arm64.AsmV2.NativeBridge.arm64V2HostOfBuild
        {} ["f"] arm64TrivialProg img hbuild 0x400001) := by
  obtain ⟨_, _, _, _, _, hsz63, _, _⟩ :=
    Arm64.AsmV2.NativeBridge.assembleArm64CodeImage_spec {} ["f"] arm64TrivialProg img hbuild
  have hfit : (0x400000 : Int64).toUInt64.toNat + img.text.size < 2 ^ 64 := by
    change 0x400000 + img.text.size < 2 ^ 64; omega
  have hok :=
    (Arm64.AsmV2.NativeBridge.arm64V2HostOfBuild_loaded_aligned {} ["f"] arm64TrivialProg img
      hbuild 0x400000 (by decide) hfit).2.2
  exact ⟨hok, p1_9_alignedCodeLoaded_rejects_unaligned _ _ _⟩

public def arm64TrivialCodeImage : Except String CodeImage :=
  Arm64.AsmV2.NativeBridge.assembleArm64CodeImage {} ["f"] arm64TrivialProg

#guard arm64TrivialCodeImage.isOk

/-- Arch-free summary witness for `P1-9` exported to `SoundnessR91ElfLowerTest`. -/
public theorem p1_9_arm64_summary (img : CodeImage) (hbuild : arm64TrivialCodeImage = .ok img) :
    img.arch = .aarch64 ∧
    (0x400001 : Int64).toUInt64.toNat % 4 ≠ 0 ∧
    (0x400000 : Int64).toUInt64.toNat % 4 = 0 := by
  have ⟨halign, _⟩ := p1_9_arm64_aligned_0x400000_ok img hbuild
  exact ⟨halign.loaded.arch_eq, unaligned_0x400001, rfl⟩

/-! ## 1b. `P2-21`: `ImageCheck.checkImage{Core,}_hosts_aligned` Regression Witness -/

private def arm64TrivialImageLit : Arm64.AsmV2.ImageCheck.ImageLit :=
  let k := Arm64.AsmV2.ImageCheck.labelKey "f"
  { textNat := 0xd65f03c0 ||| (1 <<< 32)
    textLen := 4
    codeEnd := 4
    numLabels := 1
    keyBits := k.log2 + 1
    lblKeys := k
    lblOffs := 0
    hints := 0
    pool := []
    entries := [("f", 0)] }

private theorem arm64TrivialImageLit_check :
    Arm64.AsmV2.ImageCheck.checkImage arm64TrivialProg arm64TrivialImageLit ["f"] = true := by
  decide

#guard Arm64.AsmV2.ImageCheck.checkImage arm64TrivialProg arm64TrivialImageLit ["f"]

/-- `P2-21`: Concrete regression witness exercising `checkImageCore_hosts_aligned` (at `0x400000`)
and `checkImage_hosts_aligned` (at `0x400004`), while rejecting unaligned `0x400001`. -/
theorem p2_21_checkImage_hosts_aligned_ok :
    (arm64TrivialProg.IsInfixAt
        (@_root_.Host.prog
          (Arm64.AsmV2.ImageCheck.imageHostOf
            (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check) 0x400000)) 0 ∧
      Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded
        Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel arm64TrivialImageLit.image 0x400000
        (Arm64.AsmV2.ImageCheck.imageHostOf
          (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check) 0x400000)) ∧
    (arm64TrivialProg.IsInfixAt
        (@_root_.Host.prog
          (Arm64.AsmV2.ImageCheck.imageHostOf
            (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check) 0x400004)) 0 ∧
      Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded
        Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel arm64TrivialImageLit.image 0x400004
        (Arm64.AsmV2.ImageCheck.imageHostOf
          (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check) 0x400004)) ∧
    ¬ Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded
        Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel arm64TrivialImageLit.image 0x400001
        (Arm64.AsmV2.ImageCheck.imageHostOf
          (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check) 0x400001) := by
  have hsz := Arm64.AsmV2.ImageCheck.checkImageCore_textSize
    (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check)
  have hfit0 :
      (0x400000 : Int64).toUInt64.toNat + arm64TrivialImageLit.image.text.size < 2 ^ 64 := by
    rw [hsz]; decide
  have hfit4 :
      (0x400004 : Int64).toUInt64.toNat + arm64TrivialImageLit.image.text.size < 2 ^ 64 := by
    rw [hsz]; decide
  have hcore := Arm64.AsmV2.ImageCheck.checkImageCore_hosts_aligned
    (Arm64.AsmV2.ImageCheck.checkImage_core arm64TrivialImageLit_check)
    (Arm64.AsmV2.ImageCheck.checkImage_labelsUnique arm64TrivialImageLit_check)
    0x400000 (by decide) hfit0
  have hfull := Arm64.AsmV2.ImageCheck.checkImage_hosts_aligned
    arm64TrivialImageLit_check 0x400004 (by decide) hfit4
  exact ⟨hcore, hfull, p1_9_alignedCodeLoaded_rejects_unaligned _ _ _⟩

/-! ## 2. `P1-10`: Arm64 `toElf64InputRo` `sh_addralign = 16` (`loopAlign = true`) -/

private def sampleRoDef : RodataDef :=
  RodataDef.ofBytes "k_data" (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]) 8 true

private def samplePackedRo : PackedRodata :=
  match packRodataImage [sampleRoDef] with
  | .ok p => p
  | .error _ => { bytes := ByteArray.empty, entries := [], maxAlign := 1 }

private def arm64LoopRoProg : List Kraken.AArch64.Directive :=
  [ .label "fn_ro"
  , .instr ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.label "k_data")⟩
  , .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
      (.imm { imm := .lo12 (.label "k_data"), shift := .S0 })⟩
  , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]

/-- Arch-free concrete `Elf64Input` for Arm64 `loopAlign = true` + `.rodata` (`P1-10`). -/
public def arm64LoopRoElfInput : Except String Elf64Input :=
  (Arm64.AsmV2.lowerDirectives ["fn_ro"] arm64LoopRoProg true false).map
    (Arm64.AsmV2.toElf64InputRo · samplePackedRo)

/-- `P1-10`: Arm64 `toElf64InputRo` with `loopAlign = true` sets `textAlign = 16`, and
`serializeElf64` emits `.text` `sh_addralign = 16` (`sh_offset = 64`, `64 % 16 = 0`). -/
public theorem p1_10_arm64_toElf64InputRo_align16 (inp : Elf64Input)
    (hinp : arm64LoopRoElfInput = .ok inp)
    (elf : ByteArray) (hser : serializeElf64 inp = .ok elf) :
    inp.mach = .aarch64 ∧ inp.textAlign = 16 ∧
    ∃ w : Elf64SoundWitness inp elf,
      w.shdrs[1]!.shAddrAlign = 16 ∧ w.shdrs[1]!.shOffset = 64 ∧ 64 % 16 = 0 := by
  unfold arm64LoopRoElfInput at hinp
  cases hl : Arm64.AsmV2.lowerDirectives ["fn_ro"] arm64LoopRoProg true false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have hwf := Arm64.AsmV2.toElf64InputRo_wf ["fn_ro"] arm64LoopRoProg true false lm hl
      samplePackedRo
    have hta : (Arm64.AsmV2.toElf64InputRo lm samplePackedRo).textAlign = 16 := hwf.2.2.2.1
    obtain ⟨w⟩ := serializeElf64_sound _ elf hser
    have hsh := w.text_shdr
    refine ⟨hwf.1, hta, w, ?_, by rw [hsh], by decide⟩
    rw [hsh, hta]; rfl

#guard
  match arm64LoopRoElfInput with
  | .ok inp => inp.textAlign == 16 && (serializeElf64 inp).isOk
  | .error _ => false

/-! ## 3. `P1-11`: Arm64 Relocated-Module (`lm.relocs ≠ []`) Soundness -/

private def arm64RelocProg : List Kraken.AArch64.Directive :=
  [ .label "caller"
  , .instr ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.label "k_data")⟩
  , .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
      (.imm { imm := .lo12 (.label "k_data"), shift := .S0 })⟩
  , .instr ⟨.W64, .BL (.label "ext_helper")⟩
  , .instr ⟨.W64, .B (.label "ext_tail")⟩ ]

/-- `P1-11`: Arm64 relocated-module (`lm.relocs ≠ []`) soundness connecting bytes, labels,
and all 4 relocation kinds/symbols/addends/placeholder zero fields directly to `arm64RelocProg`. -/
theorem p1_11_arm64_reloc_sound (lm : Arm64.AsmV2.ElfLoweredModule)
    (h : Arm64.AsmV2.lowerDirectives ["caller"] arm64RelocProg true false = .ok lm) :
    ∃ choices : Arm64.AsmV2.RelaxChoices,
      (lm.labels.map (·.name)).Nodup ∧
      Arm64.AsmV2.Arm64RelocDirsSound choices lm.blob.bytes
        (Arm64.AsmV2.lookupLabel lm.blob.labels) (Arm64.AsmV2.lookupPoolAddr lm.blob)
        arm64RelocProg lm.relocs 0 ∧
      (∀ r ∈ lm.relocs,
        r.offset % 4 = 0 ∧ r.offset + 4 ≤ lm.blob.codeEnd ∧
        r.addend = 0 ∧ r.sym.isEmpty = false) := by
  obtain ⟨choices, _, _, _, _, _, _, hnd, _, hrelDirs, hrelWf, _, _⟩ :=
    Arm64.AsmV2.lowerDirectives_reloc_sound ["caller"] arm64RelocProg true false lm h
  exact ⟨choices, hnd, hrelDirs, hrelWf⟩

public def arm64RelocElfInput : Except String Elf64Input :=
  (Arm64.AsmV2.lowerDirectives ["caller"] arm64RelocProg true false).map
    (Arm64.AsmV2.toElf64InputRo · samplePackedRo)

public theorem p1_11_arm64_reloc_summary (inp : Elf64Input)
    (hinp : arm64RelocElfInput = .ok inp) :
    inp.mach = .aarch64 ∧ inp.textAlign = 16 ∧
    (∀ r ∈ inp.relocs, r.offset % 4 = 0 ∧ r.offset + 4 ≤ inp.text.size ∧
      r.addend = 0 ∧ r.sym.isEmpty = false) := by
  unfold arm64RelocElfInput at hinp
  cases hl : Arm64.AsmV2.lowerDirectives ["caller"] arm64RelocProg true false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have ⟨_, _, _, hrelWf⟩ := p1_11_arm64_reloc_sound lm hl
    have hwf := Arm64.AsmV2.toElf64InputRo_wf ["caller"] arm64RelocProg true false lm hl
      samplePackedRo
    refine ⟨hwf.1, hwf.2.2.2.1, ?_⟩
    intro r hr
    have ⟨hm4, hlt⟩ := hwf.2.2.2.2.2.2.1 r hr
    have ⟨_, _, hadd, hne⟩ := hrelWf r hr
    exact ⟨hm4, hlt, hadd, hne⟩

#guard
  match Arm64.AsmV2.lowerDirectives ["caller"] arm64RelocProg true false with
  | .ok lm =>
    lm.relocs.length == 4 &&
    lm.relocs[0]!.sym == "k_data" && lm.relocs[0]!.kind == .aarch64AdrPrelPgHi21 &&
      lm.relocs[0]!.addend == 0 &&
    lm.relocs[1]!.sym == "k_data" && lm.relocs[1]!.kind == .aarch64AddAbsLo12Nc &&
      lm.relocs[1]!.addend == 0 &&
    lm.relocs[2]!.sym == "ext_helper" && lm.relocs[2]!.kind == .aarch64Call26 &&
      lm.relocs[2]!.addend == 0 &&
    lm.relocs[3]!.sym == "ext_tail" && lm.relocs[3]!.kind == .aarch64Jump26 &&
      lm.relocs[3]!.addend == 0
  | .error _ => false

/-! ## 4. `P2-7`: Arm64 0-Byte `.rodata` Symbol Preservation (Never `SHN_UNDEF`) -/

private def zeroRoDef : RodataDef :=
  RodataDef.ofBytes "empty_ro" ByteArray.empty 8 true

private def zeroPackedRo : PackedRodata :=
  match packRodataImage [zeroRoDef] with
  | .ok p => p
  | .error _ => { bytes := ByteArray.empty, entries := [], maxAlign := 1 }

private def arm64ZeroRoProg : List Kraken.AArch64.Directive :=
  [ .label "use_empty_ro"
  , .instr ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.label "empty_ro")⟩
  , .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64)
      (.imm { imm := .lo12 (.label "empty_ro"), shift := .S0 })⟩
  , .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]

public def arm64ZeroRoElfInput : Except String Elf64Input :=
  (Arm64.AsmV2.lowerDirectives ["use_empty_ro"] arm64ZeroRoProg true false).map
    (Arm64.AsmV2.toElf64InputRo · zeroPackedRo)

/-- `P2-7`: 0-byte `.rodata` symbol `"empty_ro"` on Arm64 is preserved as defined `STT_OBJECT`
in `.rodata` (`st_shndx = 2`, never `SHN_UNDEF`), even when referenced by `ADRP + ADD :lo12:`. -/
public theorem p2_7_arm64_zero_byte_rodata_defined (inp : Elf64Input)
    (hinp : arm64ZeroRoElfInput = .ok inp) (elf : ByteArray) (hser : serializeElf64 inp = .ok elf) :
    (∃ s ∈ inp.syms,
      s.name = "empty_ro" ∧ s.isDefined = true ∧ s.inRodata = true ∧ s.size = 0 ∧
      ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
        w.symEntries[idx]!.stShndx = 2 ∧ symType w.symEntries[idx]!.stInfo = 1) ∧
    (∀ s ∈ inp.syms, s.name = "empty_ro" → s.isDefined = true) := by
  unfold arm64ZeroRoElfInput at hinp
  cases hl : Arm64.AsmV2.lowerDirectives ["use_empty_ro"] arm64ZeroRoProg true false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have hpack : zeroPackedRo.entries =
        [{ name := "empty_ro", offset := 0, size := 0, align := 8, isGlobal := true }] := rfl
    have heMem : { name := "empty_ro", offset := 0, size := 0, align := 8, isGlobal := true } ∈
        zeroPackedRo.entries := by rw [hpack]; exact List.mem_singleton_self _
    have hwA := (Arm64.AsmV2.toElf64InputRo_wf ["use_empty_ro"] arm64ZeroRoProg true false lm hl
      zeroPackedRo).2.2.2.2.2.2.2.2.2 _ heMem
    obtain ⟨sA, hsAMem, hnmA, _, hszA, _, hdefA, _, hroA⟩ := hwA.1
    obtain ⟨wA, idxA, _, _, _, _, _, _, _, _, htpA, _, hshA, _⟩ :=
      serializeElf64_rodata_sym _ elf hser sA hsAMem hroA
    exact ⟨⟨sA, hsAMem, hnmA, hdefA, hroA, hszA, wA, idxA, hshA, htpA⟩, hwA.2⟩

#guard
  match arm64ZeroRoElfInput with
  | .ok inp => (serializeElf64 inp).isOk
  | .error _ => false

#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.ArmXmlKrakenNoPageDecodeRel_rejects_unaligned
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64V2AlignedCodeLoaded.rejects_unaligned
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.Arm64V2CodeLoaded_noPage_rejects_unaligned
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2HostOfBuild_loaded_aligned
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2AlignedHostNativeSem_mayReturn_aligned4
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2AlignedNativeSem_mayReturn_aligned4
#assert_std3 LeanQbe.T.Arm64.AsmV2.NativeBridge.arm64V2AlignedHostNativeSem_of_hostNativeSem
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImageCore_hosts_aligned
#assert_std3 LeanQbe.T.Arm64.AsmV2.ImageCheck.checkImage_hosts_aligned
#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_reloc_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.lowerDirectives_sound
#assert_std3 LeanQbe.T.Arm64.AsmV2.toElf64InputRo_wf
#assert_std3 p1_9_noPageDecodeRel_rejects_unaligned
#assert_std3 p1_9_alignedCodeLoaded_rejects_unaligned
#assert_std3 p1_9_codeLoaded_noPage_rejects_unaligned
#assert_std3 p1_9_alignedNativeSems_require_mod4
#assert_std3 p1_9_arm64_aligned_0x400000_ok
#assert_std3 p1_9_arm64_summary
#assert_std3 p2_21_checkImage_hosts_aligned_ok
#assert_std3 p1_10_arm64_toElf64InputRo_align16
#assert_std3 p1_11_arm64_reloc_sound
#assert_std3 p1_11_arm64_reloc_summary
#assert_std3 p2_7_arm64_zero_byte_rodata_defined

end LeanQbeTest.T.SoundnessR91ElfLowerArm64
