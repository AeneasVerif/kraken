/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.EmitElf
public import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Asm.Elf64
meta import LeanQbe.T.Asm.EmitElf
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Native.Std3Guard

/-!
# Audit R91 x86-64 Soundness Witnesses (`P1-10`, `P1-11`, `P2-7`)

Arch-isolated (`0` `Kraken.AArch64`) x86-64 regression witnesses composed into
`LeanQbeTest.T.SoundnessR91ElfLowerTest`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR91ElfLowerX64

open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.AsmV2.Elf64Sound
open Kraken.X64

private def sampleRoDef : RodataDef :=
  RodataDef.ofBytes "k_data" (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]) 8 true

private def samplePackedRo : PackedRodata :=
  match packRodataImage [sampleRoDef] with
  | .ok p => p
  | .error _ => { bytes := ByteArray.empty, entries := [], maxAlign := 1 }

private def ripSymAddr (sym : String) : _root_.AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label sym) .after_current_instruction }

/-! ## 1. `P1-10`: Amd64 `toElf64InputRo_wf` -/

private def x64RelocProg : List _root_.Directive :=
  [ .label "caller"
  , .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (ripSymAddr "k_data")))
  , .instr (.regular .W64 .W64
      (.call (.rel (.sub (.label "ext_helper") .after_current_instruction))))
  , .instr (.regular .W64 .W64
      (.jmp (.rel (.sub (.label "ext_tail") .after_current_instruction)))) ]

public def x64RelocRoElfInput : Except String Elf64Input :=
  (Amd64.AsmV2.lowerDirectives ["caller"] x64RelocProg true false).map
    (Amd64.AsmV2.toElf64InputRo · samplePackedRo)

public theorem p1_10_x64_toElf64InputRo_align32 (inp : Elf64Input)
    (hinp : x64RelocRoElfInput = .ok inp)
    (elf : ByteArray) (hser : serializeElf64 inp = .ok elf) :
    inp.mach = .x86_64 ∧ inp.textAlign = 32 ∧
    ∃ w : Elf64SoundWitness inp elf,
      w.shdrs[1]!.shAddrAlign = 32 ∧ w.shdrs[1]!.shOffset = 64 ∧ 64 % 32 = 0 := by
  unfold x64RelocRoElfInput at hinp
  cases hl : Amd64.AsmV2.lowerDirectives ["caller"] x64RelocProg true false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have hwf := Amd64.AsmV2.toElf64InputRo_wf
      ["caller"] x64RelocProg true false lm hl samplePackedRo
    have hta : (Amd64.AsmV2.toElf64InputRo lm samplePackedRo).textAlign = 32 := hwf.2.2.1
    obtain ⟨w⟩ := serializeElf64_sound _ elf hser
    have hsh := w.text_shdr
    refine ⟨hwf.1, hta, w, ?_, by rw [hsh], by decide⟩
    rw [hsh, hta]; rfl

/-! ## 2. `P1-11`: Amd64 Closed `lm.labels` & Relocated (`lm.relocs ≠ []`) Soundness -/

private def x64ClosedProg : List _root_.Directive :=
  [ .label "entry"
  , .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 0))))
  , .label ".Lloop"
  , .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 1))))
  , .instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.imm (.int64 4))))
  , .instr (.regular .W64 .W64 (.jcc .l ".Lloop"))
  , .label ".Ldone"
  , .instr (.regular .W64 .W64 .ret) ]

/-- `P1-11`: Amd64 closed-module `lm.labels` offsets agree with `mkX64V2Layout` for BOTH
`loopAlign = false` and `loopAlign = true`. -/
theorem p1_11_x64_closed_labels_sound
    (lm0 lm1 : Amd64.AsmV2.ElfLoweredModule)
    (h0 : Amd64.AsmV2.lowerDirectives ["entry"] x64ClosedProg false true = .ok lm0)
    (hno0 : lm0.relocs = [])
    (h1 : Amd64.AsmV2.lowerDirectives ["entry"] x64ClosedProg true true = .ok lm1)
    (hno1 : lm1.relocs = []) (baseAddr : Int64) :
    ((lm0.labels.map (·.name)).Nodup ∧
      ∃ rc, ∀ lbl ∈ lm0.labels,
        ∃ k < x64ClosedProg.length, x64ClosedProg[k]? = some (.label lbl.name) ∧
          ((Amd64.AsmV2.mkX64V2Layout rc x64ClosedProg baseAddr).apply x64ClosedProg).sizeBefore k =
            lbl.offset) ∧
    ((lm1.labels.map (·.name)).Nodup ∧
      ∃ rc dirsAligned, Amd64.AsmV2.DirsNopPadded x64ClosedProg dirsAligned ∧
        ∀ lbl ∈ lm1.labels,
          ∃ k < dirsAligned.length, dirsAligned[k]? = some (.label lbl.name) ∧
            ((Amd64.AsmV2.mkX64V2Layout rc dirsAligned baseAddr).apply dirsAligned).sizeBefore k =
              lbl.offset) := by
  obtain ⟨rc0, _, _, _, hnd0, hmem0, _⟩ :=
    Amd64.AsmV2.lowerDirectives_closed_labels_sound
      ["entry"] x64ClosedProg true lm0 h0 hno0 baseAddr
  obtain ⟨rc1, dirsA, hpad1, _, _, _, hnd1, hmem1, _⟩ :=
    Amd64.AsmV2.lowerDirectives_closed_labels_sound_aligned
      ["entry"] x64ClosedProg true lm1 h1 hno1 baseAddr
  refine ⟨⟨hnd0, rc0, fun lbl hl => ?_⟩, ⟨hnd1, rc1, dirsA, hpad1, fun lbl hl => ?_⟩⟩
  · obtain ⟨k, hk, hgk, hsb, _, _⟩ := hmem0 lbl hl
    exact ⟨k, hk, hgk, hsb⟩
  · obtain ⟨k, hk, hgk, hsb, _, _⟩ := hmem1 lbl hl
    exact ⟨k, hk, hgk, hsb⟩

#guard
  match Amd64.AsmV2.lowerDirectives ["entry"] x64ClosedProg false true,
        Amd64.AsmV2.lowerDirectives ["entry"] x64ClosedProg true true with
  | .ok lm0, .ok lm1 => lm0.relocs.isEmpty && lm1.relocs.isEmpty &&
      lm0.labels.length == 3 && lm1.labels.length == 3
  | _, _ => false

/-- `P1-11`: Amd64 relocated-module (`lm.relocs ≠ []`) soundness witness connecting bytes, labels,
and relocation kinds/symbols/addends/placeholders directly to `x64RelocProg` via Intel XED. -/
theorem p1_11_x64_reloc_sound (lm : Amd64.AsmV2.ElfLoweredModule)
    (h : Amd64.AsmV2.lowerDirectives ["caller"] x64RelocProg true false = .ok lm)
    (baseAddr : Int64) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    ∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      Amd64.AsmV2.X64RelocDirsSound lm.bytes baseAddr labels x64RelocProg lm.labels lm.relocs 0
        lm.bytes.size :=
  Amd64.AsmV2.lowerDirectives_reloc_sound ["caller"] x64RelocProg true false lm h baseAddr

public theorem p1_11_x64_reloc_summary (inp : Elf64Input)
    (hinp : x64RelocRoElfInput = .ok inp) :
    inp.mach = .x86_64 ∧ inp.textAlign = 32 ∧
    (∀ r ∈ inp.relocs, r.offset + 4 ≤ inp.text.size ∧
      (inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  unfold x64RelocRoElfInput at hinp
  cases hl : Amd64.AsmV2.lowerDirectives ["caller"] x64RelocProg true false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have hwf := Amd64.AsmV2.toElf64InputRo_wf
      ["caller"] x64RelocProg true false lm hl samplePackedRo
    exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.2.1⟩

#guard
  match Amd64.AsmV2.lowerDirectives ["caller"] x64RelocProg true false with
  | .ok lm =>
    lm.relocs.length == 3 &&
    lm.relocs[0]!.sym == "k_data" && lm.relocs[0]!.kind == .x86_64Pc32 &&
      lm.relocs[0]!.addend == -4 &&
    lm.relocs[1]!.sym == "ext_helper" && lm.relocs[1]!.kind == .x86_64Plt32 &&
      lm.relocs[1]!.addend == -4 &&
    lm.relocs[2]!.sym == "ext_tail" && lm.relocs[2]!.kind == .x86_64Plt32 &&
      lm.relocs[2]!.addend == -4
  | .error _ => false

/-! ## 3. `P2-7`: Amd64 0-Byte `.rodata` & `.prefetch`/`.avx` RIP-Relative Soundness -/

private def zeroRoDef : RodataDef :=
  RodataDef.ofBytes "empty_ro" ByteArray.empty 8 true

private def zeroPackedRo : PackedRodata :=
  match packRodataImage [zeroRoDef] with
  | .ok p => p
  | .error _ => { bytes := ByteArray.empty, entries := [], maxAlign := 1 }

private def x64ZeroRoProg : List _root_.Directive :=
  [ .label "use_empty_ro"
  , .instr (.regular .W64 .W64 (.lea (.low .rax .W64) (ripSymAddr "empty_ro")))
  , .instr (.regular .W64 .W64 .ret) ]

public def x64ZeroRoElfInput : Except String Elf64Input :=
  (Amd64.AsmV2.lowerDirectives ["use_empty_ro"] x64ZeroRoProg true false).map
    (Amd64.AsmV2.toElf64InputRo · zeroPackedRo)

/-- `P2-7`: 0-byte `.rodata` symbol `"empty_ro"` on x86-64 is preserved as defined `STT_OBJECT`
in `.rodata` (`st_shndx = 2`, never `SHN_UNDEF`), even when referenced by `lea empty_ro(%rip)`. -/
public theorem p2_7_x64_zero_byte_rodata_defined (inp : Elf64Input)
    (hinp : x64ZeroRoElfInput = .ok inp) (elf : ByteArray) (hser : serializeElf64 inp = .ok elf) :
    (∃ s ∈ inp.syms,
      s.name = "empty_ro" ∧ s.isDefined = true ∧ s.inRodata = true ∧ s.size = 0 ∧
      ∃ (w : Elf64SoundWitness inp elf) (idx : Nat),
        w.symEntries[idx]!.stShndx = 2 ∧ symType w.symEntries[idx]!.stInfo = 1) ∧
    (∀ s ∈ inp.syms, s.name = "empty_ro" → s.isDefined = true) := by
  unfold x64ZeroRoElfInput at hinp
  cases hl : Amd64.AsmV2.lowerDirectives ["use_empty_ro"] x64ZeroRoProg true false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have hpack : zeroPackedRo.entries =
        [{ name := "empty_ro", offset := 0, size := 0, align := 8, isGlobal := true }] := rfl
    have heMem : { name := "empty_ro", offset := 0, size := 0, align := 8, isGlobal := true } ∈
        zeroPackedRo.entries := by rw [hpack]; exact List.mem_singleton_self _
    have hwX := (Amd64.AsmV2.toElf64InputRo_wf ["use_empty_ro"] x64ZeroRoProg true false lm hl
      zeroPackedRo).2.2.2.2.2.2.2 _ heMem
    obtain ⟨sX, hsXMem, hnmX, _, hszX, _, hdefX, _, hroX⟩ := hwX.1
    obtain ⟨wX, idxX, _, _, _, _, _, _, _, _, htpX, _, hshX, _⟩ :=
      serializeElf64_rodata_sym _ elf hser sX hsXMem hroX
    exact ⟨⟨sX, hsXMem, hnmX, hdefX, hroX, hszX, wX, idxX, hshX, htpX⟩, hwX.2⟩

#guard
  match x64ZeroRoElfInput with
  | .ok inp => (serializeElf64 inp).isOk
  | .error _ => false

private def x64PrefetchRipInstr : _root_.Instr :=
  .regular .W64 .W64 (.prefetch .t0 (ripSymAddr "k_pf"))

private def x64AvxVaddsdRipInstr : _root_.Instr :=
  .avx .W64 .W128 (.vaddsd (.xmm .mm0) (.xmm .mm1) (.mem (ripSymAddr "k_f64")))

private def x64AvxVinsertf128RipInstr : _root_.Instr :=
  .avx .W64 .W256 (.vinsertf128 (.ymm .mm0) (.ymm .mm1) (.mem (ripSymAddr "k_vec128")) (.int64 1))

private def x64AvxEvexVmovupdRipInstr : _root_.Instr :=
  .avx .W64 .W512 (.vmovupd (.avx (.zmm .mm0)) (.mem (ripSymAddr "k_vec512")))

private def x64AvxPrefetchRipProg : List _root_.Directive :=
  [ .label "simd_ro"
  , .instr x64PrefetchRipInstr
  , .instr x64AvxVaddsdRipInstr
  , .instr x64AvxVinsertf128RipInstr
  , .instr x64AvxEvexVmovupdRipInstr
  , .instr (.regular .W64 .W64 .ret) ]

/-- `P2-7`: `ripAddrOfInstr?` covers `.prefetch` and `.avx` (VEX128, VEX256+imm8, EVEX512)
RIP-relative instructions, and `lowerDirectives_reloc_sound` certifies all emitted `R_X86_64_PC32`
relocations (including `addend = -5` for `imm8` `vinsertf128`). -/
theorem p2_7_x64_rip_prefetch_avx_sound (lm : Amd64.AsmV2.ElfLoweredModule)
    (h : Amd64.AsmV2.lowerDirectives ["simd_ro"] x64AvxPrefetchRipProg false false = .ok lm)
    (baseAddr : Int64) :
    Amd64.AsmV2.ripAddrOfInstr? x64PrefetchRipInstr = some (ripSymAddr "k_pf") ∧
    Amd64.AsmV2.ripAddrOfInstr? x64AvxVaddsdRipInstr = some (ripSymAddr "k_f64") ∧
    Amd64.AsmV2.ripAddrOfInstr? x64AvxVinsertf128RipInstr = some (ripSymAddr "k_vec128") ∧
    Amd64.AsmV2.ripAddrOfInstr? x64AvxEvexVmovupdRipInstr = some (ripSymAddr "k_vec512") ∧
    ∃ labels : Kraken.Label → Int64,
      Amd64.AsmV2.X64RelocDirsSound lm.bytes baseAddr labels x64AvxPrefetchRipProg
        lm.labels lm.relocs 0 lm.bytes.size := by
  obtain ⟨_, _, labels, _, hds⟩ :=
    Amd64.AsmV2.lowerDirectives_reloc_sound
      ["simd_ro"] x64AvxPrefetchRipProg false false lm h baseAddr
  exact ⟨rfl, rfl, rfl, rfl, labels, hds⟩

public def x64AvxPrefetchElfInput : Except String Elf64Input :=
  (Amd64.AsmV2.lowerDirectives ["simd_ro"] x64AvxPrefetchRipProg false false).map
    Amd64.AsmV2.toElf64Input

public theorem p2_7_x64_rip_prefetch_avx_summary (inp : Elf64Input)
    (hinp : x64AvxPrefetchElfInput = .ok inp) :
    inp.mach = .x86_64 ∧ inp.textAlign = 16 ∧
    (∀ r ∈ inp.relocs, r.offset + 4 ≤ inp.text.size ∧
      (inp.text.data.toList.drop r.offset).take 4 = [0, 0, 0, 0]) := by
  unfold x64AvxPrefetchElfInput at hinp
  cases hl : Amd64.AsmV2.lowerDirectives ["simd_ro"] x64AvxPrefetchRipProg false false with
  | error _ => rw [hl] at hinp; cases hinp
  | ok lm =>
    rw [hl] at hinp
    simp only [Except.map, Except.ok.injEq] at hinp
    subst hinp
    have hwf := Amd64.AsmV2.toElf64Input_wf ["simd_ro"] x64AvxPrefetchRipProg false false lm hl
    exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2⟩

#guard
  match Amd64.AsmV2.lowerDirectives ["simd_ro"] x64AvxPrefetchRipProg false false with
  | .ok lm =>
    lm.relocs.length == 4 &&
    lm.relocs[0]!.sym == "k_pf" && lm.relocs[0]!.kind == .x86_64Pc32 &&
      lm.relocs[0]!.addend == -4 &&
    lm.relocs[1]!.sym == "k_f64" && lm.relocs[1]!.kind == .x86_64Pc32 &&
      lm.relocs[1]!.addend == -4 &&
    lm.relocs[2]!.sym == "k_vec128" && lm.relocs[2]!.kind == .x86_64Pc32 &&
      lm.relocs[2]!.addend == -5 &&
    lm.relocs[3]!.sym == "k_vec512" && lm.relocs[3]!.kind == .x86_64Pc32 &&
      lm.relocs[3]!.addend == -4
  | .error _ => false

#assert_std3 LeanQbe.T.Amd64.AsmV2.toElf64InputRo_wf
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_labels_sound
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_closed_labels_sound_aligned
#assert_std3 LeanQbe.T.Amd64.AsmV2.lowerDirectives_reloc_sound
#assert_std3 p1_10_x64_toElf64InputRo_align32
#assert_std3 p1_11_x64_closed_labels_sound
#assert_std3 p1_11_x64_reloc_sound
#assert_std3 p1_11_x64_reloc_summary
#assert_std3 p2_7_x64_zero_byte_rodata_defined
#assert_std3 p2_7_x64_rip_prefetch_avx_sound
#assert_std3 p2_7_x64_rip_prefetch_avx_summary

end LeanQbeTest.T.SoundnessR91ElfLowerX64
