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
import LeanQbe.T.Amd64.AsmV2.InstrSound6
import LeanQbe.T.Amd64.Native.ByteSemInterpCore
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

private def ripSymAddr (sym : String) : Kraken.X64.AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label sym) .after_current_instruction }

/-! ## 1. `P1-10`: Amd64 `toElf64InputRo_wf` -/

private def x64RelocProg : List Kraken.X64.Directive :=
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

private def x64ClosedProg : List Kraken.X64.Directive :=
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

private def x64ZeroRoProg : List Kraken.X64.Directive :=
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

private def x64PrefetchRipInstr : Kraken.X64.Instr :=
  .regular .W64 .W64 (.prefetch .t0 (ripSymAddr "k_pf"))

private def x64AvxVaddsdRipInstr : Kraken.X64.Instr :=
  .avx .W64 .W128 (.vaddsd (.xmm .mm0) (.xmm .mm1) (.mem (ripSymAddr "k_f64")))

private def x64AvxVinsertf128RipInstr : Kraken.X64.Instr :=
  .avx .W64 .W256 (.vinsertf128 (.ymm .mm0) (.ymm .mm1) (.mem (ripSymAddr "k_vec128")) (.int64 1))

private def x64AvxEvexVmovupdRipInstr : Kraken.X64.Instr :=
  .avx .W64 .W512 (.vmovupd (.avx (.zmm .mm0)) (.mem (ripSymAddr "k_vec512")))

private def x64AvxPrefetchRipProg : List Kraken.X64.Directive :=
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

/-! ## 4. Audit R94 `P1-9`: `R_X86_64_PC32` Trailing-Immediate Pinning & Linker-Patching Guards -/

private def x64CmpbRipInstr : Kraken.X64.Instr :=
  .regular .W64 .W8 (.cmp (.mem (ripSymAddr "sym")) (.imm (.int64 0)))

private def x64MovlRipInstr : Kraken.X64.Instr :=
  .regular .W64 .W32 (.mov (.mem (ripSymAddr "sym")) (.imm (.int64 0)))

private def x64ImmRipProg : List Kraken.X64.Directive :=
  [ .label "imm_rip"
  , .instr x64CmpbRipInstr
  , .instr x64MovlRipInstr
  , .instr (.regular .W64 .W64 .ret) ]

#guard
  match Amd64.AsmV2.lowerDirectives ["imm_rip"] x64ImmRipProg false false with
  | .ok lm =>
    lm.relocs.length == 2 &&
    lm.relocs[0]!.sym == "sym" && lm.relocs[0]!.kind == .x86_64Pc32 &&
      lm.relocs[0]!.offset == 2 && lm.relocs[0]!.addend == -5 &&
    lm.relocs[1]!.sym == "sym" && lm.relocs[1]!.kind == .x86_64Pc32 &&
      lm.relocs[1]!.offset == 9 && lm.relocs[1]!.addend == -8
  | .error _ => false

private theorem encode_cmpb_rip_imm_len :
    ∀ pkt, Amd64.AsmV2.encodeNonBranchPacket (Amd64.AsmV2.resRipZeroFor "sym") x64CmpbRipInstr =
      .ok pkt → (Amd64.AsmV2.encodeImm pkt.imm).length = 1 := by
  intro pkt h
  have h0 : Amd64.AsmV2.encodeNonBranchPacket (Amd64.AsmV2.resRipZeroFor "sym") x64CmpbRipInstr =
      .ok { iclass := "CMP", spine := .legacy false false none, opcodes := [0x80],
            modrm? := some (7#3, .mem (.ripRel 0#32)), imm := .u8 0#8 } := rfl
  rw [h0] at h; cases h; rfl

private theorem encode_movl_rip_imm_len :
    ∀ pkt, Amd64.AsmV2.encodeNonBranchPacket (Amd64.AsmV2.resRipZeroFor "sym") x64MovlRipInstr =
      .ok pkt → (Amd64.AsmV2.encodeImm pkt.imm).length = 4 := by
  intro pkt h
  have h0 : Amd64.AsmV2.encodeNonBranchPacket (Amd64.AsmV2.resRipZeroFor "sym") x64MovlRipInstr =
      .ok { iclass := "MOV", spine := .legacy false false none, opcodes := [0xC7],
            modrm? := some (0#3, .mem (.ripRel 0#32)), imm := .u32 0#32 } := rfl
  rw [h0] at h; cases h; rfl

/-- R94 `P1-9` negative guard: on `cmpb $0, sym(%rip)` (`80 3d 00 00 00 00 00`, `sz = 7`, true
trailing immediate length `1`), the corrupted relocation `{ offset := pc + 3, addend := -4 }`
(`tlen = 0`) violates `X64RelocInstrSound` for every `bytes`, `baseAddr`, `labels`, and `pc`. -/
theorem p1_9_cmpb_corrupted_reloc_rejected (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) (pc : Nat) :
    ¬ Amd64.AsmV2.X64RelocInstrSound bytes baseAddr labels pc x64CmpbRipInstr 7
        (some { offset := pc + 3, sym := "sym", kind := .x86_64Pc32, addend := -4 }) := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, hkind, _⟩
  rcases hkind with ⟨hplt, _⟩ | ⟨_, _, tlen, _, _, _, h4t, hoff, _, pkt, hpk, htlen⟩
  · cases hplt
  · have h1 := encode_cmpb_rip_imm_len pkt hpk
    dsimp only at hoff; omega

/-- R94 `P1-9` negative guard: on `movl $0, sym(%rip)` (`c7 05 00 00 00 00 00 00 00 00`, `sz = 10`,
true trailing immediate length `4`), every corrupted `tlen < 4` relocation violates
`X64RelocInstrSound`. -/
theorem p1_9_movl_corrupted_relocs_rejected (bytes : ByteArray) (baseAddr : Int64)
    (labels : Kraken.Label → Int64) (pc tlenBad : Nat) (hlt : tlenBad < 4) :
    ¬ Amd64.AsmV2.X64RelocInstrSound bytes baseAddr labels pc x64MovlRipInstr 10
        (some { offset := pc + (6 - tlenBad), sym := "sym", kind := .x86_64Pc32,
                addend := Int64.ofInt (-((4 + tlenBad : Nat) : Int)) }) := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, hkind, _⟩
  rcases hkind with ⟨hplt, _⟩ | ⟨_, _, tlen, _, _, _, h4t, hoff, _, pkt, hpk, htlen⟩
  · cases hplt
  · have h4 := encode_movl_rip_imm_len pkt hpk
    dsimp only at hoff; omega

/-- R94 `P1-9` non-circular Intel XED negative guard: even ignoring the `tlen` pinning conjunct,
patching `cmpb $0, sym(%rip)` (`80 3d 00 00 00 00 00`) at corrupted offset `3` with
`d32 = 0x01000000#32` produces `80 3d 00 00 00 00 01` (`cmpb $1, 0(%rip)`), which provably fails
Intel XED `XedKrakenDecodeRel` against `cmpb $0, sym(%rip)` across all `292` XED blocks. -/
theorem p1_9_cmpb_corrupted_reloc_fails_xed_patch (baseAddr : Int64)
    (labels : Kraken.Label → Int64) :
    ¬ Amd64.AsmV2.XedKrakenDecodeRel
        (Amd64.AsmV2.spliceU32LE [0x80, 0x3d, 0x00, 0x00, 0x00, 0x00, 0x00] 3 0x01000000#32)
        7 x64CmpbRipInstr baseAddr
        (fun l => if l == "sym" then
          baseAddr + Int64.ofNat 3 - (-4 : Int64) +
            Int64.ofBitVec ((0x01000000#32).signExtend 64)
         else labels l) := by
  intro ⟨x, hxd, hxm⟩
  let ins1 : Kraken.X64.Instr :=
    .regular .W64 .W8 (.cmp (.mem { base := some .rip, idx := none, disp := .int64 0 })
      (.imm (.int64 1)))
  let pkt1 : Amd64.AsmV2.EncPacket :=
    { iclass := "CMP", spine := .legacy false false none, opcodes := [0x80],
      modrm? := some (7#3, .mem (.ripRel 0#32)), imm := .u8 1#8 }
  let rr0 : Nat → Kraken.X64.ConstExpr → Except String (BitVec 32) := fun _ c =>
    match c with
    | .int64 v => if v == 0 then .ok 0#32 else .error "mismatch"
    | _ => .error "mismatch"
  have hpk1 : Amd64.AsmV2.encodeNonBranchPacket rr0 ins1 = .ok pkt1 := rfl
  have hrip1 :
      Amd64.AsmV2.RipResInv rr0 baseAddr (Amd64.AsmV2.encodePacket pkt1).length labels := by
    intro c dv hr; dsimp only [rr0] at hr
    cases c with
    | int64 v =>
      dsimp only at hr
      split at hr
      · rename_i hv
        have hv0 : v = 0 := beq_iff_eq.mp hv
        subst hv0; cases hr; exact ⟨0, rfl, rfl⟩
      · cases hr
    | _ => cases hr
  obtain ⟨x1, hxd1, hxm1⟩ := Amd64.AsmV2.encodeNonBranchPacket_sound [] hpk1 hrip1
  have hbytesEq :
      Amd64.AsmV2.spliceU32LE [0x80, 0x3d, 0x00, 0x00, 0x00, 0x00, 0x00] 3 0x01000000#32 =
        Amd64.AsmV2.encodePacket pkt1 ++ [] := rfl
  rw [hbytesEq] at hxd
  have hxEq : x = x1 := Amd64.Native.xedDecodes_deterministic hxd hxd1
  subst hxEq
  rcases hxm.2.2.2.2 with ⟨o0, o1, hops, _, iv0, himm0, v0, hv0, hmatch0⟩
  rcases hxm1.2.2.2.2 with ⟨o0', o1', hops', _, iv1, himm1, v1, hv1, hmatch1⟩
  rw [hops] at hops'; cases hops'
  rw [himm0] at himm1; cases himm1
  cases hv0; cases hv1
  have hbv0 : BitVec.ofNat 8 iv0 = 0#8 := by
    rcases hmatch0 with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hbad, _⟩
    · simpa using h0
    · exact h0
    · cases hbad
  have hbv1 : BitVec.ofNat 8 iv0 = 1#8 := by
    rcases hmatch1 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨hbad, _⟩
    · simpa using h1
    · exact h1
    · cases hbad
  rw [hbv0] at hbv1; cases hbv1

/-- R94 `P1-9` positive witness: `lowerDirectives_reloc_sound` certifies BOTH `cmpb $0, sym(%rip)`
(`tlen = 1`, `addend = -5`) and `movl $0, sym(%rip)` (`tlen = 4`, `addend = -8`), including
universal Intel XED linker-patching soundness across all `d32 : BitVec 32` without assuming any
relocation fields beyond `lm.relocs.length = 2`. -/
theorem p1_9_cmpb_movl_linker_patch_sound (lm : Amd64.AsmV2.ElfLoweredModule)
    (h : Amd64.AsmV2.lowerDirectives ["imm_rip"] x64ImmRipProg false false = .ok lm)
    (hrelLen : lm.relocs.length = 2) (baseAddr : Int64) :
    ∃ (pc0 sz0 sz1 : Nat) (r0 r1 : ElfReloc) (labels : Kraken.Label → Int64),
      lm.relocs = [r0, r1] ∧
      5 ≤ sz0 ∧ 8 ≤ sz1 ∧
      r0.kind = .x86_64Pc32 ∧ r0.sym = "sym" ∧ r0.offset = pc0 + (sz0 - 5) ∧ r0.addend = -5 ∧
      r1.kind = .x86_64Pc32 ∧ r1.sym = "sym" ∧ r1.offset = pc0 + sz0 + (sz1 - 8) ∧
        r1.addend = -8 ∧
      (∀ (d32 : BitVec 32) (tail : List UInt8),
        Amd64.AsmV2.XedKrakenDecodeRel
          (Amd64.AsmV2.spliceU32LE (lm.bytes.extract pc0 (pc0 + sz0)).data.toList
            (r0.offset - pc0) d32 ++ tail) sz0
          x64CmpbRipInstr (baseAddr + Int64.ofNat pc0)
          (fun l => if l == "sym" then
            baseAddr + Int64.ofNat r0.offset - (-5 : Int64) + Int64.ofBitVec (d32.signExtend 64)
           else labels l)) ∧
      (∀ (d32 : BitVec 32) (tail : List UInt8),
        Amd64.AsmV2.XedKrakenDecodeRel
          (Amd64.AsmV2.spliceU32LE (lm.bytes.extract (pc0 + sz0) (pc0 + sz0 + sz1)).data.toList
            (r1.offset - (pc0 + sz0)) d32 ++ tail) sz1
          x64MovlRipInstr (baseAddr + Int64.ofNat (pc0 + sz0))
          (fun l => if l == "sym" then
            baseAddr + Int64.ofNat r1.offset - (-8 : Int64) + Int64.ofBitVec (d32.signExtend 64)
           else labels l)) := by
  obtain ⟨_, _, labels, _, hds⟩ :=
    Amd64.AsmV2.lowerDirectives_reloc_sound ["imm_rip"] x64ImmRipProg false false lm h baseAddr
  have hretNoReloc : ∀ (pc sz : Nat) (r : ElfReloc),
      ¬ Amd64.AsmV2.X64RelocInstrSound lm.bytes baseAddr labels pc
          (.regular .W64 .W64 .ret) sz (some r) := by
    intro pc sz r hi
    rcases hi with ⟨_, _, _, _, _, _, _, hkind, _⟩
    rcases hkind with ⟨_, _, _, ⟨_, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, hb, _⟩⟩ | ⟨_, _, _, hb, _⟩ <;>
      cases hb
  generalize hL : lm.labels = elfLbls at hds
  generalize hR : lm.relocs = rels at hds hrelLen
  generalize hS : lm.bytes.size = endPc at hds
  cases hds with
  | label _ ks _ _ _ _ _ _ _ _ _ _ hds1 =>
    rw [Nat.zero_add] at hds1
    cases hds1 with
    | instrNoReloc _ _ _ _ _ _ _ _ hds2 =>
      cases hds2 with
      | instrNoReloc _ _ _ _ _ _ _ _ hds3 =>
        cases hds3 with
        | instrNoReloc _ _ _ _ _ _ _ _ hds4 => cases hds4; simp at hrelLen
        | instrReloc _ _ r2 _ _ _ _ _ hi2 _ => exact absurd hi2 (hretNoReloc _ _ r2)
      | instrReloc _ _ _ _ _ _ _ _ _ hds3 =>
        cases hds3 with
        | instrNoReloc _ _ _ _ _ _ _ _ hds4 => cases hds4; simp at hrelLen
        | instrReloc _ _ r2 _ _ _ _ _ hi2 _ => exact absurd hi2 (hretNoReloc _ _ r2)
    | instrReloc _ sz0 r0 _ _ _ _ _ hi0 hds2 =>
      cases hds2 with
      | instrNoReloc _ _ _ _ _ _ _ _ hds3 =>
        cases hds3 with
        | instrNoReloc _ _ _ _ _ _ _ _ hds4 => cases hds4; simp at hrelLen
        | instrReloc _ _ r2 _ _ _ _ _ hi2 _ => exact absurd hi2 (hretNoReloc _ _ r2)
      | instrReloc _ sz1 r1 _ _ _ _ _ hi1 hds3 =>
        cases hds3 with
        | instrReloc _ _ r2 _ _ _ _ _ hi2 _ => exact absurd hi2 (hretNoReloc _ _ r2)
        | instrNoReloc _ _ _ _ _ _ _ _ hds4 =>
          cases hds4
          rcases hi0 with ⟨_, _, _, _, _, _, _, hkind0, hpatch0⟩
          rcases hkind0 with ⟨_, _, _, ⟨_, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, hb, _⟩⟩ |
            ⟨hk0, a0, t0, hrip0, _, hel0, h4t0, hoff0, hadd0, pkt0, hpk0, ht0⟩
          · cases hb
          · cases hb
          · cases hb
          · have ha0 : a0 = ripSymAddr "sym" := by
              have hri : Amd64.AsmV2.ripAddrOfInstr? x64CmpbRipInstr = some (ripSymAddr "sym") :=
                rfl
              rw [hri] at hrip0; exact (Option.some.inj hrip0).symm
            subst ha0
            have hsym0 : r0.sym = "sym" := by
              have hel : Amd64.AsmV2.extractRelLabel? (ripSymAddr "sym").disp = some "sym" := rfl
              rw [hel] at hel0; exact (Option.some.inj hel0).symm
            rw [hsym0] at hpk0
            have ht0_1 : t0 = 1 := ht0.trans (encode_cmpb_rip_imm_len pkt0 hpk0)
            have hadd0_eq : r0.addend = -5 := by rw [hadd0, ht0_1]; rfl
            rcases hi1 with ⟨_, _, _, _, _, _, _, hkind1, hpatch1⟩
            rcases hkind1 with ⟨_, _, _, ⟨_, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, hb, _⟩⟩ |
              ⟨hk1, a1, t1, hrip1, _, hel1, h4t1, hoff1, hadd1, pkt1, hpk1, ht1⟩
            · cases hb
            · cases hb
            · cases hb
            · have ha1 : a1 = ripSymAddr "sym" := by
                have hri : Amd64.AsmV2.ripAddrOfInstr? x64MovlRipInstr = some (ripSymAddr "sym") :=
                  rfl
                rw [hri] at hrip1; exact (Option.some.inj hrip1).symm
              subst ha1
              have hsym1 : r1.sym = "sym" := by
                have hel : Amd64.AsmV2.extractRelLabel? (ripSymAddr "sym").disp = some "sym" := rfl
                rw [hel] at hel1; exact (Option.some.inj hel1).symm
              rw [hsym1] at hpk1
              have ht1_4 : t1 = 4 := ht1.trans (encode_movl_rip_imm_len pkt1 hpk1)
              have hadd1_eq : r1.addend = -8 := by rw [hadd1, ht1_4]; rfl
              refine ⟨ks.sum, sz0, sz1, r0, r1, labels, rfl, by omega, by omega,
                hk0, hsym0, by omega, hadd0_eq, hk1, hsym1, by omega, hadd1_eq, ?_, ?_⟩
              · intro d32 tail
                have hp := hpatch0 d32 tail
                simpa [hsym0, hadd0_eq] using hp
              · intro d32 tail
                have hp := hpatch1 d32 tail
                simpa [hsym1, hadd1_eq] using hp

#assert_std3 LeanQbe.T.Amd64.AsmV2.spliceU32LE_extract_eq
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
#assert_std3 p1_9_cmpb_corrupted_reloc_rejected
#assert_std3 p1_9_movl_corrupted_relocs_rejected
#assert_std3 p1_9_cmpb_corrupted_reloc_fails_xed_patch
#assert_std3 p1_9_cmpb_movl_linker_patch_sound

end LeanQbeTest.T.SoundnessR91ElfLowerX64
