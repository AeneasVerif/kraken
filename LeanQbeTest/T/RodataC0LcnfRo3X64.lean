/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.RodataC0LcnfRo3Common
public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.AsmV2.Elf64Sound
import LeanQbe.T.Spill
import LeanQbe.T.Rega
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.Native.ByteSemRo
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.RodataC0LcnfRo3Common
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Rega
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.ByteSemRo

/-!
# Arch-Isolated x86-64 `RO-3` Lowering, NX `byteSemRo`, & ELF64 Verification (C0 + LeanLCNF)

Private-imports `LeanQbe.T.Amd64.*` only; exports arch-free `x64ByteSemRo : RoNativeSem`,
build predicates, closed NX `RoCodeImage` `byteSemRo` proofs, and `Elf64Sound` witnesses for:
1. C0 `static const` byte/word `.rodata` function `c0_ro_mix`
2. LeanLCNF `Lower1.lowerModuleRo` persistent `m_rc = 0` `.rodata` functions `l_lcnf_ro_probe`
   (closed `byteSemRo` + ELF64) and `l_lcnf_ro_rc_probe` (`inc` + `dec` ELF64).
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Native

namespace LeanQbeTest.T.RodataC0LcnfRo3.X64

private def hasX64RipLea (sym : String) (ds : List _root_.Directive) : Bool :=
  ds.any fun d =>
    match d with
    | .instr (.regular _ _ (.lea _ m)) =>
      match m.base, m.idx, m.disp with
      | some .rip, none, .sub (.label l) .after_current_instruction => l == sym
      | _, _, _ => false
    | _ => false

/-- Arch-free handle to `Amd64.Native.byteSemRo`. -/
public def x64ByteSemRo : RoNativeSem := Amd64.Native.byteSemRo

/-! ## 1. C0 `static const` `.rodata` (`c0_ro_mix`) on x86-64 -/

private def c0X64Hints : Amd64.x64Isa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Amd64.x64Isa c0_ro_mix [])

private def c0X64OrigCode : List _root_.Directive :=
  match Rega.lowerFn Amd64.x64Isa c0X64Hints {} c0_ro_mix [] with
  | .ok ds => ds
  | .error _ => []

private def c0X64Code : List _root_.Directive :=
  Amd64.x64Isa.postPair c0X64OrigCode

private theorem c0X64_lower_ok :
    Rega.lowerFn Amd64.x64Isa c0X64Hints {} c0_ro_mix [] = .ok c0X64OrigCode := rfl

#guard hasX64RipLea "K_BYTE_SBOX" c0X64Code
#guard hasX64RipLea "K_WORD_SHA" c0X64Code

public def c0X64Built (img : RoCodeImage) : Prop :=
  Amd64.Native.assembleX64RoCodeImage {} ["c0_ro_mix"] c0X64Code c0Ro3_rodata = .ok img ∧
  C0RoImgMatchesLayout img

private def c0X64BuildOk : Bool :=
  match Amd64.Native.assembleX64RoCodeImage {} ["c0_ro_mix"] c0X64Code c0Ro3_rodata with
  | .ok img => img.nxValid ["c0_ro_mix"] && checkC0RoImgLayout img
  | .error _ => false

#guard c0X64BuildOk

/-- **Closed, host-free x86-64 NX `RoCodeImage` `byteSemRo` proof for C0 `c0_ro_mix`
(`<= std3`).** -/
public theorem c0_x64RoImg_byteSemRo_spec {img : RoCodeImage} (hbuilt : c0X64Built img) :
    img.Spec x64ByteSemRo c0RoDom "c0_ro_mix" ro3Abi c0RoPost := by
  rcases hbuilt with ⟨hbuild, hbytes, he1, he2⟩
  have hspec := Amd64.Native.assembleX64RoCodeImage_spec {} ["c0_ro_mix"] c0X64Code c0Ro3_rodata
    img hbuild
  let roDirs := hspec.choose
  have h1 := hspec.choose_spec
  let imgFull := h1.choose
  have h2 := h1.choose_spec
  rcases h2 with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, hnx⟩
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "c0_ro_mix" = some off ∧ off < img.codeSize :=
    hok.entry_ok "c0_ro_mix" (by simp)
  have hconfBase := Amd64.Native.x64_conformingCallRo_of_dom (abi := ro3Abi) (maxBytes := 64)
    hcr hrt hsz63 hentEx (by unfold maxNativeArenaBytes; decide)
  have hconfEx : Amd64.Native.X64HostConfExRo img "c0_ro_mix" ro3Abi c0RoDom maxNativeStack :=
    fun ins hdom =>
      hconfBase ins ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1
  change img.Spec Amd64.Native.byteSemRo c0RoDom "c0_ro_mix" ro3Abi c0RoPost
  refine Amd64.Native.spec_byteSemRo_of_fnSpecRo
    (bound := Rega.effFrame Amd64.x64Target.toIsa c0X64Hints {} []) (nX := 0)
    (code := c0X64Code) (roDirs := roDirs)
    (hostOf := Amd64.Native.x64RoHostOfBuild {} ["c0_ro_mix"] c0X64Code c0Ro3_rodata img hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) (by decide) (by decide) hdo hconfEx ?_
  intro baseAddr _ hfit
  obtain ⟨hprog, _, hcodeEnd, hload, hroOk⟩ :=
    Amd64.Native.x64RoHostOfBuild_loaded {} ["c0_ro_mix"] c0X64Code c0Ro3_rodata img hbuild
      baseAddr hfit
  refine ⟨hprog, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) c0_ro_mix_body, ?_, ?_⟩
  · refine Amd64.x64_postPair_lowerFn_tables_ro_correct (k₀ := 0)
      (Amd64.Native.x64RoHostOfBuild {} ["c0_ro_mix"] c0X64Code c0Ro3_rodata img hbuild baseAddr)
      c0X64Hints {} [] (img.roStateAt baseAddr) c0_ro_mix
      (fun _ _ _ _ _ _ _ => False)
      (Rega.effFrame Amd64.x64Target.toIsa c0X64Hints {} []) 0 (fun _ => 0)
      c0_ro_mix_wf c0X64_lower_ok
      ⟨roDirs, by
        change c0X64Code ++ roDirs = List.drop 0 _
        rw [List.drop_zero]
        exact hprog.symm⟩
      hload.labels_unique (Nat.le_refl _) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm) hroOk
  · exact c0_ro_mix_spec_of_roImg hbytes he1 he2

public def c0X64ElfInput : Asm.Elf64Input :=
  match packRodataImage c0Ro3_rodata, Amd64.AsmV2.lowerDirectives ["c0_ro_mix"] c0X64Code false with
  | .ok packed, .ok lm => Amd64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def c0X64ElfBytes : ByteArray :=
  match Asm.serializeElf64 c0X64ElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Asm.serializeElf64 c0X64ElfInput).isOk

public theorem c0_x64Elf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 c0X64ElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness c0X64ElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound c0X64ElfInput bs hser

/-! ## 2. LeanLCNF `Lower1.lowerModuleRo` Persistent `m_rc = 0` `.rodata` on x86-64 -/

private def lcnfX64Hints : Amd64.x64Isa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Amd64.x64Isa lcnfRoProbeFn [])

private def lcnfX64OrigCode : List _root_.Directive :=
  match Rega.lowerFn Amd64.x64Isa lcnfX64Hints {} lcnfRoProbeFn [] with
  | .ok ds => ds
  | .error _ => []

private def lcnfX64Code : List _root_.Directive :=
  Amd64.x64Isa.postPair lcnfX64OrigCode

private theorem lcnfX64_lower_ok :
    Rega.lowerFn Amd64.x64Isa lcnfX64Hints {} lcnfRoProbeFn [] = .ok lcnfX64OrigCode := rfl

#guard hasX64RipLea "lcnf_ro_str_0" lcnfX64Code
#guard hasX64RipLea "lcnf_ro_str_1" lcnfX64Code
#guard hasX64RipLea "lcnf_ro_closed_l__closed_box64" lcnfX64Code
#guard hasX64RipLea "lcnf_ro_closed_l__closed_pair" lcnfX64Code

public def lcnfX64Built (img : RoCodeImage) : Prop :=
  Amd64.Native.assembleX64RoCodeImage {} ["l_lcnf_ro_probe"] lcnfX64Code lcnfRoDefs = .ok img ∧
  LcnfRoImgMatchesLayout img

private def lcnfX64BuildOk : Bool :=
  match Amd64.Native.assembleX64RoCodeImage {} ["l_lcnf_ro_probe"] lcnfX64Code lcnfRoDefs with
  | .ok img => img.nxValid ["l_lcnf_ro_probe"] && checkLcnfRoImgLayout img
  | .error _ => false

#guard lcnfX64BuildOk

/-- **Closed, host-free x86-64 NX `RoCodeImage` `byteSemRo` proof for LeanLCNF
`l_lcnf_ro_probe` (`<= std3`).** -/
public theorem lcnf_x64RoImg_byteSemRo_spec {img : RoCodeImage} (hbuilt : lcnfX64Built img) :
    img.Spec x64ByteSemRo lcnfRoDom "l_lcnf_ro_probe" ro3Abi lcnfRoPost := by
  rcases hbuilt with ⟨hbuild, hbytes, he0, he1, he2, he3⟩
  have hspec := Amd64.Native.assembleX64RoCodeImage_spec {} ["l_lcnf_ro_probe"] lcnfX64Code
    lcnfRoDefs img hbuild
  let roDirs := hspec.choose
  have h1 := hspec.choose_spec
  let imgFull := h1.choose
  have h2 := h1.choose_spec
  rcases h2 with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, hnx⟩
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "l_lcnf_ro_probe" = some off ∧ off < img.codeSize :=
    hok.entry_ok "l_lcnf_ro_probe" (by simp)
  have hconfBase := Amd64.Native.x64_conformingCallRo_of_dom (abi := ro3Abi) (maxBytes := 64)
    hcr hrt hsz63 hentEx (by unfold maxNativeArenaBytes; decide)
  have hconfEx : Amd64.Native.X64HostConfExRo img "l_lcnf_ro_probe" ro3Abi lcnfRoDom
      maxNativeStack :=
    fun ins hdom => hconfBase ins ((Bool.and_eq_true _ _).mp hdom).1
  change img.Spec Amd64.Native.byteSemRo lcnfRoDom "l_lcnf_ro_probe" ro3Abi lcnfRoPost
  refine Amd64.Native.spec_byteSemRo_of_fnSpecRo
    (bound := Rega.effFrame Amd64.x64Target.toIsa lcnfX64Hints {} []) (nX := 0)
    (code := lcnfX64Code) (roDirs := roDirs)
    (hostOf := Amd64.Native.x64RoHostOfBuild {} ["l_lcnf_ro_probe"] lcnfX64Code lcnfRoDefs
      img hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) (by decide) (by decide) hdo hconfEx ?_
  intro baseAddr _ hfit
  obtain ⟨hprog, _, hcodeEnd, hload, hroOk⟩ :=
    Amd64.Native.x64RoHostOfBuild_loaded {} ["l_lcnf_ro_probe"] lcnfX64Code lcnfRoDefs img hbuild
      baseAddr hfit
  refine ⟨hprog, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) lcnfRoProbeFn.body, ?_, ?_⟩
  · refine Amd64.x64_postPair_lowerFn_tables_ro_correct (k₀ := 0)
      (Amd64.Native.x64RoHostOfBuild {} ["l_lcnf_ro_probe"] lcnfX64Code lcnfRoDefs img hbuild
        baseAddr)
      lcnfX64Hints {} [] (img.roStateAt baseAddr) lcnfRoProbeFn
      (fun _ _ _ _ _ _ _ => False)
      (Rega.effFrame Amd64.x64Target.toIsa lcnfX64Hints {} []) 0 (fun _ => 0)
      lcnfRoProbe_wf lcnfX64_lower_ok
      ⟨roDirs, by
        change lcnfX64Code ++ roDirs = List.drop 0 _
        rw [List.drop_zero]
        exact hprog.symm⟩
      hload.labels_unique (Nat.le_refl _) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm) hroOk
  · exact lcnfRoProbe_spec_of_roImg hbytes he0 he1 he2 he3

/-! ## 3. LeanLCNF ELF64 `.o`s (`l_lcnf_ro_probe` and `l_lcnf_ro_rc_probe` with `inc` + `dec`) -/

public def lcnfX64ElfInput : Asm.Elf64Input :=
  match packRodataImage lcnfRoDefs,
      Amd64.AsmV2.lowerDirectives ["l_lcnf_ro_probe"] lcnfX64Code false with
  | .ok packed, .ok lm => Amd64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def lcnfX64ElfBytes : ByteArray :=
  match Asm.serializeElf64 lcnfX64ElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Amd64.AsmV2.lowerDirectives ["l_lcnf_ro_probe"] lcnfX64Code false).isOk
#guard (Asm.serializeElf64 lcnfX64ElfInput).isOk

public theorem lcnf_x64Elf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 lcnfX64ElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness lcnfX64ElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound lcnfX64ElfInput bs hser

private def lcnfRcX64Hints : Amd64.x64Isa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Amd64.x64Isa lcnfRoRcProbeFn [])

private def lcnfRcX64Code : List _root_.Directive :=
  let ext : Rega.Ext := { callees := [("lcnf_dec_ref_cold", [i64, i64], [])] }
  match Rega.lowerFn Amd64.x64Isa lcnfRcX64Hints ext lcnfRoRcProbeFn [] with
  | .ok ds => Amd64.x64Isa.postPair ds
  | .error _ => []

public def lcnfRcX64ElfInput : Asm.Elf64Input :=
  match packRodataImage lcnfRoDefs,
      Amd64.AsmV2.lowerDirectives ["l_lcnf_ro_rc_probe"] lcnfRcX64Code false with
  | .ok packed, .ok lm => Amd64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def lcnfRcX64ElfBytes : ByteArray :=
  match Asm.serializeElf64 lcnfRcX64ElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Amd64.AsmV2.lowerDirectives ["l_lcnf_ro_rc_probe"] lcnfRcX64Code false).isOk
#guard (Asm.serializeElf64 lcnfRcX64ElfInput).isOk

public theorem lcnfRc_x64Elf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 lcnfRcX64ElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness lcnfRcX64ElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound lcnfRcX64ElfInput bs hser

#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.c0_x64RoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.c0_x64Elf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.lcnf_x64RoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.lcnf_x64Elf_sound
#assert_std3 LeanQbeTest.T.RodataC0LcnfRo3.X64.lcnfRc_x64Elf_sound

end LeanQbeTest.T.RodataC0LcnfRo3.X64
