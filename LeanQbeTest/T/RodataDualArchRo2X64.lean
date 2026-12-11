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
import LeanQbe.T.Amd64.Targ
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Amd64.Native.ByteSemRo
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.RodataDualArchRo2Common
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Rega
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Amd64.Native.ByteSemRo

/-!
# Arch-Isolated x86-64 `.rodata` Lowering, NX `byteSemRo`, & ELF64 Verification (`RO-2`)

Private-imports `LeanQbe.T.Amd64.*` only; exports arch-free `x64ByteSemRo : RoNativeSem`,
`x64Built : RoCodeImage → Prop`, `x64RoImg_byteSemRo_spec`, `x64RoImg_nx_fault`,
`x64ElfInput`, `x64ElfBytes`, and `x64Elf_sound` so `RodataDualArchRo2Test` composes both
architectures with zero `Kraken.X64`/`Kraken.AArch64` collision.
-/

set_option autoImplicit false

open LeanQbe.T
open LeanQbe.T.Native

namespace LeanQbeTest.T.RodataDualArchRo2.X64

private def x64Hints : Amd64.x64Isa.Hints :=
  by_elab return Lean.toExpr (Spill.hints Amd64.x64Isa lookupAndMixFn [])

private def x64OrigCode : List _root_.Directive :=
  match Rega.lowerFn Amd64.x64Isa x64Hints {} lookupAndMixFn [] with
  | .ok ds => ds
  | .error _ => []

private def x64Code : List _root_.Directive :=
  Amd64.x64Isa.postPair x64OrigCode

private theorem x64_lower_ok :
    Rega.lowerFn Amd64.x64Isa x64Hints {} lookupAndMixFn [] = .ok x64OrigCode := rfl

private def lookupAndMixFlatFn : TFlatFn :=
  ⟨lookupAndMixFn.name, lookupAndMixFn.as, lookupAndMixFn.rs, reifyFunc lookupAndMixFn.body⟩

/-- `Rega.lowerFlatFn` produces the exact same x86-64 directives as `Rega.lowerFn`. -/
private theorem x64_flat_parity :
    Rega.lowerFlatFn Amd64.x64Isa x64Hints {} lookupAndMixFlatFn =
      Rega.lowerFn Amd64.x64Isa x64Hints {} lookupAndMixFn [] := by
  have h1 := Rega.lowerFlatFn_eq_lowerFn Amd64.x64Isa x64Hints {} lookupAndMixFlatFn
  have hfn : lookupAndMixFlatFn.toFn = lookupAndMixFn := by
    unfold lookupAndMixFlatFn TFlatFn.toFn lookupAndMixFn
    congr 1
  rw [hfn] at h1
  exact h1 rfl

private def hasX64RipLea (sym : String) (ds : List _root_.Directive) : Bool :=
  ds.any fun d =>
    match d with
    | .instr (.regular _ _ (.lea _ m)) =>
      match m.base, m.idx, m.disp with
      | some .rip, none, .sub (.label l) .after_current_instruction => l == sym
      | _, _, _ => false
    | _ => false

#guard hasX64RipLea "k_mix32" x64Code
#guard hasX64RipLea "k_pad_hdr" x64Code

/-- Arch-free handle to `Amd64.Native.byteSemRo` (hides `Kraken.X64` from dual-arch importers). -/
public def x64ByteSemRo : RoNativeSem := Amd64.Native.byteSemRo

public theorem x64ByteSemRo_arch : x64ByteSemRo.arch = .x86_64 := by
  unfold x64ByteSemRo; rfl

/-- Arch-free build predicate: `img` is produced by `assembleX64RoCodeImage` on `x64Code` +
`roDefs` and matches `RoImgMatchesLayout`. -/
public def x64Built (img : RoCodeImage) : Prop :=
  Amd64.Native.assembleX64RoCodeImage {} ["lookup_and_mix"] x64Code roDefs = .ok img ∧
  RoImgMatchesLayout img

/-- Runtime satisfiability guard: `assembleX64RoCodeImage` succeeds and matches `roPackedBytes`. -/
private def x64BuildOk : Bool :=
  match Amd64.Native.assembleX64RoCodeImage {} ["lookup_and_mix"] x64Code roDefs with
  | .ok img => img.nxValid ["lookup_and_mix"] && checkRoImgLayout img
  | .error _ => false

#guard x64BuildOk

/-- **Closed, host-free x86-64 NX `RoCodeImage` `byteSemRo` specification (`<= std3`):**
verified directly against the `292` verbatim Intel XED blocks (`Amd64.Native.byteSemRo`). -/
public theorem x64RoImg_byteSemRo_spec {img : RoCodeImage} (hbuilt : x64Built img) :
    img.Spec x64ByteSemRo lookupDom "lookup_and_mix" lookupAbi lookupPost := by
  rcases hbuilt with ⟨hbuild, hbytes, he1, he2⟩
  have hspec := Amd64.Native.assembleX64RoCodeImage_spec {} ["lookup_and_mix"] x64Code roDefs
    img hbuild
  let roDirs := hspec.choose
  have h1 := hspec.choose_spec
  let imgFull := h1.choose
  have h2 := h1.choose_spec
  rcases h2 with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, hnx⟩
  have hok := RoImageOk.of_nxValid hnx
  have hentEx : ∃ off, img.entry? "lookup_and_mix" = some off ∧ off < img.codeSize :=
    hok.entry_ok "lookup_and_mix" (by simp)
  have hconfBase := Amd64.Native.x64_conformingCallRo_of_dom (abi := lookupAbi) (maxBytes := 64)
    hcr hrt hsz63 hentEx (by unfold maxNativeArenaBytes; decide)
  have hconfEx : Amd64.Native.X64HostConfExRo img "lookup_and_mix" lookupAbi lookupDom
      maxNativeStack := fun ins hdom =>
    hconfBase ins ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hdom).1).1
  change img.Spec Amd64.Native.byteSemRo lookupDom "lookup_and_mix" lookupAbi lookupPost
  refine Amd64.Native.spec_byteSemRo_of_fnSpecRo
    (bound := Rega.effFrame Amd64.x64Target.toIsa x64Hints {} []) (nX := 0)
    (code := x64Code) (roDirs := roDirs)
    (hostOf := Amd64.Native.x64RoHostOfBuild {} ["lookup_and_mix"] x64Code roDefs img hbuild)
    harch hcr hrt hsz63 (by unfold maxNativeStack; decide) (by decide) (by decide) hdo hconfEx ?_
  intro baseAddr _ hfit
  obtain ⟨hprog, _, hcodeEnd, hload, hroOk⟩ :=
    Amd64.Native.x64RoHostOfBuild_loaded {} ["lookup_and_mix"] x64Code roDefs img hbuild
      baseAddr hfit
  refine ⟨hprog, hcodeEnd, hload,
    Func.specRo (img.roStateAt baseAddr) (fun _ _ _ _ _ _ _ => False) lookupAndMix, ?_, ?_⟩
  · refine Amd64.x64_postPair_lowerFn_tables_ro_correct (k₀ := 0)
      (Amd64.Native.x64RoHostOfBuild {} ["lookup_and_mix"] x64Code roDefs img hbuild baseAddr)
      x64Hints {} [] (img.roStateAt baseAddr) lookupAndMixFn
      (fun _ _ _ _ _ _ _ => False)
      (Rega.effFrame Amd64.x64Target.toIsa x64Hints {} []) 0 (fun _ => 0)
      lookupAndMix_wf x64_lower_ok
      ⟨roDirs, by
        change x64Code ++ roDirs = List.drop 0 _
        rw [List.drop_zero]
        exact hprog.symm⟩
      hload.labels_unique (Nat.le_refl _) (by decide)
      (fun _ _ _ hm => nomatch hm) (fun _ hm => nomatch hm)
      (fun _ hm => nomatch hm) hroOk
  · exact lookupAndMix_spec_of_roImg hbytes he1 he2

/-- **Formal x86-64 NX Fault Proof:** any instruction fetch from `.rodata`
(`baseAddr + img.rodataOff`) faults (`.unimplemented`, `¬ byteStep1Ro`). -/
private theorem x64RoImg_nx_fault {img : RoCodeImage} (hbuilt : x64Built img)
    (baseAddr : Int64) (s : _root_.MachineData) (Q : _root_.MachineState → Prop)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ¬ Amd64.Native.byteStep1Ro img baseAddr
        ⟨s, baseAddr + Int64.ofNat img.rodataOff⟩ Q := by
  rcases hbuilt with ⟨hbuild, hbytes, _, _⟩
  obtain ⟨_, _, _, _, _, _, hcr, hrt, _, _, _, _, _⟩ :=
    Amd64.Native.assembleX64RoCodeImage_spec {} ["lookup_and_mix"] x64Code roDefs img hbuild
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
  exact Amd64.Native.stepBRo_nx_fault hge hlt

public def x64ElfInput : Asm.Elf64Input :=
  match packRodataImage roDefs, Amd64.AsmV2.lowerDirectives ["lookup_and_mix"] x64Code false with
  | .ok packed, .ok lm => Amd64.AsmV2.toElf64InputRo lm packed
  | _, _ => default

public def x64ElfBytes : ByteArray :=
  match Asm.serializeElf64 x64ElfInput with
  | .ok bs => bs
  | .error _ => ByteArray.empty

#guard (Asm.serializeElf64 x64ElfInput).isOk

public theorem x64Elf_sound {bs : ByteArray}
    (hser : Asm.serializeElf64 x64ElfInput = .ok bs) :
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness x64ElfInput bs) :=
  AsmV2.Elf64Sound.serializeElf64_sound x64ElfInput bs hser

#assert_std3 LeanQbeTest.T.RodataDualArchRo2.X64.x64_flat_parity
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.X64.x64RoImg_byteSemRo_spec
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.X64.x64RoImg_nx_fault
#assert_std3 LeanQbeTest.T.RodataDualArchRo2.X64.x64Elf_sound
#assert_std3 LeanQbe.T.Amd64.x64_postPair_lowerFn_tables_ro_correct
#assert_std3 LeanQbe.T.Amd64.Native.stepBRo_nx_fault
#assert_std3 LeanQbe.T.Amd64.Native.spec_byteSemRo_of_fnSpecRo

end LeanQbeTest.T.RodataDualArchRo2.X64
