/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
public import Kraken.RISCV.Sep
public import Kraken.SeparationTactics

/-!
# Relocatable Machine-Code Constant-Time Stepping Kit (`KrakenKit.ByteCtStep`)

Thin, 100%-Kraken-native machine-code CT stepping, relocation, template framing, and
separation-memory helper kit built directly over `Kraken.RISCV.CTByteSem` (`byteStepCT`,
`ByteIsConstantTimeAt`, `stepBCTRun_sound`), `Kraken.RISCV.Sep` (`load_sep32`, `store_sep32`,
`load_sep_byte`, `store_sep_byte`), `Kraken.SeparationMem` (`Mem.storeInt_sep`,
`Mem.At_append_sep`), `Kraken.SeparationTactics` (`ecancel`), and `KrakenKit.SeqCore`:

1. **Relocatable Sub-Image Framing (`SubImageAt`, `checkSubImageAt`):**
   `eventually_byteStepCT_subimage` and `ByteIsConstantTimeAt.of_subimage` transfer any
   standalone subroutine CT proof verified once on `subr` directly into any full binary `img`
   containing `subr` at `subrBase` (even when the subroutine exits back inside `img`).
2. **Parameterized SPMD / PQC Code Templates (`CodeTemplate`, `CodeMatchesTemplate`):**
   decidable template matching (`by decide`) and unpatched-slot decode invariance across
   core-index `Fin 4` and parameter-set (`{512, 768, 1024}` / `{44, 65, 87}`) families.
3. **Native `byteStepCT` + `SeparationMem` Stepping Helpers & Macros:**
   `kstep_bct32`, `kstep_bct16`, `kstep_bct`, 8/16/32-bit `load_all_u*_sep` /
   `store_all_u*_sep_cont` (with SWAR `u32_At_eq_u16_sep`), and `ecancel` integration with
   zero `simp` bombs.
4. **Reflective Straight-Line Basic Blocks (`stepBCTRunN_sound`, `evalBCT_sound`):**
   multi-step wrapper around `CTByteSem.stepBCTRun_sound` stepping straight-line register-only
   RV32IMC+Zmmul arithmetic blocks in one theorem call.
5. **`SeqCore.CoreIoExec` Relocation Bridge (`coreIoExec_ct_of_subimage`):**
   connects `ByteIsConstantTimeAt ... CtProfile.bao1x` + `SubImageAt` directly into
   `SeqCore.CoreIoExec` while preserving `BioKrakenRelScratch` on the full enclosing image.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Relocatable Sub-Image Framing (`SubImageAt`, `eventually_byteStepCT_subimage`) -/

/-- `subr` mapped at `subrBase` appears byte-for-byte inside `img` mapped at `baseAddr` with
no 32-bit address wraparound. -/
def SubImageAt (img subr : ByteArray) (baseAddr subrBase : BitVec 32) : Prop :=
  baseAddr.toNat + img.size ≤ 2 ^ 32 ∧
  baseAddr.toNat ≤ subrBase.toNat ∧
  subrBase.toNat + subr.size ≤ baseAddr.toNat + img.size ∧
  ∀ i : Nat, i < subr.size →
    byteAt img (subrBase.toNat - baseAddr.toNat + i) = byteAt subr i

/-- Kernel-decidable byte-range equality check for `SubImageAt`. -/
def checkSubImageBytes (img subr : ByteArray) (delta : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (byteAt img (delta + k) == byteAt subr k) && checkSubImageBytes img subr delta k

/-- Kernel-decidable checker for `SubImageAt` (discharge concrete binaries with `by decide`). -/
def checkSubImageAt (img subr : ByteArray) (baseAddr subrBase : BitVec 32) : Bool :=
  decide (baseAddr.toNat + img.size ≤ 2 ^ 32) &&
  decide (baseAddr.toNat ≤ subrBase.toNat) &&
  decide (subrBase.toNat + subr.size ≤ baseAddr.toNat + img.size) &&
  checkSubImageBytes img subr (subrBase.toNat - baseAddr.toNat) subr.size

private theorem checkSubImageBytes_sound {img subr : ByteArray} {delta : Nat} :
    ∀ {n i : Nat}, i < n → checkSubImageBytes img subr delta n = true →
      byteAt img (delta + i) = byteAt subr i
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, hchk => by
    unfold checkSubImageBytes at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    exact if h : i = n then h ▸ hchk.1 else checkSubImageBytes_sound (by omega) hchk.2

/-- Soundness of `checkSubImageAt` (enables 1-line `subImageAt_of_check (by decide)`). -/
theorem subImageAt_of_check {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (h : checkSubImageAt img subr baseAddr subrBase = true) :
    SubImageAt img subr baseAddr subrBase := by
  unfold checkSubImageAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun _ hi => checkSubImageBytes_sound hi h.2⟩

theorem subImageAt_refl {img : ByteArray} {baseAddr : BitVec 32}
    (hfit : baseAddr.toNat + img.size ≤ 2 ^ 32) :
    SubImageAt img img baseAddr baseAddr :=
  ⟨hfit, Nat.le_refl _, Nat.le_refl _, fun _ _ => by simp⟩

theorem subImageAt_trans {img mid subr : ByteArray} {baseAddr midBase subrBase : BitVec 32}
    (h1 : SubImageAt img mid baseAddr midBase) (h2 : SubImageAt mid subr midBase subrBase) :
    SubImageAt img subr baseAddr subrBase := by
  rcases h1 with ⟨hf1, hle1, hhi1, hb1⟩
  rcases h2 with ⟨_, hle2, hhi2, hb2⟩
  refine ⟨hf1, Nat.le_trans hle1 hle2, by omega, fun i hi => ?_⟩
  have hmid : subrBase.toNat - midBase.toNat + i < mid.size := by omega
  have heq : subrBase.toNat - baseAddr.toNat + i =
      midBase.toNat - baseAddr.toNat + (subrBase.toNat - midBase.toNat + i) := by omega
  rw [heq, hb1 _ hmid, hb2 i hi]

theorem SubImageAt.pcInImage_mono {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (hsub : SubImageAt img subr baseAddr subrBase) {pc : Int64}
    (hin : pcInImage subrBase subr.size pc) :
    pcInImage baseAddr img.size pc := by
  rcases hsub with ⟨hf, hle, hhi, _⟩
  rcases hin with ⟨_, hlo, hlt⟩
  exact ⟨hf, by omega, by omega⟩

theorem SubImageAt.readU16LE_eq {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (hsub : SubImageAt img subr baseAddr subrBase) {off : Nat} (h2 : off + 2 ≤ subr.size) :
    readU16LE img (subrBase.toNat - baseAddr.toNat + off) = readU16LE subr off := by
  unfold readU16LE
  rw [Nat.add_assoc, hsub.2.2.2 (off + 1) (by omega), hsub.2.2.2 off (by omega)]

theorem SubImageAt.readU32LE_eq {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (hsub : SubImageAt img subr baseAddr subrBase) {off : Nat} (h4 : off + 4 ≤ subr.size) :
    readU32LE img (subrBase.toNat - baseAddr.toNat + off) = readU32LE subr off := by
  unfold readU32LE
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
    hsub.2.2.2 (off + 3) (by omega), hsub.2.2.2 (off + 2) (by omega),
    hsub.2.2.2 (off + 1) (by omega), hsub.2.2.2 off (by omega)]

private theorem stepB_and_fetchDecode_subimage
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ms : MachineState 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hin : pcInImage subrBase subr.size ms.pc)
    (hstep : byteStep1 Config.rv32imc subr subrBase ms P) :
    stepB Config.rv32imc img baseAddr ms .done = stepB Config.rv32imc subr subrBase ms .done ∧
    fetchDecode Config.rv32imc img baseAddr ms.pc =
      fetchDecode Config.rv32imc subr subrBase ms.pc := by
  have hinImg := hsub.pcInImage_mono hin
  have hleSub : subrBase.toNat ≤ ms.pc.toUInt64.toNat := hin.2.1
  have hleBase : baseAddr.toNat ≤ subrBase.toNat := hsub.2.1
  have hhiSub : subrBase.toNat + subr.size ≤ baseAddr.toNat + img.size := hsub.2.2.1
  have hoffEq : ms.pc.toUInt64.toNat - baseAddr.toNat =
      subrBase.toNat - baseAddr.toNat + (ms.pc.toUInt64.toNat - subrBase.toNat) := by omega
  unfold byteStep1 stepB at hstep
  simp only [hin, ↓reduceIte] at hstep
  unfold stepB fetchDecode
  simp only [hin, hinImg, ↓reduceIte]
  split at hstep
  · rename_i hal
    simp only [hal, ↓reduceIte]
    split at hstep
    · rename_i h2
      have h2Img : ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by omega
      have h16 : readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat) =
          readU16LE subr (ms.pc.toUInt64.toNat - subrBase.toNat) :=
        hoffEq ▸ hsub.readU16LE_eq h2
      simp only [h2, h2Img, h16, ↓reduceIte]
      split at hstep
      · rename_i h32
        simp only [h32, ↓reduceIte]
        split at hstep
        · rename_i h4
          have h4Img : ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size := by omega
          have h32Eq : readU32LE img (ms.pc.toUInt64.toNat - baseAddr.toNat) =
              readU32LE subr (ms.pc.toUInt64.toNat - subrBase.toNat) :=
            hoffEq ▸ hsub.readU32LE_eq h4
          simp only [h4, h4Img, h32Eq, ↓reduceIte, Config.rv32imc, Config.hasExt32] at hstep ⊢
          cases hdec : decode32 .RV32 (readU32LE subr (ms.pc.toUInt64.toNat - subrBase.toNat))
          · rw [hdec] at hstep
            cases hstep
          · exact ⟨rfl, trivial⟩
        · cases hstep
      · rename_i h16b
        simp only [h16b, Bool.false_eq_true, ↓reduceIte, Config.rv32imc] at hstep ⊢
        cases hdec : decode16 .RV32 (readU16LE subr (ms.pc.toUInt64.toNat - subrBase.toNat))
        · rw [hdec] at hstep
          cases hstep
        · exact ⟨rfl, trivial⟩
    · cases hstep
  · cases hstep

/-- One-step `byteStep1` relocation from standalone `subr` into enclosing `img`. -/
theorem byteStep1_subimage_step {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ms : MachineState 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hin : pcInImage subrBase subr.size ms.pc)
    (hstep : byteStep1 Config.rv32imc subr subrBase ms P) :
    byteStep1 Config.rv32imc img baseAddr ms P := by
  have ⟨hsb, _⟩ := stepB_and_fetchDecode_subimage hsub hin hstep
  unfold byteStep1 at hstep ⊢
  rwa [hsb]

/-- One-step `byteStepCT` relocation from standalone `subr` into enclosing `img`. -/
theorem byteStepCT_subimage_step {prof : CtProfile}
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {st : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hin : pcInImage subrBase subr.size st.ms.pc)
    (hstep : byteStepCT Config.rv32imc prof subr subrBase st Q) :
    byteStepCT Config.rv32imc prof img baseAddr st Q := by
  have ⟨hsb, hfd⟩ := stepB_and_fetchDecode_subimage hsub hin hstep
  unfold byteStepCT byteStepDelta byteStep1 at hstep ⊢
  rw [hsb, hfd]
  exact hstep

/-- **Multi-Step Relocatable Sub-Image Transfer (`eventually_byteStepCT_subimage`):**
any `Eventually (byteStepCT .rv32imc prof subr subrBase)` derivation verified once on standalone
`subr` transfers directly into ANY enclosing binary `img` satisfying `SubImageAt img subr
baseAddr subrBase` — even when `subr` exits to a PC inside `img`! -/
theorem eventually_byteStepCT_subimage {prof : CtProfile}
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {st : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hev : Eventually (byteStepCT Config.rv32imc prof subr subrBase) Q st) :
    Eventually (byteStepCT Config.rv32imc prof img baseAddr) Q st := by
  induction hev with
  | done s hq => exact .done s hq
  | step s mid_p hstep _ ih =>
    by_cases hin : pcInImage subrBase subr.size s.ms.pc
    · exact .step s mid_p (byteStepCT_subimage_step hsub hin hstep) ih
    · have hΔ : byteStepDelta Config.rv32imc prof subr subrBase s.ms = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : mid_p s := by
        unfold byteStepCT byteStep1 stepB at hstep
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔ, List.append_nil] at hstep
        exact hstep
      exact ih s hmid

/-- Transfer `ByteHasPubLeakAt` from standalone `subr` into enclosing `img`. -/
theorem _root_.Kraken.RISCV.CT.ByteHasPubLeakAt.of_subimage {Pub Sec : Type} {prof : CtProfile}
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ra : Pub → Int64} {mkInit : Pub → Sec → MachineState 32}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState 32 → Prop}
    {pubLeak : Pub → LeakTrace 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hra : ∀ pub, ¬ pcInImage baseAddr img.size (ra pub))
    (h : ByteHasPubLeakAt Config.rv32imc prof subr subrBase ra mkInit valid funcPost pubLeak) :
    ByteHasPubLeakAt Config.rv32imc prof img baseAddr ra mkInit valid funcPost pubLeak :=
  ⟨hra, fun pub sec k₀ hv => eventually_byteStepCT_subimage hsub (h.2 pub sec k₀ hv)⟩

/-- **Relocatable `ByteIsConstantTimeAt` Transfer (`ByteIsConstantTimeAt.of_subimage`):**
any `ByteIsConstantTimeAt` theorem verified once on standalone `subr` transfers directly into
any enclosing binary `img` satisfying `SubImageAt img subr baseAddr subrBase`. -/
theorem _root_.Kraken.RISCV.CT.ByteIsConstantTimeAt.of_subimage {Pub Sec : Type} {prof : CtProfile}
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ra : Pub → Int64} {mkInit : Pub → Sec → MachineState 32}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hra : ∀ pub, ¬ pcInImage baseAddr img.size (ra pub))
    (h : ByteIsConstantTimeAt Config.rv32imc prof subr subrBase ra mkInit valid funcPost) :
    ByteIsConstantTimeAt Config.rv32imc prof img baseAddr ra mkInit valid funcPost :=
  let ⟨pubLeak, hpl⟩ := h
  ⟨pubLeak, ByteHasPubLeakAt.of_subimage hsub hra hpl⟩

/-- Restrict `bioCodeMatchesImage` from an enclosing full image `img` down to any `SubImageAt`
subroutine `subr`. -/
theorem bioCodeMatchesImage_of_subImageAt {cid : CoreId} {sh : BioSharedState}
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    (hcode : bioCodeMatchesImage cid sh img baseAddr)
    (hsub : SubImageAt img subr baseAddr subrBase) :
    bioCodeMatchesImage cid sh subr subrBase := by
  rcases hsub with ⟨hf, hle, hhi, hbytes⟩
  have haddr : ∀ off : Nat, off < subr.size →
      subrBase + BitVec.ofNat 32 off =
        baseAddr + BitVec.ofNat 32 (subrBase.toNat - baseAddr.toNat + off) := fun off hoff => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨by omega, fun off hoff => ?_, fun off hoff => ?_⟩
  · rw [haddr off hoff]
    exact hcode.2.1 _ (by omega)
  · rw [haddr off hoff, hcode.2.2 _ (by omega), hbytes off hoff]

/-! ## 2. Parameterized SPMD / PQC Code Templates (`CodeTemplate`, `CodeMatchesTemplate`) -/

/-- Overwrite bytes `[off, off + patch.size)` of `bs` with `patch`, preserving `bs.size`. -/
def patchBytes (bs : ByteArray) (off : Nat) (patch : ByteArray) : ByteArray :=
  ByteArray.mk <| bs.data.mapIdx fun i b =>
    if off ≤ i && i < off + patch.size then byteAt patch (i - off) else b

/-- Apply a list of `(byteOffset, patchBytes)` sites to `base` in order. -/
def applyPatches (base : ByteArray) (patches : List (Nat × ByteArray)) : ByteArray :=
  patches.foldl (fun acc p => patchBytes acc p.1 p.2) base

/-- Little-endian 4-byte instruction/constant patch site for a 32-bit word. -/
def patchWord32 (off : Nat) (w : BitVec 32) : Nat × ByteArray :=
  (off, ByteArray.mk #[
    UInt8.ofBitVec (w.extractLsb' 0 8), UInt8.ofBitVec (w.extractLsb' 8 8),
    UInt8.ofBitVec (w.extractLsb' 16 8), UInt8.ofBitVec (w.extractLsb' 24 8)])

/-- Little-endian 2-byte compressed instruction/constant patch site for a 16-bit halfword. -/
def patchHalf16 (off : Nat) (h : BitVec 16) : Nat × ByteArray :=
  (off, ByteArray.mk #[UInt8.ofBitVec (h.extractLsb' 0 8), UInt8.ofBitVec (h.extractLsb' 8 8)])

/-- Parameterized machine-code template (for SPMD core-index `Fin 4` or PQC parameter-set
`{512, 768, 1024}` / `{44, 65, 87}` families). -/
structure CodeTemplate (Param : Type) where
  base : ByteArray
  patches : Param → List (Nat × ByteArray)

/-- Concrete byte image instantiated from template `t` at parameter `p`. -/
def CodeTemplate.instantiate {Param : Type} (t : CodeTemplate Param) (p : Param) : ByteArray :=
  applyPatches t.base (t.patches p)

/-- Enclosing image `img` at `baseAddr` matches template `t` at parameter `p` starting at
`tmplBase`. -/
def CodeMatchesTemplate {Param : Type} (img : ByteArray) (baseAddr tmplBase : BitVec 32)
    (t : CodeTemplate Param) (p : Param) : Prop :=
  SubImageAt img (t.instantiate p) baseAddr tmplBase

/-- Kernel-decidable checker for `CodeMatchesTemplate` (discharge with `by decide`). -/
def checkCodeMatchesTemplate {Param : Type} (img : ByteArray) (baseAddr tmplBase : BitVec 32)
    (t : CodeTemplate Param) (p : Param) : Bool :=
  checkSubImageAt img (t.instantiate p) baseAddr tmplBase

theorem codeMatchesTemplate_of_check {Param : Type} {img : ByteArray}
    {baseAddr tmplBase : BitVec 32} {t : CodeTemplate Param} {p : Param}
    (h : checkCodeMatchesTemplate img baseAddr tmplBase t p = true) :
    CodeMatchesTemplate img baseAddr tmplBase t p :=
  subImageAt_of_check h

theorem eventually_byteStepCT_template {Param : Type} {prof : CtProfile}
    {img : ByteArray} {baseAddr tmplBase : BitVec 32} {t : CodeTemplate Param} {p : Param}
    {st : MachineStateCT 32} {Q : MachineStateCT 32 → Prop}
    (hm : CodeMatchesTemplate img baseAddr tmplBase t p)
    (hev : Eventually (byteStepCT Config.rv32imc prof (t.instantiate p) tmplBase) Q st) :
    Eventually (byteStepCT Config.rv32imc prof img baseAddr) Q st :=
  eventually_byteStepCT_subimage hm hev

theorem _root_.Kraken.RISCV.CT.ByteIsConstantTimeAt.of_template {Param Pub Sec : Type}
    {prof : CtProfile} {img : ByteArray} {baseAddr tmplBase : BitVec 32}
    {t : CodeTemplate Param} {p : Param} {ra : Pub → Int64}
    {mkInit : Pub → Sec → MachineState 32}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState 32 → Prop}
    (hm : CodeMatchesTemplate img baseAddr tmplBase t p)
    (hra : ∀ pub, ¬ pcInImage baseAddr img.size (ra pub))
    (h : ByteIsConstantTimeAt Config.rv32imc prof (t.instantiate p) tmplBase
      ra mkInit valid funcPost) :
    ByteIsConstantTimeAt Config.rv32imc prof img baseAddr ra mkInit valid funcPost :=
  h.of_subimage hm hra

/-- Decidable check that byte range `[off, off + sz)` does not overlap any patch site. -/
def patchDisjoint (patches : List (Nat × ByteArray)) (off sz : Nat) : Bool :=
  patches.all fun p => decide (off + sz ≤ p.1 ∨ p.1 + p.2.size ≤ off)

theorem patchBytes_size (bs : ByteArray) (off : Nat) (patch : ByteArray) :
    (patchBytes bs off patch).size = bs.size := by
  simp only [patchBytes, ByteArray.size, Array.size_mapIdx]

theorem applyPatches_size (base : ByteArray) (patches : List (Nat × ByteArray)) :
    (applyPatches base patches).size = base.size := by
  induction patches generalizing base with
  | nil => rfl
  | cons p rest ih => exact (ih _).trans (patchBytes_size base p.1 p.2)

theorem byteAt_patchBytes (bs : ByteArray) (off : Nat) (patch : ByteArray) (i : Nat) :
    byteAt (patchBytes bs off patch) i =
      if i < bs.size ∧ off ≤ i ∧ i < off + patch.size then byteAt patch (i - off)
      else byteAt bs i := by
  by_cases hi : i < bs.size
  · have hi' : i < (patchBytes bs off patch).size := (patchBytes_size bs off patch).symm ▸ hi
    unfold byteAt
    rw [dite_eq_left hi', dite_eq_left hi]
    have hidx : (patchBytes bs off patch)[i]'hi' =
        (bs.data.mapIdx fun j b =>
          if off ≤ j && j < off + patch.size then byteAt patch (j - off) else b)[i]'(
            (Array.size_mapIdx ..).symm ▸ hi) := rfl
    rw [hidx, Array.getElem_mapIdx]
    by_cases h1 : off ≤ i
    · by_cases h2 : i < off + patch.size
      · simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte, hi, and_self]
        rfl
      · simp only [h1, h2, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, and_false]
        rfl
    · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        false_and, and_false]
      rfl
  · have hi' : ¬ i < (patchBytes bs off patch).size := (patchBytes_size bs off patch) ▸ hi
    simp only [byteAt, hi, hi', ↓reduceDIte, false_and, ↓reduceIte]

theorem byteAt_applyPatches_of_disjoint (base : ByteArray) (patches : List (Nat × ByteArray))
    (off sz i : Nat) (hdisj : patchDisjoint patches off sz = true)
    (hlo : off ≤ i) (hhi : i < off + sz) :
    byteAt (applyPatches base patches) i = byteAt base i := by
  induction patches generalizing base with
  | nil => rfl
  | cons p rest ih =>
    simp only [patchDisjoint, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdisj
    have hcons : applyPatches base (p :: rest) = applyPatches (patchBytes base p.1 p.2) rest := rfl
    rw [hcons, ih (patchBytes base p.1 p.2) hdisj.2, byteAt_patchBytes]
    have hno : ¬ (i < base.size ∧ p.1 ≤ i ∧ i < p.1 + p.2.size) := by omega
    simp [hno]

/-- Unpatched 16-bit halfwords in `t.instantiate p` decode identically to `t.base` for all `p`. -/
theorem readU16LE_instantiate_of_disjoint {Param : Type} (t : CodeTemplate Param) (p : Param)
    (off : Nat) (hdisj : patchDisjoint (t.patches p) off 2 = true) :
    readU16LE (t.instantiate p) off = readU16LE t.base off := by
  unfold readU16LE CodeTemplate.instantiate
  rw [byteAt_applyPatches_of_disjoint t.base (t.patches p) off 2 (off + 1) hdisj (by omega)
      (by omega),
    byteAt_applyPatches_of_disjoint t.base (t.patches p) off 2 off hdisj (by omega) (by omega)]

/-- Unpatched 32-bit words in `t.instantiate p` decode identically to `t.base` for all `p`. -/
theorem readU32LE_instantiate_of_disjoint {Param : Type} (t : CodeTemplate Param) (p : Param)
    (off : Nat) (hdisj : patchDisjoint (t.patches p) off 4 = true) :
    readU32LE (t.instantiate p) off = readU32LE t.base off := by
  unfold readU32LE CodeTemplate.instantiate
  rw [byteAt_applyPatches_of_disjoint t.base (t.patches p) off 4 (off + 3) hdisj (by omega)
      (by omega),
    byteAt_applyPatches_of_disjoint t.base (t.patches p) off 4 (off + 2) hdisj (by omega)
      (by omega),
    byteAt_applyPatches_of_disjoint t.base (t.patches p) off 4 (off + 1) hdisj (by omega)
      (by omega),
    byteAt_applyPatches_of_disjoint t.base (t.patches p) off 4 off hdisj (by omega) (by omega)]

/-! ## 3. Native `byteStepCT` + `SeparationMem` Stepping Helpers & Macros -/

/-- Unified 1-step symbolic fetch/decode/leakage rule for `Eventually (byteStepCT ...)`
covering both 16-bit compressed (`sz = 2`) and 32-bit (`sz = 4`) instructions via a single
`fetchDecode` check (on concrete images, `rfl` infers `sz` and `ins` automatically). -/
theorem byteStepCT_fetch_step {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {d : MachineData cfg.bits} {pc : Int64}
    {tr : LeakTrace cfg.bits} {sz : Nat} {ins : Instr}
    {post : MachineStateCT cfg.bits → Prop}
    (hfd : fetchDecode cfg img baseAddr pc = some (sz, ins))
    (hcont : execDecodedCT cfg prof ⟨⟨d, pc⟩, tr⟩ sz ins
      (Eventually (byteStepCT cfg prof img baseAddr) post)) :
    Eventually (byteStepCT cfg prof img baseAddr) post ⟨⟨d, pc⟩, tr⟩ := by
  refine Eventually.step _ _ ?_ (fun _ h => h)
  change byteStep1 cfg img baseAddr ⟨d, pc⟩
    (fun ms' => Eventually (byteStepCT cfg prof img baseAddr) post
      ⟨ms', tr ++ byteStepDelta cfg prof img baseAddr ⟨d, pc⟩⟩)
  have hdel : byteStepDelta cfg prof img baseAddr ⟨d, pc⟩ =
      .fetch (pc.toBitVec.setWidth cfg.bits) sz ::
        letI : Kraken.Labels := ⟨fun _ => none⟩
        let nextPc : Int64 :=
          Int64.ofBitVec
            (((pc.toBitVec.setWidth cfg.bits) + BitVec.ofNat cfg.bits sz).zeroExtend 64)
        ins.op.leakEvents cfg prof ⟨pc, nextPc⟩ d := by
    unfold byteStepDelta
    rw [hfd]
  rw [hdel]
  unfold byteStep1 stepB
  unfold fetchDecode at hfd
  by_cases hin : pcInImage baseAddr img.size pc
  · simp only [hin, ↓reduceIte] at hfd ⊢
    by_cases hal : pc.toUInt64.toNat % cfg.ialign = 0
    · simp only [hal, ↓reduceIte] at hfd ⊢
      by_cases h2 : pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
      · simp only [h2, ↓reduceIte] at hfd ⊢
        by_cases h32 : ((readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 ==
            3#2) = true
        · simp only [h32, ↓reduceIte] at hfd ⊢
          by_cases h4 : pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
          · simp only [h4, ↓reduceIte] at hfd ⊢
            cases hext : cfg.hasExt32
            · simp only [hext] at hfd ⊢
              cases hdec : decode32 cfg.xlen
                  (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) with
              | none =>
                rw [hdec] at hfd
                cases hfd
              | some ins' =>
                rw [hdec] at hfd
                cases hfd
                exact hcont
            · simp only [hext] at hfd ⊢
              cases hdec : decode32With cfg
                  (readU32LE img (pc.toUInt64.toNat - baseAddr.toNat)) with
              | none =>
                rw [hdec] at hfd
                cases hfd
              | some ins' =>
                rw [hdec] at hfd
                cases hfd
                exact hcont
          · simp only [h4, ↓reduceIte] at hfd
            cases hfd
        · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfd ⊢
          by_cases hc : cfg.hasC = true
          · simp only [hc, ↓reduceIte] at hfd ⊢
            cases hdec : decode16 cfg.xlen
                (readU16LE img (pc.toUInt64.toNat - baseAddr.toNat)) with
            | none =>
              rw [hdec] at hfd
              cases hfd
            | some ins' =>
              rw [hdec] at hfd
              cases hfd
              exact hcont
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hfd
            cases hfd
      · simp only [h2, ↓reduceIte] at hfd
        cases hfd
    · simp only [hal, ↓reduceIte] at hfd
      cases hfd
  · simp only [hin, ↓reduceIte] at hfd
    cases hfd

/-- Round-trip `Int.ofBytes` on `UInt8.toBytes`. -/
theorem bitvec8_ofInt_ofBytes_u8 (v : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes v.toBytes) = v.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 8 1 rfl v.toBitVec

/-- Round-trip `Int.ofBytes` on `UInt16.toBytes`. -/
theorem bitvec16_ofInt_ofBytes_u16 (v : UInt16) :
    BitVec.ofInt 16 (Int.ofBytes v.toBytes) = v.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 16 2 rfl v.toBitVec

/-- Round-trip `Int.ofBytes` on `UInt32.toBytes`. -/
theorem bitvec32_ofInt_ofBytes_u32 (v : UInt32) :
    BitVec.ofInt 32 (Int.ofBytes v.toBytes) = v.toBitVec :=
  BitVec.ofInt_ofBytes_toBytes 32 4 rfl v.toBitVec

theorem storeInt_sep_u8 {dm : Mem 32} {addr : BitVec 32} {old : UInt8} {R : Mem 32 → Prop}
    (hmem : dm =⋆ Eq (old.At addr) ⋆ R) (v : BitVec 8) :
    Mem.storeInt dm addr 1 v.toInt =⋆ Eq ((UInt8.ofBitVec v).At addr) ⋆ R := by
  simpa only [UInt8.At, UInt8.toBytes, UInt8.toBitVec_ofBitVec] using
    Mem.storeInt_sep addr 1 old.toBytes R dm ⟨hmem, UInt8.toBytes_length old⟩ v.toInt

theorem storeInt_sep_u16 {dm : Mem 32} {addr : BitVec 32} {old : UInt16} {R : Mem 32 → Prop}
    (hmem : dm =⋆ Eq (old.At addr) ⋆ R) (v : BitVec 16) :
    Mem.storeInt dm addr 2 v.toInt =⋆ Eq ((UInt16.ofBitVec v).At addr) ⋆ R := by
  simpa only [UInt16.At, UInt16.toBytes, UInt16.toBitVec_ofBitVec] using
    Mem.storeInt_sep addr 2 old.toBytes R dm ⟨hmem, UInt16.toBytes_length old⟩ v.toInt

theorem storeInt_sep_u32 {dm : Mem 32} {addr : BitVec 32} {old : UInt32} {R : Mem 32 → Prop}
    (hmem : dm =⋆ Eq (old.At addr) ⋆ R) (v : BitVec 32) :
    Mem.storeInt dm addr 4 v.toInt =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R := by
  simpa only [UInt32.At, UInt32.toBytes, UInt32.toBitVec_ofBitVec] using
    Mem.storeInt_sep addr 4 old.toBytes R dm ⟨hmem, UInt32.toBytes_length old⟩ v.toInt

private theorem int_take_toInt_eq_toNat {w : Nat} (v : BitVec w) :
    v.toInt.take w = (v.toNat : Int) := by
  have hlt := v.isLt
  unfold Int.take
  rw [BitVec.toInt_eq_toNat_bmod]
  have hb : (v.toNat : Int).bmod (2 ^ w) % (2 : Int) ^ w = (v.toNat : Int) % (2 : Int) ^ w := by
    rw [Int.bmod_def]
    split <;> simp
  rw [hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]

private theorem toBytes_split_halves {n : Nat} (w : BitVec (16 * n)) :
    Int.toBytes (2 * n) w.toInt =
      Int.toBytes n (w.extractLsb' 0 (8 * n)).toInt ++
      Int.toBytes n (w.extractLsb' (8 * n) (8 * n)).toInt := by
  let lo := Int.toBytes n (w.extractLsb' 0 (8 * n)).toInt
  let hi := Int.toBytes n (w.extractLsb' (8 * n) (8 * n)).toInt
  have hlen : (lo ++ hi).length = 2 * n := by
    simp only [List.length_append, lo, hi, Int.toBytes_length]
    omega
  have hrec := Int.toBytes_ofBytes_all (lo ++ hi)
  rw [hlen, Int.ofBytes_append, show lo.length = n from Int.toBytes_length _ _] at hrec
  have hpow : (256 : Int) ^ n = (2 : Int) ^ (8 * n) := by
    rw [show (256 : Int) = 2 ^ 8 by decide, ← Int.pow_mul]
  have hlo : Int.ofBytes lo = (w.toNat % 2 ^ (8 * n) : Int) := by
    rw [ofBytes_toBytes, int_take_toInt_eq_toNat]
    simp [BitVec.extractLsb']
  have hhi : Int.ofBytes hi = (w.toNat / 2 ^ (8 * n) : Int) := by
    rw [ofBytes_toBytes, int_take_toInt_eq_toNat]
    have hlt := w.isLt
    have h2 : 2 ^ (16 * n) = 2 ^ (8 * n) * 2 ^ (8 * n) := by
      rw [← Nat.pow_add, show 8 * n + 8 * n = 16 * n by omega]
    have hdiv : (w.extractLsb' (8 * n) (8 * n)).toNat = w.toNat / 2 ^ (8 * n) := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (h2 ▸ hlt))
    rw [hdiv, Int.natCast_ediv]
    rfl
  have hsum : Int.ofBytes lo + (256 : Int) ^ n * Int.ofBytes hi = w.toInt.take (8 * (2 * n)) := by
    rw [hlo, hhi, hpow, show 8 * (2 * n) = 16 * n by omega, int_take_toInt_eq_toNat]
    have hdm := Nat.div_add_mod w.toNat (2 ^ (8 * n))
    have hdmI : (2 : Int) ^ (8 * n) * (w.toNat / 2 ^ (8 * n) : Nat) +
        (w.toNat % 2 ^ (8 * n) : Nat) = (w.toNat : Int) := by exact_mod_cast hdm
    have h1 : (w.toNat / 2 ^ (8 * n) : Int) = ((w.toNat / 2 ^ (8 * n) : Nat) : Int) :=
      (Int.natCast_ediv ..).symm
    have h2 : (w.toNat % 2 ^ (8 * n) : Int) = ((w.toNat % 2 ^ (8 * n) : Nat) : Int) :=
      (Int.natCast_emod ..).symm
    rw [h1, h2]
    omega
  rw [hsum, Int.toBytes_emod] at hrec
  exact hrec

/-- Byte-level separation split/join: a 16-bit halfword cell at `a` equals two adjacent byte
cells at `a` and `a + 1#32`. -/
theorem u16_At_eq_u8_sep (h : UInt16) (a : BitVec 32) :
    Eq (h.At a) =
      Eq ((UInt8.ofBitVec (h.toBitVec.extractLsb' 0 8)).At a) ⋆
      Eq ((UInt8.ofBitVec (h.toBitVec.extractLsb' 8 8)).At (a + 1#32)) := by
  unfold UInt16.At UInt8.At UInt16.toBytes UInt8.toBytes
  rw [toBytes_split_halves (n := 1) h.toBitVec,
    Mem.At_append_sep _ _ a (by simp [Int.toBytes_length]), Int.toBytes_length]

/-- SWAR separation split/join: a 32-bit word cell at `a` equals two adjacent 16-bit halfword
cells at `a` and `a + 2#32` (for mixing `lh`/`sh` SWAR ops with `lw`/`sw` via `ecancel`). -/
theorem u32_At_eq_u16_sep (w : UInt32) (a : BitVec 32) :
    Eq (w.At a) =
      Eq ((UInt16.ofBitVec (w.toBitVec.extractLsb' 0 16)).At a) ⋆
      Eq ((UInt16.ofBitVec (w.toBitVec.extractLsb' 16 16)).At (a + 2#32)) := by
  unfold UInt32.At UInt16.At UInt32.toBytes UInt16.toBytes
  rw [toBytes_split_halves (n := 2) w.toBitVec,
    Mem.At_append_sep _ _ a (by simp [Int.toBytes_length]), Int.toBytes_length]

/-- 8-bit separation-memory load rewrite (`LB`/`LBU`, no alignment side condition needed). -/
theorem load_all_u8_sep {d : MachineData 32} {addr : BitVec 32} {v : UInt8}
    {R : Mem 32 → Prop} {ret : BitVec 8 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ Eq (v.At addr) ⋆ R) :
    (MachineData.load d addr .W8 ret).All post = (ret v.toBitVec d).All post := by
  rw [load_sep_byte d addr ret v.toBytes R hmem (UInt8.toBytes_length v),
    Kraken.Effects.All_require_read_access, bitvec8_ofInt_ofBytes_u8]

/-- 16-bit separation-memory load rewrite (`LH`/`LHU`, aligned halfword). -/
theorem load_all_u16_sep {d : MachineData 32} {addr : BitVec 32} {v : UInt16}
    {R : Mem 32 → Prop} {ret : BitVec 16 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ Eq (v.At addr) ⋆ R) (hal : isAligned .W16 addr = true) :
    (MachineData.load d addr .W16 ret).All post = (ret v.toBitVec d).All post := by
  rw [load_sep32 d addr .W16 ret v.toBytes R hmem (UInt16.toBytes_length v) hal,
    Kraken.Effects.All_require_read_access, bitvec16_ofInt_ofBytes_u16]

/-- 32-bit separation-memory load rewrite (`LW`, aligned word). -/
theorem load_all_u32_sep {d : MachineData 32} {addr : BitVec 32} {v : UInt32}
    {R : Mem 32 → Prop} {ret : BitVec 32 → MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ Eq (v.At addr) ⋆ R) (hal : isAligned .W32 addr = true) :
    (MachineData.load d addr .W32 ret).All post = (ret v.toBitVec d).All post := by
  rw [load_sep32 d addr .W32 ret v.toBytes R hmem (UInt32.toBytes_length v) hal,
    Kraken.Effects.All_require_read_access, bitvec32_ofInt_ofBytes_u32]

/-- 8-bit separation-memory store continuation rule (`SB`), handing the updated `Mem 32` and its
post-store separation predicate directly to the continuation. -/
theorem store_all_u8_sep_cont {d : MachineData 32} {addr : BitVec 32} {old : UInt8}
    {v : BitVec 8} {R : Mem 32 → Prop} {ret : MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ Eq (old.At addr) ⋆ R)
    (hk : ∀ dm', (dm' =⋆ Eq ((UInt8.ofBitVec v).At addr) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W8) v ret).All post := by
  rw [store_sep_byte d addr v ret old.toBytes R hmem (UInt8.toBytes_length old),
    Kraken.Effects.All_require_write_access]
  exact hk _ (storeInt_sep_u8 hmem v)

/-- 16-bit separation-memory store continuation rule (`SH`, aligned halfword). -/
theorem store_all_u16_sep_cont {d : MachineData 32} {addr : BitVec 32} {old : UInt16}
    {v : BitVec 16} {R : Mem 32 → Prop} {ret : MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ Eq (old.At addr) ⋆ R) (hal : isAligned .W16 addr = true)
    (hk : ∀ dm', (dm' =⋆ Eq ((UInt16.ofBitVec v).At addr) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W16) v ret).All post := by
  rw [store_sep32 d addr .W16 v ret old.toBytes R hmem (UInt16.toBytes_length old) hal,
    Kraken.Effects.All_require_write_access]
  exact hk _ (storeInt_sep_u16 hmem v)

/-- 32-bit separation-memory store continuation rule (`SW`, aligned word). -/
theorem store_all_u32_sep_cont {d : MachineData 32} {addr : BitVec 32} {old : UInt32}
    {v : BitVec 32} {R : Mem 32 → Prop} {ret : MachineData 32 → Effects 32}
    {post : MachineState 32 → Prop}
    (hmem : d.dmem =⋆ Eq (old.At addr) ⋆ R) (hal : isAligned .W32 addr = true)
    (hk : ∀ dm', (dm' =⋆ Eq ((UInt32.ofBitVec v).At addr) ⋆ R) →
      (ret { d with dmem := dm' }).All post) :
    (MachineData.store d addr (mw := .W32) v ret).All post := by
  rw [store_sep32 d addr .W32 v ret old.toBytes R hmem (UInt32.toBytes_length old) hal,
    Kraken.Effects.All_require_write_access]
  exact hk _ (storeInt_sep_u32 hmem v)

/-- Bomb-free head normalization after `byteStepCT_fetch*_step` (zero `simp` on
`Operation.interp`, matching `Examples.RISCV.ConstantTime.kstep_ct`). -/
macro "kstep_bct_norm" : tactic =>
  `(tactic|
    dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
      MachineData.setReg, MemExpr.eval, ConstExpr.evalBranchTarget, ConstExpr.interp!,
      RegFile.get, RegFile.set, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
      Config.rv32imc, Config.rv32im, Config.bits, Config.ialign, Xlen.bits,
      MemWidth.bytes, MemWidth.bits, Kraken.Effects.All, List.cons_append, List.nil_append])

/-- Single-step symbolic `byteStepCT` tactic for a 32-bit instruction (`byteStepCT_fetch32_step`
+ bomb-free `kstep_bct_norm`). -/
macro "kstep_bct32 " ins:term:max : tactic =>
  `(tactic|
    (refine byteStepCT_fetch32_step (ins := $ins)
      (by decide) (by decide) (by decide) (by decide) ?_
     kstep_bct_norm))

/-- Single-step symbolic `byteStepCT` tactic for a 16-bit compressed instruction
(`byteStepCT_fetch16_step` + bomb-free `kstep_bct_norm`). -/
macro "kstep_bct16 " ins:term:max : tactic =>
  `(tactic|
    (refine byteStepCT_fetch16_step (ins := $ins)
      rfl (by decide) (by decide) (by decide) (by decide) ?_
     kstep_bct_norm))

/-- Auto-dispatch single-step symbolic `byteStepCT` tactic: fetches and decodes either 32-bit
(`sz = 4`) or 16-bit compressed (`sz = 2`) instruction `ins` via `byteStepCT_fetch_step`
(`by decide`, avoiding unreduced `Reg.ofBitVec5` matches) + bomb-free `kstep_bct_norm`. -/
macro "kstep_bct " ins:term:max : tactic =>
  `(tactic|
    (first
      | refine byteStepCT_fetch_step (sz := 4) (ins := $ins) (by decide) ?_
      | refine byteStepCT_fetch_step (sz := 2) (ins := $ins) (by decide) ?_
     kstep_bct_norm))

/-- Step a `byteStepCT` byte load (`LB`/`LBU`) and resolve memory via `ecancel`. -/
macro "kstep_bct_load8 " ins:term:max v:term:max : tactic =>
  `(tactic|
    (kstep_bct $ins
     rw [load_all_u8_sep (v := $v) (by
       dsimp only
       ecancel)]
     kstep_bct_norm))

/-- Step a `byteStepCT` halfword load (`LH`/`LHU`) and resolve memory via `ecancel`. -/
macro "kstep_bct_load16 " ins:term:max v:term:max hal:term:max : tactic =>
  `(tactic|
    (kstep_bct $ins
     rw [load_all_u16_sep (v := $v) (by
       dsimp only
       ecancel) $hal]
     kstep_bct_norm))

/-- Step a `byteStepCT` word load (`LW`) and resolve memory via `ecancel`. -/
macro "kstep_bct_load32 " ins:term:max v:term:max hal:term:max : tactic =>
  `(tactic|
    (kstep_bct $ins
     rw [load_all_u32_sep (v := $v) (by
       dsimp only
       ecancel) $hal]
     kstep_bct_norm))

/-- Step a `byteStepCT` byte store (`SB`), resolving memory via `ecancel` and binding the updated
memory `dm'` and separation hypothesis `hmem'`. -/
macro "kstep_bct_store8 " ins:term:max old:term:max " as " dm:ident hmem:ident : tactic =>
  `(tactic|
    (kstep_bct $ins
     refine store_all_u8_sep_cont (old := $old) (by
       dsimp only
       ecancel) fun $dm $hmem => ?_
     kstep_bct_norm))

/-- Step a `byteStepCT` halfword store (`SH`), resolving memory via `ecancel`. -/
macro "kstep_bct_store16 " ins:term:max old:term:max hal:term:max " as " dm:ident hmem:ident :
    tactic =>
  `(tactic|
    (kstep_bct $ins
     refine store_all_u16_sep_cont (old := $old) (by
       dsimp only
       ecancel) $hal fun $dm $hmem => ?_
     kstep_bct_norm))

/-- Step a `byteStepCT` word store (`SW`), resolving memory via `ecancel`. -/
macro "kstep_bct_store32 " ins:term:max old:term:max hal:term:max " as " dm:ident hmem:ident :
    tactic =>
  `(tactic|
    (kstep_bct $ins
     refine store_all_u32_sep_cont (old := $old) (by
       dsimp only
       ecancel) $hal fun $dm $hmem => ?_
     kstep_bct_norm))

/-! ## 4. Reflective Straight-Line Block Stepping (`straightLineBlock_sound`) -/

/-- Check a fixed straight-line decoded instruction list `(sz, ins)` against `(img, baseAddr)`
starting at `pc` (100% concrete, discharged with `by decide` in milliseconds). -/
def checkStraightLineBlock (cfg : Config) (img : ByteArray) (baseAddr : BitVec cfg.bits)
    (pc : Int64) : List (Nat × Instr) → Bool
  | [] => true
  | (sz, ins) :: rest =>
    let nextPc : Int64 :=
      Int64.ofBitVec (((pc.toBitVec.setWidth cfg.bits) + BitVec.ofNat cfg.bits sz).zeroExtend 64)
    decide (fetchDecode cfg img baseAddr pc = some (sz, ins)) &&
      checkStraightLineBlock cfg img baseAddr nextPc rest

/-- Straight-line continuation stepping through a decoded instruction list `block` directly over
`execDecodedCT` (works for arbitrary symbolic registers and abstract `dmem`). -/
noncomputable def execStraightLineCT (cfg : Config) (prof : CtProfile)
    (st : MachineStateCT cfg.bits) :
    List (Nat × Instr) → (MachineStateCT cfg.bits → Prop) → Prop
  | [], Q => Q st
  | (sz, ins) :: rest, Q =>
    let nextPc : Int64 :=
      Int64.ofBitVec
        (((st.ms.pc.toBitVec.setWidth cfg.bits) + BitVec.ofNat cfg.bits sz).zeroExtend 64)
    execDecodedCT cfg prof st sz ins fun st₁ =>
      st₁.ms.pc = nextPc ∧ execStraightLineCT cfg prof st₁ rest Q

/-- **Symbolic Reflective Straight-Line Block Theorem (`straightLineBlock_sound`):**
verifies all instruction fetches of a straight-line basic block once via `by decide` and steps
the entire block over symbolic registers in **ONE theorem call**. -/
theorem straightLineBlock_sound {cfg : Config} {prof : CtProfile} {img : ByteArray}
    {baseAddr : BitVec cfg.bits} {st : MachineStateCT cfg.bits}
    {block : List (Nat × Instr)} {Q : MachineStateCT cfg.bits → Prop}
    (hchk : checkStraightLineBlock cfg img baseAddr st.ms.pc block = true)
    (hexec : execStraightLineCT cfg prof st block Q) :
    Eventually (byteStepCT cfg prof img baseAddr) Q st := by
  induction block generalizing st with
  | nil => exact .done st hexec
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    rcases st with ⟨⟨d, pc⟩, tr⟩
    simp only [checkStraightLineBlock, Bool.and_eq_true, decide_eq_true_eq] at hchk
    refine byteStepCT_fetch_step hchk.1 ?_
    exact effects_all_mono (fun _ ⟨hpc, hrest⟩ => ih (hpc ▸ hchk.2) hrest) _ hexec

/-! ## 5. Convenience Bridge: `ByteIsConstantTimeAt` + `SubImageAt` → `SeqCore.CoreIoExec` -/

private theorem bioKrakenRelScratch_restrict {cid : CoreId} {img subr : ByteArray}
    {baseAddr subrBase : BitVec 32} {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hrel : BioKrakenRelScratch cid img baseAddr core sh ks) :
    BioKrakenRelScratch cid subr subrBase core sh ks :=
  ⟨⟨hrel.notTrapped, hrel.noPending, hrel.pcEven, hrel.pcEq, hrel.regsEq,
    hrel.memEq, hrel.memDom, bioCodeMatchesImage_of_subImageAt hrel.codeEq hsub,
    fun a ha hrange => hrel.codeDisj a ha ⟨by
        have := hsub.2.1
        omega,
      by
        have := hsub.2.2.1
        omega⟩⟩,
   hrel.x26Eq, hrel.x27Eq⟩

private theorem bioKrakenRelScratch_reembed {cid : CoreId} {img subr : ByteArray}
    {baseAddr subrBase : BitVec 32} {core' : BioCoreState} {sh₀ sh' : BioSharedState}
    {ks₀ ks' : MachineState 32}
    (hcode₀ : bioCodeMatchesImage cid sh₀ img baseAddr)
    (hdisj₀ : ∀ a : BitVec 32, a ∈ ks₀.data.dmem →
      ¬ (baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size))
    (hflt : sh'.filter = sh₀.filter)
    (hdom : ∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem)
    (hoff : bioOffDmemPreserved cid ks₀.data.dmem sh₀ sh')
    (hrel' : BioKrakenRelScratch cid subr subrBase core' sh' ks') :
    BioKrakenRelScratch cid img baseAddr core' sh' ks' := by
  have hcode' : bioCodeMatchesImage cid sh' img baseAddr := by
    refine ⟨hcode₀.1, fun off hoff' => hflt ▸ hcode₀.2.1 off hoff', fun off hoff' => ?_⟩
    have hnotMem : baseAddr + BitVec.ofNat 32 off ∉ ks₀.data.dmem := fun hm =>
      hdisj₀ _ hm ⟨by
          have hbo := hcode₀.1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega,
        by
          have hbo := hcode₀.1
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega⟩
    exact (hoff.1 _ hnotMem (hcode₀.2.1 off hoff')).trans (hcode₀.2.2 off hoff')
  exact ⟨⟨hrel'.notTrapped, hrel'.noPending, hrel'.pcEven, hrel'.pcEq, hrel'.regsEq,
    hrel'.memEq, hrel'.memDom, hcode', fun a ha => hdisj₀ a ((hdom a).mp ha)⟩,
    hrel'.x26Eq, hrel'.x27Eq⟩

/-- **Sub-Image `Eventually` → `SeqCore.CoreIoExec` Lifter:**
lifts an `Eventually (byteStepCT .rv32imc CtProfile.bao1x subr subrBase)` proof directly into
`CoreIoExec` while preserving `BioKrakenRelScratch` on the full enclosing image `img` (only
`subr` needs `BioImagePureRv32eScratch`; the rest of `img` may freely contain BIO IO ops!). -/
theorem coreIoExec_of_eventually_subimage
    {cid : CoreId} {img subr : ByteArray} {baseAddr subrBase : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hpure : BioImagePureRv32eScratch subr subrBase)
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)
      (fun st => st.ms.pc = ra ∧ P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨core', shared', ks', hExec, hrelSub', hpc', hP', hdom', hoff'⟩ :=
    coreIoExec_of_kraken_ct_scratch (bioKrakenRelScratch_restrict hsub hrel₀) hlocal₀ hpure hev
  have hflt : shared'.filter = shared₀.filter :=
    (hExec (List.replicate (fetchPcsOfLeak L).length 0#30)
      (List.length_replicate)).comm_eq.2.2.2.2.1
  exact ⟨core', shared', ks', hExec,
    bioKrakenRelScratch_reembed hrel₀.codeEq hrel₀.codeDisj hflt hdom' hoff' hrelSub',
    hpc', hP', hdom', hoff'⟩

/-- **Convenience Bridge: `ByteIsConstantTimeAt` (`CtProfile.bao1x`) + `SubImageAt` →
`SeqCore.CoreIoExec`:**
connects a standalone subroutine CT proof (`ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x
subr subrBase ...`) + `SubImageAt img subr baseAddr subrBase` straight into a uniform-PC
`CoreIoExec` on core `cid`, preserving `BioKrakenRelScratch` on the enclosing image `img`! -/
theorem coreIoExec_ct_of_subimage {Pub Sec : Type}
    {cid : CoreId} {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ra : Pub → Int64} {mkInit : Pub → Sec → MachineState 32}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hpure : BioImagePureRv32eScratch subr subrBase)
    (hct : ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x subr subrBase ra
      mkInit valid funcPost)
    (pub : Pub) :
    ∃ pcs : List (BitVec 32),
      ∀ (sec : Sec) (core₀ : BioCoreState) (shared₀ : BioSharedState),
        valid pub sec →
        BioKrakenRelScratch cid img baseAddr core₀ shared₀ (mkInit pub sec) →
        BioLocalSramDom (mkInit pub sec).data.dmem →
        ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = pcs.length →
            CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
          BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
          ks'.pc = ra pub ∧ funcPost pub sec ks' ∧
          (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ (mkInit pub sec).data.dmem) ∧
          bioOffDmemPreserved cid (mkInit pub sec).data.dmem shared₀ shared' := by
  obtain ⟨pubLeak, _, hpub⟩ := hct
  refine ⟨fetchPcsOfLeak (pubLeak pub), fun sec core₀ shared₀ hv hrel hloc => ?_⟩
  exact coreIoExec_of_eventually_subimage hsub hpure hrel hloc (hpub pub sec [] hv)

/-- **Convenience Bridge: `ByteIsConstantTimeAt` + `CodeMatchesTemplate` →
`SeqCore.CoreIoExec`.** -/
theorem coreIoExec_ct_of_template {Param Pub Sec : Type}
    {cid : CoreId} {img : ByteArray} {baseAddr tmplBase : BitVec 32}
    {t : CodeTemplate Param} {p : Param}
    {ra : Pub → Int64} {mkInit : Pub → Sec → MachineState 32}
    {valid : Pub → Sec → Prop} {funcPost : Pub → Sec → MachineState 32 → Prop}
    (hm : CodeMatchesTemplate img baseAddr tmplBase t p)
    (hpure : BioImagePureRv32eScratch (t.instantiate p) tmplBase)
    (hct : ByteIsConstantTimeAt Config.rv32imc CtProfile.bao1x (t.instantiate p) tmplBase ra
      mkInit valid funcPost)
    (pub : Pub) :
    ∃ pcs : List (BitVec 32),
      ∀ (sec : Sec) (core₀ : BioCoreState) (shared₀ : BioSharedState),
        valid pub sec →
        BioKrakenRelScratch cid img baseAddr core₀ shared₀ (mkInit pub sec) →
        BioLocalSramDom (mkInit pub sec).data.dmem →
        ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
          (∀ clks : List (BitVec 30), clks.length = pcs.length →
            CoreIoExec cid core₀ shared₀ clks core' shared' [] pcs) ∧
          BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧
          ks'.pc = ra pub ∧ funcPost pub sec ks' ∧
          (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ (mkInit pub sec).data.dmem) ∧
          bioOffDmemPreserved cid (mkInit pub sec).data.dmem shared₀ shared' :=
  coreIoExec_ct_of_subimage hm hpure hct pub

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
