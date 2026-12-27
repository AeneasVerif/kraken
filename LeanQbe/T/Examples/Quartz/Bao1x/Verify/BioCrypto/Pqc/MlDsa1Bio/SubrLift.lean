/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio.CommandSpec
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# ML-DSA 1-BIO Subroutine Lifting Core & `w6_dz_1bio_c{0..3}` (`BioCrypto.Pqc.MlDsa1Bio.SubrLift`)

Shared `BioKrakenKit v2` lifting core (`CTByteSem` / `CtProfile.bao1x`, `SeparationMem`,
`SeqCore.CoreIoExec`, `coreIoExec_of_eventually_subimage`, compressed `c.mv` event rules, and
generic `eventually_byteStepCT_restrict_of_leak`) plus machine-code verification of:
1. **`w6_dz_1bio_c{0..3}` (`c : Fin 4`):** full `_start → .Lcmd_loop → pop(x16+c) → decode →
   .Lcmd_halt` `CoreIoExec` (9-step secret-independent PC trace `w6DzBootHaltPcs`, strictly
   `Batch4LaneOp c`), paired with landed `w6_dz_batch6_check_ct_correct` &
   `mldsa_dz_oblivious_and_batch4_sound`.
2. **`resident_1bio_v6_c{0..3}` (`c : Fin 4`) Montgomery Reduction (`0x0940`):** direct
   `CoreIoExec` lift of landed `NttKronecker.resident_montRedOne_ct_correct` via
   `eventually_byteStepCT_restrict_of_leak` + `coreIoExec_of_eventually_subimage`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Shared `BioImemLoaded` → `bioFetch`, `BioKrakenRelScratch` & Leak Restriction -/

theorem fin4_cases_mldsa (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  rcases c with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr rfl))

private theorem mldsa1Bio_text_bounds (b : MlDsa1BioBinary) :
    regionsHwCount b.image.textRegions ≤ 2048 ∧
    regionsHwCount b.image.textRegions % 2 = 0 := by
  have hAll : allMlDsa1BioBinaries.all (fun x =>
      decide (regionsHwCount x.image.textRegions ≤ 2048 ∧
        regionsHwCount x.image.textRegions % 2 = 0)) = true := by decide
  have hMem : b ∈ allMlDsa1BioBinaries := by
    cases b with
    | resident c =>
      rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> simp [allMlDsa1BioBinaries]
    | dz c =>
      rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;> simp [allMlDsa1BioBinaries]
    | bioOnly r => cases r <;> simp [allMlDsa1BioBinaries]
  exact of_decide_eq_true (List.all_eq_true.mp hAll b hMem)

/-- Bridge `BioImemLoaded b.image (sh.imems.get cid)` to `bioCodeMatchesImage` for ALL 12
ML-DSA 1-BIO binaries. -/
theorem mldsa1Bio_codeMatches_of_imemLoaded (cid : CoreId) (sh : BioSharedState)
    (b : MlDsa1BioBinary) (hld : BioImemLoaded b.image (sh.imems.get cid)) :
    bioCodeMatchesImage cid sh (bioImageTextBytes b.image) 0#32 :=
  bioCodeMatchesImage_of_imemLoaded cid sh b.image
    (mldsa1Bio_text_bounds b).1 (mldsa1Bio_text_bounds b).2 hld

private theorem ofNat_4mul_eq_shl (widx : Nat) (h1024 : widx < 1024) :
    BitVec.ofNat 32 (4 * widx) = (BitVec.ofNat 10 widx).zeroExtend 32 <<< 2 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
    BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : widx < 2 ^ 10),
    Nat.mod_eq_of_lt (by omega : widx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 4 * widx < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : widx * 2 ^ 2 < 2 ^ 32)]
  omega

/-- Read a 32-bit aligned `.text` word directly from `BioImemLoaded` in O(1) time. -/
theorem bioReadWord32_of_imemLoaded {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hld : BioImemLoaded img (sh.imems.get cid)) {widx : Nat}
    (hw : widx < (bioImageTextWords img).length) (h1024 : widx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * widx)) = (bioImageTextWords img)[widx] := by
  rw [ofNat_4mul_eq_shl widx h1024]
  let w : BitVec 10 := BitVec.ofNat 10 widx
  change bioReadWord32 cid sh (w.zeroExtend 32 <<< 2) = _
  unfold bioReadWord32 routeAddr
  have htop : ((w.zeroExtend 32 <<< 2) &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
  have hword : ((w.zeroExtend 32 <<< 2) &&& ~~~3#32).extractLsb' 2 10 = w := by wnf_omega
  dsimp only
  rw [htop, hword]
  exact hld widx hw

private theorem bioReadWord32_of_imemLoaded_plus2 {cid : CoreId} {sh : BioSharedState}
    {img : BioCryptoImage} (hld : BioImemLoaded img (sh.imems.get cid)) {widx : Nat}
    (hw : widx < (bioImageTextWords img).length) (h1024 : widx < 1024) :
    bioReadWord32 cid sh (BitVec.ofNat 32 (4 * widx + 2)) = (bioImageTextWords img)[widx] := by
  have ha : BitVec.ofNat 32 (4 * widx + 2) = (BitVec.ofNat 10 widx).zeroExtend 32 <<< 2 + 2#32 := by
    rw [← ofNat_4mul_eq_shl widx h1024]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  let w : BitVec 10 := BitVec.ofNat 10 widx
  have heq : ((w.zeroExtend 32 <<< 2) + 2#32) &&& ~~~3#32 =
      (w.zeroExtend 32 <<< 2) &&& ~~~3#32 := by wnf_omega
  have hw0 := bioReadWord32_of_imemLoaded hld hw h1024
  rw [ofNat_4mul_eq_shl widx h1024] at hw0
  rw [ha]
  change bioReadWord32 cid sh ((w.zeroExtend 32 <<< 2) + 2#32) = _
  unfold bioReadWord32 routeAddr at hw0 ⊢
  rw [heq]
  exact hw0

/-- Read a 16-bit halfword at 4-byte-aligned offset `4 * widx` from `BioImemLoaded`. -/
theorem bioFetchHalf_of_imemLoaded_0 {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hld : BioImemLoaded img (sh.imems.get cid)) {widx : Nat}
    (hw : widx < (bioImageTextWords img).length) (h1024 : widx < 1024) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * widx)) =
      ((bioImageTextWords img)[widx]).extractLsb' 0 16 := by
  unfold bioFetchHalf bioReadHalf
  have hb1 : (BitVec.ofNat 32 (4 * widx)).getLsbD 1 = false := by
    rw [ofNat_4mul_eq_shl widx h1024]
    generalize BitVec.ofNat 10 widx = w
    wnf_omega
  rw [bioReadWord32_of_imemLoaded hld hw h1024, hb1]
  rfl

private theorem shl2_plus2_bit1 (w : BitVec 10) :
    ((w.zeroExtend 32 <<< 2) + 2#32).getLsbD 1 = true := by
  have hw := w.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : w.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : w.toNat * 2 ^ 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 2 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : w.toNat * 2 ^ 2 + 2 < 2 ^ 32)]
  simp only [decide_eq_true_eq]
  omega

/-- Read a 32-bit instruction word at 4-byte-aligned offset `4 * widx` from `BioImemLoaded`. -/
theorem bioFetchWord32_of_imemLoaded_0 {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hld : BioImemLoaded img (sh.imems.get cid)) {widx : Nat}
    (hw : widx < (bioImageTextWords img).length) (h1024 : widx < 1024) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * widx)) = (bioImageTextWords img)[widx] := by
  have hadd2 : BitVec.ofNat 32 (4 * widx) + 2#32 = BitVec.ofNat 32 (4 * widx + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb0 : (BitVec.ofNat 32 (4 * widx)).getLsbD 1 = false := by
    rw [ofNat_4mul_eq_shl widx h1024]
    generalize BitVec.ofNat 10 widx = w
    wnf_omega
  have hb2 : (BitVec.ofNat 32 (4 * widx + 2)).getLsbD 1 = true := by
    rw [← hadd2, ofNat_4mul_eq_shl widx h1024]
    exact shl2_plus2_bit1 _
  unfold bioFetchWord32 bioReadHalf
  rw [hadd2, bioReadWord32_of_imemLoaded_plus2 hld hw h1024,
    bioReadWord32_of_imemLoaded hld hw h1024, hb0, hb2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  wnf_omega

/-- Read a 16-bit halfword at halfword-aligned offset `4 * widx + 2` from `BioImemLoaded`. -/
theorem bioFetchHalf_of_imemLoaded_2 {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hld : BioImemLoaded img (sh.imems.get cid)) {widx : Nat}
    (hw : widx < (bioImageTextWords img).length) (h1024 : widx < 1024) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * widx + 2)) =
      ((bioImageTextWords img)[widx]).extractLsb' 16 16 := by
  unfold bioFetchHalf bioReadHalf
  have hadd2 : BitVec.ofNat 32 (4 * widx) + 2#32 = BitVec.ofNat 32 (4 * widx + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hb2 : (BitVec.ofNat 32 (4 * widx + 2)).getLsbD 1 = true := by
    rw [← hadd2, ofNat_4mul_eq_shl widx h1024]
    exact shl2_plus2_bit1 _
  rw [bioReadWord32_of_imemLoaded_plus2 hld hw h1024, hb2]
  rfl

/-- Read a 32-bit instruction word at halfword-aligned offset `4 * widx + 2` from `BioImemLoaded`.
-/
theorem bioFetchWord32_of_imemLoaded_2 {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (hld : BioImemLoaded img (sh.imems.get cid)) {widx : Nat}
    (hw1 : widx + 1 < (bioImageTextWords img).length) (h1024 : widx + 1 < 1024) :
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * widx + 2)) =
      ((bioImageTextWords img)[widx + 1]).extractLsb' 0 16 ++
        ((bioImageTextWords img)[widx]).extractLsb' 16 16 := by
  have hadd2 : BitVec.ofNat 32 (4 * widx + 2) + 2#32 = BitVec.ofNat 32 (4 * (widx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  change bioFetchHalf cid sh (BitVec.ofNat 32 (4 * widx + 2) + 2#32) ++
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * widx + 2)) =
      ((bioImageTextWords img)[widx + 1]).extractLsb' 0 16 ++
        ((bioImageTextWords img)[widx]).extractLsb' 16 16
  rw [hadd2, bioFetchHalf_of_imemLoaded_0 hld hw1 h1024,
    bioFetchHalf_of_imemLoaded_2 hld (by omega) (by omega)]

private theorem applyBioIoOps_filter_extMem (sh : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps sh ops).filter = sh.filter ∧ (applyBioIoOps sh ops).extMem = sh.extMem := by
  induction ops generalizing sh with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    have h1 : (applyBioIoOp sh op).filter = sh.filter ∧ (applyBioIoOp sh op).extMem = sh.extMem :=
      by
      cases op <;> exact ⟨rfl, rfl⟩
    obtain ⟨hf, he⟩ := ih (applyBioIoOp sh op)
    exact ⟨hf.trans h1.1, he.trans h1.2⟩

/-- Preserve `bioCodeMatchesImage` across any `CoreIoExec` leaving IMEM unchanged. -/
theorem bioCodeMatchesImage_of_coreIoExec_imemEq {cid : CoreId} {img : ByteArray}
    {base : BitVec 32} {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hcode : bioCodeMatchesImage cid sh₀ img base)
    (hIo : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ ops pcs)
    (him : sh₁.imems.get cid = sh₀.imems.get cid) :
    bioCodeMatchesImage cid sh₁ img base := by
  have hfe := applyBioIoOps_filter_extMem sh₀ ops
  have hflt : sh₁.filter = sh₀.filter := hIo.comm_eq.2.2.2.2.1.trans hfe.1
  have hext : sh₁.extMem = sh₀.extMem := hIo.comm_eq.2.2.2.1.trans hfe.2
  refine ⟨hcode.1, fun off hoff => hflt ▸ hcode.2.1 off hoff, fun off hoff => ?_⟩
  have hbyte : bioReadByte cid sh₁ (base + BitVec.ofNat 32 off) =
      bioReadByte cid sh₀ (base + BitVec.ofNat 32 off) := by
    unfold bioReadByte bioReadWord32
    rw [hflt, him, hext]
  rw [hbyte]
  exact hcode.2.2 off hoff

/-- Build a register-only (`dmem = ∅`) `BioKrakenRelScratch` from any non-trapped core state. -/
theorem mkRelEmpty {cid : CoreId} {img : ByteArray} {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (heven : c.pc.getLsbD 0 = false)
    (hcode : bioCodeMatchesImage cid sh img 0#32) :
    BioKrakenRelScratch cid img 0#32 c sh
      ⟨⟨c.toScratchRegFile, ∅, {}⟩, Int64.ofBitVec (c.pc.zeroExtend 64)⟩ :=
  ⟨⟨hnt, hnp, heven, rfl, fun _ hr => c.toScratchRegFile_get_lt16 hr,
    fun _ _ ha => by simp at ha, fun _ ha => by simp at ha, hcode,
    fun _ ha => by simp at ha⟩,
    c.toScratchRegFile_get_x26, c.toScratchRegFile_get_x27⟩

/-- Build an `n`-word local-SRAM `BioKrakenRelScratch` at 4-byte-aligned `addr ≥ img.size`,
directly reusing `SeqCore.bioMemAgrees_of_readBioWords` & `bioLocalSramDom_words`. -/
theorem mkRelWords {cid : CoreId} {img : ByteArray} {c : BioCoreState}
    {sh : BioSharedState} {addr : BitVec 32} {n : Nat}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (heven : c.pc.getLsbD 0 = false)
    (hcode : bioCodeMatchesImage cid sh img 0#32)
    (hal : addr.toNat % 4 = 0) (hfit : addr.toNat + 4 * n ≤ 0x1000)
    (hdisj : img.size ≤ addr.toNat) :
    let dm : Mem 32 := (words32ToBytes (readBioWords cid sh addr n)).At addr
    BioKrakenRelScratch cid img 0#32 c sh
      ⟨⟨c.toScratchRegFile, dm, {}⟩, Int64.ofBitVec (c.pc.zeroExtend 64)⟩ ∧
    BioLocalSramDom dm := by
  dsimp only
  have hloc : BioLocalSramDom ((words32ToBytes (readBioWords cid sh addr n)).At addr) :=
    bioLocalSramDom_words _ addr (by rw [readBioWords_length]; exact hfit)
  refine ⟨⟨⟨hnt, hnp, heven, rfl, fun _ hr => c.toScratchRegFile_get_lt16 hr,
    bioMemAgrees_of_readBioWords cid sh addr n hal hfit,
    bioLocalSramDom_implies_noAliasDom hloc, hcode, fun a ha => ?_⟩,
    c.toScratchRegFile_get_x26, c.toScratchRegFile_get_x27⟩, hloc⟩
  rw [_root_.mem_At_iff, words32ToBytes_length, readBioWords_length] at ha
  rcases ha with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, BitVec.toNat_add]
  omega

/-- Extract `c.pc = v` from `BioKrakenRelScratch` and `ks.pc = Int64.ofBitVec (v.zeroExtend 64)`. -/
theorem pc_of_rel_eq {cid : CoreId} {img : ByteArray} {c : BioCoreState}
    {sh : BioSharedState} {ks : MachineState 32} {v : BitVec 32}
    (hrel : BioKrakenRelScratch cid img 0#32 c sh ks)
    (hpc : ks.pc = Int64.ofBitVec (v.zeroExtend 64)) : c.pc = v := by
  have h := hrel.pcEq
  rw [hpc] at h
  have htn := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
  simpa using htn.symm

/-! ### Generic Sub-Image Leak Restriction (`eventually_byteStepCT_restrict_of_leak`) -/

private theorem byteStepCT_leak_append {prof : CtProfile} {img : ByteArray} {base : BitVec 32}
    {s : MachineStateCT 32} {mid_p : MachineStateCT 32 → Prop}
    (h : byteStepCT Config.rv32imc prof img base s mid_p) :
    byteStepCT Config.rv32imc prof img base s
      (fun s' => mid_p s' ∧ s'.leak = s.leak ++ byteStepDelta Config.rv32imc prof img base s.ms) :=
  effects_all_mono (fun _ hm => ⟨hm, rfl⟩) _ h

private theorem byteStepCT_leak_prefix {prof : CtProfile} {img : ByteArray}
    {base : BitVec 32} {Q : MachineStateCT 32 → Prop} {st : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc prof img base) Q st) :
    ∃ st', Q st' ∧ ∃ suf, st'.leak = st.leak ++ suf := by
  induction hev with
  | done s hq => exact ⟨s, hq, [], by simp⟩
  | step s mid_p hstep _ ih =>
    by_cases hin : pcInImage base img.size s.ms.pc
    · obtain ⟨ms', _, hmid⟩ := byteStepRel_exists hstep
      obtain ⟨st', hq', suf, hsuf⟩ := ih ⟨ms', s.leak ++ byteStepDelta Config.rv32imc prof img
        base s.ms⟩ hmid
      exact ⟨st', hq', byteStepDelta Config.rv32imc prof img base s.ms ++ suf,
        by rw [hsuf, List.append_assoc]⟩
    · have hΔ : byteStepDelta Config.rv32imc prof img base s.ms = [] := by
        unfold byteStepDelta fetchDecode
        simp [hin]
      have hmid : mid_p s := by
        unfold byteStepCT byteStep1 stepB at hstep
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔ, List.append_nil] at hstep
        exact hstep
      exact ih s hmid

private theorem stepB_and_fetchDecode_restrict
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ms : MachineState 32} {sz : Nat} {ins : Instr}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hlo : subrBase.toNat ≤ ms.pc.toUInt64.toNat)
    (hhi : ms.pc.toUInt64.toNat + sz ≤ subrBase.toNat + subr.size)
    (hfdImg : fetchDecode Config.rv32imc img baseAddr ms.pc = some (sz, ins)) :
    stepB Config.rv32imc subr subrBase ms .done = stepB Config.rv32imc img baseAddr ms .done ∧
    fetchDecode Config.rv32imc subr subrBase ms.pc =
      fetchDecode Config.rv32imc img baseAddr ms.pc := by
  have hfitSub : subrBase.toNat + subr.size ≤ 2 ^ 32 := by
    have := hsub.1
    have := hsub.2.2.1
    omega
  have hInv : pcInImage baseAddr img.size ms.pc ∧ ms.pc.toUInt64.toNat % 2 = 0 ∧
      (sz = 2 ∨ sz = 4) := by
    unfold fetchDecode at hfdImg
    by_cases h1 : pcInImage baseAddr img.size ms.pc
    · simp only [h1, ↓reduceIte] at hfdImg
      by_cases h2 : ms.pc.toUInt64.toNat % 2 = 0
      · simp only [h2, ↓reduceIte, Config.rv32imc, Config.ialign, Config.hasExt32] at hfdImg
        by_cases h3 : ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size
        · simp only [h3, ↓reduceIte] at hfdImg
          by_cases h4 : ((readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)).extractLsb' 0 2 ==
              3#2) = true
          · simp only [h4, ↓reduceIte] at hfdImg
            by_cases h5 : ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
            · simp only [h5, ↓reduceIte] at hfdImg
              cases hdec : decode32 .RV32 (readU32LE img (ms.pc.toUInt64.toNat - baseAddr.toNat))
                <;>
                rw [hdec] at hfdImg <;> cases hfdImg
              exact ⟨h1, h2, Or.inr rfl⟩
            · simp only [h5, ↓reduceIte] at hfdImg
              cases hfdImg
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hfdImg
            cases hdec : decode16 .RV32 (readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)) <;>
              rw [hdec] at hfdImg <;> cases hfdImg
            exact ⟨h1, h2, Or.inl rfl⟩
        · simp only [h3, ↓reduceIte] at hfdImg
          cases hfdImg
      · simp only [h2, ↓reduceIte, Config.ialign] at hfdImg
        cases hfdImg
    · simp only [h1, ↓reduceIte] at hfdImg
      cases hfdImg
  obtain ⟨hinImg, heven, hsz24⟩ := hInv
  have hinSub : pcInImage subrBase subr.size ms.pc := ⟨hfitSub, hlo, by omega⟩
  have hoffEq : ms.pc.toUInt64.toNat - baseAddr.toNat =
      (subrBase.toNat - baseAddr.toNat) + (ms.pc.toUInt64.toNat - subrBase.toNat) := by
    have := hsub.2.1
    omega
  have h2Sub : ms.pc.toUInt64.toNat - subrBase.toNat + 2 ≤ subr.size := by omega
  have h2Img : ms.pc.toUInt64.toNat - baseAddr.toNat + 2 ≤ img.size := by
    have := hsub.2.1
    have := hsub.2.2.1
    omega
  have h16Eq : readU16LE img (ms.pc.toUInt64.toNat - baseAddr.toNat) =
      readU16LE subr (ms.pc.toUInt64.toNat - subrBase.toNat) :=
    hoffEq ▸ hsub.readU16LE_eq h2Sub
  unfold fetchDecode at hfdImg ⊢
  unfold stepB
  simp only [hinSub, hinImg, heven, h2Sub, h2Img, h16Eq, ↓reduceIte, Config.rv32imc,
    Config.ialign, Config.hasExt32] at hfdImg ⊢
  by_cases h32 : ((readU16LE subr (ms.pc.toUInt64.toNat - subrBase.toNat)).extractLsb' 0 2 ==
      3#2) = true
  · simp only [h32, ↓reduceIte] at hfdImg ⊢
    have hsz4 : sz = 4 := by
      by_cases h5 : ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size
      · simp only [h5, ↓reduceIte] at hfdImg
        cases hdec : decode32 .RV32 (readU32LE img (ms.pc.toUInt64.toNat - baseAddr.toNat)) <;>
          rw [hdec] at hfdImg <;> cases hfdImg
        rfl
      · simp only [h5, ↓reduceIte] at hfdImg
        cases hfdImg
    have h4Sub : ms.pc.toUInt64.toNat - subrBase.toNat + 4 ≤ subr.size := by omega
    have h4Img : ms.pc.toUInt64.toNat - baseAddr.toNat + 4 ≤ img.size := by
      have := hsub.2.1
      have := hsub.2.2.1
      omega
    have h32Eq : readU32LE img (ms.pc.toUInt64.toNat - baseAddr.toNat) =
        readU32LE subr (ms.pc.toUInt64.toNat - subrBase.toNat) :=
      hoffEq ▸ hsub.readU32LE_eq h4Sub
    simp only [h4Sub, h4Img, h32Eq, ↓reduceIte] at hfdImg ⊢
    cases hdec : decode32 .RV32 (readU32LE subr (ms.pc.toUInt64.toNat - subrBase.toNat))
    · rw [hdec] at hfdImg
      cases hfdImg
    · exact ⟨rfl, trivial⟩
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hfdImg ⊢
    cases hdec : decode16 .RV32 (readU16LE subr (ms.pc.toUInt64.toNat - subrBase.toNat))
    · rw [hdec] at hfdImg
      cases hfdImg
    · exact ⟨rfl, trivial⟩

/-- **Generic Sub-Image Leak Restriction (`eventually_byteStepCT_restrict_of_leak`):**
Restricts any `Eventually (byteStepCT .rv32imc prof img baseAddr)` whose leak suffix `L` has
every `.fetch pc sz` inside `[subrBase, subrBase + subr.size)` directly onto `subr`! -/
theorem eventually_byteStepCT_restrict_of_leak {prof : CtProfile}
    {img subr : ByteArray} {baseAddr subrBase : BitVec 32}
    {ks₀ : MachineState 32} {k₀ L : LeakTrace 32} {P : MachineState 32 → Prop}
    (hsub : SubImageAt img subr baseAddr subrBase)
    (hAllIn : ∀ e ∈ L, match e with
      | .fetch pc sz => subrBase.toNat ≤ pc.toNat ∧ pc.toNat + sz ≤ subrBase.toNat + subr.size
      | _ => True)
    (hev : Eventually (byteStepCT Config.rv32imc prof img baseAddr)
      (fun st => P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩) :
    Eventually (byteStepCT Config.rv32imc prof subr subrBase)
      (fun st => P st.ms ∧ st.leak = k₀ ++ L) ⟨ks₀, k₀⟩ := by
  have hGen : ∀ (st : MachineStateCT 32),
      Eventually (byteStepCT Config.rv32imc prof img baseAddr)
        (fun s => P s.ms ∧ s.leak = k₀ ++ L) st →
      (∃ rem, k₀ ++ L = st.leak ++ rem ∧
        ∀ e ∈ rem, match e with
          | .fetch pc sz => subrBase.toNat ≤ pc.toNat ∧ pc.toNat + sz ≤ subrBase.toNat + subr.size
          | _ => True) →
      Eventually (byteStepCT Config.rv32imc prof subr subrBase)
        (fun s => P s.ms ∧ s.leak = k₀ ++ L) st := by
    intro st hev0
    induction hev0 with
    | done s hq => exact fun _ => .done s hq
    | step s mid_p hstep hrest ih =>
      rintro ⟨rem, hRemEq, hRemIn⟩
      by_cases hin : pcInImage baseAddr img.size s.ms.pc
      · obtain ⟨ms', hr, hmid⟩ := byteStepRel_exists hstep
        obtain ⟨sz, ins, hfd, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
        obtain ⟨sz', tail, _, hΔ, _⟩ := byteStepDelta_shape_of_inImage (prof := prof) hin hr
        have hszEq : sz' = sz := by
          unfold byteStepDelta at hΔ
          rw [hfd] at hΔ
          cases hΔ
          rfl
        subst hszEq
        obtain ⟨stEnd, ⟨_, hEndLk⟩, suf, hSuf⟩ := byteStepCT_leak_prefix
          (hrest ⟨ms', s.leak ++ byteStepDelta Config.rv32imc prof img baseAddr s.ms⟩ hmid)
        have hRemSplit : rem = byteStepDelta Config.rv32imc prof img baseAddr s.ms ++ suf := by
          have h1 : s.leak ++ rem = s.leak ++ (byteStepDelta Config.rv32imc prof img baseAddr s.ms
              ++ suf) := by
            rw [← hRemEq, ← hEndLk, hSuf, List.append_assoc]
          exact List.append_cancel_left h1
        have hIn := hRemIn (.fetch (s.ms.pc.toBitVec.setWidth 32) sz')
          (by rw [hRemSplit, hΔ]; simp)
        have hpcNat : (s.ms.pc.toBitVec.setWidth 32).toNat = s.ms.pc.toUInt64.toNat := by
          have hlt32 : s.ms.pc.toUInt64.toNat < 2 ^ 32 := by
            have := hin.1
            have := hin.2.2
            omega
          change (s.ms.pc.toBitVec.setWidth 32).toNat = s.ms.pc.toBitVec.toNat
          rw [BitVec.toNat_setWidth]
          exact Nat.mod_eq_of_lt hlt32
        dsimp only at hIn
        rw [hpcNat] at hIn
        obtain ⟨hsb, hfdEq⟩ := stepB_and_fetchDecode_restrict hsub hIn.1 hIn.2 hfd
        have hStepApp := byteStepCT_leak_append hstep
        have hStepSub : byteStepCT Config.rv32imc prof subr subrBase s
            (fun s' => mid_p s' ∧
              s'.leak = s.leak ++ byteStepDelta Config.rv32imc prof img baseAddr s.ms) := by
          unfold byteStepCT byteStepDelta byteStep1 at hStepApp ⊢
          rw [hsb, hfdEq]
          exact hStepApp
        refine .step s _ hStepSub fun s' ⟨hs', hLk'⟩ => ?_
        exact ih s' hs' ⟨suf, by rw [hRemEq, hRemSplit, hLk', List.append_assoc],
          fun e he => hRemIn e (by rw [hRemSplit]; exact List.mem_append_right _ he)⟩
      · have hΔ : byteStepDelta Config.rv32imc prof img baseAddr s.ms = [] := by
          unfold byteStepDelta fetchDecode
          simp [hin]
        have hmid : mid_p s := by
          unfold byteStepCT byteStep1 stepB at hstep
          simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔ, List.append_nil] at hstep
          exact hstep
        exact ih s hmid ⟨rem, hRemEq, hRemIn⟩
  exact hGen ⟨ks₀, k₀⟩ hev ⟨L, rfl, hAllIn⟩

/-! ## 2. Compressed `c.mv` Event Rules (`x27`/`x28`/`x29`/`x30`) -/

private theorem nextPc_of_int64_sl (x : BitVec 32) :
    (Int64.ofBitVec ((x &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, Int64.toBitVec_ofBitVec,
    BitVec.zeroExtend, hi, decide_true, Bool.true_and, show i < 64 by omega, Bool.and_assoc,
    Bool.and_self]

private theorem execBioDatapathOp_cmv_sl (cid : CoreId) (sh : BioSharedState)
    (rf : RegFile 32) (pc32 : BitVec 32) (rd rs : Reg) (sz : Nat) (hrd0 : rd ≠ .x0) :
    execBioDatapathOp cid sh rf pc32 (.ADD rd .x0 rs) sz (some rd) =
      some ((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32, some (rf.get rs), sh) := by
  unfold execBioDatapathOp
  dsimp only [Operation.interp, evalBioEffects, Config.bits, Xlen.bits, MachineData.setReg,
    RegFile.get_x0, Option.map, isFenceOp]
  rw [RegFile.get_set_same _ hrd0, nextPc_of_int64_sl, BitVec.zero_add]
  rfl

private theorem popMaskedFifos_zero_sl (sh : BioSharedState) : popMaskedFifos sh 0#4 = sh := by
  cases sh
  rfl

private theorem archFifoRdMask_cmv_lt16_sl (rd : Reg) {rs : Reg} (hrs : rs.toNat < 16) :
    archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
  cases rs <;> first | exact absurd hrs (by decide) | rfl

private theorem checkArchReadBlock_cmv_lt16_sl (c : BioCoreState) (sh : BioSharedState)
    (rd : Reg) {rs : Reg} (hrs : rs.toNat < 16) :
    checkArchReadBlock c sh (.ADD rd .x0 rs) = none := by
  unfold checkArchReadBlock
  rw [archFifoRdMask_cmv_lt16_sl rd hrs]
  cases rs <;> first | exact absurd hrs (by decide) | rfl

private theorem archEvalRegs_cmv_lt16_sl (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (e : BioCoreEnv) (rd : Reg) {rs : Reg} (hrs : rs.toNat < 16) :
    (archEvalRegs cid c sh e (.ADD rd .x0 rs)).get rs = c.regs.get rs := by
  unfold archEvalRegs
  dsimp only [opSrcRegs]
  rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_right (by omega)]
  exact BioRegs.toRegFile_get_lt16 c.regs hrs

/-- 1-step BIO IO rule for compressed **`c.mv x27, rs`** (`eventMask := rs`). -/
theorem coreIoExec_cmv_setEvMask {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x27 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk] { c with pc := nextPc, eventMask := c.regs.get rs } sh [] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  eventMask := c.regs.get rs }, { sh with gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    dsimp only
    rw [checkArchReadBlock_cmv_lt16_sl c shg _ hrs, archFifoRdMask_cmv_lt16_sl _ hrs,
      popMaskedFifos_zero_sl, show opArchRd (.ADD .x27 .x0 rs) = some .x27 from rfl,
      execBioDatapathOp_cmv_sl _ _ _ _ _ _ _ (by decide)]
    dsimp only [Option.map]
    rw [archEvalRegs_cmv_lt16_sl cid c shg e .x27 hrs]
    rfl
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv x28, rs`** (`evSet`). -/
theorem coreIoExec_cmv_evSet {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x28 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits ||| m24 } [.evSet m24] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits ||| (c.regs.get rs).extractLsb' 0 24,
                   gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    dsimp only
    rw [checkArchReadBlock_cmv_lt16_sl c shg _ hrs, archFifoRdMask_cmv_lt16_sl _ hrs,
      popMaskedFifos_zero_sl, show opArchRd (.ADD .x28 .x0 rs) = some .x28 from rfl,
      execBioDatapathOp_cmv_sl _ _ _ _ _ _ _ (by decide)]
    dsimp only [Option.map]
    rw [archEvalRegs_cmv_lt16_sl cid c shg e .x28 hrs]
    rfl
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv x29, rs`** (`evClr`). -/
theorem coreIoExec_cmv_evClr {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rs : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD .x29 .x0 rs) (hrs : rs.toNat < 16) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let m24 := (c.regs.get rs).extractLsb' 0 24
    CoreIoExec cid c sh [clk] { c with pc := nextPc }
      { sh with eventBits := sh.eventBits &&& ~~~m24 } [.evClr m24] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 },
         { sh with eventBits := sh.eventBits &&& ~~~((c.regs.get rs).extractLsb' 0 24),
                   gpio := g }, .stepped) := by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    unfold stepCoreCleanOp
    dsimp only
    rw [checkArchReadBlock_cmv_lt16_sl c shg _ hrs, archFifoRdMask_cmv_lt16_sl _ hrs,
      popMaskedFifos_zero_sl, show opArchRd (.ADD .x29 .x0 rs) = some .x29 from rfl,
      execBioDatapathOp_cmv_sl _ _ _ _ _ _ _ (by decide)]
    dsimp only [Option.map]
    rw [archEvalRegs_cmv_lt16_sl cid c shg e .x29 hrs]
    rfl
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- 1-step BIO IO rule for compressed **`c.mv rd, x30`** (`evWait`). -/
theorem coreIoExec_cmv_evWait {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADD rd .x0 .x30) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set rd sh.aggregatedEvents } sh
      [.evWait c.eventMask sh.aggregatedEvents] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set rd sh.aggregatedEvents }, { sh with gpio := g }, .stepped) :=
                    by
    intro g e
    let shg := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c shg e hnt hnp hdec hwf, hop]
    have hagg : shg.aggregatedEvents = sh.aggregatedEvents := rfl
    have hrb : checkArchReadBlock c shg (.ADD rd .x0 .x30) = none := by
      unfold checkArchReadBlock
      have hm : archFifoRdMask (.ADD rd .x0 .x30) = 0#4 := rfl
      have hev : archEventRd (.ADD rd .x0 .x30) = true := rfl
      rw [hm, hev, hagg]
      simp only [firstEmptyFifo]
      rcases hready with hz | hnz
      · simp [hz]
      · simp [hnz]
    have hopRd : opArchRd (.ADD rd .x0 .x30) = some rd := by
      dsimp only [opArchRd, bioDestReg]
      cases rd <;> first | exact absurd rfl hrd0 | rfl
    have hcw : checkWriteBlock shg e rd = none := by
      cases rd <;> first | exact absurd hrd16 (by decide) | rfl
    have haw : applyDeviceWrite c shg rd sh.aggregatedEvents =
        ({ c with regs := c.regs.set rd sh.aggregatedEvents }, shg) := by
      cases rd <;> first | exact absurd hrd16 (by decide) | exact absurd rfl hrd0 | rfl
    have hget : (archEvalRegs cid c shg e (.ADD rd .x0 .x30)).get .x30 = sh.aggregatedEvents := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬ (Reg.x0).toNat ≥ 16), ite_eq_left (by decide),
        RegFile.get_set_same _ (by decide)]
      exact hagg
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl, popMaskedFifos_zero_sl,
      hopRd, execBioDatapathOp_cmv_sl _ _ _ _ _ _ _ hrd0]
    dsimp only [Option.map]
    rw [hget, hcw]
    dsimp only
    rw [haw]
  exact CoreIoExec.single (by rw [hstep sh.gpio]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [hstep sh.gpio]; intro h; cases h) (by rw [hstep sh.gpio]; intro h; cases h))
    (fun env g => by rw [hstep g env, hstep sh.gpio env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 3. Family A: `w6_dz_1bio_c{0..3}` Machine-Code Boot/Halt Lift -/

/-- Pure 12-byte `_start` prologue (`0x0000..0x000c`) identical across all 4 `w6_dz_1bio_c{0..3}`.
-/
def w6DzStartSubr : ByteArray :=
  ByteArray.mk #[0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0x80, 0x13, 0x01, 0x01, 0xb6]

/-- Pure 16-byte command-decode & halt-branch (`0x0010..0x0020`) identical across all 4
`w6_dz_1bio_c{0..3}`. -/
def w6DzHaltDecSubr : ByteArray :=
  ByteArray.mk #[0x13, 0xf4, 0xf4, 0x0f, 0x93, 0xd4, 0x84, 0x00,
                 0x13, 0x07, 0xf0, 0x0f, 0x63, 0x08, 0xe4, 0x00]

/-- Exact 9-step secret-independent PC trace for `w6_dz_1bio_c{0..3}` boot → pop halt → trap. -/
def w6DzBootHaltPcs : List (BitVec 32) :=
  [ 0x0000#32, 0x0004#32, 0x0008#32, 0x000c#32, 0x0010#32, 0x0014#32, 0x0018#32, 0x001c#32,
    0x002c#32 ]

private theorem w6Dz_subimages_all (c : Fin 4) :
    SubImageAt (bioImageTextBytes (w6Dz1BioImg c)) w6DzStartSubr 0#32 0x0000#32 ∧
    SubImageAt (bioImageTextBytes (w6Dz1BioImg c)) w6DzHaltDecSubr 0#32 0x0010#32 := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact ⟨subImageAt_of_checkBio (by decide +kernel), subImageAt_of_checkBio (by decide +kernel)⟩

private theorem w6DzStartSubr_pure : BioImagePureRv32eScratch w6DzStartSubr 0x0000#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private theorem w6DzHaltDecSubr_pure : BioImagePureRv32eScratch w6DzHaltDecSubr 0x0010#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

private def w6DzDecBlock : List (Nat × Instr) :=
  [ (4, ⟨.ANDI .s0 .s1 (.int64 255)⟩)
  , (4, ⟨.SRLI .s1 .s1 8⟩)
  , (4, ⟨.ADDI .a4 .x0 (.int64 255)⟩) ]

/-- O(k)-depth lookup of word `k` in `bioImageTextWords img` without traversing the full list. -/
theorem bioImageTextWord_of_getElem? {img : BioCryptoImage} {k : Nat} {v : BitVec 32}
    (h : (bioImageTextWords img)[k]? = some v) :
    ∃ hk : k < (bioImageTextWords img).length, (bioImageTextWords img)[k] = v :=
  List.getElem?_eq_some_iff.mp h

private theorem w6Dz_word3 (c : Fin 4) :
    ∃ h : 3 < (bioImageTextWords (w6Dz1BioImg c)).length,
      (bioImageTextWords (w6Dz1BioImg c))[3] =
        0x00080493#32 + (BitVec.ofNat 32 c.val <<< 15) := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact bioImageTextWord_of_getElem? (by decide +kernel)

private theorem w6Dz_word11 (c : Fin 4) :
    ∃ h : 11 < (bioImageTextWords (w6Dz1BioImg c)).length,
      (bioImageTextWords (w6Dz1BioImg c))[11] = 0#32 := by
  rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
    exact bioImageTextWord_of_getElem? (by decide +kernel)

private theorem w6DzStart_ev (rf : RegFile 32) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6DzStartSubr 0#32)
      (fun st => st.ms.pc = 0x0c ∧ st.ms.data.regs = rf.set .sp 0x0360#32 ∧
        st.leak = [] ++ [.fetch 0x0#32 4, .fetch 0x4#32 4, .fetch 0x8#32 4])
      ⟨⟨⟨rf, ∅, {}⟩, 0⟩, []⟩ := by
  have h1 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) = 0x1000#32 := by
    decide
  have h2 : (0x1000#32 : BitVec 32) + BitVec.setWidth 32 (-2048 : Int64).toBitVec = 0x0800#32 := by
    decide
  have h3 : (0x0800#32 : BitVec 32) + BitVec.setWidth 32 (-1184 : Int64).toBitVec = 0x0360#32 := by
    decide
  rcases rf with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
  kstep_bct ⟨.LUI .sp (.int64 1)⟩
  rw [h1]
  change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x0#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .sp .sp (.int64 (-2048))⟩
  rw [h2]
  change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x0#32 4, .fetch 0x4#32 4]⟩ : MachineStateCT 32)
  kstep_bct ⟨.ADDI .sp .sp (.int64 (-1184))⟩
  rw [h3]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

private theorem w6DzHaltDec_ev (rf : RegFile 32) (arg : BitVec 24)
    (hs1 : rf.get .s1 = encodeDz1BioCmd (.halt arg)) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6DzHaltDecSubr 0x10#32)
      (fun st => st.ms.pc = 0x2c ∧ st.ms.data.regs.get .sp = rf.get .sp ∧
        st.leak = [] ++ [.fetch 0x10#32 4, .fetch 0x14#32 4, .fetch 0x18#32 4,
          .fetch 0x1c#32 4, .branch true])
      ⟨⟨⟨rf, ∅, {}⟩, 0x10⟩, []⟩ := by
  have hCmdLo : (encodeDz1BioCmd (.halt arg)) &&& 255#32 = 255#32 := by
    unfold encodeDz1BioCmd
    wnf_omega
  have hBlk : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x w6DzHaltDecSubr 0x10#32)
      (· = ⟨⟨{ regs := ((rf.set .s0 255#32).set .s1
          ((encodeDz1BioCmd (.halt arg)) >>> 8)).set .a4 255#32, dmem := ∅, csrs := {} },
        0x1c⟩, [.fetch 0x10#32 4, .fetch 0x14#32 4, .fetch 0x18#32 4]⟩)
      ⟨⟨⟨rf, ∅, {}⟩, 0x10⟩, []⟩ := by
    refine straightLineBlock_sound (block := w6DzDecBlock) (by dsimp only; decide) ?_
    dsimp only [w6DzDecBlock, execStraightLineCT, execDecodedCT, execDecoded, Instr.interp,
      Directive.interp, Operation.interp, MachineData.setReg, RegFile.get, RegFile.set,
      ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, CtProfile.bao1x,
      Config.rv32imc, Config.bits, Xlen.bits, Kraken.Effects.All]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have hX9 : rf.X9 = encodeDz1BioCmd (.halt arg) := hs1
    rw [hX9, show BitVec.setWidth 32 (Int64.toBitVec 255) = 255#32 by decide, hCmdLo]
    cases rf
    rfl
  refine eventually_bind hBlk ?_
  rintro _ rfl
  refine byteStepCT_fetch_step (sz := 4) (ins := ⟨.BEQ .s0 .a4 (.int64 16)⟩) (by decide) ?_
  unfold execDecodedCT execDecoded
  dsimp only [Instr.interp, Directive.interp, Operation.interp, RegFile.get, RegFile.set,
    Operation.leakEvents, Operation.ctClass, Operation.isTaken, Config.rv32imc, Config.bits,
    Config.ialign, Xlen.bits, Kraken.Effects.All]
  simp only [beq_self_eq_true, ↓reduceIte,
    show BitVec.setWidth 32 (Int64.toBitVec 28) = 0x1c#32 by decide]
  exact .done _ ⟨by dsimp only; decide, rfl, rfl⟩

/-- **Parameterized `w6_dz_1bio_c{0..3}` Boot + Halt-Command Dispatch (`CoreIoExec`):**
For ANY core `c : Fin 4` and ANY halt argument `arg : BitVec 24`, executing the exact linked
bytes of `w6_dz_1bio_c{0..3}` from `CoreResetReady` with `encodeDz1BioCmd (.halt arg)` on private
FIFO `c` runs 9 steps along `w6DzBootHaltPcs`, emits strictly `Batch4LaneOp c` ops
`[.fifoPop c (encodeDz1BioCmd (.halt arg)), .halt]`, sets `sp = 0x0360`, and traps cleanly at
`pc = 0x002c`. -/
theorem w6_dz_1bio_boot_halt_coreIoExec (c : Fin 4) (arg : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (rest : List (BitVec 32))
    (clks : List (BitVec 30)) (hclks : clks.length = 9)
    (hReady : CoreResetReady c₀)
    (hIm : BioImemLoaded (w6Dz1BioImg c) (sh₀.imems.get c))
    (hFifo : (sh₀.fifos.get c).entries = encodeDz1BioCmd (.halt arg) :: rest) :
    ∃ c₁ sh₁,
      CoreIoExec c c₀ sh₀ clks c₁ sh₁ [.fifoPop c (encodeDz1BioCmd (.halt arg)), .halt]
        w6DzBootHaltPcs ∧
      c₁.trapped = true ∧ c₁.pc = 0x002c#32 ∧ c₁.regs.get .sp = 0x0360#32 ∧
      (sh₁.fifos.get c).entries = rest ∧
      BioImemLoaded (w6Dz1BioImg c) (sh₁.imems.get c) := by
  rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | ⟨k6, _ | ⟨k7,
    _ | ⟨k8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hclks
  have hcode0 := mldsa1Bio_codeMatches_of_imemLoaded c sh₀ (.dz c) hIm
  have hsub := w6Dz_subimages_all c
  have hrel0 := mkRelEmpty hReady.2.1 hReady.2.2.1 (by rw [hReady.1]; decide) hcode0
  rw [hReady.1, show Int64.ofBitVec ((0#32 : BitVec 32).zeroExtend 64) = 0 by decide] at hrel0
  obtain ⟨cA, shA, ksA, hIoA, hrelA, hpcA, hregA, _, hoffA⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs = c₀.toScratchRegFile.set .sp 0x0360#32)
      hsub.1 w6DzStartSubr_pure hrel0 (fun _ ha => by simp at ha)
      (w6DzStart_ev c₀.toScratchRegFile)
  have hcApc : cA.pc = 0x0c#32 := pc_of_rel_eq hrelA hpcA
  have hImA : BioImemLoaded (w6Dz1BioImg c) (shA.imems.get c) := fun i hi =>
    (hoffA.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hIm i hi)
  obtain ⟨hw3, hval3⟩ := w6Dz_word3 c
  obtain ⟨dPop, hPopDec, hPopWf, hPopOp, hPopSz⟩ :
      ∃ d, bioDecode (bioFetchHalf c shA (cA.pc &&& ~~~1#32))
        (bioFetchWord32 c shA (cA.pc &&& ~~~1#32)) = some d ∧
        bioWellFormedInstr d = true ∧ d.instr.op = .ADDI .s1 (fifoReg c) (.int64 0) ∧
        d.size = 4 := by
    rw [hcApc, show (0x0c#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 3) by decide,
      bioFetchHalf_of_imemLoaded_0 hImA hw3 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImA hw3 (by decide), hval3]
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
      exact ⟨_, rfl, by decide, rfl, rfl⟩
  have hFA : (shA.fifos.get c).entries = encodeDz1BioCmd (.halt arg) :: rest := by
    simpa [applyBioIoOps] using
      ((congrArg (fun f : Vec4 BioFifo =>
        (f.get c).entries) (hIoA [k0, k1, k2] rfl).comm_eq.1).trans
        hFifo)
  have hIoPop := coreIoExec_fifoPop (cid := c) (c := cA) (sh := shA) (fid := c) (rd := .s1) k3
    hrelA.notTrapped hrelA.noPending hPopDec hPopWf hPopOp (by decide) (by decide) hFA
  dsimp only at hIoPop
  let cB : BioCoreState :=
    { cA with pc := ((cA.pc &&& ~~~1#32) + BitVec.ofNat 32 dPop.size) &&& ~~~1#32,
              regs := cA.regs.set .s1 (encodeDz1BioCmd (.halt arg)) }
  have hcBpc : cB.pc = 0x10#32 := by simp [cB, hcApc, hPopSz]
  have hcodeB := bioCodeMatchesImage_of_coreIoExec_imemEq hrelA.codeEq hIoPop rfl
  have hrelB := mkRelEmpty (c := cB) hrelA.notTrapped hrelA.noPending (by rw [hcBpc]; decide) hcodeB
  rw [hcBpc, show Int64.ofBitVec ((0x10#32 : BitVec 32).zeroExtend 64) = 0x10 by decide] at hrelB
  have hs1 : cB.toScratchRegFile.get .s1 = encodeDz1BioCmd (.halt arg) := by
    have h := hrelB.regsEq .s1 (by decide)
    dsimp only at h
    rw [h]
    exact BioRegs.get_set_same (r := .s1) cA.regs (by decide) (by decide) _
  obtain ⟨cC, shC, ksC, hIoC, hrelC, hpcC, hspC, _, hoffC⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs.get .sp = cB.toScratchRegFile.get .sp)
      hsub.2 w6DzHaltDecSubr_pure hrelB (fun _ ha => by simp at ha)
      (w6DzHaltDec_ev cB.toScratchRegFile arg hs1)
  have hcCpc : cC.pc = 0x2c#32 := pc_of_rel_eq hrelC hpcC
  have hImFinal : BioImemLoaded (w6Dz1BioImg c) (shC.imems.get c) := fun i hi =>
    (hoffC.2.1 (BitVec.ofNat 10 i) fun _ _ h => by simp at h).trans (hImA i hi)
  obtain ⟨hw11, hval11⟩ := w6Dz_word11 c
  have hHaltDec : bioDecode (bioFetchHalf c shC (cC.pc &&& ~~~1#32))
      (bioFetchWord32 c shC (cC.pc &&& ~~~1#32)) = none := by
    rw [hcCpc, show (0x2c#32 &&& ~~~1#32) = BitVec.ofNat 32 (4 * 11) by decide,
      bioFetchHalf_of_imemLoaded_0 hImFinal hw11 (by decide),
      bioFetchWord32_of_imemLoaded_0 hImFinal hw11 (by decide), hval11]
    decide
  have hIoHalt := coreIoExec_halt_trap (cid := c) (c := cC) (sh := shC) k8
    hrelC.notTrapped hrelC.noPending hHaltDec
  have hIoAll := (((hIoA [k0, k1, k2] rfl).trans hIoPop).trans
    (hIoC [k4, k5, k6, k7] rfl)).trans hIoHalt
  have hSpFinal : cC.regs.get .sp = 0x0360#32 := by
    have h1 := hrelC.regsEq .sp (by decide)
    have h2 : cB.toScratchRegFile.get .sp = cA.regs.get .sp := by
      have hb := hrelB.regsEq .sp (by decide)
      dsimp only at hb
      rw [hb]
      exact BioRegs.get_set_of_ne (r₁ := .s1) (r₂ := .sp) cA.regs (by decide) _
    have h3 := hrelA.regsEq .sp (by decide)
    rw [← h1, hspC, h2, ← h3, hregA]
    rfl
  have hFifoFinal : (shC.fifos.get c).entries = rest := by
    have h1 := congrArg (fun f : Vec4 BioFifo => (f.get c).entries)
      (hIoC [k4, k5, k6, k7] rfl).comm_eq.1
    rw [h1]
    change ((shA.fifos.set c (shA.fifos.get c).pop.2).get c).entries = rest
    rw [Vec4.get_set_same]
    cases hf : shA.fifos.get c with
    | mk es lr =>
      rw [hf] at hFA
      dsimp only at hFA
      subst hFA
      rfl
  have hPcs : fetchPcsOfLeak [.fetch 0x0#32 4, .fetch 0x4#32 4, .fetch 0x8#32 4] ++
      [cA.pc] ++ fetchPcsOfLeak [.fetch 0x10#32 4, .fetch 0x14#32 4, .fetch 0x18#32 4,
        .fetch 0x1c#32 4, .branch true] ++ [cC.pc] = w6DzBootHaltPcs := by
    simp [fetchPcsOfLeak, w6DzBootHaltPcs, hcApc, hcCpc]
  have hOps : ([] ++ [BioIoOp.fifoPop c (encodeDz1BioCmd (.halt arg))]) ++ [] ++ [.halt] =
      [BioIoOp.fifoPop c (encodeDz1BioCmd (.halt arg)), .halt] := rfl
  rw [hPcs, hOps] at hIoAll
  exact ⟨{ cC with trapped := true }, shC, hIoAll, rfl, hcCpc, hSpFinal, hFifoFinal, hImFinal⟩

/-! ## 4. Family B (`resident_1bio_v6_c{0..3}`): Montgomery Reduction `CoreIoExec` Lift -/

private theorem residentMontRedOneSubr_pure :
    BioImagePureRv32eScratch residentMontRedOneSubr 0x0940#32 :=
  bioImagePureRv32eScratch_of_check (by decide) (by decide)

/-- **Parameterized `resident_1bio_v6_c{0..3}` Montgomery Reduction (`0x0940`, 4 instrs)
Lifted to `CoreIoExec`:**
Directly lifts landed `NttKronecker.resident_montRedOne_ct_correct` onto `CoreIoExec c` for ALL
4 `resident_1bio_v6_c{0..3}` cores via `eventually_byteStepCT_restrict_of_leak` +
`coreIoExec_of_eventually_subimage`! -/
theorem resident_1bio_v6_montRedOne_coreIoExec (c : Fin 4) (hi lo ra : BitVec 32)
    (s : MachineData 32) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (hrel₀ : BioKrakenRelScratch c (bioImageTextBytes (resident1BioV6Img c)) 0#32 c₀ sh₀
      ⟨{ s with regs := ((((s.regs.set .x26 8380417#32).set .x27 58728449#32).set .a4 lo).set
        .a5 hi).set .ra ra }, 0x0940⟩)
    (hloc₀ : BioLocalSramDom s.dmem) :
    ∃ c₁ sh₁ ks₁,
      (∀ clks : List (BitVec 30), clks.length = 4 →
        CoreIoExec c c₀ sh₀ clks c₁ sh₁ []
          [0x0940#32, 0x0944#32, 0x0948#32, 0x094a#32]) ∧
      c₁.pc = ra &&& ~~~1#32 ∧
      c₁.regs.get .a5 = hi - rvMulh (lo * 58728449#32) 8380417#32 ∧
      BioKrakenRelScratch c (bioImageTextBytes (resident1BioV6Img c)) 0#32 c₁ sh₁ ks₁ := by
  have hMem : (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) ∈ residentNttEntries := by
    rcases fin4_cases_mldsa c with rfl | rfl | rfl | rfl <;>
      simp [resident1BioV6Img, residentNttEntries]
  have hev := resident_montRedOne_ct_correct (resident1BioV6Img c, 0x034c, 0x03d4, 0x0940) hMem
    hi lo ra s
  have hsub := (resident_1bio_v6_matches_template c).2.2.2.2.2
  let L : LeakTrace 32 :=
    [ .fetch 0x0940#32 4, .fetch 0x0944#32 4, .fetch 0x0948#32 2, .fetch 0x094a#32 2,
      .jalr (ra &&& ~~~1#32) ]
  have hIn : ∀ e ∈ L, match e with
      | .fetch pc sz => (0x0940#32 : BitVec 32).toNat ≤ pc.toNat ∧
          pc.toNat + sz ≤ (0x0940#32 : BitVec 32).toNat + residentMontRedOneSubr.size
      | _ => True := by
    intro e he
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · trivial
  let ks₀ : MachineState 32 :=
    ⟨{ s with regs := ((((s.regs.set .x26 8380417#32).set .x27 58728449#32).set .a4 lo).set
      .a5 hi).set .ra ra }, 0x0940⟩
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x
      (bioImageTextBytes (resident1BioV6Img c)) 0#32)
      (fun st => (st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.X15 = hi - rvMulh (lo * 58728449#32) 8380417#32) ∧
        st.leak = [] ++ L) ⟨ks₀, []⟩ :=
    eventually_mono hev fun _ ⟨h1, h2, _, h4⟩ => ⟨⟨h1, h2⟩, h4⟩
  have hRes := eventually_byteStepCT_restrict_of_leak (prof := CtProfile.bao1x)
    (P := fun ms => ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
      ms.data.regs.X15 = hi - rvMulh (lo * 58728449#32) 8380417#32)
    hsub hIn hev'
  have hRes' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x residentMontRedOneSubr
    0x0940#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.X15 = hi - rvMulh (lo * 58728449#32) 8380417#32 ∧ st.leak = [] ++ L)
      ⟨ks₀, []⟩ :=
    eventually_mono hRes fun _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩
  obtain ⟨c₁, sh₁, ks₁, hIo, hrel₁, hpc₁, hX15, _, _⟩ :=
    coreIoExec_of_eventually_subimage
      (P := fun ms => ms.data.regs.X15 = hi - rvMulh (lo * 58728449#32) 8380417#32)
      hsub residentMontRedOneSubr_pure hrel₀ hloc₀ hRes'
  exact ⟨c₁, sh₁, ks₁, by simpa [L, fetchPcsOfLeak] using hIo,
    pc_of_rel_eq hrel₁ hpc₁, (hrel₁.regsEq .a5 (by decide)).symm.trans hX15, hrel₁⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio
