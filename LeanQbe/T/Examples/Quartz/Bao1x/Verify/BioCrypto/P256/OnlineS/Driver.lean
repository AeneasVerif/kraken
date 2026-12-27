/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.SubrBarrett
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Full `p256_1core_online_s` BIO Core-0 Driver (`OnlineS.Driver`)

Wires `_start → main → .Lpop_in (FIFO0..3 RX) → start_clk (x31) → onlineS_compute_span_spec
(Kraken CTByteSem CtProfile.bao1x) → end_clk (x31) → .Lpush_s (FIFO2 TX) → cycle push (FIFO3 TX)
→ halt (0x0000)` over pure `BioIsa.stepCore` (`KrakenKit.CoreIoExec`) with full `StepPrecondStream`
certificates for the fabricated `1,202`-FF Quartz `qPicoRv32` lift.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Full `.text` Slice & Static Word-Level Purity / `qPicoRv32` Certificates -/

/-- Word indices of all pure RV32IMC + `{x26, x27}` instructions in `p256_1core_online_s`
(all executable words `0..866` except the 8 BIO FIFO/clock IO words). -/
def isPureOnlineSWordIdx (i : Nat) : Bool :=
  i < 867 && i != 828 && i != 830 && i != 832 && i != 834 &&
  i != 839 && i != 853 && i != 861 && i != 865

/-- The exact 8 word indices containing compressed 16-bit instruction pairs in `.text`. -/
def isCompressedOnlineSWordIdx (i : Nat) : Bool :=
  i == 296 || i == 311 || i == 388 || i == 493 || i == 494 || i == 729 || i == 730 || i == 824

/-- Pure arithmetic check that `pc` is a valid pure RV32IMC + `{x26, x27}` instruction fetch
address inside `p256_1core_online_s` (`0-mis32`, never inside a 32-bit instruction). -/
def IsPureOnlineSPc (pc : BitVec 32) : Prop :=
  isPureOnlineSWordIdx (pc.toNat / 4) = true ∧
  (pc.toNat % 4 = 0 ∨ (pc.toNat % 4 = 2 ∧ isCompressedOnlineSWordIdx (pc.toNat / 4) = true))

instance (pc : BitVec 32) : Decidable (IsPureOnlineSPc pc) := by
  unfold IsPureOnlineSPc; infer_instance

/-- Static per-word `bioRefinableInstr` check. -/
def checkWordRefinable (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo w with
    | some d => bioRefinableInstr d
    | none => false
  else
    let hi := w.extractLsb' 16 16
    (match bioDecode lo (0#16 ++ lo) with
      | some d => bioRefinableInstr d
      | none => false) &&
    (match bioDecode hi (0#16 ++ hi) with
      | some d => bioRefinableInstr d
      | none => false)

/-- Static per-word `NoQuantaRdWord` check via `decodeStage1Eval`. -/
noncomputable def checkNoQuantaWord (m : BitVec 32) : Bool :=
  let dec := decodeStage1Eval m
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

noncomputable def checkWordNoQuanta (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  checkNoQuantaWord w &&
  (if lo.extractLsb' 0 2 == 3#2 then true
   else checkNoQuantaWord (0#16 ++ w.extractLsb' 16 16))

/-- Static per-word branch-target alignment & bounds check (`tgt % 4 = 0 ∧ tgt / 4 < 868`). -/
def checkOpBranchSafe (pc : BitVec 32) (op : Operation) : Bool :=
  match op with
  | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
  | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
    let tgt := (pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    (tgt.toNat % 4 == 0) && (tgt.toNat / 4 < 868)
  | _ => true

def checkWordBranchSafe (i : Nat) (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  let pc := BitVec.ofNat 32 (4 * i)
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo w with
    | some d => checkOpBranchSafe pc d.instr.op
    | none => false
  else
    let hi := w.extractLsb' 16 16
    (match bioDecode lo (0#16 ++ lo) with
      | some d => checkOpBranchSafe pc d.instr.op
      | none => false) &&
    (match bioDecode hi (0#16 ++ hi) with
      | some d => checkOpBranchSafe (pc + 2#32) d.instr.op
      | none => false)

/-- Check that word `i` satisfies purity (when pure), compressed-pair shape (when compressed),
refinability, and branch-target safety. -/
def checkOnlineSWordMeta (i : Nat) (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  let hi := w.extractLsb' 16 16
  (!isPureOnlineSWordIdx i || checkWordPure32 w) &&
  (!isCompressedOnlineSWordIdx i ||
    (!(lo.extractLsb' 0 2 == 3#2) && !(hi.extractLsb' 0 2 == 3#2))) &&
  ((lo.extractLsb' 0 2 == 3#2) || isCompressedOnlineSWordIdx i) &&
  checkWordRefinable w &&
  checkWordBranchSafe i w

theorem onlineS_words_meta_ok :
    (List.zipWith checkOnlineSWordMeta (List.range 867) (onlineSImemWords.take 867)).all id =
      true := by
  decide +kernel

theorem onlineS_words_noQuanta_ok :
    (onlineSImemWords.take 869).all checkWordNoQuanta = true := by
  decide +kernel

theorem onlineS_word867_eq :
    onlineSImemWords[867]'(by rw [onlineSImemWords_length]; omega) = 0#32 := by decide +kernel

private theorem onlineSWord_meta {i : Nat} (hi : i < 867) :
    checkOnlineSWordMeta i
      (onlineSImemWords[i]'(by rw [onlineSImemWords_length]; omega)) = true := by
  have hlen := onlineSImemWords_length
  have hmem : (List.zipWith checkOnlineSWordMeta (List.range 867)
      (onlineSImemWords.take 867))[i]'(by simp [List.length_zipWith, hlen]; omega) ∈
      List.zipWith checkOnlineSWordMeta (List.range 867) (onlineSImemWords.take 867) :=
    List.getElem_mem ..
  simpa [List.getElem_zipWith, List.getElem_range, List.getElem_take] using
    List.all_eq_true.mp onlineS_words_meta_ok _ hmem

private theorem onlineSWord_noQuanta {i : Nat} (hi : i < 869) :
    checkWordNoQuanta (onlineSImemWords[i]'(by rw [onlineSImemWords_length]; omega)) = true := by
  have hlen := onlineSImemWords_length
  have hmem : (onlineSImemWords.take 869)[i]'(by rw [List.length_take, hlen]; omega) ∈
      onlineSImemWords.take 869 := List.getElem_mem ..
  simpa [List.getElem_take] using List.all_eq_true.mp onlineS_words_noQuanta_ok _ hmem

private theorem localWord0_eq_imem (sh : BioSharedState) (idx : Nat) (hidx : idx < 1024) :
    bioReadWord32 0 sh (BitVec.ofNat 32 (4 * idx)) =
      (sh.imems.get 0).readWord (BitVec.ofNat 10 idx) := by
  have htop : ((BitVec.ofNat 32 (4 * idx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  apply congrArg (sh.imems.get 0).readWord
  have h1 : ((BitVec.ofNat 32 (4 * idx)) &&& ~~~3#32).toNat = 4 * idx := by wnf_omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
  omega

private theorem fetchAt_aligned {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems)
    {i : Nat} (hi : i < 876) :
    let w := onlineSImemWords[i]'(by rw [onlineSImemWords_length]; exact hi)
    bioReadWord32 0 sh (BitVec.ofNat 32 (4 * i)) = w ∧
    bioFetchHalf 0 sh (BitVec.ofNat 32 (4 * i)) = w.extractLsb' 0 16 ∧
    bioFetchWord32 0 sh (BitVec.ofNat 32 (4 * i)) = w := by
  have hw : bioReadWord32 0 sh (BitVec.ofNat 32 (4 * i)) =
      onlineSImemWords[i]'(by rw [onlineSImemWords_length]; exact hi) := by
    rw [localWord0_eq_imem sh i (by omega)]
    exact him i (by change i < onlineSImemWords.length; rw [onlineSImemWords_length]; exact hi)
  have hw2 : bioReadWord32 0 sh (BitVec.ofNat 32 (4 * i) + 2#32) =
      onlineSImemWords[i]'(by rw [onlineSImemWords_length]; exact hi) := by
    rw [← hw]
    unfold bioReadWord32 routeAddr
    rw [show (BitVec.ofNat 32 (4 * i) + 2#32) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * i) &&& ~~~3#32 by wnf_omega]
  have hb0 : (BitVec.ofNat 32 (4 * i)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]
    omega
  have hb2 : (BitVec.ofNat 32 (4 * i) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  refine ⟨hw, ?_, ?_⟩
  · unfold bioFetchHalf bioReadHalf; rw [hw, hb0]; rfl
  · unfold bioFetchWord32 bioReadHalf; rw [hw, hw2, hb0, hb2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize onlineSImemWords[i]'(by rw [onlineSImemWords_length]; exact hi) = w
    wnf_bv

/-- Every `.fetch` in `L` is a valid pure instruction PC and every `.store` targets the 304 B
stack `[0x0ed0, 0x1000)`. -/
def LeakSafe (L : LeakTrace 32) : Prop :=
  (∀ pc sz, .fetch pc sz ∈ L → IsPureOnlineSPc pc) ∧
  (∀ addr mw, .store addr mw ∈ L → 0x0ed0 ≤ addr.toNat ∧ addr.toNat < 0x1000)

theorem leakSafe_nil : LeakSafe [] := ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem leakSafe_append {a b : LeakTrace 32} (ha : LeakSafe a) (hb : LeakSafe b) :
    LeakSafe (a ++ b) :=
  ⟨fun pc sz hm => (List.mem_append.mp hm).elim (ha.1 pc sz) (hb.1 pc sz),
   fun addr mw hm => (List.mem_append.mp hm).elim (ha.2 addr mw) (hb.2 addr mw)⟩

private theorem fetchAt_hi16 {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems)
    {i : Nat} (hi : i < 876) :
    let w := onlineSImemWords[i]'(by rw [onlineSImemWords_length]; exact hi)
    bioFetchHalf 0 sh (BitVec.ofNat 32 (4 * i) + 2#32) = w.extractLsb' 16 16 := by
  have hw := (fetchAt_aligned him hi).1
  have hw2 : bioReadWord32 0 sh (BitVec.ofNat 32 (4 * i) + 2#32) =
      onlineSImemWords[i]'(by rw [onlineSImemWords_length]; exact hi) := by
    rw [← hw]
    unfold bioReadWord32 routeAddr
    rw [show (BitVec.ofNat 32 (4 * i) + 2#32) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * i) &&& ~~~3#32 by wnf_omega]
  have hb2 : (BitVec.ofNat 32 (4 * i) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    omega
  unfold bioFetchHalf bioReadHalf
  rw [hw2, hb2]
  rfl

private theorem pc_eq_word_plus {pc : BitVec 32} :
    (pc.toNat % 4 = 0 → pc = BitVec.ofNat 32 (4 * (pc.toNat / 4))) ∧
    (pc.toNat % 4 = 2 → pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32) := by
  have hlt := pc.isLt
  refine ⟨fun h0 => BitVec.eq_of_toNat_eq (by simp; omega),
    fun h2 => BitVec.eq_of_toNat_eq (by simp; omega)⟩

private theorem bioDecode_of_purePc {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems)
    {pc : BitVec 32} (hp : IsPureOnlineSPc pc) :
    ∃ d, bioDecode (bioFetchHalf 0 sh pc) (bioFetchWord32 0 sh pc) = some d ∧
      isPureRv32eScratchBioInstr d = true ∧ bioRefinableInstr d = true ∧
      checkOpBranchSafe pc d.instr.op = true ∧
      pc.toNat + d.size ≤ 4 * 867 ∧
      ((pc + BitVec.ofNat 32 d.size).toNat % 4 = 0 ∨
        ((pc + BitVec.ofNat 32 d.size).toNat % 4 = 2 ∧
          isCompressedOnlineSWordIdx ((pc + BitVec.ofNat 32 d.size).toNat / 4) = true)) := by
  have hi867 : pc.toNat / 4 < 867 := by
    have h1 := hp.1; unfold isPureOnlineSWordIdx at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1.1.1.1.1.1.1.1
  have hm := onlineSWord_meta hi867
  unfold checkOnlineSWordMeta at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
  have hpureW : checkWordPure32
      (onlineSImemWords[pc.toNat / 4]'(by rw [onlineSImemWords_length]; omega)) = true := by
    rcases hm.1.1.1.1 with h | h
    · rw [hp.1] at h; cases h
    · exact h
  have hcompOr32 := hm.1.1.2
  have hrefW := hm.1.2
  have hbrW := hm.2
  let w := onlineSImemWords[pc.toNat / 4]'(by rw [onlineSImemWords_length]; omega)
  have hdecomp := pc_eq_word_plus (pc := pc)
  rcases hp.2 with h0 | ⟨h2, hcomp⟩
  · have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) := hdecomp.1 h0
    have hf := fetchAt_aligned him (by omega : pc.toNat / 4 < 876)
    rw [hpcEq, hf.2.1, hf.2.2]
    unfold checkWordPure32 at hpureW; unfold checkWordRefinable at hrefW
    unfold checkWordBranchSafe at hbrW
    change (if ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true then _ else _) = true at hpureW
    change (if ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true then _ else _) = true at hrefW
    change (if ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true then _ else _) = true at hbrW
    by_cases h32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true
    · simp only [h32, ↓reduceIte] at hpureW hrefW hbrW
      cases hdec : bioDecode (w.extractLsb' 0 16) w with
      | none => rw [hdec] at hpureW; cases hpureW
      | some d =>
        rw [hdec] at hpureW hrefW hbrW
        have hsz4 : d.size = 4 := by
          unfold bioDecode at hdec; rw [ite_eq_left h32] at hdec
          cases hd32 : decode32 .RV32 w with
          | none => rw [hd32] at hdec; cases hdec
          | some ins =>
            rw [hd32] at hdec; dsimp only at hdec
            split at hdec <;> cases hdec; rfl
        refine ⟨d, rfl, hpureW, hrefW, hbrW, ?_, Or.inl ?_⟩
        · rw [hsz4]; simp only [BitVec.toNat_ofNat]; omega
        · rw [hsz4]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [h32, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpureW hrefW hbrW
      have hbdEq : bioDecode (w.extractLsb' 0 16) w =
          bioDecode (w.extractLsb' 0 16) (0#16 ++ w.extractLsb' 0 16) := by
        unfold bioDecode; rw [ite_eq_right h32, ite_eq_right h32]
      rw [hbdEq]
      cases hdec : bioDecode (w.extractLsb' 0 16) (0#16 ++ w.extractLsb' 0 16) with
      | none => rw [hdec] at hpureW; cases hpureW.1
      | some d =>
        rw [hdec] at hpureW hrefW hbrW
        have hsz2 : d.size = 2 := by
          unfold bioDecode at hdec; rw [ite_eq_right h32] at hdec
          cases hd16 : decode16 .RV32 (w.extractLsb' 0 16) with
          | none => rw [hd16] at hdec; cases hdec
          | some ins =>
            rw [hd16] at hdec; dsimp only at hdec
            split at hdec <;> cases hdec; rfl
        have hcompHere : isCompressedOnlineSWordIdx (pc.toNat / 4) = true :=
          hcompOr32.resolve_left h32
        refine ⟨d, rfl, hpureW.1, hrefW.1, hbrW.1, ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [hsz2]; simp only [BitVec.toNat_ofNat]; omega
        · rw [hsz2]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [hsz2]
          have hdiv : ((BitVec.ofNat 32 (4 * (pc.toNat / 4)) + BitVec.ofNat 32 2).toNat / 4) =
              pc.toNat / 4 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hdiv]; exact hcompHere
  · have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32 := hdecomp.2 h2
    have hnot32 : ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = false ∧
        ((w.extractLsb' 16 16).extractLsb' 0 2 == 3#2) = false := by
      rcases hm.1.1.1.2 with h | h
      · rw [hcomp] at h; cases h
      · exact h
    have hfHi := fetchAt_hi16 him (by omega : pc.toNat / 4 < 876)
    rw [hpcEq, hfHi]
    unfold checkWordPure32 at hpureW; unfold checkWordRefinable at hrefW
    unfold checkWordBranchSafe at hbrW
    change (if ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true then _ else _) = true at hpureW
    change (if ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true then _ else _) = true at hrefW
    change (if ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true then _ else _) = true at hbrW
    simp only [hnot32.1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpureW hrefW hbrW
    have hbdEq : bioDecode (w.extractLsb' 16 16)
        (bioFetchWord32 0 sh (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32)) =
        bioDecode (w.extractLsb' 16 16) (0#16 ++ w.extractLsb' 16 16) := by
      unfold bioDecode; simp [hnot32.2]
    rw [hbdEq]
    cases hdec : bioDecode (w.extractLsb' 16 16) (0#16 ++ w.extractLsb' 16 16) with
    | none => rw [hdec] at hpureW; cases hpureW.2
    | some d =>
      rw [hdec] at hpureW hrefW hbrW
      have hsz2 : d.size = 2 := by
        unfold bioDecode at hdec; simp only [hnot32.2, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hd16 : decode16 .RV32 (w.extractLsb' 16 16) with
        | none => rw [hd16] at hdec; cases hdec
        | some ins =>
          rw [hd16] at hdec; dsimp only at hdec
          split at hdec <;> cases hdec; rfl
      refine ⟨d, rfl, hpureW.2, hrefW.2, hbrW.2, ?_, Or.inl ?_⟩
      · rw [hsz2]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hsz2]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem noQuantaRdAt_of_imem {sh : BioSharedState} (him : OnlineSImemLoaded sh.imems)
    {a : BitVec 32} (ha : a.toNat / 4 < 869)
    (hal : a.toNat % 4 = 0 ∨ (a.toNat % 4 = 2 ∧ isCompressedOnlineSWordIdx (a.toNat / 4) = true)) :
    NoQuantaRdAt 0 sh a := by
  have hnq := onlineSWord_noQuanta ha
  unfold checkWordNoQuanta checkNoQuantaWord at hnq
  simp only [Bool.and_eq_true, bne_iff_ne] at hnq
  have hdecomp := pc_eq_word_plus (pc := a)
  rcases hal with h0 | ⟨h2, hcomp⟩
  · have haEq := hdecomp.1 h0
    have hf := fetchAt_aligned him (by omega : a.toNat / 4 < 876)
    have hb1 : a.getLsbD 1 = false := by
      rw [haEq]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    rw [hb1, Bool.false_and, ite_eq_right (by decide), haEq, hf.2.2, picoDecodeAll_eq_direct]
    exact hnq.1
  · have haEq := hdecomp.2 h2
    have hi867 : a.toNat / 4 < 867 := by
      unfold isCompressedOnlineSWordIdx at hcomp
      simp only [Bool.or_eq_true, beq_iff_eq] at hcomp; omega
    have hm := onlineSWord_meta hi867
    unfold checkOnlineSWordMeta at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
    have hnot32 :
        let w := onlineSImemWords[a.toNat / 4]'(by rw [onlineSImemWords_length]; omega)
        ((w.extractLsb' 0 16).extractLsb' 0 2 == 3#2) = false ∧
        ((w.extractLsb' 16 16).extractLsb' 0 2 == 3#2) = false := by
      rcases hm.1.1.1.2 with h | h
      · rw [hcomp] at h; cases h
      · exact h
    have hnq2 := hnq.2
    simp only [hnot32.1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hnq2
    have hfHi := fetchAt_hi16 him (by omega : a.toNat / 4 < 876)
    have hb1 : a.getLsbD 1 = true := by
      rw [haEq]; simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    unfold NoQuantaRdAt picoLatchedWord
    dsimp only
    rw [hb1, Bool.true_and, haEq, hfHi,
      ite_eq_left (by simp [beq_eq_false_iff_ne.mp hnot32.2]), picoDecodeAll_eq_direct]
    exact hnq2

/-! ## 2. `OnlineSExec` Judgment & One-Shot `CtReach` → `OnlineSExec` Lifter -/

/-- Strengthened `CoreIoExec` on BIO Core 0 carrying per-step `OnlineSImemLoaded` preservation
and `StepPrecondStream` (for direct `qPicoRv32` lifting). -/
structure OnlineSExec (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (clks : List (BitVec 30)) (c₁ : BioCoreState) (sh₁ : BioSharedState)
    (ops : List BioIoOp) (pcs : List (BitVec 32)) : Prop where
  io : CoreIoExec 0 c₀ sh₀ clks c₁ sh₁ ops pcs
  imem_at : ∀ k, k ≤ clks.length →
    OnlineSImemLoaded (bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))).2.imems
  pre_at : ∀ k, k < clks.length → ∀ e : BioCoreEnv,
    let (ck, shk) := bioCoreSteps 0 c₀ sh₀ (nonQuantumEnvs (clks.take k))
    StepPrecondStream 0 ck shk e

theorem OnlineSExec.imem_end {c₀ c₁ sh₀ sh₁ clks ops pcs}
    (h : OnlineSExec c₀ sh₀ clks c₁ sh₁ ops pcs) : OnlineSImemLoaded sh₁.imems := by
  have h1 := h.imem_at clks.length (Nat.le_refl _)
  rwa [List.take_length, h.io.run_eq] at h1

theorem OnlineSExec.trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {clks₁ clks₂ : List (BitVec 30)} {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : OnlineSExec c₀ sh₀ clks₁ c₁ sh₁ ops₁ pcs₁)
    (h₂ : OnlineSExec c₁ sh₁ clks₂ c₂ sh₂ ops₂ pcs₂) :
    OnlineSExec c₀ sh₀ (clks₁ ++ clks₂) c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  have hEnvApp : ∀ a b : List (BitVec 30),
      nonQuantumEnvs (a ++ b) = nonQuantumEnvs a ++ nonQuantumEnvs b := fun a b => by
    simp [nonQuantumEnvs]
  refine ⟨h₁.io.trans h₂.io, fun k hk => ?_, fun k hk e => ?_⟩
  · by_cases hle : k ≤ clks₁.length
    · rw [List.take_append_of_le_length hle]; exact h₁.imem_at k hle
    · have hk2 : k - clks₁.length ≤ clks₂.length := by simp at hk; omega
      rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact h₂.imem_at (k - clks₁.length) hk2
  · by_cases hlt : k < clks₁.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact h₁.pre_at k hlt e
    · have hk2 : k - clks₁.length < clks₂.length := by simp at hk; omega
      rw [List.take_append, List.take_of_length_le (by omega), hEnvApp, bioCoreSteps_append,
        h₁.io.run_eq]
      exact h₂.pre_at (k - clks₁.length) hk2 e

theorem OnlineSExec.single {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clk : BitVec 30} {ops : List BioIoOp}
    (hio : CoreIoExec 0 c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc])
    (him0 : OnlineSImemLoaded sh₀.imems) (him1 : OnlineSImemLoaded sh₁.imems)
    (hpre : ∀ e : BioCoreEnv, StepPrecondStream 0 c₀ sh₀ e) :
    OnlineSExec c₀ sh₀ [clk] c₁ sh₁ ops [c₀.pc] :=
  ⟨hio, fun k hk => by
    cases k with
    | zero => exact him0
    | succ m =>
      have hm : m = 0 := by simp at hk; omega
      subst hm; simpa [List.take_length, hio.run_eq] using him1,
   fun k hk e => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact hpre e⟩

private theorem routeAddr_local_lt (cfg : FilterConfig) {a : BitVec 32} (h : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam ((a &&& ~~~3#32).extractLsb' 2 10) := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold routeAddr; dsimp only; rw [htop]; rfl

private theorem bioWriteMasked_preserves_imem_and_ext (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4)
    (hlo : 0x0ed0 ≤ addr.toNat) (hhi : addr.toNat < 0x1000) :
    (bioWriteMasked 0 sh addr wdata strb).extMem = sh.extMem ∧
    (∀ i : Nat, i < 876 →
      ((bioWriteMasked 0 sh addr wdata strb).imems.get 0).readWord (BitVec.ofNat 10 i) =
        (sh.imems.get 0).readWord (BitVec.ofNat 10 i)) ∧
    (∀ a : BitVec 32, a.toNat < 0x0ed0 →
      bioReadWord32 0 (bioWriteMasked 0 sh addr wdata strb) a = bioReadWord32 0 sh a) := by
  have hrt := routeAddr_local_lt sh.filter hhi
  have hwidx : ((addr &&& ~~~3#32).extractLsb' 2 10).toNat ≥ 948 := by wnf_omega
  have hEqW : ∀ w : BitVec 10, w.toNat < 948 →
      ((bioWriteMasked 0 sh addr wdata strb).imems.get 0).readWord w =
        (sh.imems.get 0).readWord w := fun w hw => by
    unfold bioWriteMasked; rw [hrt]
    dsimp only; rw [Vec4.get_set_same]
    unfold WordMem.writeMasked; split
    · rfl
    · exact WordMem.readWord_writeWord_ne _
        (fun heq => by have := congrArg BitVec.toNat heq; omega) _
  refine ⟨by unfold bioWriteMasked; rw [hrt], fun i hi => hEqW (BitVec.ofNat 10 i) (by
    simp only [BitVec.toNat_ofNat]; omega), fun a ha => ?_⟩
  unfold bioReadWord32
  rw [show (bioWriteMasked 0 sh addr wdata strb).filter = sh.filter by
        unfold bioWriteMasked; rw [hrt],
    routeAddr_local_lt sh.filter (by omega)]
  exact hEqW _ (by wnf_omega)

private theorem isRv32eScratch_not_gpio {r : Reg} (h : isRv32eScratchReg r = true) :
    r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := by
  cases r <;> first
    | exact absurd h (by decide)
    | exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem bioCoreGpioIrrel_pure {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    BioCoreGpioIrrel 0 c sh := by
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  unfold opUsesOnlyRv32eScratchRegs at hop; simp only [Bool.and_eq_true] at hop
  intro env g
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 0 c { sh with gpio := g } env hnt hnp hdec hwf]
  have hRd : ∀ r : Reg, r ≠ .x21 →
      readBioReg 0 c { sh with gpio := g } env r = readBioReg 0 c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs 0 c { sh with gpio := g } env d.instr.op =
      archEvalRegs 0 c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2 <;>
      simp only [h1, h2] at hop ⊢
    · rw [hRd _ (isRv32eScratch_not_gpio hop.2).1]
    · rw [hRd _ (isRv32eScratch_not_gpio hop.1.2).1]
    · rw [hRd _ (isRv32eScratch_not_gpio hop.1.2).1, hRd _ (isRv32eScratch_not_gpio hop.2).1]
  have hWr : ∀ s a w strb, bioWriteMasked 0 { s with gpio := g } a w strb =
      { bioWriteMasked 0 s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects 0 { s with gpio := g } eff =
      (evalBioEffects 0 s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
        exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hDp : ∀ s er pc op sz rd?, execBioDatapathOp 0 { s with gpio := g } er pc op sz rd? =
      (execBioDatapathOp 0 s er pc op sz rd?).map fun p => (p.1, p.2.1, { p.2.2 with gpio := g }) :=
    fun s er pc op sz rd? => by
      simp only [execBioDatapathOp, hEff]
      cases evalBioEffects 0 s _ <;> try rfl
      cases op <;> simp [execMisalignedFallback, bioReadHalf, bioReadWord32, bioWriteHalf,
        bioWriteWord32, hWr]
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c { sh with gpio := g } d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c { sh with gpio := g } d.instr.op =
        checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos { sh with gpio := g } (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 0 c sh env d.instr.op) (c.pc &&& ~~~1#32) d.instr.op d.size
        (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hrd : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata
      simp only [Option.map, hrd] at hop ⊢
      rw [show checkWriteBlock { shM with gpio := g } env rd = checkWriteBlock shM env rd by
        cases rd <;> rfl]
      cases checkWriteBlock shM env rd with
      | none =>
        have hng := isRv32eScratch_not_gpio hop.1.1
        cases rd <;> first | rfl | grind
      | some _ => dsimp only; split <;> rfl

private theorem storeAddr_of_leakSafe_step {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 img baseAddr core sh ks)
    (hfd : fetchDecode Config.rv32imc img baseAddr ks.pc = some (d.size, d.instr))
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hszEven : d.size = 2 ∨ d.size = 4)
    (hsafe : LeakSafe (byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks)) :
    letI : Kraken.Labels := ⟨fun _ => none⟩
    ∀ (rs2 : Reg) (dst : MemExpr) (env : BioCoreEnv),
      (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
      let pc0 := core.pc &&& ~~~1#32
      let a := dst.eval (archEvalRegs 0 core sh env d.instr.op)
        ⟨Int64.ofBitVec (pc0.zeroExtend 64),
         Int64.ofBitVec (((pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩
      0x0ed0 ≤ a.toNat ∧ a.toNat < 0x1000 := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  intro rs2 dst env hstore
  have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  have hbaseSc : isRv32eScratchReg dst.base = true := by
    rcases hstore with h | h | h <;>
      (rw [h] at hopSc
       simp only [opUsesOnlyRv32eScratchRegs, opSrcRegs, opArchRd, Bool.and_eq_true] at hopSc
       exact hopSc.1.2)
  have hRead : ∀ r : Reg, isRv32eScratchReg r = true →
      readBioReg 0 core sh env r = ks.data.regs.get r := fun r hr => by
    by_cases h16 : r.toNat < 16
    · have : readBioReg 0 core sh env r = core.regs.get r := by
        cases r <;> first | rfl | exact absurd h16 (by decide)
      rw [this]; exact (hrel.regsEq r h16).symm
    · cases r with
      | x26 => exact hrel.x26Eq.symm
      | x27 => exact hrel.x27Eq.symm
      | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
  have hSetBase (rf : RegFile 32)
      (hlt : dst.base.toNat < 16 → rf.get dst.base = ks.data.regs.get dst.base) :
      (if dst.base.toNat ≥ 16 then rf.set dst.base (readBioReg 0 core sh env dst.base) else rf).get
        dst.base = ks.data.regs.get dst.base := by
    by_cases h16' : dst.base.toNat ≥ 16
    · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16'; exact absurd h16' (by decide)
      rw [ite_eq_left h16', RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
    · rw [ite_eq_right h16']; exact hlt (by omega)
  have hBaseEq : (archEvalRegs 0 core sh env d.instr.op).get dst.base =
      ks.data.regs.get dst.base := by
    have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
      rcases hstore with h | h | h <;> simp [h, opSrcRegs]
    unfold archEvalRegs; rw [hsrc]; dsimp only
    have hlt0 : dst.base.toNat < 16 →
        core.regs.toRegFile.get dst.base = ks.data.regs.get dst.base :=
      fun h => by rw [BioRegs.toRegFile_get_lt16 _ h, (hrel.regsEq dst.base h).symm]
    by_cases heq : rs2 = dst.base
    · subst heq
      by_cases h16 : dst.base.toNat ≥ 16
      · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
        rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
      · rw [ite_eq_right h16, ite_eq_right h16]; exact hlt0 (by omega)
    · by_cases h2 : rs2.toNat ≥ 16
      · rw [ite_eq_left h2, RegFile.get_set_of_ne _ heq]; exact hSetBase _ hlt0
      · rw [ite_eq_right h2]; exact hSetBase _ hlt0
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by have := hrel.pcEven; wnf_omega
  have hpcSW : ks.pc.toBitVec.setWidth 32 = core.pc := by
    rw [hrel.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
  have hNextEq : (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
      (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 d.size := by
    rw [hpcAl, hpcSW]
    have hev : (core.pc + BitVec.ofNat 32 d.size).getLsbD 0 = false := by
      have := hrel.pcEven
      rcases hszEven with h2 | h4
      · rw [h2]; wnf_bv
      · rw [h4]; wnf_bv
    wnf_omega
  let rngK : Std.Rco Int64 :=
    ⟨ks.pc, Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 d.size).zeroExtend 64)⟩
  have hRangeEq : (⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
      Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
        BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ : Std.Rco Int64) = rngK := by
    dsimp only [rngK]; rw [hNextEq, hpcAl, ← hrel.pcEq]
  have hΔ := hsafe.2
  unfold byteStepDelta at hΔ; rw [hfd] at hΔ; dsimp only at hΔ
  have hEvalEq : dst.eval (archEvalRegs 0 core sh env d.instr.op)
      ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
       Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
         BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ =
      dst.eval ks.data.regs rngK := by
    unfold MemExpr.eval; rw [hBaseEq, hRangeEq]
  dsimp only; rw [hEvalEq]
  rcases hstore with hop | hop | hop
  · exact hΔ _ .W8 (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
  · exact hΔ _ .W16 (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
  · exact hΔ _ .W32 (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])

private theorem bioReadHalf_eq_bytes_even0 (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf 0 shared a = bioReadByte 0 shared (a + 1#32) ++ bioReadByte 0 shared a := by
  have hw : bioReadWord32 0 shared (a + 1#32) = bioReadWord32 0 shared a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]; simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]; have := a.isLt
    have hex : ((a + 1#32).extractLsb' 0 2).toNat = (a.toNat + 1) % 4 := by
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
      omega
    rw [hex]; by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem bioFetch_eq_readU_of_rel0 {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc) :
    (core.pc.toNat - baseAddr.toNat + 2 ≤ img.size →
      bioFetchHalf 0 shared core.pc = readU16LE img (core.pc.toNat - baseAddr.toNat)) ∧
    (core.pc.toNat - baseAddr.toNat + 4 ≤ img.size →
      bioFetchWord32 0 shared core.pc = readU32LE img (core.pc.toNat - baseAddr.toNat)) := by
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; wnf_omega
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  have hbo := hrel.codeEq.1
  let off := core.pc.toNat - baseAddr.toNat
  have hRB : ∀ k, off + k < img.size →
      bioReadByte 0 shared (core.pc + BitVec.ofNat 32 k) = (byteAt img (off + k)).toBitVec :=
    fun k hk => by
      have ha : core.pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hrel.codeEq.2.2 (off + k) hk
  refine ⟨fun h2 => ?_, fun h4 => ?_⟩
  · have h0 : bioReadByte 0 shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    unfold bioFetchHalf readU16LE
    rw [bioReadHalf_eq_bytes_even0 shared core.pc hrel.pcEven,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
  · have h0 : bioReadByte 0 shared core.pc = (byteAt img off).toBitVec := by
      simpa using hRB 0 (by omega)
    have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
    unfold bioFetchWord32 readU32LE
    rw [bioReadHalf_eq_bytes_even0 shared core.pc hrel.pcEven,
      bioReadHalf_eq_bytes_even0 shared (core.pc + 2#32) he2,
      show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
      show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
      show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
      hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]
    wnf_omega

private def effectsStackStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    effectsStackStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, effectsStackStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    0x0ed0 ≤ a.toNat ∧ a.toNat < 0x1000 ∧ ∀ m, effectsStackStores (ret m)
  | _ => True

private theorem evalBioEffects_stackStores (s : BioSharedState) (eff : Kraken.RISCV.Effects 32)
    (hloc : effectsStackStores eff) (him : OnlineSImemLoaded s.imems)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects 0 s eff = some (st', sh')) :
    sh'.extMem = s.extMem ∧ OnlineSImemLoaded sh'.imems := by
  induction eff generalizing s with
  | done _ => cases he; exact ⟨rfl, him⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () s hloc him he
  | nonmem_load _ _ _ _ ih => exact ih _ _ s (hloc _ _) him he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    have hWr : ∀ w strb, (bioWriteMasked 0 s a w strb).extMem = s.extMem ∧
        OnlineSImemLoaded (bioWriteMasked 0 s a w strb).imems := fun w strb => by
      have ⟨hE, hI, _⟩ := bioWriteMasked_preserves_imem_and_ext s a w strb hloc.1 hloc.2.1
      exact ⟨hE, fun i hi => (hI i (by
        have hL := onlineSImemWords_length; change i < onlineSImemWords.length at hi; omega)).trans
        (him i hi)⟩
    split at he <;> try split at he
    all_goals
      have ⟨hE2, hI2⟩ := ih _ _ (hloc.2.2 _) (hWr _ _).2 he
      exact ⟨hE2.trans (hWr _ _).1, hI2⟩
  | _ => cases he

private theorem stepCore_pure_imem_ext_pre {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {Q : MachineState 32 → Prop}
    (him : OnlineSImemLoaded sh.imems)
    (hrel : BioKrakenRelScratch 0 img baseAddr core sh ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hsafe : LeakSafe (byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks))
    (hp : IsPureOnlineSPc core.pc) :
    (∀ env : BioCoreEnv,
      (stepCore 0 core sh env).2.1.extMem = sh.extMem ∧
      OnlineSImemLoaded (stepCore 0 core sh env).2.1.imems ∧
      StepPrecondStream 0 core sh env) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by have := hrel.pcEven; wnf_omega
  obtain ⟨d, hdec, hpure, href, hbr, hpcBnd, hnextAl⟩ := bioDecode_of_purePc him hp
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hMatch : d.size = sz ∧ d.instr = ins := by
    have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
      rw [hrel.pcEq]; wnf_omega
    obtain ⟨hloFn, hw32Fn⟩ := bioFetch_eq_readU_of_rel0 hrel hin
    unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
    split at hfd
    · split at hfd
      · rename_i _ h2
        by_cases h32 :
          ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hfd; split at hfd
          · rename_i h4
            unfold bioDecode at hdec; rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
            cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd32] at hfd; cases hfd
            | some ins0 =>
              rw [hd32] at hfd hdec; dsimp only [Config.rv32imc, Config.hasExt32] at hfd hdec
              cases hfd; cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
          · cases hfd
        · rw [ite_eq_right h32] at hfd; dsimp only [Config.rv32imc] at hfd
          unfold bioDecode at hdec; rw [hloFn h2, ite_eq_right h32] at hdec
          cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd16] at hfd; cases hfd
          | some ins0 =>
            rw [hd16] at hfd hdec; dsimp only at hfd hdec; cases hfd
            cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
            · cases hdec
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
              subst hdec; exact ⟨rfl, rfl⟩
      · cases hfd
    · cases hfd
  have hfd' : fetchDecode Config.rv32imc img baseAddr ks.pc = some (d.size, d.instr) := by
    rw [hMatch.1, hMatch.2]; exact hfd
  have hStoreBnd := storeAddr_of_leakSafe_step hrel hfd' hpure (bioDecode_spec hdec).2.2.1 hsafe
  intro env
  have hImAndExt : (stepCore 0 core sh env).2.1.extMem = sh.extMem ∧
      OnlineSImemLoaded (stepCore 0 core sh env).2.1.imems := by
    rw [stepCore_eq_clean_of_wellFormed 0 core sh env hrel.notTrapped hrel.noPending
      (by rwa [hpcAl]) hwf]
    have hDev : ∀ c' s' rd w, (applyDeviceWrite c' s' rd w).2.extMem = s'.extMem ∧
        (applyDeviceWrite c' s' rd w).2.imems = s'.imems := fun _ _ rd _ => by
      cases rd <;> exact ⟨rfl, rfl⟩
    unfold stepCoreCleanOp
    cases checkArchReadBlock core sh d.instr.op with
    | some _ => exact ⟨rfl, him⟩
    | none =>
      dsimp only
      have hM : ∀ np wb shM, execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
          (archEvalRegs 0 core sh env d.instr.op) (core.pc &&& ~~~1#32) d.instr.op d.size
          (opArchRd d.instr.op) = some (np, wb, shM) →
          shM.extMem = sh.extMem ∧ OnlineSImemLoaded shM.imems := by
        intro np wb shM hdp
        have hPop : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem ∧
            OnlineSImemLoaded (popMaskedFifos sh (archFifoRdMask d.instr.op)).imems := ⟨rfl, him⟩
        have hWrOk : ∀ s a w strb, 0x0ed0 ≤ a.toNat → a.toNat < 0x1000 →
            s.extMem = sh.extMem → OnlineSImemLoaded s.imems →
            (bioWriteMasked 0 s a w strb).extMem = sh.extMem ∧
            OnlineSImemLoaded (bioWriteMasked 0 s a w strb).imems :=
              fun s a w strb hlo hhi he hi' => by
          have ⟨hE, hI, _⟩ := bioWriteMasked_preserves_imem_and_ext s a w strb hlo hhi
          exact ⟨hE.trans he, fun i hilt => (hI i (by
            have hL := onlineSImemWords_length
            change i < onlineSImemWords.length at hilt; omega)).trans (hi' i hilt)⟩
        have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
            {ret : MachineData 32 → Effects 32},
            0x0ed0 ≤ addr.toNat → addr.toNat < 0x1000 → (∀ md, effectsStackStores (ret md)) →
            effectsStackStores
              (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) := by
          intro rf mw addr v ret hlo hhi hret
          unfold MachineData.store; split
          · exact trivial
          · unfold Kraken.require_access; dsimp only; split
            all_goals cases Mem.loadInt (∅ : Mem 32) _ _ with
              | some _ => exact hret _
              | none => exact ⟨hlo, hhi, fun _ => hret _⟩
        unfold execBioDatapathOp at hdp; dsimp only at hdp
        cases heff : evalBioEffects 0 (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
        | some res =>
          rcases res with ⟨st', sh'⟩; rw [heff] at hdp; cases hdp
          refine evalBioEffects_stackStores _ _ ?_ hPop.2 heff
          cases hop : d.instr.op with
          | SB rs2 dst | SH rs2 dst | SW rs2 dst =>
            have ⟨hlo, hhi⟩ := hStoreBnd rs2 dst env (by simp [hop])
            rw [hop] at hlo hhi; dsimp only [Operation.interp, Config.bits, Xlen.bits]
            exact hStoreEff hlo hhi (fun _ => trivial)
          | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
            unfold Operation.interp MachineData.load
            dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
            split
            · exact trivial
            · unfold Kraken.require_access; dsimp only; split
              all_goals cases Mem.loadInt (∅ : Mem 32) _ _ <;>
                first | exact trivial | (intro _ _; exact trivial)
          | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _ | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _
          | BGE _ _ _
          | BLTU _ _ _ | BGEU _ _ _ | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _
          | ANDI _ _ _ | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _ | ADD _ _ _ | SUB _ _ _ | SLL _ _ _
          | SLT _ _ _ | SLTU _ _ _ | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
          | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
            unfold Operation.interp; dsimp only [Config.bits, Xlen.bits]
            repeat split
            all_goals exact trivial
          | _ => rw [hop] at hsup; cases hsup
        | none =>
          rw [heff] at hdp
          cases hop : d.instr.op with
          | SH rs2 dst | SW rs2 dst =>
            have ⟨hlo, hhi⟩ := hStoreBnd rs2 dst env (by simp [hop])
            rw [hop] at hlo hhi hdp
            simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
            rcases hdp with ⟨_, _, rfl⟩
            try unfold bioWriteHalf
            try unfold bioWriteWord32
            exact hWrOk _ _ _ _ hlo hhi hPop.1 hPop.2
          | _ =>
              rw [hop] at hdp; simp only [execMisalignedFallback] at hdp
              cases hdp <;> exact hPop
      cases hdp : execBioDatapathOp 0 (popMaskedFifos sh (archFifoRdMask d.instr.op))
          (archEvalRegs 0 core sh env d.instr.op) (core.pc &&& ~~~1#32) d.instr.op d.size
          (opArchRd d.instr.op) with
      | none => exact ⟨rfl, him⟩
      | some res =>
        rcases res with ⟨np, wb, shM⟩
        have ⟨hE, hI⟩ := hM np wb shM hdp
        cases opArchRd d.instr.op <;> cases wb <;> try exact ⟨hE, hI⟩
        rename_i rd wdata
        dsimp only; cases checkWriteBlock shM env rd with
        | none =>
          dsimp only
          have ⟨hdE, hdI⟩ := hDev core shM rd wdata
          exact ⟨hdE.trans hE, hdI ▸ hI⟩
        | some _ =>
          dsimp only
          split
          · exact ⟨hE, hI⟩
          · exact ⟨rfl, him⟩
  refine ⟨hImAndExt.1, hImAndExt.2, ?_⟩
  -- `StepPrecondStream 0 core sh env`
  have hNqrNext : NoQuantaRdAt 0 sh (core.pc + BitVec.ofNat 32 d.size) :=
    noQuantaRdAt_of_imem him (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hnextAl
  unfold StepPrecondStream StepPrecond
  simp only [hrel.notTrapped, Bool.false_eq_true, ↓reduceIte, hrel.noPending, hpcAl, hdec]
  refine ⟨⟨href, hNqrNext, fun k rs1 rs2 imm64 hop => ?_⟩, fun k rs1 rs2 imm64 hop _ => ?_⟩
  · have hEqEval : (buildKrakenEvalRegs 0 core sh env d).get rs1 =
        (archEvalRegs 0 core sh env d.instr.op).get rs1 := by
      have hsp := bioDecode_spec hdec
      have hsrc : opSrcRegs d.instr.op = (some rs1, some rs2) := by
        cases k <;> rw [hop] <;> rfl
      have hpm := hsp.2.1
      unfold portsMatchArchSrc at hpm; rw [hsrc] at hpm
      unfold buildKrakenEvalRegs archEvalRegs
      rw [hsrc, (hpm.1 rs1 rfl).1, (hpm.2.1 rs2 rfl).1]
    have ⟨hlo, hhi⟩ : 0x0ed0 ≤ ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
        imm64.toBitVec.setWidth 32).toNat ∧
        ((buildKrakenEvalRegs 0 core sh env d).get rs1 +
        imm64.toBitVec.setWidth 32).toNat < 0x1000 := by
      rw [hEqEval]
      have hB := hStoreBnd rs2 { base := rs1, offset := .int64 imm64 } env
        (by cases k <;> simp [PicoStoreKind.toOp, hop])
      simpa [MemExpr.eval, ConstExpr.interp!] using hB
    have hN0 : (core.pc + BitVec.ofNat 32 d.size).toNat < 0x0ed0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hN2 : (core.pc + BitVec.ofNat 32 d.size + 2#32).toNat < 0x0ed0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hN4 : (core.pc + BitVec.ofNat 32 d.size + 4#32).toNat < 0x0ed0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    cases k <;> dsimp only [bioWriteByte, bioWriteHalf, bioWriteWord32]
    all_goals
      exact ⟨(bioWriteMasked_preserves_imem_and_ext _ _ _ _ hlo hhi).2.2 _ hN0,
        (bioWriteMasked_preserves_imem_and_ext _ _ _ _ hlo hhi).2.2 _ hN2,
        (bioWriteMasked_preserves_imem_and_ext _ _ _ _ hlo hhi).2.2 _ hN4⟩
  · cases k <;> rw [hop] at hbr <;> simp only [PicoBranchKind.toOp, checkOpBranchSafe,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbr
    all_goals
      refine ⟨noQuantaRdAt_of_imem him (by omega) (Or.inl hbr.1), fun hodd => ?_⟩
      have h0 : ((core.pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).getLsbD 1 = false := by
        simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
      rw [h0] at hodd; cases hodd

private theorem eventually_ct_leak_ext {img : ByteArray} {baseAddr : BitVec 32}
    {Q : MachineStateCT 32 → Prop} {st₀ : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q st₀) :
    ∃ stF Ls, Q stF ∧ stF.leak = st₀.leak ++ Ls := by
  induction hev with
  | done s hq => exact ⟨s, [], hq, by simp⟩
  | step s midP hs _ ih =>
    have hs1 := (byteStepCT_iff_byteStep1_delta ..).mp hs
    by_cases hin : pcInImage baseAddr img.size s.ms.pc
    · obtain ⟨s1, _, hm1⟩ := byteStepRel_exists hs1
      obtain ⟨stF, Ls, hqF, hLk⟩ := ih
        ⟨s1, s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms⟩ hm1
      exact ⟨stF, byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms ++ Ls, hqF, by
        simpa [List.append_assoc] using hLk⟩
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hm : midP s := by
        unfold byteStep1 stepB at hs1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hs1
        exact hs1
      exact ih s hm

private theorem onlineSExec_of_ct_aux {img : ByteArray} {baseAddr : BitVec 32}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (him₀ : OnlineSImemLoaded sh₀.imems)
    (hrel₀ : BioKrakenRelScratch 0 img baseAddr core₀ sh₀ ks₀)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q ⟨ks₀, k₀⟩)
    (hSafeQ : ∀ stF Ls, Q stF → stF.leak = k₀ ++ Ls → LeakSafe Ls) :
    ∃ (L : LeakTrace 32) (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        OnlineSExec core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 img baseAddr core' sh' ks' ∧
      OnlineSImemLoaded sh'.imems ∧
      Q ⟨ks', k₀ ++ L⟩ ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 0 ks₀.data.dmem sh₀ sh' := by
  generalize hst₀ : (⟨ks₀, k₀⟩ : MachineStateCT 32) = st₀ at hev
  induction hev generalizing core₀ sh₀ ks₀ k₀ with
  | done st hq =>
    cases hst₀
    exact ⟨[], core₀, sh₀, ks₀,
      (fun clks hcl => by
        cases clks with
        | nil => exact ⟨CoreIoExec.refl 0 core₀ sh₀, fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; exact him₀, fun _ hk => nomatch hk⟩
        | cons _ _ => cases hcl),
      hrel₀, him₀, (by simpa using hq), (fun _ => Iff.rfl),
      ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | step st midP hstep hnext ih =>
    cases hst₀
    have hstep1 : byteStep1 Config.rv32imc img baseAddr ks₀ (fun ms' =>
        midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage baseAddr img.size ks₀.pc
    · let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks₀
      obtain ⟨ks1', hr1, hmid1'⟩ := byteStepRel_exists hstep1
      have hsafeΔ : LeakSafe Δ := by
        obtain ⟨stF, Ls, hqF, hLk⟩ := eventually_ct_leak_ext (hnext _ hmid1')
        have hSL := hSafeQ stF (Δ ++ Ls) hqF (by simpa [List.append_assoc] using hLk)
        exact ⟨fun pc sz hm => hSL.1 pc sz (List.mem_append_left _ hm),
          fun a mw hm => hSL.2 a mw (List.mem_append_left _ hm)⟩
      have hpcSW : ks₀.pc.toBitVec.setWidth 32 = core₀.pc := by
        rw [hrel₀.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
      have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hpcSW]
      have hpPc : IsPureOnlineSPc core₀.pc := by
        obtain ⟨sz, _, _, hΔeq, _⟩ :=
          byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
        have hmem : LeakEvent.fetch (ks₀.pc.toBitVec.setWidth 32) sz ∈ Δ := by
          dsimp only [Δ]; rw [hΔeq]; simp
        have hp := hsafeΔ.1 _ _ hmem
        rwa [hpcSW] at hp
      obtain ⟨d, hdec, hpure, _, _, _, _⟩ := bioDecode_of_purePc him₀ hpPc
      have hbio : match bioDecode (bioFetchHalf 0 sh₀ core₀.pc) (bioFetchWord32 0 sh₀ core₀.pc) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False := by
        rw [hdec]; exact hpure
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have hiep := stepCore_pure_imem_ext_pre him₀ hrel₀ hin hstep1 hsafeΔ hpPc
      rcases hst : stepCore 0 core₀ sh₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim; rw [hst] at hsim
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, hoth, hoff,
        ks1, hdom1, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := by have := hrel₀.pcEven; wnf_omega
      have hirr : ∀ env, stepCore 0 core₀ sh₀ env = (c1, sh1, .stepped) := fun env => by
        rw [← hst]
        exact stepCore_env_irrelevant_of_pureRv32eScratch 0 core₀ sh₀ env {}
          hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hpure
      have ⟨hext1, him1, _⟩ := hiep {}
      rw [hst] at hext1 him1
      have hnoq : NoQuantumAccess 0 core₀ sh₀ :=
        noQuantumAccess_of_stepCore_nonQuantum 0 core₀ sh₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      have hnog : BioCoreGpioIrrel 0 core₀ sh₀ :=
        bioCoreGpioIrrel_pure hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hpure
      have hSafeQ' : ∀ stF Ls, Q stF → stF.leak = (k₀ ++ Δ) ++ Ls → LeakSafe Ls :=
        fun stF Ls hqF hLk => by
          have hSL := hSafeQ stF (Δ ++ Ls) hqF (by simpa [List.append_assoc] using hLk)
          exact ⟨fun pc sz hm => hSL.1 pc sz (List.mem_append_right _ hm),
            fun a mw hm => hSL.2 a mw (List.mem_append_right _ hm)⟩
      obtain ⟨L', core', sh', ks', hExec', hrel', him', hQ', hdom', hoff'⟩ :=
        ih ⟨ks1, k₀ ++ Δ⟩ hmid1 him1 hrel1 hSafeQ' rfl
      refine ⟨Δ ++ L', core', sh', ks', fun clks hcl => ?_, hrel', him',
        by simpa [List.append_assoc] using hQ', fun a => (hdom' a).trans (hdom1 a),
        ⟨fun a hna hf =>
          (hoff'.1 a (fun h => hna ((hdom1 a).mp h)) (hflt ▸ hf)).trans (hoff.1 a hna hf),
         fun w hw => (hoff'.2.1 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.1 w hw),
         fun w hw => (hoff'.2.2 w fun k hk hm => hw k hk ((hdom1 _).mp hm)).trans (hoff.2.2 w hw)⟩⟩
      rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : OnlineSExec core₀ sh₀ [clk] c1 sh1 [] [core₀.pc] :=
          OnlineSExec.single (CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩)
            hrel₀.notTrapped hnoq hnog ⟨hfif, hevb, hfev, hext1, hflt, hirq⟩ hgp hoth)
            him₀ him1 (fun e => (hiep e).2.2)
        simpa using h1.trans (hExec' rest (by simp at hcl; exact hcl))
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks₀ = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, k₀⟩ hmid him₀ hrel₀ hSafeQ rfl

/-- One-shot `CtReach` → `OnlineSExec` lifter for any pure RV32IMC + `{x26, x27}` span of
`p256_1core_online_s` with `LeakSafe Δ` and stack/rodata model `mkOnlineSMem st`. -/
theorem onlineSExec_of_ctReach {img : ByteArray} {baseAddr : BitVec 32}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {st st' : Fin 76 → BitVec 32} {regs' : RegFile 32} {pc₀ pc₁ : Nat} {Δ : LeakTrace 32}
    (hhi : baseAddr.toNat + img.size ≤ 0x0d90)
    (hpc₀Lt : pc₀ < 2 ^ 32) (hpc₀Even : pc₀ % 2 = 0)
    (_hpc₁Lt : pc₁ < 2 ^ 32)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = BitVec.ofNat 32 pc₀)
    (him₀ : OnlineSImemLoaded sh₀.imems)
    (hcode : bioCodeMatchesImage 0 sh₀ img baseAddr)
    (hst : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st)
    (hreach : CtReach img baseAddr
      ⟨⟨core₀.toScratchRegFile, mkOnlineSMem st, {}⟩, Int64.ofNat pc₀⟩
      ⟨⟨regs', mkOnlineSMem st', {}⟩, Int64.ofNat pc₁⟩ Δ)
    (hsafe : LeakSafe Δ) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Δ).length →
        OnlineSExec core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak Δ)) ∧
      core'.trapped = false ∧ core'.pendingWb = none ∧
      core'.pc = BitVec.ofNat 32 pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core'.regs.get r = regs'.get r) ∧
      core'.gpioMask = regs'.get .x26 ∧ core'.eventMask = regs'.get .x27 ∧
      OnlineSImemLoaded sh'.imems ∧
      readBioWords 0 sh' 0x0ed0#32 76 = List.ofFn st' ∧
      sh'.fifos = sh₀.fifos ∧ sh'.eventBits = sh₀.eventBits ∧
      sh'.fifoEvents = sh₀.fifoEvents ∧ sh'.extMem = sh₀.extMem ∧
      sh'.filter = sh₀.filter ∧ sh'.irqCfg = sh₀.irqCfg ∧ sh'.gpio = sh₀.gpio := by
  have hrel₀ : BioKrakenRelScratch 0 img baseAddr core₀ sh₀
      ⟨⟨core₀.toScratchRegFile, mkOnlineSMem st, {}⟩, Int64.ofNat pc₀⟩ :=
    ⟨⟨hnt, hnp,
      (by rw [hpc]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero,
         decide_eq_false_iff_not]; omega),
      (by rw [hpc]; apply Int64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
          simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.toNat_setWidth,
            show (Int64.ofNat pc₀).toBitVec = BitVec.ofNat 64 pc₀ from rfl]; omega),
      fun r hr => core₀.toScratchRegFile_get_lt16 hr,
      bioMemAgrees_mkOnlineSMem him₀ st hst,
      bioLocalSramDom_implies_noAliasDom (bioLocalSramDom_mkOnlineSMem st),
      hcode, codeDisj_mkOnlineSMem st hhi⟩,
     core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  obtain ⟨L', core', sh', ks', hExec, hrel', him', ⟨hksEq, hLk⟩, _, _⟩ :=
    onlineSExec_of_ct_aux him₀ hrel₀ (hreach.to_eventually []) (fun stF Ls ⟨_, hL⟩ hL2 => by
      simp only [List.nil_append] at hL hL2; rwa [← hL, hL2] at hsafe)
  simp only [List.nil_append] at hLk
  have hLeq : L' = Δ := hLk
  subst hLeq; subst hksEq
  have hpc' : core'.pc = BitVec.ofNat 32 pc₁ := by
    have h1 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    dsimp only at h1
    have hL : (Int64.ofBitVec (core'.pc.zeroExtend 64)).toBitVec.setWidth 32 = core'.pc := by
      rw [Int64.toBitVec_ofBitVec]; wnf_omega
    have hR : (Int64.ofNat pc₁).toBitVec.setWidth 32 = BitVec.ofNat 32 pc₁ := by
      change (BitVec.ofNat 64 pc₁).setWidth 32 = _; apply BitVec.eq_of_toNat_eq; simp
    rw [hL, hR] at h1; exact h1.symm
  have hcomm := (hExec (List.replicate (fetchPcsOfLeak L').length 0#30) (by simp)).io
  exact ⟨core', sh', hExec, hrel'.notTrapped, hrel'.noPending, hpc',
    fun r hr => (hrel'.regsEq r hr).symm, hrel'.x26Eq.symm, hrel'.x27Eq.symm, him',
    readBioWords_of_bioMemAgrees_mkOnlineSMem hrel'.memEq,
    hcomm.comm_eq.1, hcomm.comm_eq.2.1, hcomm.comm_eq.2.2.1, hcomm.comm_eq.2.2.2.1,
    hcomm.comm_eq.2.2.2.2.1, hcomm.comm_eq.2.2.2.2.2, hcomm.gpio_eq⟩

/-! ## 3. BIO IO 1-Step Rules (`OnlineSExec` for `fifoPop`, `fifoPush`, `clkRead`, `halt`) -/

private theorem stepPrecondStream_of_mv_io {c : BioCoreState} {sh : BioSharedState}
    {i : Nat} {d : DecodedBioInstr} {rd rs : Reg}
    (him : OnlineSImemLoaded sh.imems) (hi : i < 867)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * i))
    (hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true) (hsz : d.size = 4)
    (hop : d.instr.op = .ADDI rd rs (.int64 0)) :
    ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e := fun e => by
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * i) := by rw [hpc]; wnf_omega
  have hNqr : NoQuantaRdAt 0 sh (BitVec.ofNat 32 (4 * i) + BitVec.ofNat 32 4) :=
    noQuantaRdAt_of_imem him (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (Or.inl (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  rw [hpcAl] at hdec
  unfold StepPrecondStream StepPrecond
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hpcAl, hdec, hsz]
  exact ⟨⟨href, hNqr, fun k _ _ _ h => by cases k <;> rw [hop] at h <;> cases h⟩,
    fun k _ _ _ h _ => by cases k <;> rw [hop] at h <;> cases h⟩

private def checkIoMv (i : Nat) (rd rs : Reg) : Bool :=
  if h : i < onlineSImemWords.length then
    match bioDecode ((onlineSImemWords[i]).extractLsb' 0 16) (onlineSImemWords[i]) with
    | some d => bioWellFormedInstr d && bioRefinableInstr d && decide (d.size = 4) &&
        decide (d.instr.op = .ADDI rd rs (.int64 0))
    | none => false
  else false

private theorem onlineSExec_decode_aligned_mv {sh : BioSharedState}
    (him : OnlineSImemLoaded sh.imems) {i : Nat} (hi : i < 867) {rd rs : Reg}
    (hchk : checkIoMv i rd rs = true) :
    ∃ d, bioDecode (bioFetchHalf 0 sh (BitVec.ofNat 32 (4 * i)))
        (bioFetchWord32 0 sh (BitVec.ofNat 32 (4 * i))) = some d ∧
      bioWellFormedInstr d = true ∧ bioRefinableInstr d = true ∧
      d.size = 4 ∧ d.instr.op = .ADDI rd rs (.int64 0) := by
  have hlt : i < onlineSImemWords.length := by rw [onlineSImemWords_length]; omega
  unfold checkIoMv at hchk; rw [dite_eq_left hlt] at hchk
  have hf := fetchAt_aligned him (by omega : i < 876)
  rw [hf.2.1, hf.2.2]
  cases hd : bioDecode ((onlineSImemWords[i]'hlt).extractLsb' 0 16) (onlineSImemWords[i]'hlt) with
  | none => rw [hd] at hchk; cases hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨d, rfl, hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩

private theorem onlineSExec_fifoPop_at {c : BioCoreState} {sh : BioSharedState}
    {i : Nat} {fid : FifoId} {rd : Reg} {v : BitVec 32} {rest : List (BitVec 32)}
    (clk : BitVec 30) (hi : i < 867)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * i)) (him : OnlineSImemLoaded sh.imems)
    (hchk : checkIoMv i rd (fifoReg fid) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hent : (sh.fifos.get fid).entries = v :: rest) :
    let c' : BioCoreState := { c with pc := BitVec.ofNat 32 (4 * (i + 1)), regs := c.regs.set rd v }
    let sh' : BioSharedState := { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    OnlineSExec c sh [clk] c' sh' [.fifoPop fid v] [BitVec.ofNat 32 (4 * i)] := by
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * i) := by rw [hpc]; wnf_omega
  obtain ⟨d, hdec, hwf, href, hsz, hop⟩ := onlineSExec_decode_aligned_mv him hi hchk
  have hdec' : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by rwa [hpcAl]
  have hio := coreIoExec_fifoPop clk hnt hnp hdec' hwf hop hrd0 hrd16 hent
  have hNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (4 * (i + 1)) := by rw [hpcAl, hsz]; wnf_omega
  rw [hNext] at hio
  rw [← hpc]
  exact OnlineSExec.single hio him him
    (stepPrecondStream_of_mv_io him hi hnt hnp hpc hdec' href hsz hop)

private theorem onlineSExec_fifoPush_at {c : BioCoreState} {sh : BioSharedState}
    {i : Nat} {fid : FifoId} {rs : Reg}
    (clk : BitVec 30) (hi : i < 867)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * i)) (him : OnlineSImemLoaded sh.imems)
    (hchk : checkIoMv i (fifoReg fid) rs = true)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let c' : BioCoreState := { c with pc := BitVec.ofNat 32 (4 * (i + 1)) }
    let sh' : BioSharedState :=
      { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (c.regs.get rs)) }
    OnlineSExec c sh [clk] c' sh' [.fifoPush fid (c.regs.get rs)] [BitVec.ofNat 32 (4 * i)] := by
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * i) := by rw [hpc]; wnf_omega
  obtain ⟨d, hdec, hwf, href, hsz, hop⟩ := onlineSExec_decode_aligned_mv him hi hchk
  have hdec' : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by rwa [hpcAl]
  have hio := coreIoExec_fifoPush clk hnt hnp hdec' hwf hop hrs hw
  have hNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (4 * (i + 1)) := by rw [hpcAl, hsz]; wnf_omega
  rw [hNext] at hio
  rw [← hpc]
  exact OnlineSExec.single hio him him
    (stepPrecondStream_of_mv_io him hi hnt hnp hpc hdec' href hsz hop)

private theorem onlineSExec_clkRead_at {c : BioCoreState} {sh : BioSharedState}
    {i : Nat} {rd : Reg} (clk : BitVec 30) (hi : i < 867)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * i)) (him : OnlineSImemLoaded sh.imems)
    (hchk : checkIoMv i rd .x31 = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) :
    let clk32 : BitVec 32 := 0#2 ++ clk
    let c' : BioCoreState :=
      { c with pc := BitVec.ofNat 32 (4 * (i + 1)), regs := c.regs.set rd clk32 }
    OnlineSExec c sh [clk] c' sh [.clkRead clk32] [BitVec.ofNat 32 (4 * i)] := by
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * i) := by rw [hpc]; wnf_omega
  obtain ⟨d, hdec, hwf, href, hsz, hop⟩ := onlineSExec_decode_aligned_mv him hi hchk
  have hdec' : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by rwa [hpcAl]
  have hio := coreIoExec_clkRead (cid := 0) clk hnt hnp hdec' hwf hop hrd0 hrd16
  have hNext : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 (4 * (i + 1)) := by rw [hpcAl, hsz]; wnf_omega
  rw [hNext] at hio
  rw [← hpc]
  exact OnlineSExec.single hio him him
    (stepPrecondStream_of_mv_io him hi hnt hnp hpc hdec' href hsz hop)

private theorem onlineSExec_halt_0d8c {c : BioCoreState} {sh : BioSharedState}
    (clk : BitVec 30) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0d8c#32) (him : OnlineSImemLoaded sh.imems) :
    OnlineSExec c sh [clk] { c with trapped := true } sh [.halt] [0x0d8c#32] := by
  have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 (4 * 867) := by rw [hpc]; decide
  have hf := fetchAt_aligned him (by decide : 867 < 876)
  rw [onlineS_word867_eq] at hf
  have hdecNone : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hpcAl, hf.2.1, hf.2.2]; decide
  have hio := coreIoExec_halt_trap clk hnt hnp hdecNone
  have hpre : ∀ e : BioCoreEnv, StepPrecondStream 0 c sh e := fun e => by
    unfold StepPrecondStream StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdecNone]
    refine ⟨?_, trivial⟩
    have hlat : picoLatchedWord 0 sh (c.pc &&& ~~~1#32) = 0#32 := by
      unfold picoLatchedWord; rw [hpcAl]
      simp only [show (BitVec.ofNat 32 (4 * 867)).getLsbD 1 = false by decide, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact hf.2.2
    rw [hlat, picoDecodeAll_eq_direct]
    have h0 :
        let r1 := (decodeStage1Eval 0#32).decoded_rs1
        let r2 := (decodeStage1Eval 0#32).decoded_rs2
        ((r1 != 20#5) && (r2 != 20#5) && (r1 != 30#5) && (r2 != 30#5) &&
         (r1 != 16#5) && (r1 != 17#5) && (r1 != 18#5) && (r1 != 19#5) &&
         (r2 != 16#5) && (r2 != 17#5) && (r2 != 18#5) && (r2 != 19#5)) = true := by
      decide +kernel
    simp only [Bool.and_eq_true, bne_iff_ne] at h0
    rcases h0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [← hpc]
  exact OnlineSExec.single hio him him hpre

/-! ## 4. Compositional `LeakSafe onlineSComputeLeak` Certificate -/

private theorem isPureOnlineSPc_word {sw : Nat} (h : sw < 825 ∨ (840 ≤ sw ∧ sw < 853)) :
    IsPureOnlineSPc (BitVec.ofNat 32 (4 * sw)) := by
  have hdiv : (BitVec.ofNat 32 (4 * sw)).toNat / 4 = sw := by simp; omega
  have hmod : (BitVec.ofNat 32 (4 * sw)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨?_, Or.inl hmod⟩
  rw [hdiv]; unfold isPureOnlineSWordIdx
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  omega

private theorem stackStoreSafe {idx : Nat} (hi : idx < 76) :
    0x0ed0 ≤ (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)).toNat ∧
    (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem leakSafe_wmac0 {sw : Nat} (h : sw + 5 ≤ 825) : LeakSafe (wmac0Leak (4 * sw)) := by
  refine ⟨fun pc sz hm => ?_, fun a mw hm => by simp [wmac0Leak] at hm⟩
  simp only [wmac0Leak, List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact isPureOnlineSPc_word (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 1) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 2) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 3) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 4) (Or.inl (by omega))

private theorem leakSafe_wmac {sw : Nat} (h : sw + 8 ≤ 825) : LeakSafe (wmacLeak (4 * sw)) := by
  refine ⟨fun pc sz hm => ?_, fun a mw hm => by simp [wmacLeak] at hm⟩
  simp only [wmacLeak, List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact isPureOnlineSPc_word (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 1) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 2) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 3) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 4) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 5) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 6) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 7) (Or.inl (by omega))

private theorem leakSafe_fetch2 {sw : Nat} (h : sw + 2 ≤ 825) : LeakSafe (fetch2Leak (4 * sw)) := by
  refine ⟨fun pc sz hm => ?_, fun a mw hm => by simp [fetch2Leak] at hm⟩
  simp only [fetch2Leak, List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact isPureOnlineSPc_word (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 1) (Or.inl (by omega))

private theorem leakSafe_fetch3 {sw : Nat} (h : sw + 3 ≤ 825) : LeakSafe (fetch3Leak (4 * sw)) := by
  refine ⟨fun pc sz hm => ?_, fun a mw hm => by simp [fetch3Leak] at hm⟩
  simp only [fetch3Leak, List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact isPureOnlineSPc_word (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 1) (Or.inl (by omega))
  · simpa [Nat.mul_add] using isPureOnlineSPc_word (sw := sw + 2) (Or.inl (by omega))

private def checkLeakEventSafe : LeakEvent 32 → Bool
  | .fetch pc _ => decide (IsPureOnlineSPc pc)
  | .store a _ => decide (0x0ed0 ≤ a.toNat ∧ a.toNat < 0x1000)
  | _ => true

private theorem leakSafe_of_all {L : LeakTrace 32} (h : L.all checkLeakEventSafe = true) :
    LeakSafe L :=
  ⟨fun _ _ hm => of_decide_eq_true (List.all_eq_true.mp h _ hm),
   fun _ _ hm => of_decide_eq_true (List.all_eq_true.mp h _ hm)⟩

private theorem leakSafe_fetch_store {pc : BitVec 32} {sz idx : Nat}
    (hp : IsPureOnlineSPc pc) (hi : idx < 76) :
    LeakSafe [.fetch pc sz, .store (0x0ed0#32 + BitVec.ofNat 32 (4 * idx)) .W32] := by
  refine ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq, reduceCtorEq] at hm
    rcases hm with ⟨rfl, _⟩; exact hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or,
      LeakEvent.store.injEq, reduceCtorEq] at hm
    rcases hm with ⟨rfl, _⟩; exact stackStoreSafe hi

private theorem leakSafe_p1Step {sw oIdx bIdx j : Nat} (h : sw + 31 ≤ 825) (ho : oIdx + j < 76) :
    LeakSafe (p1StepLeak sw oIdx bIdx j) := by
  unfold p1StepLeak
  refine leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append ?_
    (leakSafe_wmac0 (sw := sw + 1) (by omega)))
    (leakSafe_fetch_store (isPureOnlineSPc_word (Or.inl (by omega))) ho))
    (leakSafe_wmac (sw := sw + 7) (by omega)))
    (leakSafe_wmac (sw := sw + 15) (by omega))) (leakSafe_wmac (sw := sw + 23) (by omega))
  refine ⟨fun pc sz hm => ?_, fun _ _ hm => by simp at hm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq, reduceCtorEq] at hm
  rcases hm with ⟨rfl, _⟩; exact isPureOnlineSPc_word (Or.inl (by omega))

private theorem leakSafe_p2Step {sw oIdx bIdx j : Nat} (h : sw + 35 ≤ 825) (ho : oIdx + j < 76) :
    LeakSafe (p2StepLeak sw oIdx bIdx j) := by
  unfold p2StepLeak
  refine leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append ?_
    (leakSafe_wmac (sw := sw + 2) (by omega)))
    (leakSafe_fetch_store (isPureOnlineSPc_word (Or.inl (by omega))) ho))
    (leakSafe_wmac (sw := sw + 11) (by omega)))
    (leakSafe_wmac (sw := sw + 19) (by omega))) (leakSafe_wmac (sw := sw + 27) (by omega))
  refine ⟨fun pc sz hm => ?_, fun _ _ hm => by simp at hm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, false_or,
    LeakEvent.fetch.injEq, reduceCtorEq] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact isPureOnlineSPc_word (Or.inl (by omega))

private theorem leakSafe_p1_4x {oIdx bIdx : Nat} {ra : BitVec 32} (ho : oIdx + 4 ≤ 76) :
    LeakSafe (p1_4x_leak oIdx bIdx ra) := by
  unfold p1_4x_leak
  exact leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
    (leakSafe_p1Step (by omega) (by omega)) (leakSafe_p1Step (by omega) (by omega)))
    (leakSafe_p1Step (by omega) (by omega))) (leakSafe_p1Step (by omega) (by omega)))
    (leakSafe_of_all (by
      simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide))

private theorem leakSafe_p2_4x {oIdx bIdx : Nat} {ra : BitVec 32} (ho : oIdx + 4 ≤ 76) :
    LeakSafe (p2_4x_leak oIdx bIdx ra) := by
  unfold p2_4x_leak
  exact leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
    (leakSafe_p2Step (by omega) (by omega)) (leakSafe_p2Step (by omega) (by omega)))
    (leakSafe_p2Step (by omega) (by omega))) (leakSafe_p2Step (by omega) (by omega)))
    (leakSafe_of_all (by
      simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide))

private theorem leakSafe_mul_8x8_mac {aIdx bIdx : Nat} {mode : Bool} {ra : BitVec 32} :
    LeakSafe (mul_8x8_mac_leak aIdx bIdx mode ra) := by
  unfold mul_8x8_mac_leak
  refine leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
    (leakSafe_append (leakSafe_of_all (by
      simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide)) ?_)
    (leakSafe_of_all (by
      simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide)))
    (leakSafe_p2_4x (by omega))) (leakSafe_of_all (by decide))) (leakSafe_p2_4x (by omega)))
    (leakSafe_of_all (by
      simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide))
  cases mode
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
      (leakSafe_of_all (by decide)) (leakSafe_p1_4x (by omega))) (leakSafe_of_all (by decide)))
      (leakSafe_p1_4x (by omega))) (leakSafe_of_all (by decide))
  · simp only [↓reduceIte]
    exact leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_of_all (by decide))
      (leakSafe_p2_4x (by omega))) (leakSafe_of_all (by decide))) (leakSafe_p2_4x (by omega))

private theorem leakSafe_csub_N_9 {ra : BitVec 32} : LeakSafe (csub_N_9_leak ra) := by
  have hMem : ∀ sw idx, sw + 7 ≤ 825 → idx < 8 → LeakSafe (csubNMemLeak sw idx) :=
      fun sw idx h1 h2 => by
    refine ⟨fun pc sz hm => ?_, fun a mw hm => ?_⟩
    · simp only [csubNMemLeak, List.mem_cons, List.not_mem_nil, or_false, false_or,
        LeakEvent.fetch.injEq, reduceCtorEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      all_goals exact isPureOnlineSPc_word (Or.inl (by omega))
    · simp only [csubNMemLeak, List.mem_cons, List.not_mem_nil, or_false, false_or,
        LeakEvent.store.injEq, reduceCtorEq] at hm
      rcases hm with ⟨rfl, _⟩; exact stackStoreSafe (by omega)
  have hFf : ∀ sw idx, sw + 7 ≤ 825 → idx < 8 → LeakSafe (csubNFfLeak sw idx) :=
      fun sw idx h1 h2 => by
    refine ⟨fun pc sz hm => ?_, fun a mw hm => ?_⟩
    · simp only [csubNFfLeak, List.mem_cons, List.not_mem_nil, or_false,
        LeakEvent.fetch.injEq, reduceCtorEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      all_goals exact isPureOnlineSPc_word (Or.inl (by omega))
    · simp only [csubNFfLeak, List.mem_cons, List.not_mem_nil, or_false, false_or,
        LeakEvent.store.injEq, reduceCtorEq] at hm
      rcases hm with ⟨rfl, _⟩; exact stackStoreSafe (by omega)
  have hSel : ∀ sw idx, sw + 4 ≤ 825 → (idx = 5 → sw = 388) → LeakSafe (cselNRegLeak sw idx) :=
    fun sw idx h1 h5 => by
      unfold cselNRegLeak
      refine leakSafe_append ?_ ⟨fun pc sz hm => ?_, fun _ _ hm => by simp at hm⟩
      · by_cases hi5 : idx = 5
        · subst hi5; have := h5 rfl; subst this
          exact leakSafe_of_all (by decide)
        · have hb : (idx == 5) = false := beq_false_of_ne hi5
          refine ⟨fun pc sz hm => ?_, fun _ _ hm => by simp [hb] at hm⟩
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
            LeakEvent.fetch.injEq, reduceCtorEq] at hm
          rcases hm with ⟨rfl, _⟩; exact isPureOnlineSPc_word (Or.inl (by omega))
      · simp only [List.mem_cons, List.not_mem_nil, or_false, LeakEvent.fetch.injEq] at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact isPureOnlineSPc_word (Or.inl (by omega))
  unfold csub_N_9_leak
  repeat (refine leakSafe_append ?_ ?_)
  all_goals
    first
    | exact hMem _ _ (by omega) (by omega)
    | exact hFf _ _ (by omega) (by omega)
    | exact hSel _ _ (by omega) (by omega)
    | exact leakSafe_of_all (by
        simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide)

private theorem leakSafe_barrettStep1 : LeakSafe barrettStep1Leak := by
  unfold barrettStep1Leak
  exact leakSafe_append (leakSafe_append (leakSafe_of_all (by decide)) (leakSafe_p1_4x (by omega)))
    (leakSafe_of_all (by decide))

private theorem leakSafe_barrettStep2 : LeakSafe barrettStep2Leak := by
  unfold barrettStep2Leak
  refine leakSafe_append ?_ ?_
  · unfold barrettStep2LoLeak
    repeat (refine leakSafe_append ?_ ?_)
    all_goals first
      | exact leakSafe_fetch2 (by omega)
      | exact leakSafe_fetch3 (by omega)
      | exact leakSafe_of_all (by decide)
  · unfold barrettStep2HiLeak
    repeat (refine leakSafe_append ?_ ?_)
    all_goals first
      | exact leakSafe_fetch2 (by omega)
      | exact leakSafe_fetch3 (by omega)
      | exact leakSafe_of_all (by decide)

private theorem leakSafe_barrettStep3 : LeakSafe barrettStep3Leak := by
  unfold barrettStep3Leak
  repeat (refine leakSafe_append ?_ ?_)
  all_goals
    first
    | exact leakSafe_p1_4x (by omega)
    | exact leakSafe_p1Step (by omega) (by omega)
    | exact leakSafe_wmac0 (by omega)
    | exact leakSafe_wmac (by omega)
    | exact leakSafe_fetch3 (by omega)
    | exact leakSafe_of_all (by decide)

private theorem leakSafe_barrettStep4 : LeakSafe barrettStep4Leak := by
  unfold barrettStep4Leak
  refine leakSafe_append (leakSafe_append (leakSafe_of_all (by decide)) ?_) ?_
  · unfold barrettStep4MidLeak
    repeat (refine leakSafe_append ?_ ?_)
    all_goals first
      | exact leakSafe_fetch2 (by omega)
      | exact leakSafe_fetch3 (by omega)
      | exact leakSafe_of_all (by decide)
  · unfold barrettStep4HiLeak
    repeat (refine leakSafe_append ?_ ?_)
    all_goals first
      | exact leakSafe_fetch2 (by omega)
      | exact leakSafe_fetch3 (by omega)
      | exact leakSafe_of_all (by decide)

private theorem leakSafe_barrettStep5 {outIdx : Nat} {ra : BitVec 32} (ho : outIdx + 8 ≤ 76) :
    LeakSafe (barrettStep5Leak outIdx ra) := by
  unfold barrettStep5Leak
  refine leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
    (leakSafe_of_all (by decide)) leakSafe_csub_N_9) (leakSafe_of_all (by decide)))
    leakSafe_csub_N_9) ?_
  refine ⟨fun pc sz hm => ?_, fun a mw hm => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or,
      LeakEvent.fetch.injEq, reduceCtorEq] at hm
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or,
      LeakEvent.store.injEq, reduceCtorEq] at hm
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact stackStoreSafe (by omega)

private theorem leakSafe_barrett_mod_n {outIdx : Nat} {ra : BitVec 32} (ho : outIdx + 8 ≤ 76) :
    LeakSafe (barrett_mod_n_leak outIdx ra) := by
  unfold barrett_mod_n_leak
  exact leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
    leakSafe_barrettStep1 leakSafe_barrettStep2) leakSafe_barrettStep3) leakSafe_barrettStep4)
    (leakSafe_barrettStep5 ho)

theorem leakSafe_onlineSComputeLeak : LeakSafe onlineSComputeLeak := by
  unfold onlineSComputeLeak
  exact leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append (leakSafe_append
    (leakSafe_append (leakSafe_append (leakSafe_of_all (by decide)) leakSafe_mul_8x8_mac)
      (leakSafe_of_all (by decide))) (leakSafe_barrett_mod_n (by omega)))
    (leakSafe_of_all (by decide))) leakSafe_mul_8x8_mac) (leakSafe_of_all (by decide)))
    (leakSafe_barrett_mod_n (by omega))

/-! ## 5. Full `p256_1core_online_s` Driver Phases (`_start` → `.Lpop_in` → `.Lpush_s` → Halt) -/

private def startImg : ByteArray := onlineSSliceImg 0 2
private def mainPreImg : ByteArray := onlineSSliceImg 825 14
private def mainPostImg : ByteArray := onlineSSliceImg 854 13

private theorem startImg_size : startImg.size = 8 := onlineSSliceImg_size (by decide)
private theorem mainPreImg_size : mainPreImg.size = 56 := onlineSSliceImg_size (by decide)
private theorem mainPostImg_size : mainPostImg.size = 52 := onlineSSliceImg_size (by decide)

private noncomputable def startTable : List (Nat × Nat × Instr) :=
  [ (0x0000, 4, ⟨.LUI .x2 (.int64 1)⟩)
  , (0x0004, 4, ⟨.JAL .x0 (.int64 3296)⟩) ]

private noncomputable def mainPreTable : List (Nat × Nat × Instr) :=
  [ (0x0ce4, 4, ⟨.ADDI .x2 .x2 (.int64 (-304))⟩)
  , (0x0ce8, 4, ⟨.ADDI .x10 .x2 (.int64 0)⟩)
  , (0x0cec, 4, ⟨.ADDI .x11 .x0 (.int64 8)⟩)
  , (0x0cf4, 4, ⟨.SW .x13 { base := .x10, offset := .int64 176 }⟩)
  , (0x0cfc, 4, ⟨.SW .x13 { base := .x10, offset := .int64 144 }⟩)
  , (0x0d04, 4, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (0x0d0c, 4, ⟨.SW .x13 { base := .x10, offset := .int64 208 }⟩)
  , (0x0d10, 4, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (0x0d14, 4, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)
  , (0x0d18, 4, ⟨.BNE .x11 .x0 (.int64 (-40))⟩) ]

private noncomputable def mainPostTable : List (Nat × Nat × Instr) :=
  [ (0x0d58, 4, ⟨.LW .x14 { base := .x2, offset := .int64 288 }⟩)
  , (0x0d5c, 4, ⟨.SUB .x13 .x13 .x14⟩)
  , (0x0d60, 4, ⟨.SLLI .x13 .x13 2⟩)
  , (0x0d64, 4, ⟨.SRLI .x13 .x13 2⟩)
  , (0x0d68, 4, ⟨.ADDI .x10 .x2 (.int64 144)⟩)
  , (0x0d6c, 4, ⟨.ADDI .x11 .x0 (.int64 8)⟩)
  , (0x0d70, 4, ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩)
  , (0x0d78, 4, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (0x0d7c, 4, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩)
  , (0x0d80, 4, ⟨.BNE .x11 .x0 (.int64 (-16))⟩)
  , (0x0d88, 4, ⟨.ADDI .x2 .x2 (.int64 304)⟩) ]

private theorem startTable_ok : checkDecodedTable startImg 0#32 startTable = true := by
  decide +kernel
private theorem mainPreTable_ok : checkDecodedTable mainPreImg 0x0ce4#32 mainPreTable = true := by
  decide +kernel
private theorem mainPostTable_ok :
    checkDecodedTable mainPostImg 0x0d58#32 mainPostTable = true := by
  decide +kernel

private theorem ioMvs_ok :
    checkIoMv 828 .x13 (fifoReg 0) = true ∧ checkIoMv 830 .x13 (fifoReg 1) = true ∧
    checkIoMv 832 .x13 (fifoReg 2) = true ∧ checkIoMv 834 .x13 (fifoReg 3) = true ∧
    checkIoMv 839 .x10 .x31 = true ∧ checkIoMv 853 .x13 .x31 = true ∧
    checkIoMv 861 (fifoReg 2) .x14 = true ∧ checkIoMv 865 (fifoReg 3) .x13 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Phase 1 (`_start` + `main` prologue, `0x0000..0x0cf0`, 5 steps):
`lui sp, 1; j main; addi sp, sp, -304; mv a0, sp; li a1, 8`. -/
private theorem onlineS_prologue_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st₀ : Fin 76 → BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : OnlineSImemLoaded sh₀.imems)
    (hst : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st₀) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 5 →
        OnlineSExec c₀ sh₀ clks c₁ sh₁ [] [0x0000#32, 0x0004#32, 0x0ce4#32, 0x0ce8#32, 0x0cec#32]) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x0cf0#32 ∧
      c₁.regs.get .x2 = 0x0ed0#32 ∧ c₁.regs.get .x10 = 0x0ed0#32 ∧ c₁.regs.get .x11 = 8#32 ∧
      OnlineSImemLoaded sh₁.imems ∧ readBioWords 0 sh₁ 0x0ed0#32 76 = List.ofFn st₀ ∧
      sh₁.fifos = sh₀.fifos := by
  have s0 := ct_step_imm (img := startImg) (baseAddr := 0#32) (pc := 0x0000) (sz := 4)
    (op := .LUI .x2 (.int64 1)) (rd := .x2)
    (d := ⟨c₀.toScratchRegFile, mkOnlineSMem st₀, {}⟩) (v := 0x1000#32) (by omega)
    (fetchDecode_of_table startTable_ok (by simp [startTable]))
    (Or.inr (Or.inl ⟨1, rfl, by decide⟩))
  let r0 := c₀.toScratchRegFile.set .x2 0x1000#32
  have s1 := ct_step_jal (img := startImg) (baseAddr := 0#32) (pc := 0x0004) (sz := 4)
    (rd := .x0) (imm := 3296)
    (d := ⟨r0, mkOnlineSMem st₀, {}⟩) (tgt := 0x0ce4) (by omega) (by decide) (by decide)
    (fetchDecode_of_table startTable_ok (by simp [startTable])) (by decide)
  have hr0x0 : r0.set .x0 (BitVec.ofNat 32 (4 + 4)) = r0 := rfl
  rw [hr0x0] at s1
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, _⟩ :=
    onlineSExec_of_ctReach (st := st₀) (st' := st₀) (regs' := r0) (pc₀ := 0) (pc₁ := 0x0ce4)
      (by rw [onlineSSliceImg_size (by decide)]; decide) (by decide) (by decide) (by decide)
      hnt hnp hpc him (onlineSSlice_codeMatches him (by decide)) hst (s0.trans s1)
      (leakSafe_of_all (by decide))
  have hspA : cA.toScratchRegFile.get .x2 = 0x1000#32 := by
    rw [cA.toScratchRegFile_get_lt16 (by decide), hregA .x2 (by decide)]
    exact RegFile.get_set_same _ (by decide) _
  have s2 := ct_step_imm (img := mainPreImg) (baseAddr := 0x0ce4#32) (pc := 0x0ce4) (sz := 4)
    (op := .ADDI .x2 .x2 (.int64 (-304))) (rd := .x2)
    (d := ⟨cA.toScratchRegFile, mkOnlineSMem st₀, {}⟩) (v := 0x0ed0#32) (by omega)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable]))
    (Or.inl ⟨.x2, -304, rfl, by rw [hspA]; decide⟩)
  let r2 := cA.toScratchRegFile.set .x2 0x0ed0#32
  have s3 := ct_step_imm (img := mainPreImg) (baseAddr := 0x0ce4#32) (pc := 0x0ce8) (sz := 4)
    (op := .ADDI .x10 .x2 (.int64 0)) (rd := .x10)
    (d := ⟨r2, mkOnlineSMem st₀, {}⟩) (v := 0x0ed0#32) (by omega)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable]))
    (Or.inl ⟨.x2, 0, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let r3 := r2.set .x10 0x0ed0#32
  have s4 := ct_step_imm (img := mainPreImg) (baseAddr := 0x0ce4#32) (pc := 0x0cec) (sz := 4)
    (op := .ADDI .x11 .x0 (.int64 8)) (rd := .x11)
    (d := ⟨r3, mkOnlineSMem st₀, {}⟩) (v := 8#32) (by omega)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable]))
    (Or.inl ⟨.x0, 8, rfl, rfl⟩)
  let r4 := r3.set .x11 8#32
  obtain ⟨cB, shB, hExB, hntB, hnpB, hpcB, hregB, _, _, himB, hstB, hfifB, _⟩ :=
    onlineSExec_of_ctReach (st := st₀) (st' := st₀) (regs' := r4) (pc₀ := 0x0ce4) (pc₁ := 0x0cf0)
      (by rw [onlineSSliceImg_size (by decide)]; decide) (by decide) (by decide) (by decide)
      hntA hnpA hpcA himA (onlineSSlice_codeMatches himA (by decide)) hstA ((s2.trans s3).trans s4)
      (leakSafe_of_all (by decide))
  refine ⟨cB, shB, fun clks hcl => ?_, hntB, hnpB, hpcB, ?_, ?_, ?_, himB, hstB, hfifB.trans hfifA⟩
  · have hSp : clks = clks.take 2 ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
    have h1 := hExA (clks.take 2) (by simp [fetchPcsOfLeak, hcl])
    have h2 := hExB (clks.drop 2) (by simp [fetchPcsOfLeak, hcl])
    rw [hSp]; simpa [fetchPcsOfLeak] using h1.trans h2
  · rw [hregB .x2 (by decide)]; dsimp only [r4, r3, r2]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]
  · rw [hregB .x10 (by decide)]; dsimp only [r4, r3]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  · rw [hregB .x11 (by decide)]; exact RegFile.get_set_same r3 (by decide) _

/-- Shared 1-step `SW x13, off(x10)` helper inside `mainPreImg` (`.Lpop_in`). -/
private theorem onlineSExec_sw13_mainPre {c : BioCoreState} {sh : BioSharedState}
    {st : Fin 76 → BitVec 32} {pc : Nat} {off : Int64} {idx : Fin 76}
    (hpcLt : pc + 4 < 2 ^ 32) (hpcEven : pc % 2 = 0)
    (hpPure : IsPureOnlineSPc (BitVec.ofNat 32 pc))
    (hTab : (pc, 4, ⟨.SW .x13 { base := .x10, offset := .int64 off }⟩) ∈ mainPreTable)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (him : OnlineSImemLoaded sh.imems)
    (hst : readBioWords 0 sh 0x0ed0#32 76 = List.ofFn st)
    (haddr : c.regs.get .x10 + off.toBitVec.setWidth 32 =
      0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) :
    ∃ (c' : BioCoreState) (sh' : BioSharedState),
      (∀ clk : BitVec 30, OnlineSExec c sh [clk] c' sh' [] [BitVec.ofNat 32 pc]) ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 (pc + 4) ∧
      (∀ r : Reg, r.toNat < 16 → c'.regs.get r = c.regs.get r) ∧
      OnlineSImemLoaded sh'.imems ∧
      readBioWords 0 sh' 0x0ed0#32 76 = List.ofFn (stackSet st idx (c.regs.get .x13)) ∧
      sh'.fifos = sh.fifos := by
  have hstStep := ct_step_sw_stack (img := mainPreImg) (baseAddr := 0x0ce4#32)
    (regs := c.toScratchRegFile) (st := st) (csrs := {}) (pc := pc) (sz := 4) (idx := idx)
    hpcLt (fetchDecode_of_table mainPreTable_ok hTab)
    (by rw [c.toScratchRegFile_get_lt16 (by decide)]; exact haddr)
  rw [c.toScratchRegFile_get_lt16 (by decide)] at hstStep
  have hSafe : LeakSafe [.fetch (BitVec.ofNat 32 pc) 4,
      .store (0x0ed0#32 + BitVec.ofNat 32 (4 * idx.val)) .W32] :=
    leakSafe_fetch_store hpPure idx.isLt
  obtain ⟨c', sh', hEx, hnt', hnp', hpc', hreg', _, _, him', hst', hfif', _⟩ :=
    onlineSExec_of_ctReach (st := st) (st' := stackSet st idx (c.regs.get .x13))
      (regs' := c.toScratchRegFile) (pc₀ := pc) (pc₁ := pc + 4)
      (by rw [onlineSSliceImg_size (by decide)]; decide) (by omega) hpcEven hpcLt hnt hnp hpc him
      (onlineSSlice_codeMatches him (by decide)) hst hstStep hSafe
  refine ⟨c', sh', fun clk => by simpa [fetchPcsOfLeak] using hEx [clk] rfl,
    hnt', hnp', hpc', fun r hr => (hreg' r hr).trans (c.toScratchRegFile_get_lt16 hr),
    him', hst', hfif'⟩

def popIterPcs : List (BitVec 32) :=
  [ 0x0cf0#32, 0x0cf4#32, 0x0cf8#32, 0x0cfc#32, 0x0d00#32, 0x0d04#32
  , 0x0d08#32, 0x0d0c#32, 0x0d10#32, 0x0d14#32, 0x0d18#32 ]

/-- One iteration `k < 8` of `.Lpop_in` (`0x0cf0..0x0d1c`, 11 steps). -/
private theorem onlineS_pop_iter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st₀ : Fin 76 → BitVec 32} {k : Nat} (hk : k < 8)
    {r0 d0 z0 k0 : BitVec 32} {rR dR zR kR : List (BitVec 32)}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0cf0#32)
    (hsp : c₀.regs.get .x2 = 0x0ed0#32)
    (ha0 : c₀.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * k))
    (ha1 : c₀.regs.get .x11 = BitVec.ofNat 32 (8 - k))
    (him : OnlineSImemLoaded sh₀.imems)
    (hst : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st₀)
    (hF0 : (sh₀.fifos.get 0).entries = r0 :: rR) (hF1 : (sh₀.fifos.get 1).entries = d0 :: dR)
    (hF2 : (sh₀.fifos.get 2).entries = z0 :: zR) (hF3 : (sh₀.fifos.get 3).entries = k0 :: kR) :
    let st' := stackSet (stackSet (stackSet (stackSet st₀ ⟨44 + k, by omega⟩ r0)
      ⟨36 + k, by omega⟩ d0) ⟨k, by omega⟩ z0) ⟨52 + k, by omega⟩ k0
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (ops : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length = 11 →
        OnlineSExec c₀ sh₀ clks c₁ sh₁ ops popIterPcs) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.pc = (if k + 1 < 8 then 0x0cf0#32 else 0x0d1c#32) ∧
      c₁.regs.get .x2 = 0x0ed0#32 ∧
      c₁.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * (k + 1)) ∧
      c₁.regs.get .x11 = BitVec.ofNat 32 (8 - (k + 1)) ∧
      OnlineSImemLoaded sh₁.imems ∧ readBioWords 0 sh₁ 0x0ed0#32 76 = List.ofFn st' ∧
      (sh₁.fifos.get 0).entries = rR ∧ (sh₁.fifos.get 1).entries = dR ∧
      (sh₁.fifos.get 2).entries = zR ∧ (sh₁.fifos.get 3).entries = kR := by
  have hPopEnt : ∀ (f : BioFifo) (x : BitVec 32) (xs : List (BitVec 32)),
      f.entries = x :: xs → f.pop.2.entries = xs := fun f x xs he => by
    cases f; simp only at he; simp [BioFifo.pop, he]
  have ⟨hM0, hM1, hM2, hM3, _, _, _, _⟩ := ioMvs_ok
  -- 1. pop FIFO0 -> x13, sw 176(a0)
  have hP0 := fun clk => onlineSExec_fifoPop_at (i := 828) (fid := 0) (rd := .x13) clk
    (by decide) hnt hnp hpc him hM0 (by decide) (by decide) hF0
  let c1a : BioCoreState := { c₀ with pc := 0x0cf4#32, regs := c₀.regs.set .x13 r0 }
  let sh1a : BioSharedState := { sh₀ with fifos := sh₀.fifos.set 0 (sh₀.fifos.get 0).pop.2 }
  have hst1a : readBioWords 0 sh1a 0x0ed0#32 76 = List.ofFn st₀ := hst
  have ha0_1a : c1a.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * k) := by
    dsimp only [c1a]; rw [BioRegs.get_set_of_ne _ (by decide), ha0]
  obtain ⟨c1b, sh1b, hS1, hnt1b, hnp1b, hpc1b, hreg1b, him1b, hst1b, hfif1b⟩ :=
    onlineSExec_sw13_mainPre (c := c1a) (sh := sh1a) (st := st₀) (pc := 0x0cf4) (off := 176)
      (idx := ⟨44 + k, by omega⟩) (by decide) (by decide) (by decide) (by simp [mainPreTable])
      hnt hnp rfl him hst1a (by rw [ha0_1a]; wnf_omega)
  have hr13_1a : c1a.regs.get .x13 = r0 :=
    BioRegs.get_set_same c₀.regs (r := .x13) (by decide) (by decide) r0
  rw [hr13_1a] at hst1b
  let st1 := stackSet st₀ ⟨44 + k, by omega⟩ r0
  -- 2. pop FIFO1 -> x13, sw 144(a0)
  have hF1_1b : (sh1b.fifos.get 1).entries = d0 :: dR := by
    rw [hfif1b]; dsimp only [sh1a]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF1
  have hP1 := fun clk => onlineSExec_fifoPop_at (i := 830) (fid := 1) (rd := .x13) clk
    (by decide) hnt1b hnp1b hpc1b him1b hM1 (by decide) (by decide) hF1_1b
  let c2a : BioCoreState := { c1b with pc := 0x0cfc#32, regs := c1b.regs.set .x13 d0 }
  let sh2a : BioSharedState := { sh1b with fifos := sh1b.fifos.set 1 (sh1b.fifos.get 1).pop.2 }
  have ha0_2a : c2a.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * k) := by
    dsimp only [c2a]; rw [BioRegs.get_set_of_ne _ (by decide), hreg1b .x10 (by decide), ha0_1a]
  obtain ⟨c2b, sh2b, hS2, hnt2b, hnp2b, hpc2b, hreg2b, him2b, hst2b, hfif2b⟩ :=
    onlineSExec_sw13_mainPre (c := c2a) (sh := sh2a) (st := st1) (pc := 0x0cfc) (off := 144)
      (idx := ⟨36 + k, by omega⟩) (by decide) (by decide) (by decide) (by simp [mainPreTable])
      hnt1b hnp1b rfl him1b hst1b (by rw [ha0_2a]; wnf_omega)
  have hr13_2a : c2a.regs.get .x13 = d0 :=
    BioRegs.get_set_same c1b.regs (r := .x13) (by decide) (by decide) d0
  rw [hr13_2a] at hst2b
  let st2 := stackSet st1 ⟨36 + k, by omega⟩ d0
  -- 3. pop FIFO2 -> x13, sw 0(a0)
  have hF2_2b : (sh2b.fifos.get 2).entries = z0 :: zR := by
    rw [hfif2b]; dsimp only [sh2a]; rw [Vec4.get_set_of_ne _ (by decide), hfif1b]
    dsimp only [sh1a]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF2
  have hP2 := fun clk => onlineSExec_fifoPop_at (i := 832) (fid := 2) (rd := .x13) clk
    (by decide) hnt2b hnp2b hpc2b him2b hM2 (by decide) (by decide) hF2_2b
  let c3a : BioCoreState := { c2b with pc := 0x0d04#32, regs := c2b.regs.set .x13 z0 }
  let sh3a : BioSharedState := { sh2b with fifos := sh2b.fifos.set 2 (sh2b.fifos.get 2).pop.2 }
  have ha0_3a : c3a.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * k) := by
    dsimp only [c3a]; rw [BioRegs.get_set_of_ne _ (by decide), hreg2b .x10 (by decide), ha0_2a]
  obtain ⟨c3b, sh3b, hS3, hnt3b, hnp3b, hpc3b, hreg3b, him3b, hst3b, hfif3b⟩ :=
    onlineSExec_sw13_mainPre (c := c3a) (sh := sh3a) (st := st2) (pc := 0x0d04) (off := 0)
      (idx := ⟨k, by omega⟩) (by decide) (by decide) (by decide) (by simp [mainPreTable])
      hnt2b hnp2b rfl him2b hst2b (by rw [ha0_3a]; wnf_omega)
  have hr13_3a : c3a.regs.get .x13 = z0 :=
    BioRegs.get_set_same c2b.regs (r := .x13) (by decide) (by decide) z0
  rw [hr13_3a] at hst3b
  let st3 := stackSet st2 ⟨k, by omega⟩ z0
  -- 4. pop FIFO3 -> x13, then 4 steps: sw 208(a0); addi a0, +4; addi a1, -1; bnez a1, -40
  have hF3_3b : (sh3b.fifos.get 3).entries = k0 :: kR := by
    rw [hfif3b]; dsimp only [sh3a]; rw [Vec4.get_set_of_ne _ (by decide), hfif2b]
    dsimp only [sh2a]; rw [Vec4.get_set_of_ne _ (by decide), hfif1b]
    dsimp only [sh1a]; rw [Vec4.get_set_of_ne _ (by decide)]; exact hF3
  have hP3 := fun clk => onlineSExec_fifoPop_at (i := 834) (fid := 3) (rd := .x13) clk
    (by decide) hnt3b hnp3b hpc3b him3b hM3 (by decide) (by decide) hF3_3b
  let c4a : BioCoreState := { c3b with pc := 0x0d0c#32, regs := c3b.regs.set .x13 k0 }
  let sh4a : BioSharedState := { sh3b with fifos := sh3b.fifos.set 3 (sh3b.fifos.get 3).pop.2 }
  have hreg4a : ∀ r : Reg, r.toNat < 16 → r ≠ .x13 → c4a.regs.get r = c₀.regs.get r :=
      fun r hr h13 => by
    dsimp only [c4a]; rw [BioRegs.get_set_of_ne _ h13.symm, hreg3b r hr]
    dsimp only [c3a]; rw [BioRegs.get_set_of_ne _ h13.symm, hreg2b r hr]
    dsimp only [c2a]; rw [BioRegs.get_set_of_ne _ h13.symm, hreg1b r hr]
    dsimp only [c1a]; rw [BioRegs.get_set_of_ne _ h13.symm]
  have sA := ct_step_sw_stack (img := mainPreImg) (baseAddr := 0x0ce4#32)
    (regs := c4a.toScratchRegFile) (st := st3) (csrs := {}) (pc := 0x0d0c) (sz := 4)
    (rs2 := .x13) (base := .x10) (off := 208) (idx := ⟨52 + k, by omega⟩) (by omega)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable]))
    (by
      rw [c4a.toScratchRegFile_get_lt16 (by decide), hreg4a .x10 (by decide) (by decide), ha0]
      wnf_omega)
  have hr13_4a : c4a.toScratchRegFile.get .x13 = k0 := by
    rw [c4a.toScratchRegFile_get_lt16 (by decide)]
    exact BioRegs.get_set_same c3b.regs (r := .x13) (by decide) (by decide) k0
  rw [hr13_4a] at sA
  let st4 := stackSet st3 ⟨52 + k, by omega⟩ k0
  have sB := ct_step_imm (img := mainPreImg) (baseAddr := 0x0ce4#32) (pc := 0x0d10) (sz := 4)
    (op := .ADDI .x10 .x10 (.int64 4)) (rd := .x10)
    (d := ⟨c4a.toScratchRegFile, mkOnlineSMem st4, {}⟩)
    (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * (k + 1))) (by omega)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable]))
    (Or.inl ⟨.x10, 4, rfl, by
      rw [c4a.toScratchRegFile_get_lt16 (by decide), hreg4a .x10 (by decide) (by decide), ha0]
      wnf_omega⟩)
  let rB := c4a.toScratchRegFile.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * (k + 1)))
  have sC := ct_step_imm (img := mainPreImg) (baseAddr := 0x0ce4#32) (pc := 0x0d14) (sz := 4)
    (op := .ADDI .x11 .x11 (.int64 (-1))) (rd := .x11)
    (d := ⟨rB, mkOnlineSMem st4, {}⟩) (v := BitVec.ofNat 32 (8 - (k + 1))) (by omega)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable]))
    (Or.inl ⟨.x11, -1, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), c4a.toScratchRegFile_get_lt16 (by decide),
        hreg4a .x11 (by decide) (by decide), ha1]; wnf_omega⟩)
  let rC := rB.set .x11 (BitVec.ofNat 32 (8 - (k + 1)))
  let taken : Bool := decide (k + 1 < 8)
  have hTaken : (rC.get .x11 != rC.get .x0) = taken := by
    rw [RegFile.get_set_same _ (by decide), show rC.get .x0 = 0#32 from rfl]
    dsimp only [taken]; by_cases hlt : k + 1 < 8
    · simp only [hlt, decide_true, bne_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; simp at this; omega
    · simp only [hlt, decide_false, bne_eq_false_iff_eq]
      apply BitVec.eq_of_toNat_eq; simp; omega
  have sD := ct_step_bne (img := mainPreImg) (baseAddr := 0x0ce4#32) (pc := 0x0d18) (sz := 4)
    (r1 := .x11) (r2 := .x0) (imm := -40) (d := ⟨rC, mkOnlineSMem st4, {}⟩)
    (tgt := 0x0cf0) (taken := taken) (by omega) (by decide) (by decide)
    (fetchDecode_of_table mainPreTable_ok (by simp [mainPreTable])) hTaken (by decide)
  have hSafe4 : LeakSafe ([.fetch 0x0d0c#32 4,
      .store (0x0ed0#32 + BitVec.ofNat 32 (4 * (52 + k))) .W32] ++
      [.fetch 0x0d10#32 4, .fetch 0x0d14#32 4, .fetch 0x0d18#32 4, .branch taken]) :=
    leakSafe_append (leakSafe_fetch_store (by decide) (by omega))
      (leakSafe_of_all (by
        simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide))
  have hCt4 := ((sA.trans sB).trans sC).trans sD
  simp only [List.append_assoc] at hCt4
  obtain ⟨c4b, sh4b, hS4, hnt4b, hnp4b, hpc4b, hreg4b, _, _, him4b, hst4b, hfif4b, _⟩ :=
    onlineSExec_of_ctReach (core₀ := c4a) (sh₀ := sh4a) (st := st3) (st' := st4) (regs' := rC)
      (pc₀ := 0x0d0c) (pc₁ := if taken then 0x0cf0 else 0x0d1c)
      (by rw [onlineSSliceImg_size (by decide)]; decide) (by decide) (by decide)
      (by cases taken <;> decide)
      hnt3b hnp3b rfl him3b (onlineSSlice_codeMatches him3b (by decide)) hst3b hCt4
      (by simpa [List.append_assoc] using hSafe4)
  refine ⟨c4b, sh4b, [.fifoPop 0 r0, .fifoPop 1 d0, .fifoPop 2 z0, .fifoPop 3 k0],
    fun clks hcl => ?_, hnt4b, hnp4b, ?_, ?_, ?_, ?_, him4b, hst4b, ?_, ?_, ?_, ?_⟩
  · match clks, hcl with
    | k0c :: k1c :: k2c :: k3c :: k4c :: k5c :: k6c :: rest, hcl =>
      have h4 := hS4 rest (by simp only [List.length_cons] at hcl; simp [fetchPcsOfLeak]; omega)
      have hAll := ((((((hP0 k0c).trans (hS1 k1c)).trans (hP1 k2c)).trans (hS2 k3c)).trans
        (hP2 k4c)).trans (hS3 k5c)).trans ((hP3 k6c).trans h4)
      simpa [popIterPcs, fetchPcsOfLeak, List.append_assoc] using hAll
  · rw [hpc4b]; dsimp only [taken]; by_cases hlt : k + 1 < 8 <;> simp [hlt]
  · rw [hreg4b .x2 (by decide)]; dsimp only [rC, rB]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      c4a.toScratchRegFile_get_lt16 (by decide), hreg4a .x2 (by decide) (by decide), hsp]
  · rw [hreg4b .x10 (by decide)]; dsimp only [rC, rB]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  · rw [hreg4b .x11 (by decide)]; exact RegFile.get_set_same rB (by decide) _
  · rw [hfif4b]; dsimp only [sh4a]; rw [Vec4.get_set_of_ne _ (by decide), hfif3b]
    dsimp only [sh3a]; rw [Vec4.get_set_of_ne _ (by decide), hfif2b]
    dsimp only [sh2a]; rw [Vec4.get_set_of_ne _ (by decide), hfif1b]
    dsimp only [sh1a]; rw [Vec4.get_set_same]; exact hPopEnt _ r0 rR hF0
  · rw [hfif4b]; dsimp only [sh4a]; rw [Vec4.get_set_of_ne _ (by decide), hfif3b]
    dsimp only [sh3a]; rw [Vec4.get_set_of_ne _ (by decide), hfif2b]
    dsimp only [sh2a]; rw [Vec4.get_set_same]; exact hPopEnt _ d0 dR hF1_1b
  · rw [hfif4b]; dsimp only [sh4a]; rw [Vec4.get_set_of_ne _ (by decide), hfif3b]
    dsimp only [sh3a]; rw [Vec4.get_set_same]; exact hPopEnt _ z0 zR hF2_2b
  · rw [hfif4b]; dsimp only [sh4a]; rw [Vec4.get_set_same]; exact hPopEnt _ k0 kR hF3_3b

private theorem onlineS_pop_loop_aux :
    ∀ (m k : Nat) (_hkm : k + m = 8)
      {c₀ : BioCoreState} {sh₀ : BioSharedState} {st₀ : Fin 76 → BitVec 32}
      {r d z kInv : List (BitVec 32)}
      (_hrL : r.length = m) (_hdL : d.length = m) (_hzL : z.length = m) (_hkL : kInv.length = m)
      (_hnt : c₀.trapped = false) (_hnp : c₀.pendingWb = none)
      (_hpc : c₀.pc = if 0 < m then 0x0cf0#32 else 0x0d1c#32)
      (_hsp : c₀.regs.get .x2 = 0x0ed0#32)
      (_ha0 : c₀.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * k))
      (_ha1 : c₀.regs.get .x11 = BitVec.ofNat 32 m)
      (_him : OnlineSImemLoaded sh₀.imems)
      (_hst : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st₀)
      (_hF0 : (sh₀.fifos.get 0).entries = r) (_hF1 : (sh₀.fifos.get 1).entries = d)
      (_hF2 : (sh₀.fifos.get 2).entries = z) (_hF3 : (sh₀.fifos.get 3).entries = kInv),
      ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (st₁ : Fin 76 → BitVec 32) (ops : List BioIoOp),
        (∀ clks : List (BitVec 30), clks.length = 11 * m →
          OnlineSExec c₀ sh₀ clks c₁ sh₁ ops (List.replicate m popIterPcs).flatten) ∧
        c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x0d1c#32 ∧
        c₁.regs.get .x2 = 0x0ed0#32 ∧ OnlineSImemLoaded sh₁.imems ∧
        readBioWords 0 sh₁ 0x0ed0#32 76 = List.ofFn st₁ ∧
        (∀ i : Fin 76, ¬(44 + k ≤ i.val ∧ i.val < 52) → ¬(36 + k ≤ i.val ∧ i.val < 44) →
          ¬(k ≤ i.val ∧ i.val < 8) → ¬(52 + k ≤ i.val ∧ i.val < 60) → st₁ i = st₀ i) ∧
        stackSlice st₁ (44 + k) m (by omega) = r ∧ stackSlice st₁ (36 + k) m (by omega) = d ∧
        stackSlice st₁ k m (by omega) = z ∧ stackSlice st₁ (52 + k) m (by omega) = kInv ∧
        (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
        (sh₁.fifos.get 2).entries = [] ∧ (sh₁.fifos.get 3).entries = []
  | 0, k, hkm, c₀, sh₀, st₀, r, d, z, kInv, hrL, hdL, hzL, hkL, hnt, hnp, hpc, hsp, _, _,
      him, hst, hF0, hF1, hF2, hF3 => by
    cases r <;> cases d <;> cases z <;> cases kInv
    all_goals try (simp at hrL hdL hzL hkL)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hpc
    refine ⟨c₀, sh₀, st₀, [], fun clks hcl => ?_, hnt, hnp, hpc, hsp, him, hst,
      fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, hF0, hF1, hF2, hF3⟩
    cases clks with
    | nil => exact ⟨CoreIoExec.refl 0 c₀ sh₀, fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact him, fun _ hj => nomatch hj⟩
    | cons _ _ => simp at hcl
  | m + 1, k, hkm, c₀, sh₀, st₀, r, d, z, kInv, hrL, hdL, hzL, hkL, hnt, hnp, hpc, hsp, ha0, ha1,
      him, hst, hF0, hF1, hF2, hF3 => by
    rcases r with _ | ⟨r0, rR⟩; · simp at hrL
    rcases d with _ | ⟨d0, dR⟩; · simp at hdL
    rcases z with _ | ⟨z0, zR⟩; · simp at hzL
    rcases kInv with _ | ⟨k0, kR⟩; · simp at hkL
    simp only [Nat.zero_lt_succ, ↓reduceIte] at hpc
    obtain ⟨cA, shA, opsA, hExA, hntA, hnpA, hpcA, hspA, ha0A, ha1A, himA, hstA,
      hF0A, hF1A, hF2A, hF3A⟩ :=
      onlineS_pop_iter_exec (hk := by omega) hnt hnp hpc hsp ha0
        (by rw [show 8 - k = m + 1 by omega]; exact ha1) him hst hF0 hF1 hF2 hF3
    let stA := stackSet (stackSet (stackSet (stackSet st₀ ⟨44 + k, by omega⟩ r0)
      ⟨36 + k, by omega⟩ d0) ⟨k, by omega⟩ z0) ⟨52 + k, by omega⟩ k0
    have hpcA' : cA.pc = if 0 < m then 0x0cf0#32 else 0x0d1c#32 := by
      rw [hpcA]; by_cases hm : 0 < m <;> simp [show k + 1 < 8 ↔ 0 < m by omega, hm]
    obtain ⟨cB, shB, stB, opsB, hExB, hntB, hnpB, hpcB, hspB, himB, hstB, hstFrB,
      hR', hD', hZ', hK', h0B, h1B, h2B, h3B⟩ :=
      onlineS_pop_loop_aux m (k + 1) (by omega) (c₀ := cA) (sh₀ := shA) (st₀ := stA)
        (by simp at hrL; omega) (by simp at hdL; omega)
        (by simp at hzL; omega) (by simp at hkL; omega)
        hntA hnpA hpcA' hspA ha0A (by rw [show 8 - (k + 1) = m by omega] at ha1A; exact ha1A)
        himA hstA hF0A hF1A hF2A hF3A
    have hSliceCons : ∀ (base : Nat) (hb : base + (m + 1) ≤ 76) (v : BitVec 32)
        (vs : List (BitVec 32)),
        stB ⟨base, by omega⟩ = v → stackSlice stB (base + 1) m (by omega) = vs →
        stackSlice stB base (m + 1) hb = v :: vs := fun base hb v vs hv hrest => by
      apply List.ext_getElem (by simp [stackSlice_length]; rw [← hrest, stackSlice_length])
      intro i hi _; rw [stackSlice_length] at hi; rw [stackSlice_getElem _ _ _ _ hi]
      cases i with
      | zero => simpa using hv
      | succ j =>
        have hj : j < m := by omega
        have := congrArg (fun l => l[j]?) hrest
        rw [List.getElem?_eq_getElem (by rw [stackSlice_length]; exact hj),
          stackSlice_getElem _ _ _ _ hj,
          List.getElem?_eq_getElem (by rw [← hrest, stackSlice_length]; exact hj)] at this
        simpa [show base + (j + 1) = base + 1 + j by omega] using Option.some.inj this
    refine ⟨cB, shB, stB, opsA ++ opsB, fun clks hcl => ?_, hntB, hnpB, hpcB, hspB, himB, hstB,
      fun i h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_, h0B, h1B, h2B, h3B⟩
    · have hSp : clks = clks.take 11 ++ clks.drop 11 := (List.take_append_drop 11 clks).symm
      rw [hSp, List.replicate_succ, List.flatten_cons]
      exact (hExA (clks.take 11) (by simp [hcl]; omega)).trans
        (hExB (clks.drop 11) (by simp [hcl]; omega))
    · rw [hstFrB i (by omega) (by omega) (by omega) (by omega)]
      simp only [stA]; repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
    · refine hSliceCons (44 + k) (by omega) r0 rR ?_ (by simpa [Nat.add_assoc] using hR')
      rw [hstFrB _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp only [stA]; repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
      exact stackSet_same ..
    · refine hSliceCons (36 + k) (by omega) d0 dR ?_ (by simpa [Nat.add_assoc] using hD')
      rw [hstFrB _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp only [stA]; repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
      exact stackSet_same ..
    · refine hSliceCons k (by omega) z0 zR ?_ hZ'
      rw [hstFrB _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simp only [stA]; repeat (rw [stackSet_ne _ (by simp only [ne_eq, Fin.ext_iff]; omega)])
      exact stackSet_same ..
    · refine hSliceCons (52 + k) (by omega) k0 kR ?_ (by simpa [Nat.add_assoc] using hK')
      rw [hstFrB _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      exact stackSet_same ..

def epiloguePrePushPcs : List (BitVec 32) :=
  [0x0d58#32, 0x0d5c#32, 0x0d60#32, 0x0d64#32, 0x0d68#32, 0x0d6c#32]

def pushIterPcs : List (BitVec 32) :=
  [0x0d70#32, 0x0d74#32, 0x0d78#32, 0x0d7c#32, 0x0d80#32]

private theorem cycle_delta_mask30 (startClk endClk : BitVec 30) :
    ((((0#2 ++ endClk) - (0#2 ++ startClk)) <<< 2).ushiftRight 2) = 0#2 ++ (endClk - startClk) := by
  have h1 : ∀ x : BitVec 32, ((x <<< 2).ushiftRight 2) = 0#2 ++ x.extractLsb' 0 30 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h30 : i < 30
    · simp only [h30, decide_true, ↓reduceIte, Bool.true_and, Nat.zero_add]
      have h32 : 2 + i < 32 := by omega
      have hge : ¬(2 + i < 2) := by omega
      simp [h32, hge, BitVec.getLsbD_eq_getElem hi]
    · have h32 : ¬(2 + i < 32) := by omega
      simp [h30, h32]
  have h2 : ((0#2 ++ endClk) - (0#2 ++ startClk)).extractLsb' 0 30 = endClk - startClk := by
    apply BitVec.eq_of_toNat_eq
    have hE : (0#2 ++ endClk).toNat = endClk.toNat := by wnf_omega
    have hS : (0#2 ++ startClk).toNat = startClk.toNat := by wnf_omega
    have he := endClk.isLt; have hs := startClk.isLt
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_sub, hE, hS]
    have hmul : (2 ^ 32 : Nat) = 4 * 2 ^ 30 := by decide
    have hmod : ∀ a : Nat, (a % (4 * 2 ^ 30)) % 2 ^ 30 = a % 2 ^ 30 := fun a =>
      Nat.mod_mod_of_dvd a ⟨4, Nat.mul_comm _ _⟩
    rw [hmul, hmod]
    have hadd : 4 * 2 ^ 30 - startClk.toNat + endClk.toNat =
        (2 ^ 30 - startClk.toNat + endClk.toNat) + 2 ^ 30 * 3 := by omega
    rw [hadd, Nat.add_mul_mod_self_left]
  rw [h1, h2]

/-- Epilogue pre-push (`0x0d58..0x0d70`, 6 steps): computes 30-bit cycle delta in `a3`,
sets `a0 = sp + 144` and `a1 = 8`. -/
private theorem onlineS_epilogue_pre_push_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 76 → BitVec 32} {startClk endClk : BitVec 30}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x0d58#32)
    (hsp : c₀.regs.get .x2 = 0x0ed0#32) (ha3 : c₀.regs.get .x13 = 0#2 ++ endClk)
    (h72 : st ⟨72, by decide⟩ = 0#2 ++ startClk)
    (him : OnlineSImemLoaded sh₀.imems)
    (hst : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 6 →
        OnlineSExec c₀ sh₀ clks c₁ sh₁ [] epiloguePrePushPcs) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x0d70#32 ∧
      c₁.regs.get .x2 = 0x0ed0#32 ∧ c₁.regs.get .x13 = 0#2 ++ (endClk - startClk) ∧
      c₁.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * 36) ∧ c₁.regs.get .x11 = 8#32 ∧
      OnlineSImemLoaded sh₁.imems ∧ readBioWords 0 sh₁ 0x0ed0#32 76 = List.ofFn st ∧
      sh₁.fifos = sh₀.fifos := by
  have s0 := ct_step_lw_stack (img := mainPostImg) (baseAddr := 0x0d58#32)
    (regs := c₀.toScratchRegFile) (st := st) (csrs := {}) (pc := 0x0d58) (sz := 4)
    (rd := .x14) (base := .x2) (off := 288) (idx := ⟨72, by decide⟩) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (by rw [c₀.toScratchRegFile_get_lt16 (by decide), hsp]; decide)
  rw [h72] at s0
  let r0 := c₀.toScratchRegFile.set .x14 (0#2 ++ startClk)
  let diff := (0#2 ++ endClk) - (0#2 ++ startClk)
  have s1 := ct_step_alu3 (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d5c) (sz := 4)
    (op := .SUB .x13 .x13 .x14) (rd := .x13)
    (d := ⟨r0, mkOnlineSMem st, {}⟩) (v := diff) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (Or.inr (Or.inl ⟨.x13, .x14, rfl, by
      rw [RegFile.get_set_of_ne _ (by decide), c₀.toScratchRegFile_get_lt16 (by decide), ha3,
        RegFile.get_set_same _ (by decide)]⟩))
  let r1 := r0.set .x13 diff
  have s2 := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d60) (sz := 4)
    (op := .SLLI .x13 .x13 2) (rd := .x13)
    (d := ⟨r1, mkOnlineSMem st, {}⟩) (v := diff <<< 2) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 2, rfl, by decide,
      by rw [RegFile.get_set_same _ (by decide)]⟩))))
  let r2 := r1.set .x13 (diff <<< 2)
  have s3 := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d64) (sz := 4)
    (op := .SRLI .x13 .x13 2) (rd := .x13)
    (d := ⟨r2, mkOnlineSMem st, {}⟩) (v := 0#2 ++ (endClk - startClk)) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, 2, rfl, by decide, by
      rw [RegFile.get_set_same _ (by decide)]; exact (cycle_delta_mask30 startClk endClk).symm⟩)))))
  let r3 := r2.set .x13 (0#2 ++ (endClk - startClk))
  have hr3_sp : r3.get .x2 = 0x0ed0#32 := by
    dsimp only [r3, r2, r1, r0]; repeat (rw [RegFile.get_set_of_ne _ (by decide)])
    rw [c₀.toScratchRegFile_get_lt16 (by decide), hsp]
  have s4 := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d68) (sz := 4)
    (op := .ADDI .x10 .x2 (.int64 144)) (rd := .x10)
    (d := ⟨r3, mkOnlineSMem st, {}⟩) (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * 36)) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (Or.inl ⟨.x2, 144, rfl, by rw [hr3_sp]; decide⟩)
  let r4 := r3.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * 36))
  have s5 := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d6c) (sz := 4)
    (op := .ADDI .x11 .x0 (.int64 8)) (rd := .x11)
    (d := ⟨r4, mkOnlineSMem st, {}⟩) (v := 8#32) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (Or.inl ⟨.x0, 8, rfl, rfl⟩)
  let r5 := r4.set .x11 8#32
  have hCt := ((((s0.trans s1).trans s2).trans s3).trans s4).trans s5
  simp only [List.append_assoc] at hCt
  obtain ⟨c₁, sh₁, hEx, hnt₁, hnp₁, hpc₁, hreg₁, _, _, him₁, hst₁, hfif₁, _⟩ :=
    onlineSExec_of_ctReach (st := st) (st' := st) (regs' := r5) (pc₀ := 0x0d58) (pc₁ := 0x0d70)
      (by rw [onlineSSliceImg_size (by decide)]; decide) (by decide) (by decide) (by decide)
      hnt hnp hpc him (onlineSSlice_codeMatches him (by decide)) hst hCt
      (leakSafe_of_all (by decide))
  refine ⟨c₁, sh₁, fun clks hcl => by simpa [epiloguePrePushPcs, fetchPcsOfLeak] using hEx clks (by
    simpa [fetchPcsOfLeak] using hcl), hnt₁, hnp₁, hpc₁, ?_, ?_, ?_, ?_, him₁, hst₁, hfif₁⟩
  · rw [hreg₁ .x2 (by decide)]; dsimp only [r5, r4]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hr3_sp]
  · rw [hreg₁ .x13 (by decide)]; dsimp only [r5, r4, r3]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]
  · rw [hreg₁ .x10 (by decide)]; dsimp only [r5, r4]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  · rw [hreg₁ .x11 (by decide)]; exact RegFile.get_set_same r4 (by decide) _

/-- `.Lpush_s` loop (`0x0d70..0x0d84`, `m` remaining iterations × 5 steps): pushes
`stackSlice st (36 + k) m` to `FIFO2`. -/
private theorem onlineS_push_loop_aux :
    ∀ (m k : Nat) (_hkm : k + m = 8)
      {c₀ : BioCoreState} {sh₀ : BioSharedState} {st : Fin 76 → BitVec 32} {pre : List (BitVec 32)}
      (_hpre : pre.length = k)
      (_hnt : c₀.trapped = false) (_hnp : c₀.pendingWb = none)
      (_hpc : c₀.pc = if 0 < m then 0x0d70#32 else 0x0d84#32)
      (_hsp : c₀.regs.get .x2 = 0x0ed0#32)
      (_ha0 : c₀.regs.get .x10 = 0x0ed0#32 + BitVec.ofNat 32 (4 * (36 + k)))
      (_ha1 : c₀.regs.get .x11 = BitVec.ofNat 32 m)
      (_him : OnlineSImemLoaded sh₀.imems)
      (_hst : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st)
      (_hF2 : (sh₀.fifos.get 2).entries = pre),
      ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (ops : List BioIoOp),
        (∀ clks : List (BitVec 30), clks.length = 5 * m →
          OnlineSExec c₀ sh₀ clks c₁ sh₁ ops (List.replicate m pushIterPcs).flatten) ∧
        c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x0d84#32 ∧
        c₁.regs.get .x2 = 0x0ed0#32 ∧ c₁.regs.get .x13 = c₀.regs.get .x13 ∧
        OnlineSImemLoaded sh₁.imems ∧ readBioWords 0 sh₁ 0x0ed0#32 76 = List.ofFn st ∧
        (sh₁.fifos.get 2).entries = pre ++ stackSlice st (36 + k) m (by omega) ∧
        (∀ f : FifoId, f ≠ 2 → sh₁.fifos.get f = sh₀.fifos.get f)
  | 0, k, hkm, c₀, sh₀, st, pre, _, hnt, hnp, hpc, hsp, _, _, him, hst, hF2 => by
    simp only [Nat.lt_irrefl, ↓reduceIte] at hpc
    refine ⟨c₀, sh₀, [], fun clks hcl => ?_, hnt, hnp, hpc, hsp, rfl, him, hst,
      by simp [stackSlice, hF2], fun _ _ => rfl⟩
    cases clks with
    | nil => exact ⟨CoreIoExec.refl 0 c₀ sh₀, fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; exact him, fun _ hj => nomatch hj⟩
    | cons _ _ => simp at hcl
  | m + 1, k, hkm, c₀, sh₀, st, pre, hpre, hnt, hnp, hpc, hsp, ha0, ha1, him, hst, hF2 => by
    simp only [Nat.zero_lt_succ, ↓reduceIte] at hpc
    -- 1. lw a4, 0(a0) at 0x0d70
    have sLw := ct_step_lw_stack (img := mainPostImg) (baseAddr := 0x0d58#32)
      (regs := c₀.toScratchRegFile) (st := st) (csrs := {}) (pc := 0x0d70) (sz := 4)
      (rd := .x14) (base := .x10) (off := 0) (idx := ⟨36 + k, by omega⟩) (by omega)
      (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
      (by rw [c₀.toScratchRegFile_get_lt16 (by decide), ha0]; wnf_omega)
    obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, _⟩ :=
      onlineSExec_of_ctReach (st := st) (st' := st)
        (regs' := c₀.toScratchRegFile.set .x14 (st ⟨36 + k, by omega⟩))
        (pc₀ := 0x0d70) (pc₁ := 0x0d74)
        (by rw [onlineSSliceImg_size (by decide)]; decide) (by decide) (by decide) (by decide)
        hnt hnp hpc him (onlineSSlice_codeMatches him (by decide)) hst sLw
        (leakSafe_of_all (by
          simp only [List.all_cons, List.all_nil, checkLeakEventSafe, Bool.and_true]; decide))
    -- 2. mv x18, a4 at 0x0d74 (fifoPush 2)
    have hWr : (shA.fifos.get 2).writable = true := by
      simp only [BioFifo.writable, hfifA, hF2, hpre, bioFifoDepth, decide_eq_true_eq]; omega
    have hPush := fun clk => onlineSExec_fifoPush_at (i := 861) (fid := 2) (rs := .x14) clk
      (by decide) hntA hnpA hpcA himA ioMvs_ok.2.2.2.2.2.2.1 (by decide) hWr
    let v := st ⟨36 + k, by omega⟩
    have ha4A : cA.regs.get .x14 = v := by
      rw [hregA .x14 (by decide), RegFile.get_set_same _ (by decide)]
    let cB : BioCoreState := { cA with pc := 0x0d78#32 }
    let shB : BioSharedState :=
      { shA with fifos := shA.fifos.set 2 ((shA.fifos.get 2).push (cA.regs.get .x14)) }
    have hregB_ne : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → cB.regs.get r = c₀.regs.get r :=
        fun r hr h14 => by
      dsimp only [cB]
      rw [hregA r hr, RegFile.get_set_of_ne _ h14.symm, c₀.toScratchRegFile_get_lt16 hr]
    -- 3. addi a0, +4; addi a1, -1; bnez a1, -16 (`0x0d78..0x0d80`)
    have s1 := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d78) (sz := 4)
      (op := .ADDI .x10 .x10 (.int64 4)) (rd := .x10)
      (d := ⟨cB.toScratchRegFile, mkOnlineSMem st, {}⟩)
      (v := 0x0ed0#32 + BitVec.ofNat 32 (4 * (36 + (k + 1)))) (by omega)
      (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
      (Or.inl ⟨.x10, 4, rfl, by
        rw [cB.toScratchRegFile_get_lt16 (by decide), hregB_ne .x10 (by decide) (by decide), ha0]
        wnf_omega⟩)
    let r1 := cB.toScratchRegFile.set .x10 (0x0ed0#32 + BitVec.ofNat 32 (4 * (36 + (k + 1))))
    have s2 := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d7c) (sz := 4)
      (op := .ADDI .x11 .x11 (.int64 (-1))) (rd := .x11)
      (d := ⟨r1, mkOnlineSMem st, {}⟩) (v := BitVec.ofNat 32 m) (by omega)
      (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
      (Or.inl ⟨.x11, -1, rfl, by
        rw [RegFile.get_set_of_ne _ (by decide), cB.toScratchRegFile_get_lt16 (by decide),
          hregB_ne .x11 (by decide) (by decide), ha1]; wnf_omega⟩)
    let r2 := r1.set .x11 (BitVec.ofNat 32 m)
    let taken : Bool := decide (0 < m)
    have hTaken : (r2.get .x11 != r2.get .x0) = taken := by
      rw [RegFile.get_set_same _ (by decide), show r2.get .x0 = 0#32 from rfl]
      dsimp only [taken]; by_cases hm : 0 < m
      · simp only [hm, decide_true, bne_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq; simp at this; omega
      · simp only [hm, decide_false, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; simp; omega
    have s3 := ct_step_bne (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d80) (sz := 4)
      (r1 := .x11) (r2 := .x0) (imm := -16) (d := ⟨r2, mkOnlineSMem st, {}⟩)
      (tgt := 0x0d70) (taken := taken) (by omega) (by decide) (by decide)
      (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable])) hTaken (by decide)
    have hCt3 := (s1.trans s2).trans s3
    simp only [List.append_assoc] at hCt3
    obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, _, _, himC, hstC, hfifC, _⟩ :=
      onlineSExec_of_ctReach (core₀ := cB) (sh₀ := shB) (st := st) (st' := st) (regs' := r2)
        (pc₀ := 0x0d78) (pc₁ := if taken then 0x0d70 else 0x0d84)
        (by rw [onlineSSliceImg_size (by decide)]; decide) (by decide) (by decide)
        (by cases taken <;> decide)
        hntA hnpA rfl himA (onlineSSlice_codeMatches himA (by decide)) hstA hCt3
        (leakSafe_of_all (by
          simp only [List.all_append, List.all_cons, List.all_nil,
            checkLeakEventSafe, Bool.and_true]; decide))
    have hF2C : (shC.fifos.get 2).entries = pre ++ [v] := by
      rw [hfifC]; dsimp only [shB]
      rw [Vec4.get_set_same, BioFifo.push, ite_eq_left hWr, hfifA, hF2, ha4A]
    obtain ⟨cD, shD, opsD, hExD, hntD, hnpD, hpcD, hspD, ha13D, himD, hstD, hF2D, hOthD⟩ :=
      onlineS_push_loop_aux m (k + 1) (by omega) (c₀ := cC) (sh₀ := shC) (st := st)
        (pre := pre ++ [v]) (by simp [hpre]) hntC hnpC
        (by rw [hpcC]; dsimp only [taken]; by_cases hm : 0 < m <;> simp [hm])
        (by rw [hregC .x2 (by decide)]; dsimp only [r2, r1]
            rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
              cB.toScratchRegFile_get_lt16 (by decide), hregB_ne .x2 (by decide) (by decide), hsp])
        (by rw [hregC .x10 (by decide)]; dsimp only [r2, r1]
            rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
        (by rw [hregC .x11 (by decide)]; exact RegFile.get_set_same r1 (by decide) _)
        himC hstC hF2C
    refine ⟨cD, shD, .fifoPush 2 (cA.regs.get .x14) :: opsD, fun clks hcl => ?_,
      hntD, hnpD, hpcD, hspD, ?_, himD, hstD, ?_, fun f hf => ?_⟩
    · match clks, hcl with
      | k0c :: k1c :: rest, hcl =>
        have hRL : rest.length = 3 + 5 * m := by simp only [List.length_cons] at hcl; omega
        have hC := hExC (rest.take 3) (by simp [fetchPcsOfLeak, hRL])
        have hD := hExD (rest.drop 3) (by simp [hRL])
        have hSp : rest = rest.take 3 ++ rest.drop 3 := (List.take_append_drop 3 rest).symm
        rw [hSp, List.replicate_succ, List.flatten_cons]
        have h1 := hExA [k0c] (by simp [fetchPcsOfLeak])
        simpa [pushIterPcs, fetchPcsOfLeak, List.append_assoc] using
          ((h1.trans (hPush k1c)).trans hC).trans hD
    · rw [ha13D, hregC .x13 (by decide)]; dsimp only [r2, r1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        cB.toScratchRegFile_get_lt16 (by decide), hregB_ne .x13 (by decide) (by decide)]
    · rw [hF2D, List.append_assoc]; congr 1
      apply List.ext_getElem (by simp [stackSlice_length])
      intro i hi _
      simp only [List.length_append, List.length_cons, List.length_nil, stackSlice_length] at hi
      rw [stackSlice_getElem _ _ _ _ (by omega)]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [List.singleton_append, List.getElem_cons_succ]
        rw [stackSlice_getElem _ _ _ _ (by omega)]
        congr 1; exact Fin.ext (by dsimp only; omega)
    · rw [hOthD f hf, hfifC]; dsimp only [shB]; rw [Vec4.get_set_of_ne _ hf.symm, hfifA]

/-- Exact secret-independent PC trace of the full `p256_1core_online_s` execution (`pc = 0` to
halt at `0x0d8c`). -/
noncomputable def onlineSFullPcs : List (BitVec 32) :=
  [0x0000#32, 0x0004#32, 0x0ce4#32, 0x0ce8#32, 0x0cec#32] ++
  (List.replicate 8 popIterPcs).flatten ++
  [0x0d1c#32] ++
  fetchPcsOfLeak onlineSComputeLeak ++
  [0x0d54#32] ++
  epiloguePrePushPcs ++
  (List.replicate 8 pushIterPcs).flatten ++
  [0x0d84#32, 0x0d88#32, 0x0d8c#32]

theorem onlineSComputeLeak_pcs_length : (fetchPcsOfLeak onlineSComputeLeak).length = 2926 := by
  have hW0 : ∀ pc, (fetchPcsOfLeak (wmac0Leak pc)).length = 5 := fun _ => rfl
  have hW : ∀ pc, (fetchPcsOfLeak (wmacLeak pc)).length = 8 := fun _ => rfl
  have hF2 : ∀ pc, (fetchPcsOfLeak (fetch2Leak pc)).length = 2 := fun _ => rfl
  have hF3 : ∀ pc, (fetchPcsOfLeak (fetch3Leak pc)).length = 3 := fun _ => rfl
  have hP1s : ∀ sw o b j, (fetchPcsOfLeak (p1StepLeak sw o b j)).length = 31 := fun _ _ _ _ => by
    simp [p1StepLeak, fetchPcsOfLeak_append, hW0, hW, fetchPcsOfLeak]
  have hP2s : ∀ sw o b j, (fetchPcsOfLeak (p2StepLeak sw o b j)).length = 35 := fun _ _ _ _ => by
    simp [p2StepLeak, fetchPcsOfLeak_append, hW, fetchPcsOfLeak]
  have hP1 : ∀ o b ra, (fetchPcsOfLeak (p1_4x_leak o b ra)).length = 127 := fun _ _ _ => by
    simp [p1_4x_leak, fetchPcsOfLeak_append, hP1s, fetchPcsOfLeak]
  have hP2 : ∀ o b ra, (fetchPcsOfLeak (p2_4x_leak o b ra)).length = 143 := fun _ _ _ => by
    simp [p2_4x_leak, fetchPcsOfLeak_append, hP2s, fetchPcsOfLeak]
  have hMT : ∀ a b ra, (fetchPcsOfLeak (mul_8x8_mac_leak a b true ra)).length = 610 :=
    fun _ _ _ => by simp [mul_8x8_mac_leak, fetchPcsOfLeak_append, hP2, fetchPcsOfLeak]
  have hMF : ∀ a b ra, (fetchPcsOfLeak (mul_8x8_mac_leak a b false ra)).length = 579 :=
    fun _ _ _ => by simp [mul_8x8_mac_leak, fetchPcsOfLeak_append, hP1, hP2, fetchPcsOfLeak]
  have hCs : ∀ ra, (fetchPcsOfLeak (csub_N_9_leak ra)).length = 90 := fun _ => by
    simp [csub_N_9_leak, csubNMemLeak, csubNFfLeak, cselNRegLeak, fetchPcsOfLeak]
  have hB1 : (fetchPcsOfLeak barrettStep1Leak).length = 146 := by
    simp [barrettStep1Leak, fetchPcsOfLeak_append, hP1, fetchPcsOfLeak]
  have hB2 : (fetchPcsOfLeak barrettStep2Leak).length = 169 := by
    simp [barrettStep2Leak, barrettStep2LoLeak, barrettStep2HiLeak,
      fetchPcsOfLeak_append, hF2, hF3, fetchPcsOfLeak]
  have hB3 : (fetchPcsOfLeak barrettStep3Leak).length = 225 := by
    simp [barrettStep3Leak, fetchPcsOfLeak_append, hP1, hP1s, hW0, hW, hF3, fetchPcsOfLeak]
  have hB4 : (fetchPcsOfLeak barrettStep4Leak).length = 126 := by
    simp [barrettStep4Leak, barrettStep4LoLeak, barrettStep4MidLeak, barrettStep4HiLeak,
      fetchPcsOfLeak_append, hF2, hF3, fetchPcsOfLeak]
  have hB5 : ∀ o ra, (fetchPcsOfLeak (barrettStep5Leak o ra)).length = 196 := fun _ _ => by
    simp [barrettStep5Leak, fetchPcsOfLeak_append, hCs, fetchPcsOfLeak]
  have hBar : ∀ o ra, (fetchPcsOfLeak (barrett_mod_n_leak o ra)).length = 862 := fun _ _ => by
    simp [barrett_mod_n_leak, fetchPcsOfLeak_append, hB1, hB2, hB3, hB4, hB5]
  simp [onlineSComputeLeak, fetchPcsOfLeak_append, hMT, hMF, hBar, fetchPcsOfLeak]

theorem onlineSFullPcs_length : onlineSFullPcs.length = 3070 := by
  have hPopL : (List.replicate 8 popIterPcs).flatten.length = 88 := by decide
  have hPushL : (List.replicate 8 pushIterPcs).flatten.length = 40 := by decide
  have hEpiL : epiloguePrePushPcs.length = 6 := rfl
  simp only [onlineSFullPcs, List.length_append, List.length_cons, List.length_nil,
    hPopL, hPushL, hEpiL, onlineSComputeLeak_pcs_length]

/-- **Full Core-0 Driver Theorem (`onlineS_core0_full_exec`):**
Executes the entire `p256_1core_online_s` binary on BIO Core 0 from `pc = 0` to clean halt trap
at `0x0d8c`, draining `(r, d, z, kInv)` from `FIFO0..3`, emitting canonical
`s = kInv * (z + r * d) mod n256` (8 words) to `FIFO2` and the 30-bit hardware cycle delta
`0#2 ++ (endClk - startClk)` (1 word) to `FIFO3`, preserving `OnlineSImemLoaded` and
`StepPrecondStream` at every single step, along the 100% secret-independent PC trace
`onlineSFullPcs`. -/
theorem onlineS_core0_full_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {r d z kInv : List (BitVec 32)} {clks : List (BitVec 30)}
    (hrL : r.length = 8) (hdL : d.length = 8) (hzL : z.length = 8) (hkL : kInv.length = 8)
    (hrB : evalWords32 r < n256) (hdB : evalWords32 d < n256) (hkB : evalWords32 kInv < n256)
    (hcl : clks.length = onlineSFullPcs.length)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : OnlineSImemLoaded sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = r) (hF1 : (sh₀.fifos.get 1).entries = d)
    (hF2 : (sh₀.fifos.get 2).entries = z) (hF3 : (sh₀.fifos.get 3).entries = kInv) :
    let nComp := (fetchPcsOfLeak onlineSComputeLeak).length
    let startClk := clks.getD 93 0#30
    let endClk := clks.getD (94 + nComp) 0#30
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ops : List BioIoOp) (sWords : List (BitVec 32)),
      OnlineSExec c₀ sh₀ clks c' sh' ops onlineSFullPcs ∧
      c'.trapped = true ∧ c'.pc = 0x0d8c#32 ∧
      OnlineSImemLoaded sh'.imems ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = sWords ∧ sWords.length = 8 ∧
      evalWords32 sWords =
        (evalWords32 kInv * (evalWords32 z + evalWords32 r * evalWords32 d)) % n256 ∧
      evalWords32 sWords < n256 ∧
      (sh'.fifos.get 3).entries = [0#2 ++ (endClk - startClk)] := by
  have hNComp : (fetchPcsOfLeak onlineSComputeLeak).length = 2926 := onlineSComputeLeak_pcs_length
  have hClksL : clks.length = 3070 := hcl.trans onlineSFullPcs_length
  -- Initial stack snapshot `st₀`
  let st₀ : Fin 76 → BitVec 32 := fun i =>
    (readBioWords 0 sh₀ 0x0ed0#32 76)[i.val]'(by rw [readBioWords_length]; exact i.isLt)
  have hst₀ : readBioWords 0 sh₀ 0x0ed0#32 76 = List.ofFn st₀ := by
    apply List.ext_getElem (by rw [readBioWords_length, List.length_ofFn])
    intro i hi _; simp only [List.getElem_ofFn, st₀]
  -- Split `clks` at exact boundaries: 5 | 88 | 1 | 2926 | 1 | 6 | 40 | 3
  let clks1 := clks.take 5
  let r1 := clks.drop 5
  let clks2 := r1.take 88
  let r2 := r1.drop 88
  let startClk := clks.getD 93 0#30
  let clks4 := (r2.drop 1).take 2926
  let r4 := (r2.drop 1).drop 2926
  let endClk := clks.getD 3020 0#30
  let clks6 := (r4.drop 1).take 6
  let r6 := (r4.drop 1).drop 6
  let clks7 := r6.take 40
  let clks8 := r6.drop 40
  have hr2L : r2 = clks.drop 93 := by
    dsimp only [r2, r1]; rw [List.drop_drop]
  have hr2Head : r2 = startClk :: r2.drop 1 := by
    have hgt : 93 < clks.length := by omega
    have hget : clks[93]'hgt = startClk := by
      simp [startClk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgt]
    rw [hr2L, List.drop_eq_getElem_cons hgt, hget, List.drop_succ_cons, List.drop_zero]
  have hr4L : r4 = clks.drop 3020 := by
    dsimp only [r4]; rw [hr2L, List.drop_drop, List.drop_drop]
  have hr4Head : r4 = endClk :: r4.drop 1 := by
    have hgt : 3020 < clks.length := by omega
    have hget : clks[3020]'hgt = endClk := by
      simp [endClk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgt]
    rw [hr4L, List.drop_eq_getElem_cons hgt, hget, List.drop_succ_cons, List.drop_zero]
  have hclks8L : clks8.length = 3 := by
    have h8L : clks8 = clks.drop 3067 := by
      dsimp only [clks8, r6]; rw [hr4L, List.drop_drop, List.drop_drop, List.drop_drop]
    rw [h8L, List.length_drop]; omega
  rcases h8 : clks8 with _ | ⟨c8a, _ | ⟨c8b, _ | ⟨c8c, _ | _⟩⟩⟩
  all_goals try (simp [h8] at hclks8L)
  have hClksEq : clks = clks1 ++ clks2 ++ [startClk] ++ clks4 ++ [endClk] ++ clks6 ++ clks7 ++
      ([c8a] ++ [c8b] ++ [c8c]) := by
    have h1 : clks = clks1 ++ r1 := (List.take_append_drop 5 clks).symm
    have h2 : r1 = clks2 ++ r2 := (List.take_append_drop 88 r1).symm
    have h3 : r2.drop 1 = clks4 ++ r4 := (List.take_append_drop 2926 (r2.drop 1)).symm
    have h4 : r4.drop 1 = clks6 ++ r6 := (List.take_append_drop 6 (r4.drop 1)).symm
    have h5 : r6 = clks7 ++ clks8 := (List.take_append_drop 40 r6).symm
    rw [h1, h2, hr2Head, h3, hr4Head, h4, h5, h8]; simp [List.append_assoc]
  -- Phase 1: prologue (5 steps)
  obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hsp1, ha01, ha11, him1, hst1, hfif1⟩ :=
    onlineS_prologue_exec hnt hnp hpc him hst₀
  -- Phase 2: `.Lpop_in` (88 steps)
  obtain ⟨c2, sh2, st2, ops2, hEx2, hnt2, hnp2, hpc2, hsp2, him2, hst2, _,
    hR2, hD2, hZ2, hK2, hF0_2, hF1_2, hF2_2, hF3_2⟩ :=
    onlineS_pop_loop_aux 8 0 rfl hrL hdL hzL hkL hnt1 hnp1 hpc1 hsp1 (by simpa using ha01) ha11
      him1 hst1 (hfif1 ▸ hF0) (hfif1 ▸ hF1) (hfif1 ▸ hF2) (hfif1 ▸ hF3)
  -- Phase 3: start clock read (`0x0d1c`, 1 step)
  have hClk1 := onlineSExec_clkRead_at (i := 839) (rd := .x10) startClk (by decide)
    hnt2 hnp2 hpc2 him2 ioMvs_ok.2.2.2.2.1 (by decide) (by decide)
  let c3 : BioCoreState := { c2 with pc := 0x0d20#32, regs := c2.regs.set .x10 (0#2 ++ startClk) }
  -- Phase 4: pure compute span (`0x0d20..0x0d54`, `nComp` steps via `onlineS_compute_span_spec`)
  obtain ⟨rComp, stComp, hCtComp, hspComp, h72Comp, hSval, hSlt⟩ :=
    onlineS_compute_span_spec (startClk := 0#2 ++ startClk) (regs := c3.toScratchRegFile)
      (st := st2) (csrs := {})
      (by rw [c3.toScratchRegFile_get_lt16 (by decide)]; dsimp only [c3]
          rw [BioRegs.get_set_of_ne _ (by decide), hsp2])
      (by rw [c3.toScratchRegFile_get_lt16 (by decide)]
          exact BioRegs.get_set_same c2.regs (r := .x10) (by decide) (by decide) _)
      (by simpa [hR2] using hrB) (by simpa [hD2] using hdB) (by simpa [hK2] using hkB)
  rw [hR2, hD2, hZ2, hK2] at hSval
  obtain ⟨c4, sh4, hEx4, hnt4, hnp4, hpc4, hreg4, _, _, him4, hst4, hfif4, _⟩ :=
    onlineSExec_of_ctReach (core₀ := c3) (sh₀ := sh2) (st := st2) (st' := stComp) (regs' := rComp)
      (pc₀ := 0x0d20) (pc₁ := 0x0d54)
      (by rw [onlineSComputeImg_size]; decide) (by decide) (by decide) (by decide)
      hnt2 hnp2 rfl him2 (onlineSCompute_codeMatches him2) hst2 hCtComp leakSafe_onlineSComputeLeak
  -- Phase 5: end clock read (`0x0d54`, 1 step) + epilogue pre-push (`0x0d58..0x0d70`, 6 steps)
  have hClk2 := onlineSExec_clkRead_at (i := 853) (rd := .x13) endClk (by decide)
    hnt4 hnp4 hpc4 him4 ioMvs_ok.2.2.2.2.2.1 (by decide) (by decide)
  let c5 : BioCoreState := { c4 with pc := 0x0d58#32, regs := c4.regs.set .x13 (0#2 ++ endClk) }
  obtain ⟨c6, sh6, hEx6, hnt6, hnp6, hpc6, hsp6, ha13_6, ha0_6, ha1_6, him6, hst6, hfif6⟩ :=
    onlineS_epilogue_pre_push_exec (c₀ := c5) (sh₀ := sh4) (st := stComp)
      (startClk := startClk) (endClk := endClk) hnt4 hnp4 rfl
      (by dsimp only [c5]; rw [BioRegs.get_set_of_ne _ (by decide), hreg4 .x2 (by decide), hspComp])
      (BioRegs.get_set_same c4.regs (r := .x13) (by decide) (by decide) _) h72Comp him4 hst4
  -- Phase 6: `.Lpush_s` (40 steps)
  obtain ⟨c7, sh7, ops7, hEx7, hnt7, hnp7, hpc7, hsp7, ha13_7, him7, hst7, hF2_7, hOth7⟩ :=
    onlineS_push_loop_aux 8 0 rfl (c₀ := c6) (sh₀ := sh6) (st := stComp) (pre := []) rfl
      hnt6 hnp6 hpc6 hsp6 ha0_6 ha1_6 him6 hst6 (by rw [hfif6, hfif4]; exact hF2_2)
  -- Phase 7: push cycle delta to FIFO3 (`0x0d84`), `addi sp, +304` (`0x0d88`), halt trap (`0x0d8c`)
  have hF3_7 : (sh7.fifos.get 3).entries = [] := by
    rw [hOth7 3 (by decide), hfif6, hfif4]; exact hF3_2
  have hWr3 : (sh7.fifos.get 3).writable = true := by
    simp [BioFifo.writable, hF3_7, bioFifoDepth]
  have hPush3 := onlineSExec_fifoPush_at (i := 865) (fid := 3) (rs := .x13) c8a (by decide)
    hnt7 hnp7 hpc7 him7 ioMvs_ok.2.2.2.2.2.2.2 (by decide) hWr3
  let c8 : BioCoreState := { c7 with pc := 0x0d88#32 }
  let sh8 : BioSharedState :=
    { sh7 with fifos := sh7.fifos.set 3 ((sh7.fifos.get 3).push (c7.regs.get .x13)) }
  have sSp := ct_step_imm (img := mainPostImg) (baseAddr := 0x0d58#32) (pc := 0x0d88) (sz := 4)
    (op := .ADDI .x2 .x2 (.int64 304)) (rd := .x2)
    (d := ⟨c8.toScratchRegFile, mkOnlineSMem stComp, {}⟩) (v := 0x1000#32) (by omega)
    (fetchDecode_of_table mainPostTable_ok (by simp [mainPostTable]))
    (Or.inl ⟨.x2, 304, rfl, by
      rw [c8.toScratchRegFile_get_lt16 (by decide)]; dsimp only [c8]; rw [hsp7]; decide⟩)
  obtain ⟨c9, sh9, hEx9, hnt9, hnp9, hpc9, _, _, _, him9, _, hfif9, _⟩ :=
    onlineSExec_of_ctReach (core₀ := c8) (sh₀ := sh8) (st := stComp) (st' := stComp)
      (regs' := c8.toScratchRegFile.set .x2 0x1000#32)
      (pc₀ := 0x0d88) (pc₁ := 0x0d8c) (by rw [onlineSSliceImg_size (by decide)]; decide)
      (by decide) (by decide) (by decide) hnt7 hnp7 rfl him7
      (onlineSSlice_codeMatches him7 (by decide)) hst7 sSp (leakSafe_of_all (by decide))
  have hHalt := onlineSExec_halt_0d8c (c := c9) (sh := sh9) c8c hnt9 hnp9 hpc9 him9
  -- Stitch all phases
  have hAll :=
    (((((((hEx1 clks1 (by simp [clks1]; omega)).trans
      (hEx2 clks2 (by simp [clks2, r1]; omega))).trans hClk1).trans
      (hEx4 clks4 (by simp [clks4, hr2L, hNComp]; omega))).trans hClk2).trans
      (hEx6 clks6 (by simp [clks6, hr4L]; omega))).trans
      (hEx7 clks7 (by simp [clks7, r6, hr4L]; omega))).trans
      ((hPush3.trans (hEx9 [c8b] (by simp [fetchPcsOfLeak]))).trans hHalt)
  have hAll' : OnlineSExec c₀ sh₀ clks { c9 with trapped := true } sh9
      ([] ++ ops2 ++ [.clkRead (0#2 ++ startClk)] ++ [] ++ [.clkRead (0#2 ++ endClk)] ++ [] ++
        ops7 ++ ([.fifoPush 3 (c7.regs.get .x13)] ++ [] ++ [.halt])) onlineSFullPcs := by
    rw [hClksEq]; simpa [onlineSFullPcs, fetchPcsOfLeak, List.append_assoc] using hAll
  refine ⟨{ c9 with trapped := true }, sh9, _, stackSlice stComp 36 8 (by decide), hAll',
    rfl, hpc9, him9, ?_, ?_, ?_, stackSlice_length .., hSval, hSlt, ?_⟩
  · rw [hfif9]; dsimp only [sh8]; rw [Vec4.get_set_of_ne _ (by decide), hOth7 0 (by decide),
      hfif6, hfif4]; exact hF0_2
  · rw [hfif9]; dsimp only [sh8]; rw [Vec4.get_set_of_ne _ (by decide), hOth7 1 (by decide),
      hfif6, hfif4]; exact hF1_2
  · rw [hfif9]; dsimp only [sh8]; rw [Vec4.get_set_of_ne _ (by decide), hF2_7]; rfl
  · rw [hfif9]; dsimp only [sh8]
    rw [Vec4.get_set_same, BioFifo.push, ite_eq_left hWr3, hF3_7, ha13_7, ha13_6, hNComp]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
