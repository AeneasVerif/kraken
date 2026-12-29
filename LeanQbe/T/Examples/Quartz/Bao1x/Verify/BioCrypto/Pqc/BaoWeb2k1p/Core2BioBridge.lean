/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2StepKit
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 `C2Reach` → `CoreIoExec` Lifter & BIO IO Rules (`Core2BioBridge`)

Connects `Kraken.RISCV.CTByteSem` (`C2Reach`, `CtProfile.bao1x`) directly to pure `BioIsa`
execution (`KrakenKit.CoreIoExec 2`) on `baoweb_2k1p_768_c2`:
1. Static per-word purity certificate (`core2_pure_words_ok`): every non-IO PC `< 1880`
   decodes to a `isPureRv32eScratchBioInstr` instruction (`0-mis32`, `0 x19`, `0 x28`/`x29`).
2. One-shot `c2Reach_to_coreIoExec` lifter preserving `Core2ImemLoaded`, stack words,
   `FIFO3`, and `eventBits`.
3. 1-step BIO IO `CoreIoExec` rules for both 32-bit `mv`/`addi` and 16-bit compressed `c.mv`
   (`ADD rd x0 rs`): `FIFO{0,1,2}` pop, `FIFO2` push, `x31` clk read, `x30` `ev[28]` wait,
   and `0x0c8` halt trap — all statically and dynamically preserving `FIFO3` and `eventBits`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Dynamic `0 x19` (`FIFO3`) & `0 x28`/`x29` Isolation Predicate (`Core2SafeOps`) -/

/-- A `BioIoOp` touches neither `FIFO3` (`x19`) nor event-set/clear registers (`x28`/`x29`). -/
def isCore2SafeOp : BioIoOp → Prop
  | .fifoPush fid _ => fid ≠ ⟨3, by decide⟩
  | .fifoPop fid _ => fid ≠ ⟨3, by decide⟩
  | .evSet _ => False
  | .evClr _ => False
  | .evWait _ _ | .clkRead _ | .halt => True

/-- Every BIO IO event in `ops` respects Core 2 isolation (`0 FIFO3`, `0 x28`/`x29`). -/
def Core2SafeOps (ops : List BioIoOp) : Prop :=
  ∀ op ∈ ops, isCore2SafeOp op

theorem core2SafeOps_nil : Core2SafeOps [] := fun _ hm => nomatch hm

theorem core2SafeOps_append {a b : List BioIoOp} (ha : Core2SafeOps a) (hb : Core2SafeOps b) :
    Core2SafeOps (a ++ b) := fun op hm =>
  (List.mem_append.mp hm).elim (ha op) (hb op)

theorem core2SafeOps_preserves_fifo3_and_events {sh : BioSharedState} {ops : List BioIoOp}
    (hs : Core2SafeOps ops) :
    (applyBioIoOps sh ops).fifos.get ⟨3, by decide⟩ = sh.fifos.get ⟨3, by decide⟩ ∧
    (applyBioIoOps sh ops).eventBits = sh.eventBits := by
  induction ops generalizing sh with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    have hop := hs op (.head _)
    have hrest : Core2SafeOps rest := fun o ho => hs o (.tail _ ho)
    have ⟨hf, he⟩ := ih (sh := applyBioIoOp sh op) hrest
    cases op with
    | fifoPush fid v =>
      have hne : fid ≠ ⟨3, by decide⟩ := hop
      exact ⟨hf.trans (Vec4.get_set_of_ne _ hne _), he⟩
    | fifoPop fid v =>
      have hne : fid ≠ ⟨3, by decide⟩ := hop
      exact ⟨hf.trans (Vec4.get_set_of_ne _ hne _), he⟩
    | evSet _ | evClr _ => exact hop.elim
    | evWait _ _ | clkRead _ | halt => exact ⟨hf, he⟩

theorem coreIoExec_fifo3_events_of_safe {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {clks : List (BitVec 30)} {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (hex : CoreIoExec 2 c₀ sh₀ clks c₁ sh₁ ops pcs) (hs : Core2SafeOps ops) :
    sh₁.fifos.get ⟨3, by decide⟩ = sh₀.fifos.get ⟨3, by decide⟩ ∧
    sh₁.eventBits = sh₀.eventBits := by
  have ⟨hf, he⟩ := core2SafeOps_preserves_fifo3_and_events (sh := sh₀) hs
  exact ⟨by rw [hex.comm_eq.1, hf], by rw [hex.comm_eq.2.1, he]⟩

/-! ## 2. Exact Static Purity Certificate for All Non-IO PCs of `baoweb_2k1p_768_c2` -/

/-- Exact 19 BIO IO / halt-trap byte PCs in `baoweb_2k1p_768_c2` (`0x000..0x758`). -/
def isCore2IoPcNat (pc : Nat) : Bool :=
  pc == 0x020 || pc == 0x03a || pc == 0x074 || pc == 0x098 || pc == 0x0a2 ||
  pc == 0x0a4 || pc == 0x0a6 || pc == 0x0a8 || pc == 0x0c8 || pc == 0x0ca ||
  pc == 0x0d8 || pc == 0x0dc || pc == 0x0e0 || pc == 0x170 || pc == 0x458 ||
  pc == 0x614 || pc == 0x620 || pc == 0x688 || pc == 0x752

/-- Check that 32-bit `.text` word `i` (`pc = 4*i`) has `0-mis32` and every non-IO half/word
slot satisfies `isPureRv32eScratchBioInstr`. -/
def checkCore2WordPure (i : Nat) (w : BitVec 32) : Bool :=
  let pc := 4 * i
  let lo := w.extractLsb' 0 16
  if lo.extractLsb' 0 2 == 3#2 then
    if isCore2IoPcNat pc then true
    else match bioDecode lo w with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  else
    let hi := w.extractLsb' 16 16
    !(hi.extractLsb' 0 2 == 3#2) &&
    (if isCore2IoPcNat pc then true
     else match bioDecode lo (0#16 ++ lo) with
       | some d => isPureRv32eScratchBioInstr d
       | none => false) &&
    (if isCore2IoPcNat (pc + 2) then true
     else match bioDecode hi (0#16 ++ hi) with
       | some d => isPureRv32eScratchBioInstr d
       | none => false)

/-- Kernel-checked certificate: every non-IO PC `< 1880` in `baoweb_2k1p_768_c2` is pure
RV32IMC + `{x26, x27}` scratch with `0-mis32`. -/
theorem core2_words_pure_ok :
    (List.zipWith checkCore2WordPure (List.range 470) (core2ImemWords.take 470)).all id = true := by
  decide +kernel

/-- Valid pure compute PC in `baoweb_2k1p_768_c2`: `< 1880`, even, non-IO, and never pointing
at the upper half of a 32-bit instruction. -/
def IsCore2PurePc (pc : BitVec 32) : Prop :=
  pc.toNat < 1880 ∧ pc.toNat % 2 = 0 ∧ isCore2IoPcNat pc.toNat = false ∧
  (pc.toNat % 4 = 2 →
    ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2)

/-- Every `.fetch` in `L` is a valid pure Core 2 PC and every `.store` targets stack
`[0x09e0, 0x1000)`. -/
def C2LeakSafe (L : LeakTrace 32) : Prop :=
  (∀ pc sz, .fetch pc sz ∈ L → IsCore2PurePc pc) ∧
  (∀ a mw, .store a mw ∈ L → 0x09e0 ≤ a.toNat ∧ a.toNat < 0x1000)

theorem c2LeakSafe_nil : C2LeakSafe [] :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem c2LeakSafe_append {a b : LeakTrace 32} (ha : C2LeakSafe a) (hb : C2LeakSafe b) :
    C2LeakSafe (a ++ b) :=
  ⟨fun pc sz h => (List.mem_append.mp h).elim (ha.1 pc sz) (hb.1 pc sz),
   fun addr mw h => (List.mem_append.mp h).elim (ha.2 addr mw) (hb.2 addr mw)⟩

theorem c2LeakSafe_flatten {ls : List (LeakTrace 32)} (h : ∀ l ∈ ls, C2LeakSafe l) :
    C2LeakSafe ls.flatten := by
  induction ls with
  | nil => exact c2LeakSafe_nil
  | cons l rest ih =>
    exact c2LeakSafe_append (h l (.head _)) (ih fun x hx => h x (.tail _ hx))

private theorem core2Word_pure {i : Nat} (hi : i < 470) :
    checkCore2WordPure i (core2ImemWords.getD i 0#32) = true := by
  have hlen := core2ImemWords_length
  have hmem : (List.zipWith checkCore2WordPure (List.range 470)
      (core2ImemWords.take 470))[i]'(by simp [List.length_zipWith, hlen]; omega) ∈
      List.zipWith checkCore2WordPure (List.range 470) (core2ImemWords.take 470) :=
    List.getElem_mem ..
  have h1 := List.all_eq_true.mp core2_words_pure_ok _ hmem
  simp only [id_eq, List.getElem_zipWith, List.getElem_range, List.getElem_take] at h1
  have hget : core2ImemWords.getD i 0#32 = core2ImemWords[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hlen, show i < 560 by omega]
  rwa [hget]

private theorem fetchAt2_aligned {sh : BioSharedState} (him : Core2ImemLoaded sh.imems)
    {i : Nat} (hi : i < 560) :
    let w := core2ImemWords.getD i 0#32
    bioReadWord32 2 sh (BitVec.ofNat 32 (4 * i)) = w ∧
    bioFetchHalf 2 sh (BitVec.ofNat 32 (4 * i)) = w.extractLsb' 0 16 ∧
    bioFetchWord32 2 sh (BitVec.ofNat 32 (4 * i)) = w := by
  have hlen := core2ImemWords_length
  have hget : core2ImemWords.getD i 0#32 = core2ImemWords[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hlen, show i < 560 by omega]
  have hw : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * i)) = core2ImemWords.getD i 0#32 := by
    have htop : ((BitVec.ofNat 32 (4 * i) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
    have hidx : ((BitVec.ofNat 32 (4 * i) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 i := by
      have h1 : (BitVec.ofNat 32 (4 * i) &&& ~~~3#32).toNat = 4 * i := by wnf_omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]; omega
    rw [hidx, hget]
    exact him i (by change i < core2ImemWords.length; omega)
  have hw2 : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * i) + 2#32) = core2ImemWords.getD i 0#32 := by
    rw [← hw]; unfold bioReadWord32 routeAddr
    rw [show (BitVec.ofNat 32 (4 * i) + 2#32) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * i) &&& ~~~3#32 by wnf_omega]
  have hb0 : (BitVec.ofNat 32 (4 * i)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]; omega
  have hb2 : (BitVec.ofNat 32 (4 * i) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
  refine ⟨hw, ?_, ?_⟩
  · unfold bioFetchHalf bioReadHalf; rw [hw, hb0]; rfl
  · unfold bioFetchWord32 bioReadHalf; rw [hw, hw2, hb0, hb2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize core2ImemWords.getD i 0#32 = w; wnf_bv

private theorem bioDecode_of_core2PurePc {sh : BioSharedState} (him : Core2ImemLoaded sh.imems)
    {pc : BitVec 32} (hp : IsCore2PurePc pc) :
    ∃ d, bioDecode (bioFetchHalf 2 sh pc) (bioFetchWord32 2 sh pc) = some d ∧
      isPureRv32eScratchBioInstr d = true := by
  rcases hp with ⟨hlt, heven, hnoio, hnotmid⟩
  have hi : pc.toNat / 4 < 470 := by omega
  have hwp := core2Word_pure hi
  unfold checkCore2WordPure at hwp
  have ⟨hw, hfh, hfw⟩ := fetchAt2_aligned him (show pc.toNat / 4 < 560 by omega)
  by_cases h4 : pc.toNat % 4 = 0
  · have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    rw [hpcEq, hfh, hfw]
    have hio : isCore2IoPcNat (4 * (pc.toNat / 4)) = false := by
      rwa [show 4 * (pc.toNat / 4) = pc.toNat by omega]
    by_cases h32 : (((core2ImemWords.getD
      (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 == 3#2) = true
    · rw [ite_eq_left h32, ite_eq_right (by rw [hio]; decide)] at hwp
      cases hd : bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
          (core2ImemWords.getD (pc.toNat / 4) 0#32) with
      | none => rw [hd] at hwp; cases hwp
      | some d => rw [hd] at hwp; exact ⟨d, rfl, hwp⟩
    · rw [ite_eq_right h32] at hwp
      simp only [Bool.and_eq_true] at hwp
      rw [ite_eq_right (by rw [hio]; decide)] at hwp
      have hloF : (((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ==
          3#2) = false := Bool.eq_false_iff.mpr h32
      have hdecEq : bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
            (core2ImemWords.getD (pc.toNat / 4) 0#32) =
          bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
            (0#16 ++ (core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16) := by
        unfold bioDecode; simp only [hloF, Bool.false_eq_true, ↓reduceIte]
      rw [hdecEq]
      cases hd : bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
          (0#16 ++ (core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16) with
      | none => rw [hd] at hwp; exact absurd hwp.1.2 (by decide)
      | some d => rw [hd] at hwp; exact ⟨d, rfl, hwp.1.2⟩
  · have hmod2 : pc.toNat % 4 = 2 := by omega
    have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32 :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hlo16 : ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠
      3#2 :=
      hnotmid hmod2
    have hloB : (((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ==
        3#2) = false := beq_false_of_ne hlo16
    have hio : isCore2IoPcNat (4 * (pc.toNat / 4) + 2) = false := by
      rwa [show 4 * (pc.toNat / 4) + 2 = pc.toNat by omega]
    have hwp' :
        (!((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 == 3#2) =
          true ∧
        (match bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
            (0#16 ++ (core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16) with
         | some d => isPureRv32eScratchBioInstr d
         | none => false) = true := by
      rw [ite_eq_right (by rw [hloB]; decide)] at hwp
      simp only [Bool.and_eq_true] at hwp
      have h2 := hwp.2
      rw [ite_eq_right (by rw [hio]; decide)] at h2
      exact ⟨hwp.1.1, h2⟩
    have hfh2 : bioFetchHalf 2 sh pc = (core2ImemWords.getD
      (pc.toNat / 4) 0#32).extractLsb' 16 16 := by
      conv => lhs; rw [hpcEq]
      unfold bioFetchHalf bioReadHalf
      have hw2 : bioReadWord32 2 sh (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32) =
          core2ImemWords.getD (pc.toNat / 4) 0#32 := by
        rw [← hw]; unfold bioReadWord32 routeAddr
        rw [show (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32) &&& ~~~3#32 =
          BitVec.ofNat 32 (4 * (pc.toNat / 4)) &&& ~~~3#32 by wnf_omega]
      have hb2 : (BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32).getLsbD 1 = true := by
        simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
      rw [hw2, hb2]; rfl
    rw [hfh2]
    have hhiF : (((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 ==
        3#2) = false := by
      have h1 := hwp'.1; simp only [Bool.not_eq_true'] at h1; exact h1
    have hdecEq : bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
          (bioFetchWord32 2 sh pc) =
        bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
          (0#16 ++ (core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16) := by
      unfold bioDecode; simp only [hhiF, Bool.false_eq_true, ↓reduceIte]
    rw [hdecEq]
    cases hd : bioDecode ((core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
        (0#16 ++ (core2ImemWords.getD (pc.toNat / 4) 0#32).extractLsb' 16 16) with
    | none => rw [hd] at hwp'; exact absurd hwp'.2 (by decide)
    | some d => rw [hd] at hwp'; exact ⟨d, rfl, hwp'.2⟩

private theorem eventually_ct_leak_ext {img : ByteArray} {baseAddr : BitVec 32}
    {Q : MachineStateCT 32 → Prop} {st₀ : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q st₀) :
    ∃ stF Ls, Q stF ∧ stF.leak = st₀.leak ++ Ls := by
  induction hev with
  | done s hq => exact ⟨s, [], hq, by simp⟩
  | step s midP hs _ ih =>
    have hs1 := (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x img baseAddr s
      midP).mp hs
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

private theorem bioWriteMasked_preserves_ext_imem (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4) (hlo : 0x09e0 ≤ addr.toNat)
    (hhi : addr.toNat < 0x1000) :
    (bioWriteMasked 2 sh addr wdata strb).extMem = sh.extMem ∧
    ∀ i < 560, ((bioWriteMasked 2 sh addr wdata strb).imems.get 2).readWord (BitVec.ofNat 10 i) =
      (sh.imems.get 2).readWord (BitVec.ofNat 10 i) := by
  have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have hroute : routeAddr sh.filter addr = .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := by
    unfold routeAddr; dsimp only; rw [htop]; rfl
  unfold bioWriteMasked; rw [hroute]
  refine ⟨rfl, fun i hi => ?_⟩
  have hne : BitVec.ofNat 10 i ≠ (addr &&& ~~~3#32).extractLsb' 2 10 := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    have h2 : (addr &&& ~~~3#32).toNat = (addr.toNat / 4) * 4 := by wnf_omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
    omega
  simp only [Vec4.get_set_same, WordMem.writeMasked]
  split
  · rfl
  · unfold WordMem.readWord WordMem.writeWord
    have hne' : (BitVec.ofNat 10 i == (addr &&& 4294967292#32).extractLsb' 2 10) = false :=
      beq_false_of_ne (by simpa [show (~~~3#32 : BitVec 32) = 4294967292#32 by decide] using hne)
    simp [List.lookup, hne']

private def c2EffectsStackStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    c2EffectsStackStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, c2EffectsStackStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    (0x09e0 ≤ a.toNat ∧ a.toNat < 0x1000) ∧ ∀ m, c2EffectsStackStores (ret m)
  | _ => True

private theorem c2EffectsStackStores_req {ctor a n k}
    (hctor : ∀ sp c, c2EffectsStackStores (c ()) → c2EffectsStackStores (ctor sp c))
    (hk : c2EffectsStackStores (k ())) :
    c2EffectsStackStores (Kraken.require_access ctor a n k) := by
  unfold Kraken.require_access; dsimp only; split
  · exact hctor _ _ hk
  · exact hctor _ _ (hctor _ _ hk)

private theorem evalBioEffects_preserves_ext_imem (sh : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hloc : c2EffectsStackStores eff)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects 2 sh eff = some (st', sh')) :
    sh'.extMem = sh.extMem ∧
    ∀ i < 560, (sh'.imems.get 2).readWord (BitVec.ofNat 10 i) =
      (sh.imems.get 2).readWord (BitVec.ofNat 10 i) := by
  induction eff generalizing sh with
  | done _ => cases he; exact ⟨rfl, fun _ _ => rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh hloc he
  | nonmem_load _ _ _ _ ih => exact ih _ _ sh (hloc _ _) he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals
      have ⟨he1, hi1⟩ := ih _ _ (hloc.2 _) he
      have hwm := bioWriteMasked_preserves_ext_imem sh a
      exact ⟨he1.trans (hwm _ _ hloc.1.1 hloc.1.2).1,
        fun i hi => (hi1 i hi).trans ((hwm _ _ hloc.1.1 hloc.1.2).2 i hi)⟩
  | _ => cases he

private theorem bioReadHalf_eq_bytes_even2 (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf 2 shared a = bioReadByte 2 shared (a + 1#32) ++ bioReadByte 2 shared a := by
  have hw : bioReadWord32 2 shared (a + 1#32) = bioReadWord32 2 shared a := by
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
    rw [hbit1]; have ha := a.isLt
    simp only [BitVec.extractLsb', Nat.shiftRight_zero, BitVec.toNat_ofNat, BitVec.toNat_add]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte; rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem stepCore_pure_ext_imem {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {Q : MachineState 32 → Prop}
    (him : Core2ImemLoaded sh.imems)
    (hrel : BioKrakenRelScratch 2 img baseAddr core sh ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hsafe : C2LeakSafe (byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks))
    (hpPc : IsCore2PurePc core.pc) :
    let res := stepCore 2 core sh {}
    res.2.1.extMem = sh.extMem ∧ Core2ImemLoaded res.2.1.imems := by
  obtain ⟨_, hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  obtain ⟨d, hdec, hpure⟩ := bioDecode_of_core2PurePc him hpPc
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
  have hszEven : d.size = 2 ∨ d.size = 4 := by have := (bioDecode_spec hdec).2.2.1; omega
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by have := hrel.pcEven; wnf_omega
  have hpcSW : ks.pc.toBitVec.setWidth 32 = core.pc := by
    rw [hrel.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
  -- Match `d.size = sz ∧ d.instr = ins` generically from `hrel.codeEq` (ZERO concrete `img`
  -- unfolding!)
  have ⟨hszM, hI⟩ : d.size = sz ∧ d.instr = ins := by
    have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by rw [hrel.pcEq]; wnf_omega
    have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
    have hbo := hrel.codeEq.1
    let off := core.pc.toNat - baseAddr.toNat
    have hRB : ∀ k, off + k < img.size →
        bioReadByte 2 sh (core.pc + BitVec.ofNat 32 k) = (byteAt img (off + k)).toBitVec :=
      fun k hk => by
        have ha : core.pc + BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 (off + k) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [ha]; exact hrel.codeEq.2.2 (off + k) hk
    have hloFn : off + 2 ≤ img.size → bioFetchHalf 2 sh core.pc = readU16LE img off := fun h2 => by
      have h0 : bioReadByte 2 sh core.pc = (byteAt img off).toBitVec := by
        simpa using hRB 0 (by omega)
      unfold bioFetchHalf readU16LE
      rw [bioReadHalf_eq_bytes_even2 sh core.pc hrel.pcEven,
        show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
    have hw32Fn : off + 4 ≤ img.size → bioFetchWord32 2 sh core.pc = readU32LE img off :=
      fun h4 => by
      have h0 : bioReadByte 2 sh core.pc = (byteAt img off).toBitVec := by
        simpa using hRB 0 (by omega)
      have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
      unfold bioFetchWord32 readU32LE
      rw [bioReadHalf_eq_bytes_even2 sh core.pc hrel.pcEven,
        bioReadHalf_eq_bytes_even2 sh (core.pc + 2#32) he2,
        show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
        show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
        show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
        hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]; wnf_omega
    unfold fetchDecode at hfd
    simp only [hin, ↓reduceIte, Config.rv32imc, Config.ialign, hpcNat] at hfd
    split at hfd
    · split at hfd
      · rename_i _ h2
        by_cases h32 : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
          true
        · rw [ite_eq_left h32] at hfd
          split at hfd
          · rename_i h4
            simp only [Config.hasExt32, Bool.or_self] at hfd
            unfold bioDecode at hdec; rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
            cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd32] at hfd; cases hfd
            | some i0 =>
              rw [hd32] at hfd hdec; dsimp only at hfd hdec; cases hfd
              cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
          · cases hfd
        · rw [ite_eq_right h32] at hfd
          unfold bioDecode at hdec; rw [hloFn h2, ite_eq_right h32] at hdec
          cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd16] at hfd; cases hfd
          | some i0 =>
            rw [hd16] at hfd hdec; dsimp only at hfd hdec; cases hfd
            cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
            · cases hdec
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
              subst hdec; exact ⟨rfl, rfl⟩
      · cases hfd
    · cases hfd
  -- Now evaluate `stepCoreCleanOp` and use `hsafe.2` for store addresses in `[0x9e0, 0x1000)`
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 2 core sh {} hrel.notTrapped hrel.noPending
    (by rwa [hpcAl]) hwf]
  have hStoreAddr : ∀ (rs2 : Reg) (dst : MemExpr),
      (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
      letI : Kraken.Labels := ⟨fun _ => none⟩
      let pc0 := core.pc &&& ~~~1#32
      let a := dst.eval (archEvalRegs 2 core sh {} d.instr.op)
        ⟨Int64.ofBitVec (pc0.zeroExtend 64),
         Int64.ofBitVec (((pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩
      0x09e0 ≤ a.toNat ∧ a.toNat < 0x1000 := by
    letI : Kraken.Labels := ⟨fun _ => none⟩
    intro rs2 dst hstore
    have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
    have hbaseSc : isRv32eScratchReg dst.base = true := by
      rcases hstore with h | h | h <;>
        (rw [h] at hopSc
         dsimp only [opUsesOnlyRv32eScratchRegs, opSrcRegs, opArchRd] at hopSc
         exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hopSc).1).2)
    have hRead : ∀ r : Reg, isRv32eScratchReg r = true →
        readBioReg 2 core sh {} r = ks.data.regs.get r := fun r hr => by
      by_cases h16 : r.toNat < 16
      · have : readBioReg 2 core sh {} r = core.regs.get r := by
          cases r <;> first | rfl | exact absurd h16 (by decide)
        rw [this]; exact (hrel.regsEq r h16).symm
      · cases r with
        | x26 => exact hrel.x26Eq.symm
        | x27 => exact hrel.x27Eq.symm
        | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
    have hSetBase (rf : RegFile 32)
        (hlt : dst.base.toNat < 16 → rf.get dst.base = ks.data.regs.get dst.base) :
        (if dst.base.toNat ≥ 16 then rf.set dst.base (readBioReg 2 core sh {} dst.base) else rf).get
          dst.base = ks.data.regs.get dst.base := by
      by_cases h16' : dst.base.toNat ≥ 16
      · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16'; exact absurd h16' (by decide)
        rw [ite_eq_left h16', RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
      · rw [ite_eq_right h16']; exact hlt (by omega)
    have hBaseEq : (archEvalRegs 2 core sh {} d.instr.op).get dst.base =
      ks.data.regs.get dst.base := by
      have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
        rcases hstore with h | h | h <;> (rw [h]; rfl)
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
    have hNextEq : (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
        (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 d.size := by
      rw [hpcAl, hpcSW]
      have hev : (core.pc + BitVec.ofNat 32 d.size).getLsbD 0 = false := by
        have := hrel.pcEven; rcases hszEven with h2 | h2 <;> (rw [h2]; wnf_bv)
      wnf_omega
    let rngK : Std.Rco Int64 :=
      ⟨ks.pc, Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) +
        BitVec.ofNat 32 d.size).zeroExtend 64)⟩
    have hRangeEq : (⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
        Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
          BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ : Std.Rco Int64) = rngK := by
      dsimp only [rngK]; rw [hNextEq, hpcAl, ← hrel.pcEq]
    have hΔ := hsafe.2
    unfold byteStepDelta at hΔ; rw [hfd, ← hszM, ← hI] at hΔ; dsimp only at hΔ
    have hEvalEq : dst.eval (archEvalRegs 2 core sh {} d.instr.op)
        ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
         Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
           BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ = dst.eval ks.data.regs rngK := by
      unfold MemExpr.eval; rw [hBaseEq, hRangeEq]
    dsimp only; rw [hEvalEq]
    rcases hstore with hop | hop | hop
    · exact hΔ _ .W8 (by rw [hop]; dsimp only [Operation.leakEvents, Operation.ctClass, rngK]; simp)
    · exact hΔ _ .W16 (by rw [hop]; dsimp only [Operation.leakEvents, Operation.ctClass, rngK]
                          simp)
    · exact hΔ _ .W32 (by rw [hop]; dsimp only [Operation.leakEvents, Operation.ctClass, rngK]
                          simp)
  have hDev : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem ∧
      (applyDeviceWrite c' sh' rd w).2.imems = sh'.imems := fun _ _ rd _ => by
        cases rd <;> exact ⟨rfl, rfl⟩
  have hM : ∀ nextPc wbVal? shM,
      execBioDatapathOp 2 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 2 core sh {} d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
      shM.extMem = sh.extMem ∧ Core2ImemLoaded shM.imems := by
    intro nextPc wbVal? shM hdp
    have hPopE : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem := rfl
    have hPopI : (popMaskedFifos sh (archFifoRdMask d.instr.op)).imems = sh.imems := rfl
    have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
        {ret : MachineData 32 → Effects 32},
        (0x09e0 ≤ addr.toNat ∧ addr.toNat < 0x1000) → (∀ md, c2EffectsStackStores (ret md)) →
        c2EffectsStackStores
          (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) := by
      intro rf mw addr v ret hL hret; unfold MachineData.store; split
      · exact trivial
      · refine c2EffectsStackStores_req (fun _ _ h => h) ?_
        cases Mem.loadInt (∅ : Mem 32) _ _ with
        | some _ => exact hret _
        | none => exact ⟨hL, fun _ => hret _⟩
    unfold execBioDatapathOp at hdp; dsimp only at hdp
    cases heff : evalBioEffects 2 (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
    | some res =>
      rcases res with ⟨st', sh'⟩; rw [heff] at hdp; cases hdp
      have ⟨he1, hi1⟩ := evalBioEffects_preserves_ext_imem _ _ ?_ heff
      · refine ⟨he1.trans hPopE, fun i hi => ?_⟩
        have h560 : i < 560 := by
          change i < core2ImemWords.length at hi; rw [core2ImemWords_length] at hi; exact hi
        exact (hi1 i h560).trans (hPopI ▸ him i hi)
      · cases hop : d.instr.op with
        | SB rs2 dst =>
          have hL := hStoreAddr rs2 dst (Or.inl hop); rw [hop] at hL
          dsimp only [Operation.interp, Config.bits, Xlen.bits]
          exact hStoreEff hL (fun _ => trivial)
        | SH rs2 dst =>
          have hL := hStoreAddr rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL
          dsimp only [Operation.interp, Config.bits, Xlen.bits]
          exact hStoreEff hL (fun _ => trivial)
        | SW rs2 dst =>
          have hL := hStoreAddr rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL
          dsimp only [Operation.interp, Config.bits, Xlen.bits]
          exact hStoreEff hL (fun _ => trivial)
        | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
          unfold Operation.interp MachineData.load
          dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]; split
          · exact trivial
          · refine c2EffectsStackStores_req (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _ with
            | some _ => exact trivial
            | none => intro _ _; exact trivial
        | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
        | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
        | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
        | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
        | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
        | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
        | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
          unfold Operation.interp; dsimp only [Config.bits, Xlen.bits]; repeat split
          all_goals exact trivial
        | _ => rw [hop] at hsup; cases hsup
    | none =>
      rw [heff] at hdp
      cases hop : d.instr.op with
      | SH rs2 dst =>
        have hL := hStoreAddr rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL hdp
        simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
        rcases hdp with ⟨_, _, rfl⟩
        unfold bioWriteHalf
        split <;>
          exact ⟨(bioWriteMasked_preserves_ext_imem _ _ _ _ hL.1 hL.2).1.trans hPopE,
            fun i hi =>
              ((bioWriteMasked_preserves_ext_imem _ _ _ _ hL.1 hL.2).2 i
                (by change i < core2ImemWords.length at hi; rw [core2ImemWords_length] at hi
                    exact hi)).trans
                (hPopI ▸ him i hi)⟩
      | SW rs2 dst =>
        have hL := hStoreAddr rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL hdp
        simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
        rcases hdp with ⟨_, _, rfl⟩
        unfold bioWriteWord32
        exact ⟨(bioWriteMasked_preserves_ext_imem _ _ _ _ hL.1 hL.2).1.trans hPopE,
          fun i hi =>
            ((bioWriteMasked_preserves_ext_imem _ _ _ _ hL.1 hL.2).2 i
              (by change i < core2ImemWords.length at hi; rw [core2ImemWords_length] at hi
                  exact hi)).trans
              (hPopI ▸ him i hi)⟩
      | _ =>
        rw [hop] at hdp; simp only [execMisalignedFallback] at hdp
        cases hdp <;> exact ⟨hPopE, hPopI ▸ him⟩
  unfold stepCoreCleanOp
  cases checkArchReadBlock core sh d.instr.op with
  | some _ => exact ⟨rfl, him⟩
  | none =>
    dsimp only
    cases hdp : execBioDatapathOp 2 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 2 core sh {} d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => exact ⟨rfl, him⟩
    | some res =>
      rcases res with ⟨nextPc, wbVal?, shM⟩
      have ⟨heM, hiM⟩ := hM nextPc wbVal? shM hdp
      cases opArchRd d.instr.op <;> cases wbVal? <;> try exact ⟨heM, hiM⟩
      rename_i rd wdata; dsimp only
      cases checkWriteBlock shM {} rd with
      | none =>
        dsimp only; have ⟨hdE, hdI⟩ := hDev core shM rd wdata
        exact ⟨hdE.trans heM, hdI ▸ hiM⟩
      | some _ => dsimp only; split <;> first | exact ⟨heM, hiM⟩ | exact ⟨rfl, him⟩

/-- Shared Layer-B GPIO-irrelevance theorem for Core 2 clean instructions (no `x21..x25`). -/
theorem core2_bioCoreGpioIrrel_of_clean {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf 2 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 2 sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hs1 : (opSrcRegs d.instr.op).1 ≠ some .x21)
    (hs2 : (opSrcRegs d.instr.op).2 ≠ some .x21)
    (hrd : match opArchRd d.instr.op with
      | some rd => rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25
      | none => True) :
    BioCoreGpioIrrel 2 c sh := by
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  have hdec' : bioDecode (bioFetchHalf 2 sh' (c.pc &&& ~~~1#32))
      (bioFetchWord32 2 sh' (c.pc &&& ~~~1#32)) = some d := hdec
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed 2 c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed 2 c sh' env hnt hnp hdec' hwf]
  have hRdReg : ∀ r : Reg, r ≠ .x21 → readBioReg 2 c sh' env r = readBioReg 2 c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs 2 c sh' env d.instr.op = archEvalRegs 2 c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2; simp only [h1, h2, hRdReg r2 (fun h => hs2 (by rw [h2, h]))]
    · rename_i r1; simp only [h1, h2, hRdReg r1 (fun h => hs1 (by rw [h1, h]))]
    · rename_i r1 r2
      simp only [h1, h2, hRdReg r1 (fun h => hs1 (by rw [h1, h])),
        hRdReg r2 (fun h => hs2 (by rw [h2, h]))]
  have hWr : ∀ s a w strb, bioWriteMasked 2 { s with gpio := g } a w strb =
      { bioWriteMasked 2 s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects 2 { s with gpio := g } eff =
      (evalBioEffects 2 s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff => by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hDp : ∀ s er pc op sz rd?,
      execBioDatapathOp 2 { s with gpio := g } er pc op sz rd? =
        (execBioDatapathOp 2 s er pc op sz rd?).map fun p => (p.1, p.2.1,
          { p.2.2 with gpio := g }) :=
    fun s er pc op sz rd? => by
      simp only [execBioDatapathOp, hEff]
      cases evalBioEffects 2 s _ <;> try rfl
      cases op <;> simp [execMisalignedFallback, bioReadHalf, bioReadWord32, bioWriteHalf,
        bioWriteWord32, hWr]
  have hDw : ∀ s rd w, (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
      applyDeviceWrite c { s with gpio := g } rd w =
        ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ rd _ h => by cases rd <;> first | rfl | grind
  have hCw : ∀ s rd, checkWriteBlock { s with gpio := g } env rd = checkWriteBlock s env rd :=
    fun _ rd => by cases rd <;> rfl
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c sh' d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c sh' d.instr.op = checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos sh' (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp 2 (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs 2 c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hRdOpt : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata; simp only [Option.map]; rw [hRdOpt] at hrd; rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata hrd]
      | some _ => dsimp only; split <;> rfl

private theorem core2_io_of_ct_aux {img : ByteArray} {baseAddr : BitVec 32}
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (him₀ : Core2ImemLoaded sh₀.imems)
    (hrel₀ : BioKrakenRelScratch 2 img baseAddr core₀ sh₀ ks₀)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q ⟨ks₀, k₀⟩)
    (hSafeQ : ∀ stF Ls, Q stF → stF.leak = k₀ ++ Ls → C2LeakSafe Ls) :
    ∃ (L : LeakTrace 32) (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec 2 core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 2 img baseAddr core' sh' ks' ∧
      Core2ImemLoaded sh'.imems ∧ Q ⟨ks', k₀ ++ L⟩ := by
  generalize hst₀ : (⟨ks₀, k₀⟩ : MachineStateCT 32) = st₀ at hev
  induction hev generalizing core₀ sh₀ ks₀ k₀ with
  | done st hq =>
    cases hst₀
    exact ⟨[], core₀, sh₀, ks₀,
      (fun clks hcl => by
        cases clks with
        | nil => exact CoreIoExec.refl 2 core₀ sh₀
        | cons _ _ => cases hcl),
      hrel₀, him₀, (by simpa using hq)⟩
  | step st midP hstep hnext ih =>
    cases hst₀
    have hstep1 : byteStep1 Config.rv32imc img baseAddr ks₀ (fun ms' =>
        midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage baseAddr img.size ks₀.pc
    · let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks₀
      obtain ⟨ks1', hr1, hmid1'⟩ := byteStepRel_exists hstep1
      have hsafeΔ : C2LeakSafe Δ := by
        obtain ⟨stF, Ls, hqF, hLk⟩ := eventually_ct_leak_ext (hnext _ hmid1')
        have hSL := hSafeQ stF (Δ ++ Ls) hqF (by simpa [List.append_assoc] using hLk)
        exact ⟨fun pc sz hm => hSL.1 pc sz (List.mem_append_left _ hm),
          fun a mw hm => hSL.2 a mw (List.mem_append_left _ hm)⟩
      have hpcSW : ks₀.pc.toBitVec.setWidth 32 = core₀.pc := by
        rw [hrel₀.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
      have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hpcSW]
      have hpPc : IsCore2PurePc core₀.pc := by
        obtain ⟨sz, _, _, hΔeq, _⟩ :=
          byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
        have hmem : LeakEvent.fetch (ks₀.pc.toBitVec.setWidth 32) sz ∈ Δ := by
          dsimp only [Δ]; rw [hΔeq]; simp
        have hp := hsafeΔ.1 _ _ hmem
        rwa [hpcSW] at hp
      obtain ⟨d, hdec, hpure⟩ := bioDecode_of_core2PurePc him₀ hpPc
      have hbio : match bioDecode (bioFetchHalf 2 sh₀ core₀.pc) (bioFetchWord32 2 sh₀ core₀.pc) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False := by
        rw [hdec]; exact hpure
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have ⟨hext1, him1⟩ := stepCore_pure_ext_imem him₀ hrel₀ hin hstep1 hsafeΔ hpPc
      rcases hst : stepCore 2 core₀ sh₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hext1 him1; rw [hst] at hsim hext1 him1
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, hoth, _, ks1, _, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := by have := hrel₀.pcEven; wnf_omega
      have hirr : ∀ env, stepCore 2 core₀ sh₀ env = (c1, sh1, .stepped) := fun env => by
        rw [← hst]
        exact stepCore_env_irrelevant_of_pureRv32eScratch 2 core₀ sh₀ env {}
          hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hpure
      have hnoq : NoQuantumAccess 2 core₀ sh₀ :=
        noQuantumAccess_of_stepCore_nonQuantum 2 core₀ sh₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      have hnog : BioCoreGpioIrrel 2 core₀ sh₀ := by
        have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
        have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true :=
          ((Bool.and_eq_true _ _).mp hpure).2
        unfold opUsesOnlyRv32eScratchRegs at hop; simp only [Bool.and_eq_true] at hop
        have hng : ∀ r : Reg, isRv32eScratchReg r = true →
            r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := fun r hr => by
          cases r <;> first | exact absurd hr (by decide) | decide
        refine core2_bioCoreGpioIrrel_of_clean hrel₀.notTrapped hrel₀.noPending
          (by rwa [hpcAl]) hwf ?_ ?_ ?_
        · cases hs1 : (opSrcRegs d.instr.op).1 with
          | none => simp
          | some r => rw [hs1] at hop; intro h; exact (hng r hop.1.2).1 (Option.some.inj h)
        · cases hs2 : (opSrcRegs d.instr.op).2 with
          | none => simp
          | some r => rw [hs2] at hop; intro h; exact (hng r hop.2).1 (Option.some.inj h)
        · cases hrd : opArchRd d.instr.op with
          | none => trivial
          | some r => rw [hrd] at hop; exact hng r hop.1.1
      have hSafeQ' : ∀ stF Ls, Q stF → stF.leak = (k₀ ++ Δ) ++ Ls → C2LeakSafe Ls :=
        fun stF Ls hqF hLk => by
          have hSL := hSafeQ stF (Δ ++ Ls) hqF (by simpa [List.append_assoc] using hLk)
          exact ⟨fun pc sz hm => hSL.1 pc sz (List.mem_append_right _ hm),
            fun a mw hm => hSL.2 a mw (List.mem_append_right _ hm)⟩
      obtain ⟨L', core', sh', ks', hExec', hrel', him', hQ'⟩ :=
        ih ⟨ks1, k₀ ++ Δ⟩ hmid1 him1 hrel1 hSafeQ' rfl
      refine ⟨Δ ++ L', core', sh', ks', fun clks hcl => ?_, hrel', him',
        by simpa [List.append_assoc] using hQ'⟩
      rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : CoreIoExec 2 core₀ sh₀ [clk] c1 sh1 [] [core₀.pc] :=
          CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
            ⟨hfif, hevb, hfev, hext1, hflt, hirq⟩ hgp hoth
        simpa using h1.trans (hExec' rest (by simp at hcl; exact hcl))
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks₀ = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, k₀⟩ hmid him₀ hrel₀ hSafeQ rfl

/-- **One-Shot `C2Reach` → `CoreIoExec 2` Lifter (`c2Reach_to_coreIoExec`):**
Lifts any `C2Reach` (`CtProfile.bao1x`) compute span with `C2LeakSafe Δ` directly into pure
`BioIsa` `CoreIoExec 2` emitting zero IO ops, preserving `Core2ImemLoaded`, `FIFO3`, and
`eventBits`, and syncing the updated 392-word stack `st'`. -/
theorem c2Reach_to_coreIoExec
    {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {st st' : Fin 392 → BitVec 32} {regs' : RegFile 32} {pc₀ pc₁ : Nat} {Δ : LeakTrace 32}
    (hpc₀Lt : pc₀ < 2 ^ 32) (hpc₀Even : pc₀ % 2 = 0) (_hpc₁Lt : pc₁ < 2 ^ 32)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = BitVec.ofNat 32 pc₀)
    (him₀ : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hreach : C2Reach
      ⟨⟨core₀.toScratchRegFile, mkCore2Mem st, {}⟩, Int64.ofNat pc₀⟩
      ⟨⟨regs', mkCore2Mem st', {}⟩, Int64.ofNat pc₁⟩ Δ)
    (hsafe : C2LeakSafe Δ) :
    ∃ core₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Δ).length →
        CoreIoExec 2 core₀ sh₀ clks core₁ sh₁ [] (fetchPcsOfLeak Δ)) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = BitVec.ofNat 32 pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core₁.regs.get r = regs'.get r) ∧
      core₁.gpioMask = regs'.get .x26 ∧ core₁.eventMask = regs'.get .x27 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  let ks₀ : MachineState 32 := ⟨⟨core₀.toScratchRegFile, mkCore2Mem st, {}⟩, Int64.ofNat pc₀⟩
  have hpcEven : core₀.pc.getLsbD 0 = false := by
    rw [hpc]; simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_zero,
      decide_eq_false_iff_not]; omega
  have hpcEq : ks₀.pc = Int64.ofBitVec (core₀.pc.zeroExtend 64) := by
    dsimp only [ks₀]; rw [hpc]
    apply Int64.toBitVec_inj.mp
    have h1 : (Int64.ofNat pc₀).toBitVec = BitVec.ofNat 64 pc₀ := rfl
    rw [h1, Int64.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hrel₀ : BioKrakenRelScratch 2 core2TextImg 0#32 core₀ sh₀ ks₀ :=
    ⟨⟨hnt, hnp, hpcEven, hpcEq, fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      bioMemAgrees_mkCore2Mem him₀ st hst,
      bioLocalSramDom_implies_noAliasDom (bioLocalSramDom_mkCore2Mem st),
      core2Text_codeMatches him₀, codeDisj_mkCore2Mem st⟩,
     core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  obtain ⟨L, core₁, sh₁, ks₁, hExec, hrel₁, him₁, ⟨hks₁, hLk⟩⟩ :=
    core2_io_of_ct_aux him₀ hrel₀ (hreach.to_eventually [])
      (fun _ Ls ⟨_, hL⟩ hL' => by
        rw [List.nil_append] at hL hL'; rw [hL] at hL'; subst hL'; exact hsafe)
  have hLeq : L = Δ := by simpa using hLk
  subst hLeq
  subst hks₁
  have hpc₁ : core₁.pc = BitVec.ofNat 32 pc₁ := by
    have hp := hrel₁.pcEq
    have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hp
    have hL : (Int64.ofNat pc₁).toBitVec.setWidth 32 = BitVec.ofNat 32 pc₁ := by
      have h1 : (Int64.ofNat pc₁).toBitVec = BitVec.ofNat 64 pc₁ := rfl
      rw [h1]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hR : (Int64.ofBitVec (core₁.pc.zeroExtend 64)).toBitVec.setWidth 32 = core₁.pc := by
      wnf_omega
    rw [hL, hR] at h32; exact h32.symm
  have hEx0 := hExec (List.replicate (fetchPcsOfLeak L).length 0#30) List.length_replicate
  exact ⟨core₁, sh₁, hExec, hrel₁.notTrapped, hrel₁.noPending, hpc₁,
    fun r hr => (hrel₁.regsEq r hr).symm, hrel₁.x26Eq.symm, hrel₁.x27Eq.symm,
    him₁, readBioWords_of_bioMemAgrees_mkCore2Mem hrel₁.memEq,
    hEx0.comm_eq.1, hEx0.comm_eq.2.1, hEx0.comm_eq.2.2.1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
