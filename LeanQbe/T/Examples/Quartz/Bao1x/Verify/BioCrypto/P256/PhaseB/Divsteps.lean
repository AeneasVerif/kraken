/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.StepKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified SafeGCD `divsteps_swar_half` & `divsteps_n` (`P256.PhaseB.Divsteps`)

Native `byteStepCTPure` (`CtProfile.bao1x`) machine-code proofs directly over `phaseBTextImg`:
1. `divsteps_swar_half_spec` (`0x0008..0x037c`): 15 unrolled `DIVSTEP2_SWAR_OPT` steps + SWAR
unpack.
2. `divsteps_n_spec` (`0x037c..0x03be`): 2× `divsteps_swar_half` + 2×2 matrix multiply = `mDivstep2N
30`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Bind-style ALU block stepper: introduces a genuinely opaque `rf'` (`∀ rf', P rf' → ...`),
preventing nested `evalAluBlock` expansion during kernel typechecking! -/
theorem aluBlockPure_bind {d : MachineData 32} {tr : LeakTrace 32} {off : Nat}
    {block : List (Nat × Instr)} {P : RegFile 32 → Prop} {Q : MachineStateCT 32 → Prop}
    (hro : RodataInv d.dmem)
    (hchk : checkPhaseBAluBlock off block = true)
    (heval : P (evalAluBlock off block d.regs))
    (hcont : ∀ rf', P rf' →
      Eventually byteStepCTPure Q
        ⟨⟨{ d with regs := rf' }, Int64.ofNat (off + blockBytes block)⟩,
          tr ++ aluBlockLeak off block⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ :=
  aluBlockPure_sound hro hchk (hcont _ heval)

/-! ## 1. Compact `≤ 6`-Instruction ALU Blocks & Standalone Eval Lemmas -/

noncomputable def swarPrologueBlock : List (Nat × Instr) := [
  (2, ⟨.ADDI .x8 .x0 (.int64 1)⟩),
  (2, ⟨.LUI .x3 (.int64 16)⟩)
]

noncomputable def swarStepA : List (Nat × Instr) := [
  (4, ⟨.SLLI .x13 .x12 31⟩),
  (4, ⟨.SRAI .x14 .x10 31⟩),
  (2, ⟨.SRAI .x13 .x13 31⟩),
  (2, ⟨.AND .x14 .x14 .x13⟩),
  (2, ⟨.XOR .x10 .x10 .x14⟩),
  (2, ⟨.ADDI .x10 .x10 (.int64 (-1))⟩)
]

noncomputable def swarStepB1 : List (Nat × Instr) := [
  (4, ⟨.AND .x15 .x8 .x13⟩),
  (2, ⟨.AND .x13 .x13 .x11⟩),
  (2, ⟨.XOR .x13 .x13 .x14⟩),
  (2, ⟨.SUB .x13 .x13 .x14⟩),
  (2, ⟨.XOR .x15 .x15 .x14⟩),
  (4, ⟨.XOR .x9 .x11 .x12⟩)
]

noncomputable def swarStepB2 : List (Nat × Instr) := [
  (2, ⟨.AND .x9 .x9 .x14⟩),
  (2, ⟨.XOR .x11 .x11 .x9⟩),
  (2, ⟨.ADD .x12 .x12 .x13⟩),
  (2, ⟨.SRAI .x12 .x12 1⟩),
  (4, ⟨.SUB .x15 .x15 .x14⟩)
]

noncomputable def swarStepC : List (Nat × Instr) := [
  (4, ⟨.XOR .x13 .x8 .x3⟩),
  (2, ⟨.AND .x13 .x13 .x14⟩),
  (2, ⟨.XOR .x8 .x8 .x13⟩),
  (2, ⟨.ADD .x3 .x3 .x15⟩),
  (2, ⟨.SLLI .x8 .x8 1⟩)
]

noncomputable def swarEpilogueA1 : List (Nat × Instr) := [
  (4, ⟨.LUI .x15 (.int64 393216)⟩),
  (4, ⟨.LUI .x14 (.int64 6)⟩),
  (4, ⟨.ADD .x13 .x8 .x14⟩),
  (2, ⟨.SLLI .x13 .x13 16⟩),
  (2, ⟨.SRLI .x13 .x13 16⟩),
  (2, ⟨.SUB .x13 .x13 .x14⟩)
]

noncomputable def swarEpilogueA2 : List (Nat × Instr) := [
  (2, ⟨.SUB .x8 .x8 .x13⟩),
  (2, ⟨.ADD .x8 .x8 .x15⟩),
  (2, ⟨.SRLI .x8 .x8 16⟩),
  (2, ⟨.SUB .x8 .x8 .x14⟩)
]

noncomputable def swarEpilogueB : List (Nat × Instr) := [
  (2, ⟨.ADD .x15 .x0 .x3⟩),
  (2, ⟨.SLLI .x15 .x15 16⟩),
  (2, ⟨.SRAI .x15 .x15 16⟩),
  (4, ⟨.SUB .x9 .x3 .x15⟩),
  (2, ⟨.SRAI .x9 .x9 16⟩)
]

private theorem swarCopy0_halves_eq :
    (List.range 15).all (fun i =>
      (List.range 28).all (fun j =>
        phaseBHalfFast (6 + 28 * i + j) == phaseBHalfFast (6 + j))) = true := by
  decide

private theorem swarStepA_copy0 : checkPhaseBAluBlock 0x000c swarStepA = true := by decide
private theorem swarStepB1_copy0 : checkPhaseBAluBlock 0x001c swarStepB1 = true := by decide
private theorem swarStepB2_copy0 : checkPhaseBAluBlock 0x002c swarStepB2 = true := by decide
private theorem swarStepC_copy0 : checkPhaseBAluBlock 0x0038 swarStepC = true := by decide
private theorem swarStepC_copy14_last :
    checkNoQuantaWord (phaseBLatchedAt 0x0354) = true := by decide

private theorem phaseBHalfFast_swar_eq {i j : Nat} (hi : i < 15) (hj : j < 28) :
    phaseBHalfFast (6 + 28 * i + j) = phaseBHalfFast (6 + j) := by
  have h1 := List.all_eq_true.mp swarCopy0_halves_eq i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))

private theorem swarStep_aluBlock_copy {i rel : Nat} {blk : List (Nat × Instr)}
    (hi : i < 15) (hrelEv : rel % 2 = 0) (hrelEnd : rel + blockBytes blk ≤ 56)
    (h0 : checkPhaseBAluBlock (0x000c + rel) blk = true) :
    checkPhaseBAluBlock (0x000c + 56 * i + rel) blk = true := by
  induction blk generalizing rel with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [checkPhaseBAluBlock, Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
    rcases h0 with ⟨⟨⟨⟨hlt0, hfd0⟩, hpure0⟩, hok⟩, hrest0⟩
    have hsz : sz = 2 ∨ sz = 4 := by
      unfold phaseBFetchDecodeFast at hfd0
      dsimp only at hfd0
      split at hfd0
      · by_cases h32 : ((phaseBHalfFast ((0x000c + rel) / 2)).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hfd0
          split at hfd0
          · cases hdec : decode32 .RV32 _ <;>
            (rw [hdec] at hfd0
             cases hfd0)
            exact Or.inr rfl
          · cases hfd0
        · rw [ite_eq_right h32] at hfd0
          cases hdec : decode16 .RV32 _ <;>
            (rw [hdec] at hfd0
             cases hfd0)
          exact Or.inl rfl
      · cases hfd0
    have hfitB : rel + sz ≤ 56 := by
      simp only [blockBytes] at hrelEnd
      omega
    have hh0 : phaseBHalfFast ((0x000c + 56 * i + rel) / 2) =
        phaseBHalfFast ((0x000c + rel) / 2) := by
      have h1 : (0x000c + 56 * i + rel) / 2 = 6 + 28 * i + rel / 2 := by omega
      have h2 : (0x000c + rel) / 2 = 6 + rel / 2 := by omega
      rw [h1, h2]
      exact phaseBHalfFast_swar_eq hi (by omega)
    have hh1 : ∀ (d : Nat), rel + 2 * d < 56 →
        phaseBHalfFast ((0x000c + 56 * i + rel) / 2 + d) =
          phaseBHalfFast ((0x000c + rel) / 2 + d) := by
      intro d hd
      have h1 : (0x000c + 56 * i + rel) / 2 + d = 6 + 28 * i + (rel / 2 + d) := by omega
      have h2 : (0x000c + rel) / 2 + d = 6 + (rel / 2 + d) := by omega
      rw [h1, h2]
      exact phaseBHalfFast_swar_eq hi (by omega)
    have hfd : phaseBFetchDecodeFast (0x000c + 56 * i + rel) = some (sz, ins) := by
      unfold phaseBFetchDecodeFast at hfd0 ⊢
      dsimp only at hfd0 ⊢
      have hc1 : (0x000c + 56 * i + rel) % 2 = 0 ∧ 0x000c + 56 * i + rel + 2 ≤ 0x0ecc := by omega
      have hc0 : (0x000c + rel) % 2 = 0 ∧ 0x000c + rel + 2 ≤ 0x0ecc := by omega
      simp only [hc1, hc0, hh0] at hfd0 ⊢
      by_cases h32 : ((phaseBHalfFast ((0x000c + rel) / 2)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hfd0 ⊢
        have h4_1 : 0x000c + 56 * i + rel + 4 ≤ 0x0ecc := by omega
        have h4_0 : 0x000c + rel + 4 ≤ 0x0ecc := by omega
        have hlt54 : rel + 2 < 56 := by
          by_cases h54 : rel = 54
          · subst h54
            exact absurd h32 (by decide)
          · omega
        simp only [h4_1, h4_0, ↓reduceIte] at hfd0 ⊢
        unfold phaseBFetch32Fast at hfd0 ⊢
        rw [hh1 1 hlt54, hh0]
        exact hfd0
      · rw [ite_eq_right h32] at hfd0 ⊢
        exact hfd0
    have hpure : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x000c + 56 * i + rel)) = true := by
      have hlatEq : checkNoQuantaWord (phaseBLatchedAt (0x000c + 56 * i + rel + sz)) = true := by
        by_cases hlt56 : rel + sz < 56
        · have hnextEq : phaseBLatchedAt (0x000c + 56 * i + rel + sz) =
              phaseBLatchedAt (0x000c + rel + sz) := by
            unfold phaseBLatchedAt phaseBFetch32Fast
            dsimp only
            have hmod : decide ((0x000c + 56 * i + rel + sz) % 4 ≥ 2) =
                decide ((0x000c + rel + sz) % 4 ≥ 2) := by
              by_cases hc : (0x000c + rel + sz) % 4 ≥ 2
              · have hc' : (0x000c + 56 * i + rel + sz) % 4 ≥ 2 := by omega
                simp [hc, hc']
              · have hc' : ¬ (0x000c + 56 * i + rel + sz) % 4 ≥ 2 := by omega
                simp [hc, hc']
            have ha : (0x000c + 56 * i + rel + sz) / 2 = 6 + 28 * i + (rel + sz) / 2 := by
              rcases hsz with rfl | rfl <;> omega
            have hb : (0x000c + rel + sz) / 2 = 6 + (rel + sz) / 2 := by
              rcases hsz with rfl | rfl <;> omega
            have h0' : phaseBHalfFast ((0x000c + 56 * i + rel + sz) / 2) =
                phaseBHalfFast ((0x000c + rel + sz) / 2) := by
              rw [ha, hb]
              exact phaseBHalfFast_swar_eq hi (by omega)
            rw [h0', hmod]
            split
            · rfl
            · by_cases hlt54 : rel + sz + 2 < 56
              · have ha1 : (0x000c + 56 * i + rel + sz) / 2 + 1 =
                    6 + 28 * i + ((rel + sz) / 2 + 1) := by
                  rcases hsz with rfl | rfl <;> omega
                have hb1 : (0x000c + rel + sz) / 2 + 1 = 6 + ((rel + sz) / 2 + 1) := by
                  rcases hsz with rfl | rfl <;> omega
                rw [ha1, hb1, phaseBHalfFast_swar_eq hi (by omega)]
              · have heq54 : 0x000c + rel + sz = 66 := by rcases hsz with rfl | rfl <;> omega
                exfalso
                have h54ok : ((0x000c + rel + sz) % 4 ≥ 2) ∧
                    ((phaseBHalfFast ((0x000c + rel + sz) / 2)).extractLsb' 0 2 != 3#2) = true := by
                  rw [heq54]
                  exact ⟨by decide, by decide⟩
                rename_i hnot
                exact hnot (by simp [h54ok.1, h54ok.2])
          rw [hnextEq]
          unfold checkPureAndPrecondAtPc at hpure0
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x000c + rel < 2 ^ 32),
            Bool.and_eq_true, beq_iff_eq] at hpure0
          cases hd0 : bioDecode (phaseBHalfFast ((0x000c + rel) / 2))
              (phaseBFetch32Fast ((0x000c + rel) / 2)) with
          | none =>
            rw [hd0] at hpure0
            cases hpure0.2
          | some d0 =>
            rw [hd0] at hpure0
            have hdsz : d0.size = sz := by
              unfold bioDecode at hd0
              unfold phaseBFetchDecodeFast at hfd0
              dsimp only at hd0 hfd0
              have hc0 : (0x000c + rel) % 2 = 0 ∧ 0x000c + rel + 2 ≤ 0x0ecc := by omega
              simp only [hc0] at hfd0
              by_cases h32 : ((phaseBHalfFast ((0x000c + rel) / 2)).extractLsb' 0 2 == 3#2) = true
              · rw [ite_eq_left h32] at hfd0 hd0
                have h4_0 : 0x000c + rel + 4 ≤ 0x0ecc := by omega
                simp only [h4_0, ↓reduceIte] at hfd0
                cases hdec : decode32 .RV32 _ <;>
                  (rw [hdec] at hfd0 hd0
                   simp at hfd0 hd0)
                rcases hd0 with ⟨_, rfl⟩
                exact hfd0.1
              · rw [ite_eq_right h32] at hfd0 hd0
                cases hdec : decode16 .RV32 _ <;>
                  (rw [hdec] at hfd0 hd0
                   simp at hfd0 hd0)
                rcases hd0 with ⟨_, rfl⟩
                exact hfd0.1
            simp only [Bool.and_eq_true, hdsz] at hpure0
            exact hpure0.2.1.2
        · have heq56 : rel + sz = 56 := by omega
          by_cases hi14 : i < 14
          · have hnextEq : phaseBLatchedAt (0x000c + 56 * i + rel + sz) =
                phaseBLatchedAt 0x000c := by
              unfold phaseBLatchedAt phaseBFetch32Fast
              dsimp only
              have h1 : 0x000c + 56 * i + rel + sz = 0x000c + 56 * (i + 1) := by omega
              rw [h1]
              have ha1 : (0x000c + 56 * (i + 1)) / 2 + 1 = 6 + 28 * (i + 1) + 1 := by omega
              have ha : (0x000c + 56 * (i + 1)) / 2 = 6 + 28 * (i + 1) + 0 := by omega
              rw [ha1, ha, phaseBHalfFast_swar_eq (by omega) (by decide),
                phaseBHalfFast_swar_eq (by omega) (by decide)]
              simp [show (0x000c + 56 * (i + 1)) % 4 = 0 by omega]
            rw [hnextEq]
            decide
          · have hiEq : i = 14 := by omega
            subst hiEq
            rw [show 0x000c + 56 * 14 + rel + sz = 0x0354 by omega]
            exact swarStepC_copy14_last
      unfold checkPureAndPrecondAtPc at hpure0 ⊢
      have hm1 : (BitVec.ofNat 32 (0x000c + 56 * i + rel)).toNat = 0x000c + 56 * i + rel := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x000c + 56 * i + rel < 2 ^ 32)]
      have hm0 : (BitVec.ofNat 32 (0x000c + rel)).toNat = 0x000c + rel := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x000c + rel < 2 ^ 32)]
      rw [hm1]
      rw [hm0] at hpure0
      have hb1 : ((0x000c + 56 * i + rel) % 2 == 0) = true := by
        simp
        omega
      have hb1b : (0x000c + 56 * i + rel + 2 ≤ 0x0ecc) := by omega
      have hb0 : ((0x000c + rel) % 2 == 0) = true := by
        simp
        omega
      have hb0b : (0x000c + rel + 2 ≤ 0x0ecc) := by omega
      simp only [hb1, hb1b, hb0, hb0b, decide_true, Bool.true_and, hh0] at hpure0 ⊢
      have hdecEq : bioDecode (phaseBHalfFast ((0x000c + rel) / 2))
          (phaseBFetch32Fast ((0x000c + 56 * i + rel) / 2)) =
          bioDecode (phaseBHalfFast ((0x000c + rel) / 2))
          (phaseBFetch32Fast ((0x000c + rel) / 2)) := by
        unfold bioDecode
        dsimp only
        by_cases h32 : ((phaseBHalfFast ((0x000c + rel) / 2)).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32, ite_eq_left h32]
          have hlt54 : rel + 2 < 56 := by
            by_cases h54 : rel = 54
            · subst h54
              exact absurd h32 (by decide)
            · omega
          unfold phaseBFetch32Fast
          rw [hh1 1 hlt54, hh0]
        · rw [ite_eq_right h32, ite_eq_right h32]
      rw [hdecEq]
      cases hd0 : bioDecode (phaseBHalfFast ((0x000c + rel) / 2))
          (phaseBFetch32Fast ((0x000c + rel) / 2)) with
      | none =>
        rw [hd0] at hpure0
        cases hpure0
      | some d0 =>
        rw [hd0] at hpure0
        have ⟨hdsz, hdop⟩ : d0.size = sz ∧ d0.instr = ins := by
          unfold bioDecode at hd0
          unfold phaseBFetchDecodeFast at hfd0
          dsimp only at hd0 hfd0
          have hc0 : (0x000c + rel) % 2 = 0 ∧ 0x000c + rel + 2 ≤ 0x0ecc := by omega
          simp only [hc0] at hfd0
          by_cases h32 : ((phaseBHalfFast ((0x000c + rel) / 2)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hfd0 hd0
            have h4_0 : 0x000c + rel + 4 ≤ 0x0ecc := by omega
            simp only [h4_0, ↓reduceIte] at hfd0
            cases hdec : decode32 .RV32 _ <;>
              (rw [hdec] at hfd0 hd0
               simp at hfd0 hd0)
            rcases hd0 with ⟨_, rfl⟩
            exact ⟨hfd0.1, hfd0.2⟩
          · rw [ite_eq_right h32] at hfd0 hd0
            cases hdec : decode16 .RV32 _ <;>
              (rw [hdec] at hfd0 hd0
               simp at hfd0 hd0)
            rcases hd0 with ⟨_, rfl⟩
            exact ⟨hfd0.1, hfd0.2⟩
        simp only [Bool.and_eq_true] at hpure0 ⊢
        refine ⟨⟨hpure0.1.1, hdsz ▸ hlatEq⟩, ?_⟩
        rw [hdop]
        cases hop : ins.op <;> first
          | rfl
          | rw [hop] at hok
            simp [isAluOpOk] at hok
    refine ⟨⟨⟨⟨by omega, hfd⟩, hpure⟩, hok⟩, ?_⟩
    have hnext := ih (rel := rel + sz) (by rcases hsz with rfl | rfl <;> omega)
      (by
        simp only [blockBytes] at hrelEnd
        omega)
      (by simpa only [Nat.add_assoc] using hrest0)
    simpa only [Nat.add_assoc] using hnext

/-! ## 2. Fast Standalone Eval Lemmas (`≤ 6` instrs each, `< 0.2s` kernel check!) -/

private def swarStepA_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x13 = (rf.get .x12 <<< 31).sshiftRight 31 ∧
  rf1.get .x14 = (rf.get .x10).sshiftRight 31 &&& (rf.get .x12 <<< 31).sshiftRight 31 ∧
  rf1.get .x10 = (rf.get .x10 ^^^ rf1.get .x14) + BitVec.ofInt 32 (-1) ∧
  rf1.get .x11 = rf.get .x11 ∧ rf1.get .x12 = rf.get .x12 ∧
  rf1.get .x8 = rf.get .x8 ∧ rf1.get .x3 = rf.get .x3 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarStepA_eval (off : Nat) (rf : RegFile 32) :
    swarStepA_post rf (evalAluBlock off swarStepA rf) := by
  have hm1 : ((-1 : Int64).toBitVec.setWidth 32) = BitVec.ofInt 32 (-1) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarStepA]
  · rf_norm [swarStepA]
  · rf_norm [swarStepA, hm1]
  · rf_norm [swarStepA]
  · rf_norm [swarStepA]
  · rf_norm [swarStepA]
  · rf_norm [swarStepA]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarStepA])

private def swarStepB1_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x10 = rf.get .x10 ∧ rf1.get .x11 = rf.get .x11 ∧ rf1.get .x12 = rf.get .x12 ∧
  rf1.get .x14 = rf.get .x14 ∧ rf1.get .x8 = rf.get .x8 ∧ rf1.get .x3 = rf.get .x3 ∧
  rf1.get .x13 = ((rf.get .x13 &&& rf.get .x11) ^^^ rf.get .x14) - rf.get .x14 ∧
  rf1.get .x15 = (rf.get .x8 &&& rf.get .x13) ^^^ rf.get .x14 ∧
  rf1.get .x9 = rf.get .x11 ^^^ rf.get .x12 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarStepB1_eval (off : Nat) (rf : RegFile 32) :
    swarStepB1_post rf (evalAluBlock off swarStepB1 rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · rf_norm [swarStepB1]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarStepB1])

private def swarStepB2_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x10 = rf.get .x10 ∧
  rf1.get .x11 = rf.get .x11 ^^^ (rf.get .x9 &&& rf.get .x14) ∧
  rf1.get .x12 = (rf.get .x12 + rf.get .x13).sshiftRight 1 ∧
  rf1.get .x15 = rf.get .x15 - rf.get .x14 ∧
  rf1.get .x14 = rf.get .x14 ∧ rf1.get .x8 = rf.get .x8 ∧ rf1.get .x3 = rf.get .x3 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarStepB2_eval (off : Nat) (rf : RegFile 32) :
    swarStepB2_post rf (evalAluBlock off swarStepB2 rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarStepB2]
  · rf_norm [swarStepB2]
  · rf_norm [swarStepB2]
  · rf_norm [swarStepB2]
  · rf_norm [swarStepB2]
  · rf_norm [swarStepB2]
  · rf_norm [swarStepB2]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarStepB2])

private def swarStepC_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x10 = rf.get .x10 ∧ rf1.get .x11 = rf.get .x11 ∧ rf1.get .x12 = rf.get .x12 ∧
  rf1.get .x8 = (rf.get .x8 ^^^ ((rf.get .x8 ^^^ rf.get .x3) &&& rf.get .x14)) <<< 1 ∧
  rf1.get .x3 = rf.get .x3 + rf.get .x15 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarStepC_eval (off : Nat) (rf : RegFile 32) :
    swarStepC_post rf (evalAluBlock off swarStepC rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarStepC]
  · rf_norm [swarStepC]
  · rf_norm [swarStepC]
  · rf_norm [swarStepC]
  · rf_norm [swarStepC]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarStepC])

private def swarEpilogueA1_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x10 = rf.get .x10 ∧ rf1.get .x11 = rf.get .x11 ∧
  rf1.get .x12 = rf.get .x12 ∧ rf1.get .x3 = rf.get .x3 ∧
  rf1.get .x8 = rf.get .x8 ∧ rf1.get .x14 = 0x00006000#32 ∧ rf1.get .x15 = 0x60000000#32 ∧
  rf1.get .x13 = (unpackBiasedUV (rf.get .x8)).1 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarEpilogueA1_eval (rf : RegFile 32) :
    swarEpilogueA1_post rf (evalAluBlock 0x0354 swarEpilogueA1 rf) := by
  have h6 : ((6 : Int64).toBitVec.setWidth 32 <<< 12) = 0x00006000#32 := by decide
  have h60 : ((393216 : Int64).toBitVec.setWidth 32 <<< 12) = 0x60000000#32 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarEpilogueA1]
  · rf_norm [swarEpilogueA1]
  · rf_norm [swarEpilogueA1]
  · rf_norm [swarEpilogueA1]
  · rf_norm [swarEpilogueA1]
  · rf_norm [swarEpilogueA1, h6]
  · rf_norm [swarEpilogueA1, h60]
  · rf_norm [swarEpilogueA1, unpackBiasedUV, h6]
    rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarEpilogueA1])

private def swarEpilogueA2_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x10 = rf.get .x10 ∧ rf1.get .x11 = rf.get .x11 ∧
  rf1.get .x12 = rf.get .x12 ∧ rf1.get .x3 = rf.get .x3 ∧ rf1.get .x13 = rf.get .x13 ∧
  rf1.get .x8 = (((rf.get .x8 - rf.get .x13) + rf.get .x15) >>> 16) - rf.get .x14 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarEpilogueA2_eval (rf : RegFile 32) :
    swarEpilogueA2_post rf (evalAluBlock 0x0366 swarEpilogueA2 rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarEpilogueA2]
  · rf_norm [swarEpilogueA2]
  · rf_norm [swarEpilogueA2]
  · rf_norm [swarEpilogueA2]
  · rf_norm [swarEpilogueA2]
  · rf_norm [swarEpilogueA2]
    rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarEpilogueA2])

private def swarEpilogueB_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x10 = rf.get .x10 ∧ rf1.get .x11 = rf.get .x11 ∧ rf1.get .x12 = rf.get .x12 ∧
  rf1.get .x13 = rf.get .x13 ∧ rf1.get .x8 = rf.get .x8 ∧
  rf1.get .x15 = (unpackSignedQR (rf.get .x3)).1 ∧
  rf1.get .x9 = (unpackSignedQR (rf.get .x3)).2 ∧
  (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rf1.get r = rf.get r)

private theorem swarEpilogueB_eval (rf : RegFile 32) :
    swarEpilogueB_post rf (evalAluBlock 0x036e swarEpilogueB rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [swarEpilogueB]
  · rf_norm [swarEpilogueB]
  · rf_norm [swarEpilogueB]
  · rf_norm [swarEpilogueB]
  · rf_norm [swarEpilogueB]
  · rf_norm [swarEpilogueB, unpackSignedQR, BitVec.zero_add]
  · rf_norm [swarEpilogueB, unpackSignedQR, BitVec.zero_add]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rf_norm [swarEpilogueB])

/-! ## 3. `divsteps_swar_half` (`0x0008..0x037c`) -/

noncomputable def swarOneStepLeak (off : Nat) : LeakTrace 32 :=
  aluBlockLeak off swarStepA ++ aluBlockLeak (off + 16) swarStepB1 ++
    aluBlockLeak (off + 32) swarStepB2 ++ aluBlockLeak (off + 44) swarStepC

noncomputable def swarStepsLeak : Nat → Nat → LeakTrace 32
  | _, 0 => []
  | off, k + 1 => swarOneStepLeak off ++ swarStepsLeak (off + 56) k

/-- Public-only CT leak trace of `divsteps_swar_half` (`0x0008..0x037c`). -/
noncomputable def divstepsSwarHalfLeak (retPc : BitVec 32) : LeakTrace 32 :=
  aluBlockLeak 0x0008 swarPrologueBlock ++
  swarStepsLeak 0x000c 15 ++
  aluBlockLeak 0x0354 swarEpilogueA1 ++
  aluBlockLeak 0x0366 swarEpilogueA2 ++
  aluBlockLeak 0x036e swarEpilogueB ++
  [.fetch 0x037a#32 2, .jalr retPc]

private theorem swarOneStep_spec {d : MachineData 32} {tr : LeakTrace 32} {k : Nat}
    (hk : k < 15) (hro : RodataInv d.dmem) :
    let off := 0x000c + 56 * k
    let st' := divstep2SwarStep
      ⟨d.regs.get .x10, d.regs.get .x11, d.regs.get .x12, d.regs.get .x8, d.regs.get .x3⟩
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofNat (off + 56) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .x10 = st'.m ∧ st.ms.data.regs.get .x11 = st'.f0 ∧
        st.ms.data.regs.get .x12 = st'.g0 ∧ st.ms.data.regs.get .x8 = st'.uv ∧
        st.ms.data.regs.get .x3 = st'.qr ∧
        (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], st.ms.data.regs.get r = d.regs.get r) ∧
        st.leak = tr ++ swarOneStepLeak off)
      ⟨⟨d, Int64.ofNat off⟩, tr⟩ := by
  dsimp only
  have hA : checkPhaseBAluBlock (0x000c + 56 * k) swarStepA = true := by
    simpa using swarStep_aluBlock_copy (rel := 0) hk (by decide) (by decide) swarStepA_copy0
  have hB1 : checkPhaseBAluBlock (0x001c + 56 * k) swarStepB1 = true := by
    simpa [show 0x000c + 56 * k + 16 = 0x001c + 56 * k by omega] using
      swarStep_aluBlock_copy (rel := 16) hk (by decide) (by decide) swarStepB1_copy0
  have hB2 : checkPhaseBAluBlock (0x002c + 56 * k) swarStepB2 = true := by
    simpa [show 0x000c + 56 * k + 32 = 0x002c + 56 * k by omega] using
      swarStep_aluBlock_copy (rel := 32) hk (by decide) (by decide) swarStepB2_copy0
  have hC : checkPhaseBAluBlock (0x0038 + 56 * k) swarStepC = true := by
    simpa [show 0x000c + 56 * k + 44 = 0x0038 + 56 * k by omega] using
      swarStep_aluBlock_copy (rel := 44) hk (by decide) (by decide) swarStepC_copy0
  have h16 : 0x000c + 56 * k + 16 = 0x001c + 56 * k := by omega
  have h32 : 0x001c + 56 * k + 16 = 0x002c + 56 * k := by omega
  have h44 : 0x002c + 56 * k + 12 = 0x0038 + 56 * k := by omega
  have h56 : 0x0038 + 56 * k + 12 = 0x000c + 56 * k + 56 := by omega
  refine aluBlockPure_bind (block := swarStepA) hro hA (swarStepA_eval _ _) fun rf1 eA => ?_
  rw [show blockBytes swarStepA = 16 by decide, h16]
  refine aluBlockPure_bind (block := swarStepB1) hro hB1 (swarStepB1_eval _ _) fun rf2 eB1 => ?_
  rw [show blockBytes swarStepB1 = 16 by decide, h32]
  refine aluBlockPure_bind (block := swarStepB2) hro hB2 (swarStepB2_eval _ _) fun rf3 eB2 => ?_
  rw [show blockBytes swarStepB2 = 12 by decide, h44]
  refine aluBlockPure_bind (block := swarStepC) hro hC (swarStepC_eval _ _) fun rf4 eC => .done _ ?_
  rw [show blockBytes swarStepC = 12 by decide, h56]
  dsimp only [divstep2SwarStep]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eC.1, eB2.1, eB1.1, eA.2.2.1, eA.2.1]
  · rw [eC.2.1, eB2.2.1, eB1.2.1, eB1.2.2.2.2.2.2.2.2.1, eB1.2.2.2.1, eA.2.2.2.1, eA.2.2.2.2.1,
      eA.2.1]
  · rw [eC.2.2.1, eB2.2.2.1, eB1.2.2.1, eB1.2.2.2.2.2.2.1, eA.2.2.2.2.1, eA.2.2.2.1, eA.1, eA.2.1,
      BitVec.and_comm ((d.regs.get .x12 <<< 31).sshiftRight 31) (d.regs.get .x11)]
  · rw [eC.2.2.2.1, eB2.2.2.2.2.2.1, eB2.2.2.2.2.2.2.1, eB2.2.2.2.2.1,
      eB1.2.2.2.2.1, eB1.2.2.2.2.2.1, eB1.2.2.2.1, eA.2.2.2.2.2.1, eA.2.2.2.2.2.2.1, eA.2.1]
  · rw [eC.2.2.2.2.1, eB2.2.2.2.2.2.2.1, eB2.2.2.2.1, eB1.2.2.2.2.2.1, eB1.2.2.2.2.2.2.2.1,
      eB1.2.2.2.1, eA.2.2.2.2.2.1, eA.2.2.2.2.2.2.1, eA.1, eA.2.1]
  · intro r hr
    exact (eC.2.2.2.2.2 r hr).trans ((eB2.2.2.2.2.2.2.2 r hr).trans
      ((eB1.2.2.2.2.2.2.2.2.2 r hr).trans (eA.2.2.2.2.2.2.2 r hr)))
  · rw [swarOneStepLeak, show 0x001c + 56 * k = 0x000c + 56 * k + 16 by omega,
      show 0x002c + 56 * k = 0x000c + 56 * k + 32 by omega,
      show 0x0038 + 56 * k = 0x000c + 56 * k + 44 by omega]
    simp only [List.append_assoc]

private theorem divstepsSwarHalf_m (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).m = (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).m := rfl
private theorem divstepsSwarHalf_f0 (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).f0 = (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).f0 := rfl
private theorem divstepsSwarHalf_g0 (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).g0 = (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).g0 := rfl
private theorem divstepsSwarHalf_u (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).u =
      (unpackBiasedUV (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).uv).1 := rfl
private theorem divstepsSwarHalf_v (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).v =
      (unpackBiasedUV (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).uv).2 := rfl
private theorem divstepsSwarHalf_q (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).q =
      (unpackSignedQR (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).qr).1 := rfl
private theorem divstepsSwarHalf_r (k : Nat) (m f0 g0 : BitVec 32) :
    (divstepsSwarHalf k m f0 g0).r =
      (unpackSignedQR (divstep2SwarN k ⟨m, f0, g0, 1#32, 0x10000#32⟩).qr).2 := rfl

/-- Exact CT machine-code spec for `divsteps_swar_half` (`0x0008..0x037c`). -/
theorem divsteps_swar_half_spec {d : MachineData 32} {tr : LeakTrace 32} {retPc : BitVec 32}
    (hro : RodataInv d.dmem) (hra : d.regs.get .x1 = retPc) (hev : retPc.toNat % 2 = 0) :
    let res := divstepsSwarHalf 15 (d.regs.get .x10) (d.regs.get .x11) (d.regs.get .x12)
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧
        st.ms.data.regs.get .x10 = res.m ∧ st.ms.data.regs.get .x11 = res.f0 ∧
        st.ms.data.regs.get .x12 = res.g0 ∧ st.ms.data.regs.get .x13 = res.u ∧
        st.ms.data.regs.get .x8 = res.v ∧ st.ms.data.regs.get .x15 = res.q ∧
        st.ms.data.regs.get .x9 = res.r ∧
        (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], st.ms.data.regs.get r = d.regs.get r) ∧
        st.leak = tr ++ divstepsSwarHalfLeak retPc)
      ⟨⟨d, Int64.ofNat 0x0008⟩, tr⟩ := by
  dsimp only
  refine aluBlockPure_sound (block := swarPrologueBlock) hro (by decide) ?_
  rw [show blockBytes swarPrologueBlock = 4 by decide]
  have h15 : ∀ (n : Nat) (hn : n ≤ 15) (d0 : MachineData 32) (tr0 : LeakTrace 32),
      d0.dmem = d.dmem →
      Eventually byteStepCTPure
        (fun st =>
          let st' := divstep2SwarN n
            ⟨d0.regs.get .x10, d0.regs.get .x11, d0.regs.get .x12, d0.regs.get .x8, d0.regs.get .x3⟩
          st.ms.pc = Int64.ofNat 0x0354 ∧
          st.ms.data.dmem = d.dmem ∧
          st.ms.data.regs.get .x10 = st'.m ∧ st.ms.data.regs.get .x11 = st'.f0 ∧
          st.ms.data.regs.get .x12 = st'.g0 ∧ st.ms.data.regs.get .x8 = st'.uv ∧
          st.ms.data.regs.get .x3 = st'.qr ∧
          (∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], st.ms.data.regs.get r = d0.regs.get r) ∧
          st.leak = tr0 ++ swarStepsLeak (0x000c + 56 * (15 - n)) n)
        ⟨⟨d0, Int64.ofNat (0x000c + 56 * (15 - n))⟩, tr0⟩ := by
    intro n
    induction n with
    | zero =>
      intro _ d0 tr0 hdm0
      exact .done _ ⟨rfl, hdm0, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp [swarStepsLeak]⟩
    | succ m ih =>
      intro hm15 d0 tr0 hdm0
      refine eventually_bind (swarOneStep_spec (k := 15 - (m + 1)) (by omega) (hdm0.symm ▸ hro))
        fun st1 hst1 => ?_
      rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
      rcases hst1 with ⟨hpc1, hdm1, hm1, hf1, hg1, huv1, hqr1, hpres1, hlk1⟩
      dsimp only at hpc1 hdm1 hm1 hf1 hg1 huv1 hqr1 hpres1 hlk1
      subst hpc1
      have hoff : 0x000c + 56 * (15 - (m + 1)) + 56 = 0x000c + 56 * (15 - m) := by omega
      rw [hoff]
      refine eventually_mono (ih (by omega) d1 tr1 (hdm1.trans hdm0)) fun st hst => ?_
      rcases hst with ⟨hpc, hdm, hm, hf, hg, huv, hqr, hpres, hlk⟩
      have hst1Eq : (⟨d1.regs.get .x10, d1.regs.get .x11, d1.regs.get .x12,
          d1.regs.get .x8, d1.regs.get .x3⟩ : SwarRegState) =
          divstep2SwarStep ⟨d0.regs.get .x10, d0.regs.get .x11, d0.regs.get .x12,
            d0.regs.get .x8, d0.regs.get .x3⟩ := by
        rw [hm1, hf1, hg1, huv1, hqr1]
      rw [hst1Eq] at hm hf hg huv hqr
      rw [swarStepsLeak, divstep2SwarN]
      refine ⟨hpc, hdm, hm, hf, hg, huv, hqr, fun r hr => (hpres r hr).trans (hpres1 r hr), ?_⟩
      rw [hlk, hlk1, hoff, List.append_assoc]
  refine eventually_bind (h15 15 (by decide) _ _ rfl) fun st hst => ?_
  rcases st with ⟨⟨d1, pc1⟩, tr1⟩
  rcases hst with ⟨hpc1, hdm1, hm1, hf1, hg1, huv1, hqr1, hpres1, hlk1⟩
  dsimp only at hpc1 hdm1 hm1 hf1 hg1 huv1 hqr1 hpres1 hlk1
  subst hpc1
  have hro1 : RodataInv d1.dmem := hdm1.symm ▸ hro
  refine aluBlockPure_bind (block := swarEpilogueA1) hro1 (by decide) (swarEpilogueA1_eval _)
    fun rfA1 eA1 => ?_
  rw [show blockBytes swarEpilogueA1 = 18 by decide]
  refine aluBlockPure_bind (block := swarEpilogueA2) hro1 (by decide) (swarEpilogueA2_eval _)
    fun rfA2 eA2 => ?_
  rw [show blockBytes swarEpilogueA2 = 8 by decide]
  refine aluBlockPure_bind (block := swarEpilogueB) hro1 (by decide) (swarEpilogueB_eval _)
    fun rfB eB => ?_
  rw [show blockBytes swarEpilogueB = 12 by decide]
  have hrfPres : ∀ r ∈ [Reg.x1, .x2, .x5, .x6, .x7, .x26, .x27], rfB.get r = d.regs.get r := by
    intro r hr
    have h0 : (evalAluBlock 0x0008 swarPrologueBlock d.regs).get r = d.regs.get r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rf_norm [swarPrologueBlock])
    exact (eB.2.2.2.2.2.2.2 r hr).trans ((eA2.2.2.2.2.2.2 r hr).trans
      ((eA1.2.2.2.2.2.2.2.2 r hr).trans ((hpres1 r hr).trans h0)))
  have hra1 : rfB.get .x1 = retPc := (hrfPres .x1 (by simp)).trans hra
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro1 (by decide) (by decide) hra1 hev
    (.done _ ?_)
  have hpro :
      (evalAluBlock 0x0008 swarPrologueBlock d.regs).get .x10 = d.regs.get .x10 ∧
      (evalAluBlock 0x0008 swarPrologueBlock d.regs).get .x11 = d.regs.get .x11 ∧
      (evalAluBlock 0x0008 swarPrologueBlock d.regs).get .x12 = d.regs.get .x12 ∧
      (evalAluBlock 0x0008 swarPrologueBlock d.regs).get .x8 = 0x00000001#32 ∧
      (evalAluBlock 0x0008 swarPrologueBlock d.regs).get .x3 = 0x00010000#32 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rf_norm [swarPrologueBlock]
    · rf_norm [swarPrologueBlock]
    · rf_norm [swarPrologueBlock]
    · rf_norm [swarPrologueBlock]
      decide
    · rf_norm [swarPrologueBlock]
      decide
  rw [hpro.1, hpro.2.1, hpro.2.2.1, hpro.2.2.2.1, hpro.2.2.2.2] at hm1 hf1 hg1 huv1 hqr1
  refine ⟨rfl, hdm1,
    by
      dsimp only
      rw [eB.1, eA2.1, eA1.1, hm1, divstepsSwarHalf_m],
    by
      dsimp only
      rw [eB.2.1, eA2.2.1, eA1.2.1, hf1, divstepsSwarHalf_f0],
    by
      dsimp only
      rw [eB.2.2.1, eA2.2.2.1, eA1.2.2.1, hg1, divstepsSwarHalf_g0],
    by
      dsimp only
      rw [eB.2.2.2.1, eA2.2.2.2.2.1, eA1.2.2.2.2.2.2.2.1, huv1, divstepsSwarHalf_u],
    by
      dsimp only
      rw [eB.2.2.2.2.1, eA2.2.2.2.2.2.1, eA1.2.2.2.2.1, eA1.2.2.2.2.2.1,
        eA1.2.2.2.2.2.2.1, eA1.2.2.2.2.2.2.2.1, huv1, divstepsSwarHalf_v]
      rfl,
    by
      dsimp only
      rw [eB.2.2.2.2.2.1, eA2.2.2.2.1, eA1.2.2.2.1, hqr1, divstepsSwarHalf_q],
    by
      dsimp only
      rw [eB.2.2.2.2.2.2.1, eA2.2.2.2.1, eA1.2.2.2.1, hqr1, divstepsSwarHalf_r],
    hrfPres, ?_⟩
  rw [show 0x000c + 56 * (15 - 15) = 0x000c from rfl] at hlk1
  dsimp only
  rw [divstepsSwarHalfLeak, hlk1]
  simp only [List.append_assoc]

/-! ## 4. `divsteps_n` (`0x037c..0x03be`) -/

noncomputable def divstepsNMidBlock : List (Nat × Instr) := [
  (2, ⟨.ADD .x26 .x0 .x13⟩),
  (2, ⟨.ADD .x27 .x0 .x8⟩),
  (2, ⟨.ADD .x5 .x0 .x15⟩),
  (2, ⟨.ADD .x6 .x0 .x9⟩)
]

noncomputable def divstepsNMatA : List (Nat × Instr) := [
  (4, ⟨.MUL .x14 .x13 .x26⟩),
  (4, ⟨.MUL .x3 .x8 .x5⟩),
  (4, ⟨.MUL .x4 .x13 .x27⟩),
  (4, ⟨.MUL .x11 .x8 .x6⟩),
  (2, ⟨.ADD .x14 .x14 .x3⟩),
  (2, ⟨.ADD .x4 .x4 .x11⟩)
]

noncomputable def divstepsNMatB1 : List (Nat × Instr) := [
  (4, ⟨.MUL .x3 .x15 .x27⟩),
  (4, ⟨.MUL .x6 .x9 .x6⟩),
  (4, ⟨.MUL .x11 .x15 .x26⟩),
  (4, ⟨.MUL .x5 .x9 .x5⟩)
]

noncomputable def divstepsNMatB2 : List (Nat × Instr) := [
  (2, ⟨.ADD .x6 .x6 .x3⟩),
  (2, ⟨.ADD .x5 .x5 .x11⟩),
  (2, ⟨.ADD .x8 .x0 .x14⟩),
  (2, ⟨.ADD .x9 .x0 .x4⟩)
]

private def divstepsNMatA_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x2 = rf.get .x2 ∧ rf1.get .x10 = rf.get .x10 ∧ rf1.get .x15 = rf.get .x15 ∧
  rf1.get .x9 = rf.get .x9 ∧ rf1.get .x26 = rf.get .x26 ∧ rf1.get .x27 = rf.get .x27 ∧
  rf1.get .x5 = rf.get .x5 ∧ rf1.get .x6 = rf.get .x6 ∧
  rf1.get .x14 = rf.get .x13 * rf.get .x26 + rf.get .x8 * rf.get .x5 ∧
  rf1.get .x4 = rf.get .x13 * rf.get .x27 + rf.get .x8 * rf.get .x6

private theorem divstepsNMatA_eval (rf : RegFile 32) :
    divstepsNMatA_post rf (evalAluBlock 0x038c divstepsNMatA rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rf_norm [divstepsNMatA])

private def divstepsNMatB1_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x2 = rf.get .x2 ∧ rf1.get .x10 = rf.get .x10 ∧
  rf1.get .x14 = rf.get .x14 ∧ rf1.get .x4 = rf.get .x4 ∧
  rf1.get .x3 = rf.get .x15 * rf.get .x27 ∧ rf1.get .x6 = rf.get .x9 * rf.get .x6 ∧
  rf1.get .x11 = rf.get .x15 * rf.get .x26 ∧ rf1.get .x5 = rf.get .x9 * rf.get .x5

private theorem divstepsNMatB1_eval (rf : RegFile 32) :
    divstepsNMatB1_post rf (evalAluBlock 0x03a0 divstepsNMatB1 rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rf_norm [divstepsNMatB1])

private def divstepsNMatB2_post (rf rf1 : RegFile 32) : Prop :=
  rf1.get .x2 = rf.get .x2 ∧ rf1.get .x10 = rf.get .x10 ∧
  rf1.get .x8 = rf.get .x14 ∧ rf1.get .x9 = rf.get .x4 ∧
  rf1.get .x5 = rf.get .x5 + rf.get .x11 ∧ rf1.get .x6 = rf.get .x6 + rf.get .x3

private theorem divstepsNMatB2_eval (rf : RegFile 32) :
    divstepsNMatB2_post rf (evalAluBlock 0x03b0 divstepsNMatB2 rf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rf_norm [divstepsNMatB2]
  · rf_norm [divstepsNMatB2]
  · rf_norm [divstepsNMatB2, BitVec.zero_add]
  · rf_norm [divstepsNMatB2, BitVec.zero_add]
  · rf_norm [divstepsNMatB2]
  · rf_norm [divstepsNMatB2]

/-- 15-step SWAR tracking of `(f0, g0) mod 2^15` + `m` bounds for composing two 15-step halves. -/
private theorem divstep2SwarN_preserves_fg (k r : Nat) (hk : k + r ≤ 30) (s : DivstepState)
    (hm_lo : -(2 ^ 30 : Int) + ((k + r : Nat) : Int) ≤ s.m)
    (hm_hi : s.m ≤ (2 ^ 30 : Int) - ((k + r : Nat) : Int))
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ (k + r) : Int) = s.f % (2 ^ (k + r) : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ (k + r) : Int) = s.g % (2 ^ (k + r) : Int)) :
    let s' := mDivstep2N k s
    let st' := divstep2SwarN k
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    (-(2 ^ 30 : Int)) + (r : Int) ≤ s'.m ∧ s'.m ≤ (2 ^ 30 : Int) - (r : Int) ∧
    (st'.f0.toNat : Int) % (2 ^ r : Int) = s'.f % (2 ^ r : Int) ∧
    (st'.g0.toNat : Int) % (2 ^ r : Int) = s'.g % (2 ^ r : Int) := by
  induction k generalizing s f0 g0 with
  | zero =>
    have h0 : 0 + r = r := Nat.zero_add r
    rw [h0] at hm_lo hm_hi hf0 hg0
    exact ⟨hm_lo, hm_hi, hf0, hg0⟩
  | succ k ih =>
    have hstep := divstep2SwarStep_preserves_pack s (k + 1 + r) (by omega) (by omega)
      (by omega) (by omega) f0 g0 hf0 hg0
    let st0 : SwarRegState :=
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    rcases hst : divstep2SwarStep st0 with ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at hstep
    rcases hstep with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1 ⊢
    have hm1 : -(2 ^ 30 : Int) + ((k + r : Nat) : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - ((k + r : Nat) : Int) := by
      clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst
      grind [mDivstep2Step]
    have hkr : k + 1 + r - 1 = k + r := by omega
    rw [hkr] at hf1 hg1
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1]
    exact ih (by omega) (mDivstep2Step s) hm1.1 hm1.2 f1 g1 hf1 hg1

/-- Public-only CT leak trace of `divsteps_n` (`0x037c..0x03be`). -/
noncomputable def divstepsNLeak (sp0 retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x037c#32 2, .fetch 0x037e#32 2, .store (sp0 - 16#32) .W32, .fetch 0x0380#32 2, .jump] ++
  divstepsSwarHalfLeak 0x0382#32 ++
  aluBlockLeak 0x0382 divstepsNMidBlock ++
  [.fetch 0x038a#32 2, .jump] ++
  divstepsSwarHalfLeak 0x038c#32 ++
  aluBlockLeak 0x038c divstepsNMatA ++
  aluBlockLeak 0x03a0 divstepsNMatB1 ++
  aluBlockLeak 0x03b0 divstepsNMatB2 ++
  [.fetch 0x03b8#32 2, .load (sp0 - 16#32) .W32, .fetch 0x03ba#32 2, .fetch 0x03bc#32 2,
    .jalr retPc]

/-- Exact CT machine-code spec for `divsteps_n` (`0x037c..0x03be`), matching
`SwarDivstepMath.mDivstep2N 30`! -/
theorem divsteps_n_spec {d : MachineData 32} {tr : LeakTrace 32}
    {sp0 retPc : BitVec 32} {stk4 : List (BitVec 32)} {R : Mem 32 → Prop}
    {m f g : Int}
    (hstkL : stk4.length = 4) (hspAl : sp0.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hsp : d.regs.get .x2 = sp0) (hra : d.regs.get .x1 = retPc)
    (hm : d.regs.get .x10 = BitVec.ofInt 32 m)
    (hf : d.regs.get .x11 = BitVec.ofInt 32 f)
    (hg : d.regs.get .x12 = BitVec.ofInt 32 g)
    (hm_lo : -(2 ^ 30 : Int) + 30 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 30)
    (hmem : d.dmem =⋆ wordsAt (sp0 - 16#32) stk4 ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    Eventually byteStepCTPure
      (fun st =>
        st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        (st.ms.data.dmem =⋆ wordsAt (sp0 - 16#32) (stk4.set 0 retPc) ⋆
          wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        st.ms.data.regs.get .x2 = sp0 ∧ st.ms.data.regs.get .x1 = retPc ∧
        st.ms.data.regs.get .x10 = BitVec.ofInt 32 s30.m ∧
        (st.ms.data.regs.get .x8).toInt = s30.mat.u ∧
        (st.ms.data.regs.get .x9).toInt = s30.mat.v ∧
        (st.ms.data.regs.get .x5).toInt = s30.mat.q ∧
        (st.ms.data.regs.get .x6).toInt = s30.mat.r ∧
        s30.mat.u.natAbs + s30.mat.v.natAbs ≤ 2 ^ 30 ∧
        s30.mat.q.natAbs + s30.mat.r.natAbs ≤ 2 ^ 30 ∧
        st.leak = tr ++ divstepsNLeak sp0 retPc)
      ⟨⟨d, Int64.ofNat 0x037c⟩, tr⟩ := by
  dsimp only
  have hro : RodataInv d.dmem :=
    ⟨wordsAt (sp0 - 16#32) stk4 ⋆ R, fperm% hmem⟩
  have hsp16 : sp0 + (-16 : Int64).toBitVec.setWidth 32 = sp0 - 16#32 := by wnf_omega
  have hspAl16 : isAligned .W32 (sp0 - 16#32 + BitVec.ofNat 32 (4 * 0)) = true := by
    rw [BitVec.add_zero]
    exact isAligned_w32_of_mod (by wnf_omega)
  have h0i : ((0 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)]) hro (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] = 2 by decide]
  refine pure_step_sw (sz := 2) (rs2 := .x1) (rs1 := .x2) (imm := 0)
    (base := sp0 - 16#32) (ws := stk4) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := 0)
    (by decide) (by decide) (by decide)
    (by rf_norm [hsp, hsp16, h0i])
    (by omega) (by omega) hspAl16 (by
      dsimp only
      fperm hmem)
    fun dm1 hdm1 =>
      ⟨⟨wordsAt (sp0 - 16#32) (stk4.set 0 ((evalAluBlock 0x037c [(2,
        ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).get .x1)) ⋆ R,
        fperm% hdm1⟩, ?_⟩
  have hro1 : RodataInv dm1 :=
    ⟨wordsAt (sp0 - 16#32) (stk4.set 0 ((evalAluBlock 0x037c [(2,
      ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).get .x1)) ⋆ R,
      fperm% hdm1⟩
  refine pure_step_jal (sz := 2) (tgt := 0x0008) (rd := .x1) (imm := -888)
    (by decide) hro1 (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_bind (divsteps_swar_half_spec (retPc := 0x0382#32) hro1
    (by rf_norm) (by decide)) fun st1 hst1 => ?_
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  rcases hst1 with ⟨hpc1, hdm1Eq, hm1, hf1, hg1, hu1, hv1, hq1, hr1, hpres1, hlk1⟩
  dsimp only at hpc1 hdm1Eq hm1 hf1 hg1 hu1 hv1 hq1 hr1 hpres1 hlk1
  have hpc1Eq : pc1 = Int64.ofNat 0x0382 :=
    hpc1.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc1Eq
  have hro1' : RodataInv d1.dmem := hdm1Eq.symm ▸ hro1
  refine aluBlockPure_sound (block := divstepsNMidBlock) hro1' (by decide) ?_
  rw [show blockBytes divstepsNMidBlock = 8 by decide]
  refine pure_step_jal (sz := 2) (tgt := 0x0008) (rd := .x1) (imm := -898)
    (by decide) hro1' (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  refine eventually_bind (divsteps_swar_half_spec (retPc := 0x038c#32) hro1'
    (by rf_norm) (by decide)) fun st2 hst2 => ?_
  rcases st2 with ⟨⟨d2, pc2⟩, tr2⟩
  rcases hst2 with ⟨hpc2, hdm2Eq, hm2, hf2, hg2, hu2, hv2, hq2, hr2, hpres2, hlk2⟩
  dsimp only at hpc2 hdm2Eq hm2 hf2 hg2 hu2 hv2 hq2 hr2 hpres2 hlk2
  have hpc2Eq : pc2 = Int64.ofNat 0x038c :=
    hpc2.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
  subst hpc2Eq
  have hro2 : RodataInv d2.dmem := hdm2Eq.symm ▸ hro1'
  refine aluBlockPure_bind (block := divstepsNMatA) hro2 (by decide) (divstepsNMatA_eval _)
    fun rfMA eMA => ?_
  rw [show blockBytes divstepsNMatA = 20 by decide]
  refine aluBlockPure_bind (block := divstepsNMatB1) hro2 (by decide) (divstepsNMatB1_eval _)
    fun rfMB1 eMB1 => ?_
  rw [show blockBytes divstepsNMatB1 = 16 by decide]
  refine aluBlockPure_bind (block := divstepsNMatB2) hro2 (by decide) (divstepsNMatB2_eval _)
    fun rfMB2 eMB2 => ?_
  rw [show blockBytes divstepsNMatB2 = 8 by decide]
  have hsp2 : rfMB2.get .x2 = sp0 - 16#32 := by
    have hp2 := hpres2 .x2 (by simp)
    have hp1 := hpres1 .x2 (by simp)
    rw [eMB2.1, eMB1.1, eMA.1, hp2]
    dsimp only [divstepsNMidBlock] at hp1 ⊢
    rf_norm
    rw [hp1]
    rf_norm [hsp, hsp16]
  have hdm2 : d2.dmem =⋆ wordsAt (sp0 - 16#32) (stk4.set 0 retPc) ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R := by
    have hraVal : (evalAluBlock 0x037c [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).get .x1 =
        retPc := by rf_norm [hra]
    rw [hdm2Eq, hdm1Eq]
    dsimp only at hdm1
    rw [hraVal] at hdm1
    fperm hdm1
  refine pure_step_lw (sz := 2) (rd := .x1) (rs1 := .x2) (imm := 0)
    (base := sp0 - 16#32) (ws := stk4.set 0 retPc) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
    (i := 0) (by decide) hro2 (by decide) (by decide) (by rw [hsp2, h0i])
    (by simp [hstkL]) (by simp [hstkL]) hspAl16 (by
      dsimp only
      fperm hdm2) ?_
  refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)]) hro2 (by decide) ?_
  rw [show blockBytes [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)] = 2 by decide]
  have hraEnd : (evalAluBlock 0x03ba [(2, ⟨.ADDI .x2 .x2 (.int64 16)⟩)]
      (rfMB2.set .x1 ((stk4.set 0 retPc)[0]'(by simp [hstkL])))).get .x1 = retPc := by
    rf_norm
    exact List.getElem_set_self (by simp [hstkL])
  refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) hro2 (by decide) (by decide) hraEnd hev
    (.done _ ?_)
  -- Connect the two 15-step halves + 2×2 matrix multiply to `mDivstep2N 30`
  have hmod30 : ∀ x : Int, ((BitVec.ofInt 32 x).toNat : Int) % (2 ^ 30 : Int) =
    x % (2 ^ 30 : Int) :=
    fun x => by
      have h32 : ((BitVec.ofInt 32 x).toNat : Int) = x % (2 ^ 32 : Int) := by
        rw [BitVec.toNat_ofInt]
        exact Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
      rw [h32, Int.emod_emod_of_dvd _ ⟨4, by decide⟩]
  have hmod15 : ∀ x : Int, ((BitVec.ofInt 32 x).toNat : Int) % (2 ^ 15 : Int) =
    x % (2 ^ 15 : Int) :=
    fun x => by
      have hdvd15 : (2 ^ 15 : Int) ∣ (2 ^ 30 : Int) := ⟨2 ^ 15, by decide⟩
      rw [← Int.emod_emod_of_dvd ((BitVec.ofInt 32 x).toNat : Int) hdvd15,
        hmod30 x, Int.emod_emod_of_dvd _ hdvd15]
  have hfg15 := divstep2SwarN_preserves_fg 15 15 (by decide) ⟨m, f, g, SwarMat.id⟩
    hm_lo hm_hi (BitVec.ofInt 32 f) (BitVec.ofInt 32 g) (hmod30 f) (hmod30 g)
  have hs1 := divstepsSwarHalf_15_sound m f g (by omega) (by omega)
    (BitVec.ofInt 32 f) (BitVec.ofInt 32 g) (hmod15 f) (hmod15 g)
  obtain ⟨s1, hs1Eq⟩ : ∃ s1, mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = s1 := ⟨_, rfl⟩
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 1#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x10000#32 := rfl
  dsimp only at hs1 hfg15
  rw [hs1Eq] at hs1 hfg15
  rw [hid1, hid2] at hfg15
  have hswCongr : ∀ a b c a' b' c', a = a' → b = b' → c = c' →
      divstepsSwarHalf 15 a b c = divstepsSwarHalf 15 a' b' c' := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  let rf0 := (evalAluBlock 0x037c [(2, ⟨.ADDI .x2 .x2 (.int64 (-16))⟩)] d.regs).set .x1
    (BitVec.ofNat 32 (0x037c + 2 + 2 + 2))
  have hsw1 : divstepsSwarHalf 15 (rf0.get .x10) (rf0.get .x11) (rf0.get .x12) =
      divstepsSwarHalf 15 (BitVec.ofInt 32 m) (BitVec.ofInt 32 f) (BitVec.ofInt 32 g) :=
    hswCongr _ _ _ _ _ _
      (by rf_norm [rf0, hm])
      (by rf_norm [rf0, hf])
      (by rf_norm [rf0, hg])
  have hd1m : d1.regs.get .x10 = BitVec.ofInt 32 s1.m :=
    hm1.trans ((congrArg SwarUnpackState.m hsw1).trans hs1.1)
  have hd1f : ((d1.regs.get .x11).toNat : Int) % (2 ^ 15 : Int) = s1.f % (2 ^ 15 : Int) := by
    rw [hf1.trans (congrArg SwarUnpackState.f0 hsw1), divstepsSwarHalf_f0]
    exact hfg15.2.2.1
  have hd1g : ((d1.regs.get .x12).toNat : Int) % (2 ^ 15 : Int) = s1.g % (2 ^ 15 : Int) := by
    rw [hg1.trans (congrArg SwarUnpackState.g0 hsw1), divstepsSwarHalf_g0]
    exact hfg15.2.2.2
  have hd1u : d1.regs.get .x13 = BitVec.ofInt 32 s1.mat.u :=
    hu1.trans ((congrArg SwarUnpackState.u hsw1).trans hs1.2.1)
  have hd1v : d1.regs.get .x8 = BitVec.ofInt 32 s1.mat.v :=
    hv1.trans ((congrArg SwarUnpackState.v hsw1).trans hs1.2.2.1)
  have hd1q : d1.regs.get .x15 = BitVec.ofInt 32 s1.mat.q :=
    hq1.trans ((congrArg SwarUnpackState.q hsw1).trans hs1.2.2.2.1)
  have hd1r : d1.regs.get .x9 = BitVec.ofInt 32 s1.mat.r :=
    hr1.trans ((congrArg SwarUnpackState.r hsw1).trans hs1.2.2.2.2)
  have hs2 := divstepsSwarHalf_15_sound s1.m s1.f s1.g hfg15.1 hfg15.2.1
    (d1.regs.get .x11) (d1.regs.get .x12) hd1f hd1g
  obtain ⟨s2, hs2Eq⟩ : ∃ s2, mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ = s2 := ⟨_, rfl⟩
  dsimp only at hs2
  rw [hs2Eq] at hs2
  have hcomp := divsteps_15_15_compose_30 m f g
  dsimp only at hcomp
  rw [hs1Eq, hs2Eq] at hcomp
  let rfMid := (evalAluBlock 0x0382 divstepsNMidBlock d1.regs).set .x1
    (BitVec.ofNat 32 (0x0382 + 8 + 2))
  have hsw2 : divstepsSwarHalf 15 (rfMid.get .x10) (rfMid.get .x11) (rfMid.get .x12) =
      divstepsSwarHalf 15 (BitVec.ofInt 32 s1.m) (d1.regs.get .x11) (d1.regs.get .x12) :=
    hswCongr _ _ _ _ _ _
      (by rf_norm [rfMid, divstepsNMidBlock, hd1m])
      (by rf_norm [rfMid, divstepsNMidBlock])
      (by rf_norm [rfMid, divstepsNMidBlock])
  have hd2m : d2.regs.get .x10 = BitVec.ofInt 32 s2.m :=
    hm2.trans ((congrArg SwarUnpackState.m hsw2).trans hs2.1)
  have hd2u : d2.regs.get .x13 = BitVec.ofInt 32 s2.mat.u :=
    hu2.trans ((congrArg SwarUnpackState.u hsw2).trans hs2.2.1)
  have hd2v : d2.regs.get .x8 = BitVec.ofInt 32 s2.mat.v :=
    hv2.trans ((congrArg SwarUnpackState.v hsw2).trans hs2.2.2.1)
  have hd2q : d2.regs.get .x15 = BitVec.ofInt 32 s2.mat.q :=
    hq2.trans ((congrArg SwarUnpackState.q hsw2).trans hs2.2.2.2.1)
  have hd2r : d2.regs.get .x9 = BitVec.ofInt 32 s2.mat.r :=
    hr2.trans ((congrArg SwarUnpackState.r hsw2).trans hs2.2.2.2.2)
  have h26 : d2.regs.get .x26 = BitVec.ofInt 32 s1.mat.u := by
    have h := hpres2 .x26 (by simp)
    dsimp only [divstepsNMidBlock] at h
    rw [h]
    rf_norm [BitVec.zero_add, hd1u]
  have h27 : d2.regs.get .x27 = BitVec.ofInt 32 s1.mat.v := by
    have h := hpres2 .x27 (by simp)
    dsimp only [divstepsNMidBlock] at h
    rw [h]
    rf_norm [BitVec.zero_add, hd1v]
  have h5 : d2.regs.get .x5 = BitVec.ofInt 32 s1.mat.q := by
    have h := hpres2 .x5 (by simp)
    dsimp only [divstepsNMidBlock] at h
    rw [h]
    rf_norm [BitVec.zero_add, hd1q]
  have h6 : d2.regs.get .x6 = BitVec.ofInt 32 s1.mat.r := by
    have h := hpres2 .x6 (by simp)
    dsimp only [divstepsNMidBlock] at h
    rw [h]
    rf_norm [BitVec.zero_add, hd1r]
  have hmul := swarMatMul_bv32_exact s2.mat s1.mat
  have hs32 := divsteps_30_s32_exact m f g
  have hl1 := mDivstep2N_l1_bounds 30 m f g
  have hs2m : s2.m = (mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩).m := (congrArg DivstepState.m hcomp).symm
  have hs2M : s2.mat.mul s1.mat = (mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩).mat :=
    (congrArg DivstepState.mat hcomp).symm
  have hspFin : sp0 - 16#32 + (16 : Int64).toBitVec.setWidth 32 = sp0 := by wnf_omega
  refine ⟨rfl, hdm2, (by
    rf_norm [hsp2]
    exact hspFin), hraEnd, ?_, ?_, ?_, ?_, ?_, hl1.1, hl1.2, ?_⟩
  · rf_norm [eMB2.2.1, eMB1.2.1, eMA.2.1, hd2m, hs2m]
  · rf_norm [eMB2.2.2.1, eMB1.2.2.1, eMA.2.2.2.2.2.2.2.2.1, hd2u, hd2v, h26, h5, hmul.1, hs2M]
    exact hs32.2.2.1
  · rf_norm
    rw [eMB2.2.2.2.1, eMB1.2.2.2.1, eMA.2.2.2.2.2.2.2.2.2, hd2u, hd2v, h27, h6, hmul.2.1,
      hs2M]
    exact hs32.2.2.2.1
  · rf_norm
    rw [eMB2.2.2.2.2.1, eMB1.2.2.2.2.2.2.1, eMB1.2.2.2.2.2.2.2, eMA.2.2.1, eMA.2.2.2.1,
      eMA.2.2.2.2.1, eMA.2.2.2.2.2.2.1, hd2q, hd2r, h26, h5, BitVec.add_comm, hmul.2.2.1, hs2M]
    exact hs32.2.2.2.2.1
  · rf_norm
    rw [eMB2.2.2.2.2.2, eMB1.2.2.2.2.1, eMB1.2.2.2.2.2.1, eMA.2.2.1, eMA.2.2.2.1,
      eMA.2.2.2.2.2.1, eMA.2.2.2.2.2.2.2.1, hd2q, hd2r, h27, h6, BitVec.add_comm, hmul.2.2.2, hs2M]
    exact hs32.2.2.2.2.2
  · dsimp only
    rw [divstepsNLeak, hlk2, hlk1]
    simp only [show (892 + 2 : Nat) = 894 from rfl, show (892 + 2 + 2 : Nat) = 896 from rfl,
      show (898 + 8 : Nat) = 906 from rfl, show (908 + 20 : Nat) = 928 from rfl,
      show (908 + 20 + 16 : Nat) = 944 from rfl, show (908 + 20 + 16 + 8 : Nat) = 952 from rfl,
      show (908 + 20 + 16 + 8 + 2 : Nat) = 954 from rfl,
      show (908 + 20 + 16 + 8 + 2 + 2 : Nat) = 956 from rfl,
      show (4 * 0 : Nat) = 0 from rfl, BitVec.add_zero, aluBlockLeak,
      List.append_assoc, List.cons_append, List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
