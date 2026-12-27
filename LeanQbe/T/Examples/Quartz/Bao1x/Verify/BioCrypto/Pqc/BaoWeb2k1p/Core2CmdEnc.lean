/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2EncSubr
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

private theorem enc_loop_step {kind : Fin 4} {biasMode buf cmpMode : Bool}
    {st : Fin 392 → BitVec 32} {expWs : List (BitVec 32)} {initFlag : BitVec 32}
    {sh₀ : BioSharedState}
    (hRef1 : ∀ i < mlkemN, (core2EncPoly kind biasMode buf st).getD i 0 < 2 ^ core2KindD kind)
    {i : Nat} (hi : i < 256) {c : BioCoreState} {sh : BioSharedState}
    (hInv : encInv kind biasMode buf cmpMode st expWs initFlag sh₀ i c sh) :
    let d := core2KindD kind
    let g := core2EncPoly kind biasMode buf st
    let inI : Nat → List (FifoId × BitVec 32) := fun m =>
      if bitWriterEmits d m ∧ cmpMode then [(⟨2, by decide⟩,
                                                      expWs.getD (bitWriterWords d m) 0#32)] else []
    let outI : Nat → List (BitVec 32) := fun m =>
      if bitWriterEmits d m ∧ !cmpMode then [byteEncodeWord d g (bitWriterWords d m)] else []
    let pcsI : Nat → List (BitVec 32) := fun m =>
      [0x5e8#32, 0x5ec#32, 0x5f0#32] ++
      (if kind.val = 3 then [] else [0x5f4#32, 0x5f8#32, 0x5fc#32]) ++
      [0x600#32, 0x604#32, 0x606#32, 0x608#32, 0x60c#32] ++
      (if bitWriterEmits d m then
        [0x610#32] ++
        (if cmpMode then [0x614#32, 0x616#32, 0x618#32, 0x61a#32, 0x61c#32, 0x61e#32]
         else [0x620#32]) ++
        [0x624#32, 0x628#32, 0x62c#32]
       else []) ++
      [0x630#32]
    ∃ c' sh' opsI,
      encInv kind biasMode buf cmpMode st expWs initFlag sh₀ (i + 1) c' sh' ∧
      Core2StreamExec c sh c' sh' (inI i) (outI i) opsI (pcsI i) := by
  intro d g inI outI pcsI
  have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  let base := polyBufWordOff buf
  have hBaseGe : 8 ≤ base := (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have hBaseLe : base + 128 ≤ 392 := (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  let flagAt := encFlagAt kind biasMode buf cmpMode st expWs initFlag
  rcases hInv with ⟨acc, hntI, hnpI, hpcI, h2I, h3I, h4I, h5I, h6I, h7I, h8I, h9I, h10I, h11I,
    h27I, hbwI, himI, hstI, hEmpI, hOthI, hevI, hfevI⟩
  simp only [show i ≠ 256 by omega, ↓reduceIte] at hpcI
  let stI := c2StackSet st ⟨3, by decide⟩ (flagAt i)
  let hIdx : Fin 784 := ⟨2 * base + i, by omega⟩
  have hVal : (c2StackGet16 stI hIdx).zeroExtend 32 = BitVec.ofNat 32 ((c2Poly st buf).getD i 0) :=
    by
    have hwNe : (⟨(2 * base + i) / 2, by omega⟩ : Fin 392) ≠ ⟨3, by decide⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hLane : c2StackGet16 stI hIdx = c2StackGet16 st hIdx := by
      unfold c2StackGet16; dsimp only [stI, hIdx]; rw [c2StackSet_ne st hwNe]
    rw [hLane]
    apply BitVec.eq_of_toNat_eq
    have hGet := polyOfWords128_getD (c2PolyWords st buf) (show i < mlkemN from hi)
    dsimp only [c2Poly] at *; rw [hGet]
    dsimp only [c2PolyWords, c2StackSlice]
    have hi2 : i / 2 < 128 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi2, ↓reduceDIte, Option.getD_some]
    unfold c2StackGet16; dsimp only [hIdx]
    have hdiv : (2 * base + i) / 2 = base + i / 2 := by omega
    have hmod : (2 * base + i) % 2 = i % 2 := by omega
    have hfin : (⟨(2 * base + i) / 2, by omega⟩ : Fin 392) =
        ⟨polyBufWordOff buf + i / 2, by omega⟩ := Fin.ext (by dsimp only [base]; omega)
    rw [hfin, hmod]
    by_cases he : i % 2 = 0
    · simp only [he, ↓reduceIte, swarLo16]; wnf_omega
    · simp only [he, ↓reduceIte, swarHi16]; wnf_omega
  let v : BitVec 32 := core2EncCoeff kind biasMode (BitVec.ofNat 32 ((c2Poly st buf).getD i 0))
  have hvEq : v.toNat = g.getD i 0 := by
    dsimp only [g, core2EncPoly]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show i < mlkemN from hi)]; rfl
  have hvLt : v.toNat < 2 ^ d := by rw [hvEq]; exact hRef1 i hi
  -- Part A: `0x5e8..0x60c` (load + optional compress + pack into `x8`/`x9` + check `< 32`)
  have a0 := c2_step_lhu_stack (regs := c.toScratchRegFile) (st := stI) (csrs := {}) (h := hIdx)
    (by decide) (c2_fd 0x5e8 4 ⟨.LHU .x13 { base := .x10, offset := .int64 0 }⟩ (by decide +kernel))
    (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10I]; dsimp only [hIdx]
        wnf_omega)
  rw [hVal] at a0; let ra1 := c.toScratchRegFile.set .x13 (BitVec.ofNat 32
    ((c2Poly st buf).getD i 0))
  have a1 := c2_step_imm (d := ⟨ra1, mkCore2Mem stI, {}⟩) (rd := .x10)
    (v := 0x09e0#32 + BitVec.ofNat 32 (2 * (2 * base + (i + 1)))) (by decide)
    (c2_fd 0x5ec 4 ⟨.ADDI .x10 .x10 (.int64 2)⟩ (by decide +kernel))
    (Or.inl ⟨.x10, 2, rfl, by
      dsimp only [ra1]; rw [RegFile.get_set_of_ne _ (by decide),
        BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10I]; wnf_omega⟩)
  let ra2 := ra1.set .x10 (0x09e0#32 + BitVec.ofNat 32 (2 * (2 * base + (i + 1))))
  have hMulZ : (core2EncMulK kind == 0#32) = decide (kind.val = 3) := by
    have hfin : ∀ k : Fin 4, (core2EncMulK k == 0#32) = decide (k.val = 3) := by decide
    exact hfin kind
  have a2 := c2_step_branch (d := ⟨ra2, mkCore2Mem stI, {}⟩) (tgt := 0x600)
    (taken := decide (kind.val = 3)) (by decide) (by decide) (by decide)
    (c2_fd 0x5f0 4 ⟨.BEQ .x6 .x0 (.int64 16)⟩ (by decide +kernel))
    (Or.inl ⟨.x6, .x0, rfl, by
      dsimp only [ra2, ra1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        h6I, RegFile.get_x0, hMulZ]⟩) (by decide)
  have hComp : ∃ raC lkC,
      C2Reach ⟨⟨ra2, mkCore2Mem stI, {}⟩,
        Int64.ofNat (if decide (kind.val = 3) then 0x600 else 0x5f4)⟩
        ⟨⟨raC, mkCore2Mem stI, {}⟩, Int64.ofNat 0x600⟩ lkC ∧
      C2LeakSafe lkC ∧
      fetchPcsOfLeak lkC = (if kind.val = 3 then [] else [0x5f4#32, 0x5f8#32, 0x5fc#32]) ∧
      raC.get .x13 = v ∧ (∀ r, r ≠ .x13 → raC.get r = ra2.get r) := by
    by_cases h3 : kind.val = 3
    · simp only [h3, decide_true, ↓reduceIte]
      refine ⟨ra2, [], C2Reach.refl _, c2LeakSafe_nil, rfl, ?_, fun _ _ => rfl⟩
      dsimp only [ra2, ra1, v, core2EncCoeff]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      simp [h3]
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h32m : (32 - d) % 32 = 32 - d := by omega
      have c0 := c2_step_alu3 (d := ⟨ra2, mkCore2Mem stI, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 ((c2Poly st buf).getD i 0) * core2EncMulK kind) (by decide)
        (c2_fd 0x5f4 4 ⟨.MUL .x13 .x13 .x6⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x6, rfl, by
          dsimp only [ra2, ra1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide),
                                          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
            h6I]⟩)))))))))
      let rc1 := ra2.set .x13 (BitVec.ofNat 32 ((c2Poly st buf).getD i 0) * core2EncMulK kind)
      have c1 := c2_step_alu3 (d := ⟨rc1, mkCore2Mem stI, {}⟩) (rd := .x13)
        (v := BitVec.ofNat 32 ((c2Poly st buf).getD i 0) * core2EncMulK kind +
          core2EncAddK kind biasMode) (by decide)
        (c2_fd 0x5f8 4 ⟨.ADD .x13 .x13 .x7⟩ (by decide +kernel))
        (Or.inl ⟨.x13, .x7, rfl, by
          dsimp only [rc1, ra2, ra1]; rw [RegFile.get_set_same _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide),
                                          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
            h7I h3]⟩)
      let rc2 := rc1.set .x13 (BitVec.ofNat 32 ((c2Poly st buf).getD i 0) * core2EncMulK kind +
        core2EncAddK kind biasMode)
      have c2 := c2_step_alu3 (d := ⟨rc2, mkCore2Mem stI, {}⟩) (rd := .x13) (v := v) (by decide)
        (c2_fd 0x5fc 4 ⟨.SRL .x13 .x13 .x4⟩ (by decide +kernel))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x4, rfl, by
          dsimp only [rc2, rc1, ra2, ra1, v, core2EncCoeff]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide),
                                          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
            h4I, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 - d < 2 ^ 32), h32m]
          simp [h3, d]⟩))))))))
      let rc3 := rc2.set .x13 v
      exact ⟨rc3, _, (c0.trans c1).trans c2, c2LeakSafe_check_events _ (by decide +kernel),
        by decide, RegFile.get_set_same _ (by decide) _, fun r hr => by
        dsimp only [rc3, rc2, rc1]; rw [RegFile.get_set_of_ne _ hr.symm,
            RegFile.get_set_of_ne _ hr.symm, RegFile.get_set_of_ne _ hr.symm]⟩
  rcases hComp with ⟨raC, lkC, hCR, hCS, hCPcs, hraC13, hraCPres⟩
  have hnb32 : bitWriterNbits d i < 32 := bitWriterNbits_lt32 d i
  have hraC_lt : ∀ r : Reg, r.toNat < 16 → r ≠ .x10 → r ≠ .x13 → raC.get r = c.regs.get r := by
    intro r hlt h10 h13; rw [hraCPres r h13]; dsimp only [ra2, ra1]
    rw [RegFile.get_set_of_ne _ h10.symm, RegFile.get_set_of_ne _ h13.symm,
      BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  have p0 := c2_step_alu3 (d := ⟨raC, mkCore2Mem stI, {}⟩) (rd := .x14)
    (v := v <<< bitWriterNbits d i) (by decide)
    (c2_fd 0x600 4 ⟨.SLL .x14 .x13 .x9⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x13, .x9, rfl, by
      rw [hraC13, hraC_lt .x9 (by decide) (by decide) (by decide), h9I, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : bitWriterNbits d i < 2 ^ 32),
        Nat.mod_eq_of_lt hnb32]⟩)))))))
  let rp1 := raC.set .x14 (v <<< bitWriterNbits d i)
  let acc1 := acc ||| (v <<< bitWriterNbits d i)
  have p1 := c2_step_alu3 (d := ⟨rp1, mkCore2Mem stI, {}⟩) (rd := .x8) (v := acc1) (by decide)
    (c2_fd 0x604 2 ⟨.OR .x8 .x8 .x14⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x8, .x14, rfl, by
      dsimp only [rp1, acc1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), hraC_lt .x8 (by decide) (by decide) (by decide),
                                     h8I]⟩)))))
  let rp2 := rp1.set .x8 acc1
  have p2 := c2_step_alu3 (d := ⟨rp2, mkCore2Mem stI, {}⟩) (rd := .x9)
    (v := BitVec.ofNat 32 (bitWriterNbits d i + d)) (by decide)
    (c2_fd 0x606 2 ⟨.ADD .x9 .x9 .x5⟩ (by decide +kernel))
    (Or.inl ⟨.x9, .x5, rfl, by
      dsimp only [rp2, rp1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hraC_lt .x9 (by decide) (by decide) (by decide),
        hraC_lt .x5 (by decide) (by decide) (by decide), h9I, h5I, BitVec.ofNat_add]⟩)
  let rp3 := rp2.set .x9 (BitVec.ofNat 32 (bitWriterNbits d i + d))
  have p3 := c2_step_imm (d := ⟨rp3, mkCore2Mem stI, {}⟩) (rd := .x15) (v := 32#32) (by decide)
    (c2_fd 0x608 4 ⟨.ADDI .x15 .x0 (.int64 32)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 32, rfl, by rw [RegFile.get_x0]; decide⟩)
  let rp4 := rp3.set .x15 32#32
  have hblt : BitVec.slt (rp4.get .x9) (rp4.get .x15) = !(bitWriterEmits d i) := by
    dsimp only [rp4, rp3]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
    unfold bitWriterEmits
    have hfin : ∀ n : Fin 44, BitVec.slt (BitVec.ofNat 32 n.val) 32#32 = !decide (32 ≤ n.val) := by
      decide
    exact hfin ⟨bitWriterNbits d i + d, by omega⟩
  have p4 := c2_step_branch (d := ⟨rp4, mkCore2Mem stI, {}⟩) (tgt := 0x630)
    (taken := !(bitWriterEmits d i)) (by decide) (by decide) (by decide)
    (c2_fd 0x60c 4 ⟨.BLT .x9 .x15 (.int64 36)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inl ⟨.x9, .x15, rfl, hblt⟩))) (by decide)
  have hWithSafe : ∀ {s₁ s₂ lk}, C2Reach s₁ s₂ lk → C2LeakSafe lk →
      C2Reach s₁ s₂ lk ∧ C2LeakSafe lk := fun a b => ⟨a, b⟩
  have ⟨hPartA, hPartAS⟩ := hWithSafe
    ((((a0.trans a1).trans a2).trans hCR).trans ((((p0.trans p1).trans p2).trans p3).trans p4))
    (c2LeakSafe_append
      (c2LeakSafe_append
        (c2LeakSafe_append
          (c2LeakSafe_append
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons trivial c2LeakSafe_nil))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel)) c2LeakSafe_nil))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial c2LeakSafe_nil)))
        hCS)
      (by cases bitWriterEmits d i <;> exact c2LeakSafe_check_events _ (by decide +kernel)))
  have hrp4Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x13 → r ≠ .x14 →
      r ≠ .x15 → rp4.get r = c.regs.get r := by
    intro r hlt h8 h9 h10 h13 h14 h15; dsimp only [rp4, rp3, rp2, rp1]
    rw [RegFile.get_set_of_ne _ h15.symm, RegFile.get_set_of_ne _ h9.symm,
      RegFile.get_set_of_ne _ h8.symm, RegFile.get_set_of_ne _ h14.symm,
      hraC_lt r hlt h10 h13]
  have hrp4_27 : rp4.get .x27 = c.eventMask := by
    dsimp only [rp4, rp3, rp2, rp1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), hraCPres .x27 (by decide)]
    dsimp only [ra2, ra1]; rw [RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x27]
  -- Split on `bitWriterEmits d i`
  by_cases hEm : bitWriterEmits d i = true
  · have hge32 : 32 ≤ bitWriterNbits d i + d := by unfold bitWriterEmits at hEm; simpa using hEm
    have hBw := bitWriter_step_emit hd1 hd12 hbwI hvEq hvLt hge32
    have hnbNext : bitWriterNbits d (i + 1) = bitWriterNbits d i + d - 32 := by
      rw [bitWriterNbits_succ d i hd12, hEm]; rfl
    have hwNext : bitWriterWords d (i + 1) = bitWriterWords d i + 1 := by
      rw [bitWriterWords_succ d i hd12, hEm]; rfl
    simp only [hEm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPartA hPartAS
    -- `0x610: beq x27, x0, +16` (`0x620` if `!cmpMode`, else `0x614`)
    have bCmp := c2_step_branch (d := ⟨rp4, mkCore2Mem stI, {}⟩) (tgt := 0x620)
      (taken := !cmpMode) (by decide) (by decide) (by decide)
      (c2_fd 0x610 4 ⟨.BEQ .x27 .x0 (.int64 16)⟩ (by decide +kernel))
      (Or.inl ⟨.x27, .x0, rfl, by rw [hrp4_27, RegFile.get_x0, h27I]⟩) (by decide)
    obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, h27_1, him1, hst1M, hfif1, hev1, hfev1⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by cases cmpMode <;> decide)
        hntI hnpI hpcI himI hstI (hPartA.trans bCmp)
        (c2LeakSafe_append hPartAS (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons trivial c2LeakSafe_nil)))
    obtain ⟨c', sh', opsE, hInv', hRunE⟩ := enc_emit_step hi hEm hBw.1 hBw.2 hnt1 hnp1 hpc1
      (by rw [hreg1 .x2 (by decide),
        hrp4Pres .x2 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h2I])
      (by rw [hreg1 .x3 (by decide),
        hrp4Pres .x3 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h3I])
      (by rw [hreg1 .x4 (by decide),
        hrp4Pres .x4 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h4I])
      (by rw [hreg1 .x5 (by decide),
        hrp4Pres .x5 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h5I])
      (by rw [hreg1 .x6 (by decide),
        hrp4Pres .x6 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h6I])
      (fun hn => by rw [hreg1 .x7 (by decide),
        hrp4Pres .x7 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h7I hn])
      (by rw [hreg1 .x8 (by decide)]; dsimp only [rp4, rp3, rp2]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
      (by rw [hreg1 .x9 (by decide)]; dsimp only [rp4, rp3]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
      (by rw [hreg1 .x10 (by decide)]; dsimp only [rp4, rp3, rp2, rp1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hraCPres .x10 (by decide)]
          exact RegFile.get_set_same _ (by decide) _)
      (by rw [hreg1 .x11 (by decide),
        hrp4Pres .x11 (by decide) (by decide) (by decide) (by
                                                             decide)
                                                               (by decide) (by decide) (by decide),
                                                                     h11I])
      (by rw [hreg1 .x13 (by decide)]; dsimp only [rp4, rp3, rp2, rp1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hraC13])
      (by rw [h27_1, hrp4_27, h27I])
      him1 hst1M (by rw [hfif1]; exact hEmpI)
      (fun f' hf' => by rw [hfif1]; exact hOthI f' hf')
      (hev1.trans hevI) (hfev1.trans hfevI)
    have hTot := (Core2StreamExec.coreBurst hEx1 core2SafeOps_nil).trans hRunE
    exact ⟨c', sh', _, hInv', by
      simpa only [inI, outI, pcsI, hEm, true_and, ↓reduceIte, fetchPcsOfLeak_append, hCPcs,
        fetchPcsOfLeak, List.nil_append, List.append_nil, List.cons_append,
        List.append_assoc] using hTot⟩
  · have hEmF : bitWriterEmits d i = false := Bool.eq_false_iff.mpr hEm
    have hlt32 : bitWriterNbits d i + d < 32 := by
      unfold bitWriterEmits at hEmF; simp only [decide_eq_false_iff_not, Nat.not_le] at hEmF
      exact hEmF
    have hBw := bitWriter_step_lt hd1 hd12 hbwI hvEq hvLt hlt32
    have hnbNext : bitWriterNbits d (i + 1) = bitWriterNbits d i + d := by
      rw [bitWriterNbits_succ d i hd12, hEmF]; rfl
    have hwNext : bitWriterWords d (i + 1) = bitWriterWords d i := by
      rw [bitWriterWords_succ d i hd12, hEmF]; simp
    have hFlagEq : flagAt (i + 1) = flagAt i := by
      dsimp only [flagAt, encFlagAt]; dsimp only [d] at hwNext; rw [hwNext]
    simp only [hEmF, Bool.not_false, ↓reduceIte] at hPartA hPartAS
    obtain ⟨cM, shM, hExM, hntM, hnpM, hpcM, hregM, _, h27M, himM, hstM, hfifM, hevM, hfevM⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntI hnpI hpcI himI hstI
        hPartA hPartAS
    dsimp only [stI] at hstM; rw [← hFlagEq] at hstM
    obtain ⟨c', sh', hInv', hRunE⟩ := enc_end_step hi hntM hnpM hpcM
      (by rw [hregM .x2 (by decide),
        hrp4Pres .x2 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h2I])
      (by rw [hregM .x3 (by decide),
        hrp4Pres .x3 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h3I])
      (by rw [hregM .x4 (by decide),
        hrp4Pres .x4 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h4I])
      (by rw [hregM .x5 (by decide),
        hrp4Pres .x5 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h5I])
      (by rw [hregM .x6 (by decide),
        hrp4Pres .x6 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h6I])
      (fun hn => by rw [hregM .x7 (by decide),
        hrp4Pres .x7 (by decide) (by decide) (by decide) (by
                                                            decide) (by decide) (by decide)
                                                                          (by decide), h7I hn])
      (by rw [hregM .x8 (by decide)]
          dsimp only [rp4, rp3, rp2]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_same _ (by decide)])
      (by rw [hregM .x9 (by decide)]
          dsimp only [rp4, rp3]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hnbNext])
      (by rw [hregM .x10 (by decide)]
          dsimp only [rp4, rp3, rp2, rp1]
          rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
            hraCPres .x10 (by decide)]
          exact RegFile.get_set_same _ (by decide) _)
      (by rw [hregM .x11 (by decide),
        hrp4Pres .x11 (by decide) (by decide) (by decide) (by
                                                             decide)
                                                               (by decide) (by decide) (by decide),
                                                                     h11I])
      (by rw [h27M, hrp4_27, h27I])
      hBw himM hstM (by rw [hfifM]; exact hEmpI)
      (fun f' hf' => by rw [hfifM]; exact hOthI f' hf')
      (hevM.trans hevI) (hfevM.trans hfevI)
    have hTot := (Core2StreamExec.coreBurst hExM core2SafeOps_nil).trans hRunE
    exact ⟨c', sh', _, hInv', by
      simpa only [inI, outI, pcsI, hEmF, Bool.false_eq_true, false_and, ↓reduceIte,
        fetchPcsOfLeak_append, hCPcs, fetchPcsOfLeak, List.nil_append, List.append_nil,
        List.cons_append, List.append_assoc] using hTot⟩

/-- **Full `.Lcmd_enc_comp` (`0x598 → 0x06c`/`0x070`) `Core2StreamExec` + FIPS 203 Spec:**
- In emit mode (`cmpMode = false`, `expWs = []`): outputs `outWs = byteEncodeWords d g`
  (`u32ListToBytesLE outWs = byteEncode d g`), exits to `0x06c` (`.Lcmd_done_wait`).
- In CT compare mode (`cmpMode = true`, `expWs.length = 8 * d`): consumes `expWs` from `FIFO2`,
  updates `st[3] := c2CmpFlagFold initFlag (byteEncodeWords d g) expWs`, exits to `0x070`.
- Preserves `FIFO3`, `eventBits`, `Core2ImemLoaded`, and all stack slots outside `{3}` with
  100% secret-independent PC trace `c2CmdEncPcs`. -/
theorem core2_cmd_enc_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {expWs : List (BitVec 32)}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x598#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (hBound : let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
      let buf := ((arg >>> 2) &&& 1#32) != 0#32
      let biasMode := (arg &&& 128#32) != 0#32
      ∀ i < mlkemN,
        if biasMode = false then (c2Poly st buf).getD i 0 < mlkemQ
        else if kind.val = 2 then (c2Poly st buf).getD i 0 ≤ 3332
        else if kind.val = 3 then (c2Poly st buf).getD i 0 < mlkemQ
        else (c2Poly st buf).getD i 0 ≤ 4997)
    (hExpLen : ((arg &&& 8#32) != 0#32) = true →
      expWs.length = 8 * core2KindD ⟨(arg &&& 3#32).toNat, by wnf_omega⟩)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    let kind : Fin 4 := ⟨(arg &&& 3#32).toNat, by wnf_omega⟩
    let d := core2KindD kind
    let buf := ((arg >>> 2) &&& 1#32) != 0#32
    let cmpMode := (arg &&& 8#32) != 0#32
    let clrFlag := (arg &&& 16#32) != 0#32
    let biasMode := (arg &&& 128#32) != 0#32
    let g := core2EncPoly kind biasMode buf st
    let encWs := byteEncodeWords d g
    let initFlag := if clrFlag then 0#32 else st ⟨3, by decide⟩
    let endFlag := if cmpMode then c2CmpFlagFold initFlag encWs expWs else initFlag
    let st' := c2StackSet st ⟨3, by decide⟩ endFlag
    let inF := if cmpMode then expWs.map fun w => (⟨2, by decide⟩, w) else []
    let outF := if cmpMode then [] else encWs
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ inF outF ops (c2CmdEncPcs kind buf cmpMode clrFlag biasMode) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.pc = (if cmpMode then 0x070#32 else 0x06c#32) ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro kind d buf cmpMode clrFlag biasMode g encWs initFlag endFlag st' inF outF
  have hd1 : 1 ≤ d := (show ∀ k : Fin 4, 1 ≤ core2KindD k by decide) kind
  have hd12 : d ≤ 12 := (show ∀ k : Fin 4, core2KindD k ≤ 12 by decide) kind
  have hRef := core2EncPoly_eq_ref kind biasMode buf st hBound
  -- 1. Prologue `0x598 → 0x5e8`
  obtain ⟨rP, lkP, hPro, hProS, hProPcs, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hP10, hP11,
    hP27⟩ :=
    c2_enc_prologue_spec (regs := c₀.toScratchRegFile) (st := st) (csrs := {}) (arg := arg)
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx2])
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx3])
      (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx12]) hst4
  have hst1Eq : (if (arg &&& 16#32 != 0#32) = true then c2StackSet st ⟨3, by decide⟩ 0#32 else st) =
      c2StackSet st ⟨3, by decide⟩ initFlag := by
    funext i; dsimp only [initFlag, clrFlag]
    by_cases hclr : (arg &&& 16#32 != 0#32) = true
    · simp only [hclr, ↓reduceIte]
    · rw [ite_eq_right (fun h => absurd h hclr), ite_eq_right (fun h => absurd h hclr)]
      by_cases hi3 : i = ⟨3, by decide⟩
      · subst hi3; rw [c2StackSet_same]
      · rw [c2StackSet_ne _ hi3]
  rw [hst1Eq] at hPro
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst hPro hProS
  -- 2. 256-iteration `.Lenc_loop` (`0x5e8 → 0x634`)
  let base := polyBufWordOff buf
  have hBaseGe : 8 ≤ base := (show ∀ b : Bool, 8 ≤ polyBufWordOff b by decide) buf
  have hBaseLe : base + 128 ≤ 392 := (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  let flagAt := encFlagAt kind biasMode buf cmpMode st expWs initFlag
  let inI : Nat → List (FifoId × BitVec 32) := fun i =>
    if bitWriterEmits d i ∧ cmpMode then [(⟨2, by decide⟩,
                                                    expWs.getD (bitWriterWords d i) 0#32)] else []
  let outI : Nat → List (BitVec 32) := fun i =>
    if bitWriterEmits d i ∧ !cmpMode then [byteEncodeWord d g (bitWriterWords d i)] else []
  let pcsI : Nat → List (BitVec 32) := fun i =>
    [0x5e8#32, 0x5ec#32, 0x5f0#32] ++
    (if kind.val = 3 then [] else [0x5f4#32, 0x5f8#32, 0x5fc#32]) ++
    [0x600#32, 0x604#32, 0x606#32, 0x608#32, 0x60c#32] ++
    (if bitWriterEmits d i then
      [0x610#32] ++
      (if cmpMode then [0x614#32, 0x616#32, 0x618#32, 0x61a#32, 0x61c#32, 0x61e#32]
       else [0x620#32]) ++
      [0x624#32, 0x628#32, 0x62c#32]
     else []) ++
    [0x630#32]
  let Inv := encInv kind biasMode buf cmpMode st expWs initFlag sh₀
  have hStep : ∀ i < 256, ∀ c sh, Inv i c sh →
      ∃ c' sh' opsI, Inv (i + 1) c' sh' ∧
        Core2StreamExec c sh c' sh' (inI i) (outI i) opsI (pcsI i) :=
    fun i hi c sh hInv => enc_loop_step hRef.1 hi hInv
  -- Run 256-iteration loop by induction
  have hLoopAll : ∀ m ≤ 256, ∃ cM shM opsM, Inv m cM shM ∧
      Core2StreamExec cA shA cM shM ((List.range m).map inI).flatten
        ((List.range m).map outI).flatten opsM ((List.range m).map pcsI).flatten := by
    intro m hm; induction m with
    | zero =>
      refine ⟨cA, shA, [], ⟨0#32, hntA, hnpA, hpcA,
        by rw [hregA .x2 (by decide), hP2], by rw [hregA .x3 (by decide), hP3],
        by rw [hregA .x4 (by decide), hP4], by rw [hregA .x5 (by decide), hP5],
        by rw [hregA .x6 (by decide), hP6], fun hn => by rw [hregA .x7 (by decide), hP7 hn],
        by rw [hregA .x8 (by decide), hP8],
        by rw [hregA .x9 (by decide), hP9]; rfl,
        by rw [hregA .x10 (by decide), hP10]; dsimp only [polyBufAddr, base]; wnf_omega,
        by rw [hregA .x11 (by decide), hP11],
        by rw [h27A, hP27], bitWriterInv_zero d g, himA,
        by rw [hstA]; congr 1; funext j; dsimp only [encFlagAt]
           have h0 : bitWriterWords (core2KindD kind) 0 = 0 := by unfold bitWriterWords; simp
           cases cmpMode <;> simp [h0],
        by rw [hfifA, hempty], fun f' _ => by rw [hfifA], hevA, hfevA⟩,
        Core2StreamExec.refl cA shA⟩
    | succ r ih =>
      obtain ⟨cM, shM, opsM, hInvM, hRunM⟩ := ih (by omega)
      obtain ⟨c', sh', opsR, hInv', hStepR⟩ := hStep r (by omega) cM shM hInvM
      refine ⟨c', sh', opsM ++ opsR, hInv', ?_⟩
      simpa only [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton] using hRunM.trans hStepR
  obtain ⟨cL, shL, opsL, ⟨_, hntL, hnpL, hpcL, h2L, h3L, _, _, _, _, _, _, _, _, h27L, _,
      himL, hstL, hEmpL, hOthL, hevL, hfevL⟩, hLoop⟩ := hLoopAll 256 (Nat.le_refl _)
  simp only [↓reduceIte] at hpcL
  -- 3. Epilogue `0x634..0x638 → 0x070 / 0x06c`
  have hFlagEnd : encFlagAt kind biasMode buf cmpMode st expWs initFlag 256 = endFlag := by
    dsimp only [encFlagAt, endFlag, encWs, c2CmpFlagFold, d, g]
    rw [bitWriterWords_256 (core2KindD kind), byteEncodeWords_length]
  rw [hFlagEnd] at hstL
  have hbneEnd : (cL.toScratchRegFile.get .x27 != cL.toScratchRegFile.get .x0) = cmpMode := by
    rw [BioCoreState.toScratchRegFile_get_x27, RegFile.get_x0]
    change (!(cL.eventMask == 0#32)) = cmpMode
    rw [h27L]; cases cmpMode <;> rfl
  have e0 := c2_step_branch (d := ⟨cL.toScratchRegFile, mkCore2Mem st', {}⟩) (tgt := 0x070)
    (taken := cmpMode) (by decide) (by decide) (by decide)
    (c2_fd 0x634 4 ⟨.BNE .x27 .x0 (.int64 (-1476))⟩ (by decide +kernel))
    (Or.inr (Or.inl ⟨.x27, .x0, rfl, hbneEnd⟩)) (by decide)
  have hEp : ∃ lkE,
      C2Reach ⟨⟨cL.toScratchRegFile, mkCore2Mem st', {}⟩, Int64.ofNat 0x634⟩
        ⟨⟨cL.toScratchRegFile, mkCore2Mem st', {}⟩,
          Int64.ofNat (if cmpMode then 0x070 else 0x06c)⟩ lkE ∧
      C2LeakSafe lkE ∧
      fetchPcsOfLeak lkE = [0x634#32] ++ (if cmpMode then [] else [0x638#32]) := by
    cases hC : cmpMode
    · simp only [hC, Bool.false_eq_true, ↓reduceIte] at e0 ⊢
      have e1 := c2_step_jal (d := ⟨cL.toScratchRegFile, mkCore2Mem st', {}⟩) (tgt := 0x06c)
        (by decide) (by decide) (by decide)
        (c2_fd 0x638 4 ⟨.JAL .x0 (.int64 (-1484))⟩ (by decide +kernel)) (by decide)
      rw [RegFile.set_x0] at e1
      exact ⟨_, e0.trans e1, c2LeakSafe_check_events _ (by decide +kernel), by decide⟩
    · simp only [hC, ↓reduceIte] at e0 ⊢
      exact ⟨_, e0, c2LeakSafe_check_events _ (by decide +kernel), by decide⟩
  rcases hEp with ⟨lkE, hEpR, hEpS, hEpPcs⟩
  obtain ⟨cE, shE, hExE, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by cases cmpMode <;> decide)
      hntL hnpL hpcL himL hstL hEpR hEpS
  -- Stream identities for `inI` and `outI`
  have hInEq : ((List.range 256).map inI).flatten = inF := by
    cases hC : cmpMode
    · have hnil : ∀ m, ((List.range m).map inI).flatten = [] := fun m => by induction m with
      | zero => rfl
        | succ r ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, ih]; dsimp only [inI]; simp [hC]
      rw [hnil 256]; dsimp only [inF]; simp [hC]
    · have hlenE := hExpLen hC
      have hgo : ∀ m ≤ 256, ((List.range m).map inI).flatten =
          (expWs.take (bitWriterWords d m)).map fun w => (⟨2, by decide⟩, w) := by
        intro m hm; induction m with
        | zero => simp [bitWriterWords]
        | succ r ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, ih (by omega), bitWriterWords_succ d r hd12]
          dsimp only [inI]
          cases hE : bitWriterEmits d r
          · simp [hC]
          · simp only [hC, and_self, ↓reduceIte]
            have hlt : bitWriterWords d r < expWs.length := by
              have hlenE' : expWs.length = 8 * d := hlenE
              rw [hlenE']; unfold bitWriterWords
              have hmul : d * r < d * 256 := Nat.mul_lt_mul_of_pos_left (by omega) hd1
              have hmul' : r * d < 256 * d := by rw [Nat.mul_comm, Nat.mul_comm 256]; exact hmul
              omega
            rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
              List.map_append,
              List.map_singleton]
            congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hgo 256 (Nat.le_refl _), bitWriterWords_256 d,
        List.take_of_length_le (by rw [hlenE]; exact Nat.le_refl _)]
      dsimp only [inF]; simp [hC]
  have hOutEq : ((List.range 256).map outI).flatten = outF := by
    cases hC : cmpMode
    · have hgo : ∀ m ≤ 256, ((List.range m).map outI).flatten =
          (List.range (bitWriterWords d m)).map (byteEncodeWord d g) := by
        intro m hm; induction m with
        | zero => simp [bitWriterWords]
        | succ r ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, ih (by omega), bitWriterWords_succ d r hd12]
          dsimp only [outI]
          cases hE : bitWriterEmits d r
          · simp [hC]
          · simp [hC, List.range_succ, List.map_append]
      rw [hgo 256 (Nat.le_refl _), bitWriterWords_256 d]
      dsimp only [outF, encWs, byteEncodeWords]; simp [hC]
    · have hnil : ∀ m, ((List.range m).map outI).flatten = [] := fun m => by induction m with
      | zero => rfl
        | succ r ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, ih]; dsimp only [outI]; simp [hC]
      rw [hnil 256]; dsimp only [outF]; simp [hC]
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoop).trans
    (Core2StreamExec.coreBurst hExE core2SafeOps_nil)
  rw [hInEq, hOutEq] at hTot
  exact ⟨cE, shE, _,
    by simpa only [c2CmdEncPcs, pcsI, hProPcs, hEpPcs, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc] using hTot,
    hntE, hnpE,
    by rw [hpcE]; cases cmpMode <;> decide,
    by rw [hregE .x2 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2L],
    by rw [hregE .x3 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h3L],
    himE, hstE, by rw [hfifE]; exact hEmpL, fun f' hf' => by rw [hfifE]; exact hOthL f' hf',
    hevE.trans hevL, hfevE.trans hfevL⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
