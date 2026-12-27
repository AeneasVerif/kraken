/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2BmacSpec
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
/-- Exact secret-independent PC trace of `.Lrd12_reg` (`0x450 → ra`) for coefficient `c`. -/
def c2Rd12RegPcs (c : Nat) : List (BitVec 32) :=
  if bitReaderNeedsPop 12 c then
    [0x450#32, 0x454#32, 0x458#32, 0x45c#32, 0x460#32, 0x464#32, 0x466#32, 0x468#32,
     0x46c#32, 0x470#32, 0x474#32, 0x476#32, 0x484#32]
  else
    [0x450#32, 0x454#32, 0x478#32, 0x47c#32, 0x480#32, 0x482#32, 0x484#32]

/-- Streaming `Core2StreamExec` spec for `.Lrd12_reg` (`0x450 → ra`), popping 0 or 1 word from
`FIFO2` according to the secret-independent schedule `bitReaderNeedsPop 12 c`. -/
private theorem core2_rd12_reg_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {ws : List (BitVec 32)} {c ra : Nat} {rem : BitVec 32}
    (hws : ws.length = 96) (hc : c < mlkemN) (hraLt : ra < 2 ^ 32) (hraEven : ra % 2 = 0)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x450#32)
    (hx5 : c₀.regs.get .x5 = rem)
    (hx6 : c₀.regs.get .x6 = BitVec.ofNat 32 (bitReaderNbits 12 c))
    (hx12 : c₀.regs.get .x12 = 0xfff#32)
    (hx26 : c₀.gpioMask = BitVec.ofNat 32 ra)
    (hbr : BitReaderInv 12 ws c rem)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    let w := ws.getD (bitReaderWords 12 c) 0#32
    let inF := if bitReaderNeedsPop 12 c then [(⟨2, by decide⟩, w)] else []
    let ops := if bitReaderNeedsPop 12 c then [.fifoPop ⟨2, by decide⟩ w] else []
    ∃ c₁ sh₁ rem',
      Core2StreamExec c₀ sh₀ c₁ sh₁ inF [] ops (c2Rd12RegPcs c) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = BitVec.ofNat 32 ra ∧
      c₁.regs.get .x5 = rem' ∧
      c₁.regs.get .x6 = BitVec.ofNat 32 (bitReaderNbits 12 (c + 1)) ∧
      c₁.regs.get .x14 = BitVec.ofNat 32 (rawDecodeCoeff 12 ws c) ∧
      BitReaderInv 12 ws (c + 1) rem' ∧
      (∀ r : Reg, r.toNat < 16 → r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
        c₁.regs.get r = c₀.regs.get r) ∧
      c₁.eventMask = c₀.eventMask ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  intro w inF ops
  have hnb32 : bitReaderNbits 12 c < 32 := bitReaderNbits_lt32 12 c
  have hRaCast : Int64.ofBitVec ((BitVec.ofNat 32 ra).zeroExtend 64) = Int64.ofNat ra := by
    apply Int64.toBitVec_inj.mp; change BitVec.zeroExtend 64 (BitVec.ofNat 32 ra) =
      BitVec.ofNat 64 ra
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hraLt, Nat.mod_eq_of_lt (by omega : ra < 2 ^ 64)]
  have h12mask : (1#32 <<< 12) - 1#32 = (0xfff#32 : BitVec 32) := by decide
  have s0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x15) (v := 12#32)
    (by decide) (c2_fd 0x450 4 ⟨.ADDI .x15 .x0 (.int64 12)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 12, rfl, by rw [RegFile.get_x0]; decide⟩)
  let r1 := c₀.toScratchRegFile.set .x15 12#32
  have hbge : (!BitVec.slt (r1.get .x6) (r1.get .x15)) = !(bitReaderNeedsPop 12 c) := by
    dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx6]
    unfold bitReaderNeedsPop
    have hslt : BitVec.slt (BitVec.ofNat 32 (bitReaderNbits 12 c)) 12#32 =
        decide (bitReaderNbits 12 c < 12) := by
      have hfin : ∀ n : Fin 32, BitVec.slt (BitVec.ofNat 32 n.val) 12#32 = decide (n.val < 12) := by
        decide
      exact hfin ⟨bitReaderNbits 12 c, hnb32⟩
    rw [hslt]
  have s1 := c2_step_branch (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x478)
    (taken := !(bitReaderNeedsPop 12 c)) (by decide) (by decide) (by decide)
    (c2_fd 0x454 4 ⟨.BGE .x6 .x15 (.int64 36)⟩ (by decide +kernel))
    (Or.inr (Or.inr (Or.inr ⟨.x6, .x15, rfl, hbge⟩))) (by decide)
  by_cases hPop : bitReaderNeedsPop 12 c = true
  · have hlt12 : bitReaderNbits 12 c < 12 := by unfold bitReaderNeedsPop at hPop; simpa using hPop
    have hStep := bitReader_step_refill (d := 12) (c := c) (ws := ws) (rem := rem)
      (by decide) (by decide) hws hc hbr hlt12
    dsimp only [h12mask] at hStep
    simp only [hPop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s1
    obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, h26A, h27A, himA, hstA, hfifA, hevA, hfevA⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst (s0.trans s1)
        (c2LeakSafe_check_events _ (by decide +kernel))
    let shP : BioSharedState :=
      { shA with fifos := shA.fifos.set ⟨2, by decide⟩ ((shA.fifos.get ⟨2, by decide⟩).push w) }
    have hPush : Core2StreamExec cA shA cA shP [(⟨2, by decide⟩, w)] [] [] [] :=
      Core2StreamExec.peerPush (c := cA) (sh := shA) (fid := ⟨2, by decide⟩) (v := w) (by decide)
        (by rw [hfifA, hempty]; decide)
    have hEntP : (shP.fifos.get ⟨2, by decide⟩).entries = [w] := by
      dsimp only [shP]; rw [Vec4.get_set_same]; unfold BioFifo.push BioFifo.writable
      rw [hfifA, hempty]
      simp only [List.length_nil, bioFifoDepth, show 0 < 9 by decide, decide_true,
        ↓reduceIte, List.nil_append]
    have hPopIo := fun clk => core2_io_fifoPop (c := cA) (sh := shP) (pc := 0x458) (sz := 4)
      (fid := ⟨2, by decide⟩) (rd := .x15) (v := w) (rest := [])
      (ins := ⟨.ADDI .x15 .x18 (.int64 0)⟩) clk hntA hnpA hpcA himA
      (by decide +kernel) (Or.inl rfl) (by decide) (by decide) (by decide) hEntP
    let cB : BioCoreState :=
      { cA with pc := ((0x458#32 &&& ~~~1#32) + 4#32) &&& ~~~1#32, regs := cA.regs.set .x15 w }
    let shB : BioSharedState :=
      { shP with fifos := shP.fifos.set ⟨2, by decide⟩ (shP.fifos.get ⟨2, by decide⟩).pop.2 }
    have hExPop : ∀ clks : List (BitVec 30), clks.length = ([0x458#32] : List (BitVec 32)).length →
        CoreIoExec 2 cA shP clks cB shB [.fifoPop ⟨2, by decide⟩ w] [0x458#32] := by
      intro clks hlen; rcases clks with _ | ⟨clk, rest⟩
      · simp at hlen
      · cases rest with
        | cons _ _ => simp at hlen
        | nil => simpa only [hpcA] using (hPopIo clk).1
    have hSafePop : Core2SafeOps [.fifoPop ⟨2, by decide⟩ w] := (hPopIo 0#30).2.1
    have hpcB : cB.pc = 0x45c#32 := by dsimp only [cB]; decide
    have himB : Core2ImemLoaded shB.imems := by rw [(hPopIo 0#30).2.2.2.2.1]; exact himA
    have hstB : readBioWords 2 shB 0x09e0#32 392 = List.ofFn st := hstA
    have hregB_lt : ∀ r : Reg, r.toNat < 16 → r ≠ .x15 → cB.regs.get r = c₀.regs.get r := by
      intro r hlt h15; dsimp only [cB]; rw [BioRegs.get_set_of_ne _ h15.symm, hregA r hlt]
      dsimp only [r1]; rw [RegFile.get_set_of_ne _ h15.symm,
        BioCoreState.toScratchRegFile_get_lt16 _ hlt]
    let nbits := bitReaderNbits 12 c
    let outV := (rem ||| (w <<< nbits)) &&& 0xfff#32
    let rem' := w >>> (12 - nbits)
    have hOutEq : outV = BitVec.ofNat 32 (rawDecodeCoeff 12 ws c) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [outV]
      rw [show (4095#32 : BitVec 32) = (1#32 <<< 12) - 1#32 by decide, hStep.1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (rawDecodeCoeff_lt 12 ws c) (by decide))]
    have t0 := c2_step_alu3 (d := ⟨cB.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x14)
      (v := w <<< nbits) (by decide) (c2_fd 0x45c 4 ⟨.SLL .x14 .x15 .x6⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x6, rfl, by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hregB_lt .x6 (by decide) (by decide), hx6]
        dsimp only [cB]; rw [BioRegs.get_set_same _ (by decide) (by decide), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : nbits < 2 ^ 32), Nat.mod_eq_of_lt hnb32]⟩)))))))
    let rt1 := cB.toScratchRegFile.set .x14 (w <<< nbits)
    have t1 := c2_step_alu3 (d := ⟨rt1, mkCore2Mem st,
      {}⟩) (rd := .x14) (v := rem ||| (w <<< nbits))
      (by decide) (c2_fd 0x460 4 ⟨.OR .x14 .x5 .x14⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x5, .x14, rfl, by
        dsimp only [rt1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hregB_lt .x5 (by decide) (by decide), hx5]⟩)))))
    let rt2 := rt1.set .x14 (rem ||| (w <<< nbits))
    have t2 := c2_step_alu3 (d := ⟨rt2, mkCore2Mem st, {}⟩) (rd := .x14) (v := outV) (by decide)
      (c2_fd 0x464 2 ⟨.AND .x14 .x14 .x12⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x14, .x12, rfl, by
        dsimp only [rt2, rt1, outV]; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hregB_lt .x12 (by decide) (by decide), hx12]⟩))))))
    let rt3 := rt2.set .x14 outV
    have t3 := c2_step_imm (d := ⟨rt3, mkCore2Mem st, {}⟩) (rd := .x5) (v := 12#32) (by decide)
      (c2_fd 0x466 2 ⟨.ADDI .x5 .x0 (.int64 12)⟩ (by decide +kernel))
      (Or.inl ⟨.x0, 12, rfl, by rw [RegFile.get_x0]; decide⟩)
    let rt4 := rt3.set .x5 12#32
    have hsub : 12#32 - BitVec.ofNat 32 nbits = BitVec.ofNat 32 (12 - nbits) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_ofNat]; omega
    have t4 := c2_step_alu3 (d := ⟨rt4, mkCore2Mem st, {}⟩) (rd := .x5)
      (v := BitVec.ofNat 32 (12 - nbits)) (by decide)
      (c2_fd 0x468 4 ⟨.SUB .x5 .x5 .x6⟩ (by decide +kernel))
      (Or.inr (Or.inl ⟨.x5, .x6, rfl, by
        dsimp only [rt4, rt3, rt2, rt1]; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hregB_lt .x6 (by decide) (by decide), hx6, hsub]⟩))
    let rt5 := rt4.set .x5 (BitVec.ofNat 32 (12 - nbits))
    have t5 := c2_step_alu3 (d := ⟨rt5, mkCore2Mem st, {}⟩) (rd := .x5) (v := rem') (by decide)
      (c2_fd 0x46c 4 ⟨.SRL .x5 .x15 .x5⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x15, .x5, rfl, by
        dsimp only [rt5, rt4, rt3, rt2, rt1, rem']; rw [RegFile.get_set_same _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
        dsimp only [cB]; rw [BioRegs.get_set_same _ (by decide) (by decide)]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 12 - nbits < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 12 - nbits < 32)]; rfl⟩))))))))
    let rt6 := rt5.set .x5 rem'
    have t6 := c2_step_imm (d := ⟨rt6, mkCore2Mem st, {}⟩) (rd := .x6)
      (v := BitVec.ofNat 32 (nbits + 16)) (by decide)
      (c2_fd 0x470 4 ⟨.ADDI .x6 .x6 (.int64 16)⟩ (by decide +kernel))
      (Or.inl ⟨.x6, 16, rfl, by
        dsimp only [rt6, rt5, rt4, rt3, rt2, rt1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hregB_lt .x6 (by decide) (by decide), hx6]; wnf_omega⟩)
    let rt7 := rt6.set .x6 (BitVec.ofNat 32 (nbits + 16))
    have hnbNext : bitReaderNbits 12 (c + 1) = nbits + 20 := by
      rw [bitReaderNbits_succ 12 c (by decide) (by decide), hPop]
      simp only [↓reduceIte]; dsimp only [nbits]; omega
    have t7 := c2_step_imm (d := ⟨rt7, mkCore2Mem st, {}⟩) (rd := .x6)
      (v := BitVec.ofNat 32 (bitReaderNbits 12 (c + 1))) (by decide)
      (c2_fd 0x474 2 ⟨.ADDI .x6 .x6 (.int64 4)⟩ (by decide +kernel))
      (Or.inl ⟨.x6, 4, rfl, by
        dsimp only [rt7]; rw [RegFile.get_set_same _ (by decide), hnbNext]
        dsimp only [nbits]; wnf_omega⟩)
    let rt8 := rt7.set .x6 (BitVec.ofNat 32 (bitReaderNbits 12 (c + 1)))
    have t8 := c2_step_jal (d := ⟨rt8, mkCore2Mem st, {}⟩) (tgt := 0x484) (by decide) (by decide)
      (by decide) (c2_fd 0x476 2 ⟨.JAL .x0 (.int64 14)⟩ (by decide +kernel)) (by decide)
    rw [RegFile.set_x0] at t8
    have hrt8Pres : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → rt8.get r = cB.toScratchRegFile.get r := by
      intro r h5 h6 h14; dsimp only [rt8, rt7, rt6, rt5, rt4, rt3, rt2, rt1]
      rw [RegFile.get_set_of_ne _ h6.symm, RegFile.get_set_of_ne _ h6.symm,
        RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h5.symm,
        RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h14.symm, RegFile.get_set_of_ne _ h14.symm]
    have t9 := c2_step_jr (d := ⟨rt8, mkCore2Mem st, {}⟩) (ra := BitVec.ofNat 32 ra) (by decide)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraLt]; exact hraEven)
      (c2_fd 0x484 4 ⟨.JALR .x0 .x26 (.int64 0)⟩ (by decide +kernel))
      (by rw [hrt8Pres .x26 (by decide) (by decide) (by decide),
          BioCoreState.toScratchRegFile_get_x26]; dsimp only [cB]
          rw [h26A]; dsimp only [r1]; rw [RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_x26, hx26])
    rw [hRaCast] at t9
    obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, _, h27C, himC, hstC, hfifC, hevC, hfevC⟩ :=
      c2Reach_to_coreIoExec (core₀ := cB) (by decide) (by decide) hraLt hntA hnpA hpcB himB hstB
        (((((((((t0.trans t1).trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans
          t8).trans t9)
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial c2LeakSafe_nil)))
    have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hPush).trans
      ((Core2StreamExec.coreBurst hExPop hSafePop).trans
        (Core2StreamExec.coreBurst hExC core2SafeOps_nil))
    refine ⟨cC, shC, rem', ?_, hntC, hnpC, hpcC,
      by rw [hregC .x5 (by decide)]; dsimp only [rt8, rt7, rt6]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide)],
      by rw [hregC .x6 (by decide)]; dsimp only [rt8]; rw [RegFile.get_set_same _ (by decide)],
      by rw [hregC .x14 (by decide)]; dsimp only [rt8, rt7, rt6, rt5, rt4, rt3]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hOutEq],
      hStep.2,
      fun r hlt h5 h6 h14 h15 => by
        rw [hregC r hlt, hrt8Pres r h5 h6 h14, BioCoreState.toScratchRegFile_get_lt16 _ hlt,
          hregB_lt r hlt h15],
      by rw [h27C, hrt8Pres .x27 (by decide) (by decide) (by decide),
          BioCoreState.toScratchRegFile_get_x27]; dsimp only [cB]; rw [h27A]; dsimp only [r1]
         rw [RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x27],
      himC, hstC,
      by rw [hfifC]; dsimp only [shB]; rw [Vec4.get_set_same, BioFifo.pop, hEntP],
      fun f' hf' => by
        rw [hfifC]; dsimp only [shB, shP]
        rw [Vec4.get_set_of_ne _ hf'.symm, Vec4.get_set_of_ne _ hf'.symm, hfifA],
      hevC.trans hevA, hfevC.trans hfevA⟩
    simpa only [inF, ops, c2Rd12RegPcs, hPop, ↓reduceIte, fetchPcsOfLeak_append, fetchPcsOfLeak,
      List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using hTot
  · have hPopF : bitReaderNeedsPop 12 c = false := Bool.eq_false_iff.mpr hPop
    have hge12 : 12 ≤ bitReaderNbits 12 c := by
      unfold bitReaderNeedsPop at hPopF; simp only [decide_eq_false_iff_not, Nat.not_lt] at hPopF
      exact hPopF
    have hStep := bitReader_step_have (d := 12) (c := c) (ws := ws) (rem := rem)
      (by decide) (by decide) hws hc hbr hge12
    dsimp only [h12mask] at hStep
    simp only [hPopF, Bool.not_false, ↓reduceIte] at s1
    let outV := rem &&& 0xfff#32
    let rem' := rem >>> 12
    have hOutEq : outV = BitVec.ofNat 32 (rawDecodeCoeff 12 ws c) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [outV]
      rw [show (4095#32 : BitVec 32) = (1#32 <<< 12) - 1#32 by decide, hStep.1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (rawDecodeCoeff_lt 12 ws c) (by decide))]
    have t0 := c2_step_alu3 (d := ⟨r1, mkCore2Mem st, {}⟩) (rd := .x14) (v := outV) (by decide)
      (c2_fd 0x478 4 ⟨.AND .x14 .x5 .x12⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x5, .x12, rfl, by
        dsimp only [r1, outV]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx5, hx12]⟩))))))
    let rt1 := r1.set .x14 outV
    have t1 := c2_step_imm (d := ⟨rt1, mkCore2Mem st, {}⟩) (rd := .x5) (v := rem') (by decide)
      (c2_fd 0x47c 4 ⟨.SRLI .x5 .x5 12⟩ (by decide +kernel))
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x5, 12, rfl, by decide, by
        dsimp only [rt1, r1, rem']; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hx5]; rfl⟩))))))
    let rt2 := rt1.set .x5 rem'
    have t2 := c2_step_imm (d := ⟨rt2, mkCore2Mem st, {}⟩) (rd := .x6)
      (v := BitVec.ofNat 32 (bitReaderNbits 12 c - 8)) (by decide)
      (c2_fd 0x480 2 ⟨.ADDI .x6 .x6 (.int64 (-8))⟩ (by decide +kernel))
      (Or.inl ⟨.x6, -8, rfl, by
        dsimp only [rt2, rt1, r1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hx6]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have h8 : (BitVec.setWidth 32 (Int64.toBitVec (-8))).toNat = 2 ^ 32 - 8 := by decide
        rw [h8]; omega⟩)
    let rt3 := rt2.set .x6 (BitVec.ofNat 32 (bitReaderNbits 12 c - 8))
    have hnbNext : bitReaderNbits 12 (c + 1) = bitReaderNbits 12 c - 12 := by
      rw [bitReaderNbits_succ 12 c (by decide) (by decide), hPopF]; rfl
    have t3 := c2_step_imm (d := ⟨rt3, mkCore2Mem st, {}⟩) (rd := .x6)
      (v := BitVec.ofNat 32 (bitReaderNbits 12 (c + 1))) (by decide)
      (c2_fd 0x482 2 ⟨.ADDI .x6 .x6 (.int64 (-4))⟩ (by decide +kernel))
      (Or.inl ⟨.x6, -4, rfl, by
        dsimp only [rt3]; rw [RegFile.get_set_same _ (by decide), hnbNext]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have h4 : (BitVec.setWidth 32 (Int64.toBitVec (-4))).toNat = 2 ^ 32 - 4 := by decide
        rw [h4]; omega⟩)
    let rt4 := rt3.set .x6 (BitVec.ofNat 32 (bitReaderNbits 12 (c + 1)))
    have hrt4Pres : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x14 → r ≠ .x15 →
        rt4.get r = c₀.toScratchRegFile.get r := by
      intro r h5 h6 h14 h15; dsimp only [rt4, rt3, rt2, rt1, r1]
      rw [RegFile.get_set_of_ne _ h6.symm, RegFile.get_set_of_ne _ h6.symm,
        RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h14.symm,
        RegFile.get_set_of_ne _ h15.symm]
    have t4 := c2_step_jr (d := ⟨rt4, mkCore2Mem st, {}⟩) (ra := BitVec.ofNat 32 ra) (by decide)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraLt]; exact hraEven)
      (c2_fd 0x484 4 ⟨.JALR .x0 .x26 (.int64 0)⟩ (by decide +kernel))
      (by rw [hrt4Pres .x26 (by decide) (by decide) (by decide) (by decide),
          BioCoreState.toScratchRegFile_get_x26, hx26])
    rw [hRaCast] at t4
    obtain ⟨cC, shC, hExC, hntC, hnpC, hpcC, hregC, _, h27C, himC, hstC, hfifC, hevC, hfevC⟩ :=
      c2Reach_to_coreIoExec (by decide) (by decide) hraLt hnt hnp hpc him hst
        ((((((s0.trans s1).trans t0).trans t1).trans t2).trans t3).trans t4)
        (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial c2LeakSafe_nil)))
    refine ⟨cC, shC, rem', ?_, hntC, hnpC, hpcC,
      by rw [hregC .x5 (by decide)]; dsimp only [rt4, rt3, rt2]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide)],
      by rw [hregC .x6 (by decide)]; exact RegFile.get_set_same _ (by decide) _,
      by rw [hregC .x14 (by decide)]; dsimp only [rt4, rt3, rt2, rt1]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hOutEq],
      hStep.2,
      fun r hlt h5 h6 h14 h15 => by
        rw [hregC r hlt, hrt4Pres r h5 h6 h14 h15, BioCoreState.toScratchRegFile_get_lt16 _ hlt],
      by rw [h27C, hrt4Pres .x27 (by decide) (by decide) (by decide) (by decide),
          BioCoreState.toScratchRegFile_get_x27],
      himC, hstC, by rw [hfifC, hempty], fun f' _ => by rw [hfifC], hevC, hfevC⟩
    have hExec := Core2StreamExec.coreBurst hExC core2SafeOps_nil
    simpa only [inF, ops, c2Rd12RegPcs, hPopF, Bool.false_eq_true, ↓reduceIte,
      fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc] using hExec



/-- Streaming `Core2StreamExec` spec for `.Lbmac_1p` (`0x488 → ra`, `src = 5`) for pair `p < 128`.
-/
theorem core2_bmac12_pair_exec {accumMode : Bool} {ws : List (BitVec 32)} (hws : ws.length = 96)
    {c : BioCoreState} {sh : BioSharedState} {stP : Fin 392 → BitVec 32}
    {p ra : Nat} (hp : p < 128) (hraLt : ra < 2 ^ 32) (hraEven : ra % 2 = 0) {zu rem : BitVec 32}
    (hntP : c.trapped = false) (hnpP : c.pendingWb = none) (hpcP : c.pc = 0x488#32)
    (h1P : c.regs.get .x1 = BitVec.ofNat 32 ra)
    (h2P : c.regs.get .x2 = 0x09e0#32) (h3P : c.regs.get .x3 = 3329#32)
    (h5P : c.regs.get .x5 = rem)
    (h6P : c.regs.get .x6 = BitVec.ofNat 32 (bitReaderNbits 12 (2 * p)))
    (h7P : c.regs.get .x7 = 5#32)
    (h10P : c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + p)))
    (h11P : c.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * p)))
    (h12P : c.regs.get .x12 = 0xfff#32) (h27P : c.eventMask = zu)
    (hbrP : BitReaderInv 12 ws (2 * p) rem)
    (hst1P : stP ⟨1, by decide⟩ = (if accumMode then 1#32 else 0#32))
    (himP : Core2ImemLoaded sh.imems)
    (hstP : readBioWords 2 sh 0x09e0#32 392 = List.ofFn stP)
    (hEmpP : (sh.fifos.get ⟨2, by decide⟩).entries = []) :
    let bCoeffs : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (rawDecodeCoeff 12 ws i)
    let in0 := if bitReaderNeedsPop 12 (2 * p) then [(⟨2, by decide⟩,
                                                               ws.getD (bitReaderWords 12
                                                                 (2 * p)) 0#32)] else []
    let in1 := if bitReaderNeedsPop 12 (2 * p + 1) then [(⟨2, by decide⟩,
                                                                   ws.getD (bitReaderWords 12
                                                                     (2 * p + 1)) 0#32)] else []
    ∃ c' sh' rem' opsP,
    Core2StreamExec c sh c' sh' (in0 ++ in1) [] opsP
      ([0x488#32, 0x48c#32, 0x4a0#32] ++ c2Rd12RegPcs (2 * p) ++ [0x4a4#32, 0x4a8#32] ++
        c2Rd12RegPcs (2 * p + 1) ++ [0x4ac#32] ++
        fetchPcsOfLeak (c2BmacCoreLeak accumMode p (BitVec.ofNat 32 ra))) ∧
    c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = BitVec.ofNat 32 ra ∧
    c'.regs.get .x2 = 0x09e0#32 ∧ c'.regs.get .x3 = 3329#32 ∧
    c'.regs.get .x4 = c.regs.get .x4 ∧
    c'.regs.get .x5 = rem' ∧
    c'.regs.get .x6 = BitVec.ofNat 32 (bitReaderNbits 12 (2 * (p + 1))) ∧
    c'.regs.get .x7 = 5#32 ∧
    c'.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (8 + (p + 1))) ∧
    c'.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (136 + 2 * (p + 1))) ∧
    c'.regs.get .x12 = 0xfff#32 ∧ c'.eventMask = zu ∧
    BitReaderInv 12 ws (2 * (p + 1)) rem' ∧
    Core2ImemLoaded sh'.imems ∧
    readBioWords 2 sh' 0x09e0#32 392 =
      List.ofFn (swarBmacPairStack accumMode p hp zu (bCoeffs (2 * p)) (bCoeffs (2 * p + 1)) stP) ∧
    (sh'.fifos.get ⟨2, by decide⟩).entries = [] ∧
    (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh'.fifos.get f' = sh.fifos.get f') ∧
    sh'.eventBits = sh.eventBits ∧ sh'.fifoEvents = sh.fifoEvents := by
  intro bCoeffs in0 in1
  have u0 := c2_step_imm (d := ⟨c.toScratchRegFile, mkCore2Mem stP, {}⟩) (rd := .x14) (v := 5#32)
    (by decide) (c2_fd 0x488 4 ⟨.ADDI .x14 .x0 (.int64 5)⟩ (by decide +kernel))
    (Or.inl ⟨.x0, 5, rfl, by rw [RegFile.get_x0]; decide⟩)
  let ru1 := c.toScratchRegFile.set .x14 5#32
  have u1 := c2_step_branch (d := ⟨ru1, mkCore2Mem stP, {}⟩) (tgt := 0x4a0) (taken := true)
    (by decide) (by decide) (by decide)
    (c2_fd 0x48c 4 ⟨.BEQ .x7 .x14 (.int64 20)⟩ (by decide +kernel))
    (Or.inl ⟨.x7, .x14, rfl, by
      dsimp only [ru1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
        h7P]; decide⟩) (by decide)
  have u2 := c2_step_jal (d := ⟨ru1, mkCore2Mem stP, {}⟩) (tgt := 0x450) (by decide) (by decide)
    (by decide) (c2_fd 0x4a0 4 ⟨.JAL .x26 (.int64 (-80))⟩ (by decide +kernel)) (by decide)
  let ru2 := ru1.set .x26 0x4a4#32
  obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, h26_1, h27_1, him1, hst1, hfif1, hev1, hfev1⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hntP hnpP hpcP himP hstP
      ((u0.trans u1).trans u2) (c2LeakSafe_check_events _ (by decide +kernel))
  have hru2Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x14 → c1.regs.get r = c.regs.get r := by
    intro r hlt h14; rw [hreg1 r hlt]; dsimp only [ru2, ru1]
    rw [RegFile.get_set_of_ne _ (by intro h; subst h
                                    exact absurd hlt (by decide)), RegFile.get_set_of_ne _ h14.symm,
      BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  -- 1st `.Lrd12_reg` (`0x450 → 0x4a4`)
  obtain ⟨c2, sh2, rem1, hEx2, hnt2, hnp2, hpc2, h5_2, h6_2, h14_2, hbr2, hreg2, h27_2, him2,
      hst2, hEmp2, hOth2, hev2, hfev2⟩ :=
    core2_rd12_reg_exec (c₀ := c1) (sh₀ := sh1) (st := stP) (ws := ws) (c := 2 * p) (ra := 0x4a4)
      hws (by dsimp only [mlkemN]; omega) (by decide) (by decide) hnt1 hnp1 hpc1
      (by rw [hru2Pres .x5 (by decide) (by decide), h5P])
      (by rw [hru2Pres .x6 (by decide) (by decide), h6P])
      (by rw [hru2Pres .x12 (by decide) (by decide), h12P])
      (by rw [h26_1]; exact RegFile.get_set_same _ (by decide) _)
      hbrP him1 hst1 (by rw [hfif1]; exact hEmpP)
  -- `0x4a4..0x4a8 → 0x450`
  have v0 := c2_step_imm (d := ⟨c2.toScratchRegFile, mkCore2Mem stP, {}⟩) (rd := .x8)
    (v := bCoeffs (2 * p)) (by decide)
    (c2_fd 0x4a4 4 ⟨.ADDI .x8 .x14 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x14, 0, rfl, by
      rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h14_2]; dsimp only [bCoeffs]; simp⟩)
  let rv1 := c2.toScratchRegFile.set .x8 (bCoeffs (2 * p))
  have v1 := c2_step_jal (d := ⟨rv1, mkCore2Mem stP, {}⟩) (tgt := 0x450) (by decide) (by decide)
    (by decide) (c2_fd 0x4a8 4 ⟨.JAL .x26 (.int64 (-88))⟩ (by decide +kernel)) (by decide)
  let rv2 := rv1.set .x26 0x4ac#32
  obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, h26_3, h27_3, him3, hst3, hfif3, hev3, hfev3⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt2 hnp2 hpc2 him2 hst2
      (v0.trans v1) (c2LeakSafe_check_events _ (by decide +kernel))
  have hrv2Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x8 → c3.regs.get r = c2.regs.get r := by
    intro r hlt h8; rw [hreg3 r hlt]; dsimp only [rv2, rv1]
    rw [RegFile.get_set_of_ne _ (by intro h; subst h
                                    exact absurd hlt (by decide)), RegFile.get_set_of_ne _ h8.symm,
      BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  -- 2nd `.Lrd12_reg` (`0x450 → 0x4ac`)
  obtain ⟨c4, sh4, rem2, hEx4, hnt4, hnp4, hpc4, h5_4, h6_4, h14_4, hbr4, hreg4, h27_4, him4,
      hst4M, hEmp4, hOth4, hev4, hfev4⟩ :=
    core2_rd12_reg_exec (c₀ := c3) (sh₀ := sh3) (st := stP) (ws := ws) (c := 2 * p + 1)
      (ra := 0x4ac) hws (by dsimp only [mlkemN]; omega) (by decide) (by decide) hnt3 hnp3 hpc3
      (by rw [hrv2Pres .x5 (by decide) (by decide), h5_2])
      (by rw [hrv2Pres .x6 (by decide) (by decide), h6_2])
      (by rw [hrv2Pres .x12 (by decide) (by decide),
        hreg2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hru2Pres .x12 (by decide) (by decide), h12P])
      (by rw [h26_3]; exact RegFile.get_set_same _ (by decide) _)
      hbr2 him3 hst3 (by rw [hfif3]; exact hEmp2)
  -- `0x4ac: addi x15, x8, 0` + `.Lbmac_core` (`0x4b0 → ra`)
  have hc4Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x5 → r ≠ .x6 → r ≠ .x8 → r ≠ .x14 → r ≠ .x15 →
      c4.regs.get r = c.regs.get r := by
    intro r hlt h5 h6 h8 h14 h15
    rw [hreg4 r hlt h5 h6 h14 h15, hrv2Pres r hlt h8, hreg2 r hlt h5 h6 h14 h15,
      hru2Pres r hlt h14]
  have hc4_8 : c4.regs.get .x8 = bCoeffs (2 * p) := by
    rw [hreg4 .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg3 .x8 (by decide)]; dsimp only [rv2, rv1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
  have hc4_27 : c4.eventMask = zu := by
    rw [h27_4, h27_3]; dsimp only [rv2, rv1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_x27, h27_2, h27_1]; dsimp only [ru2, ru1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_x27, h27P]
  have w0 := c2_step_imm (d := ⟨c4.toScratchRegFile, mkCore2Mem stP, {}⟩) (rd := .x15)
    (v := bCoeffs (2 * p)) (by decide)
    (c2_fd 0x4ac 4 ⟨.ADDI .x15 .x8 (.int64 0)⟩ (by decide +kernel))
    (Or.inl ⟨.x8, 0, rfl, by
      rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), hc4_8]; simp⟩)
  let rw1 := c4.toScratchRegFile.set .x15 (bCoeffs (2 * p))
  obtain ⟨rwF, hCore, hrwF10, hrwF11, hrwFPres⟩ := c2_bmac_core_spec (regs := rw1) (st := stP)
    (csrs := {}) (accumMode := accumMode) (p := p) hp (ra := BitVec.ofNat 32 ra) (zu := zu)
    (b0 := bCoeffs (2 * p)) (b1 := bCoeffs (2 * p + 1))
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraLt]; exact hraEven)
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
      hc4Pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1P])
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
      hc4Pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2P])
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
      hc4Pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3P])
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
      hc4Pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h10P])
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
      hc4Pres .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h11P])
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h14_4])
    (RegFile.get_set_same _ (by decide) _)
    (by dsimp only [rw1]; rw [RegFile.get_set_of_ne _ (by decide),
      BioCoreState.toScratchRegFile_get_x27, hc4_27]) hst1P
  have hRaCast : Int64.ofBitVec ((BitVec.ofNat 32 ra).zeroExtend 64) = Int64.ofNat ra := by
    apply Int64.toBitVec_inj.mp
    change BitVec.zeroExtend 64 (BitVec.ofNat 32 ra) = BitVec.ofNat 64 ra
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hraLt, Nat.mod_eq_of_lt (by omega : ra < 2 ^ 64)]
  rw [hRaCast] at hCore
  obtain ⟨c5, sh5, hEx5, hnt5, hnp5, hpc5, hreg5, _, h27_5, him5, hst5, hfif5, hev5, hfev5⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) hraLt hnt4 hnp4 hpc4 him4 hst4M
      (w0.trans hCore)
      (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
        (c2BmacCoreLeak_safe accumMode p hp (BitVec.ofNat 32 ra)))
  have hTot := ((((Core2StreamExec.coreBurst hEx1 core2SafeOps_nil).trans hEx2).trans
    (Core2StreamExec.coreBurst hEx3 core2SafeOps_nil)).trans hEx4).trans
    (Core2StreamExec.coreBurst hEx5 core2SafeOps_nil)
  have h2p2 : 2 * p + 1 + 1 = 2 * (p + 1) := by omega
  have h5Pres : ∀ r : Reg, r.toNat < 16 → r ≠ .x8 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 →
      r ≠ .x14 → r ≠ .x15 → c5.regs.get r = c4.regs.get r := by
    intro r hlt h8 h9 h10 h11 h14 h15
    have hne26 : r ≠ .x26 := by intro h; subst h; exact absurd hlt (by decide)
    rw [hreg5 r hlt, hrwFPres r h8 h9 h10 h11 h14 h15 hne26]
    dsimp only [rw1]
    rw [RegFile.get_set_of_ne _ h15.symm, BioCoreState.toScratchRegFile_get_lt16 _ hlt]
  exact ⟨c5, sh5, rem2, _,
    by simpa only [fetchPcsOfLeak_append, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.cons_append, List.append_assoc] using hTot,
    hnt5, hnp5, hpc5,
    by rw [h5Pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), hc4Pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), h2P],
    by rw [h5Pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), hc4Pres .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), h3P],
    by rw [h5Pres .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), hc4Pres .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide)],
    by rw [h5Pres .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), h5_4],
    by rw [h5Pres .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), h6_4, h2p2],
    by rw [h5Pres .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), hc4Pres .x7 (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), h7P],
    by rw [hreg5 .x10 (by decide), hrwF10], by rw [hreg5 .x11 (by decide), hrwF11],
    by rw [h5Pres .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), hc4Pres .x12 (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide), h12P],
    by rw [h27_5, hrwFPres .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
         (by decide) (by decide)]; dsimp only [rw1]
       rw [RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_x27, hc4_27],
    by rwa [h2p2] at hbr4, him5, hst5, by rw [hfif5]; exact hEmp4,
    fun f' hf' => by rw [hfif5, hOth4 f' hf', hfif3, hOth2 f' hf', hfif1],
    hev5.trans (hev4.trans (hev3.trans (hev2.trans hev1))),
    hfev5.trans (hfev4.trans (hfev3.trans (hfev2.trans hfev1)))⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
