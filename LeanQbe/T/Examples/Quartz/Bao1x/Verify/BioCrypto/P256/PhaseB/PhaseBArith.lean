/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.PhaseBMontRed
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Phase-B Montgomery Multiplication by `2^-88 mod n` (`P256.PhaseB.PhaseBArith`)

Native `PhaseBExec` (`CoreIoExec` + `PhaseBImemLoaded` + `StepPrecondStream`) machine-code proof
for `mul_inv2_88_n` (`0x0bdc..0x0c7a`), re-exporting `PhaseBMontRed` (`mn_red_1step_spec`).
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

private theorem rodata_n_addr' (i : Nat) :
    0x0edc#32 + BitVec.ofNat 32 (4 * i) = 0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i)) := by
  wnf_omega

private theorem bv32_addr_step4' (base : BitVec 32) (j : Nat) :
    base + BitVec.ofNat 32 (4 * j) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  rw [h4, BitVec.add_assoc]
  congr 1
  wnf_omega

/-! ## 4. `mul_inv2_88_n` (`0x0bdc..0x0c7a`) -/

noncomputable def mulInv288Pcs : List (BitVec 32) :=
  [0x0bdc#32] ++
  (List.replicate 8 [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32, 0x0be6#32]).flatten ++
  [0x0bea#32, 0x0bee#32, 0x0bf2#32, 0x0bf4#32, 0x0bf6#32] ++
  mnRed1StepPcs ++
  [0x0bfa#32, 0x0bfc#32] ++
  mnRed1StepPcs ++
  [0x0c00#32, 0x0c02#32, 0x0c06#32, 0x0c0a#32, 0x0c0e#32, 0x0c12#32, 0x0c16#32, 0x0c1a#32,
   0x0c1e#32, 0x0c22#32, 0x0c26#32, 0x0c2a#32, 0x0c2c#32, 0x0c2e#32] ++
  (List.replicate 7 [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
    0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32,
    0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten ++
  [0x0c68#32, 0x0c6c#32, 0x0c70#32, 0x0c74#32, 0x0c78#32]

private theorem mul288_cert_lw : phaseBFetchDecodeFast 0x0bde =
    some (2, ⟨.LW .x13 ⟨.x10, .int64 0⟩⟩) := by decide
private theorem mul288_cert_lw_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0bde) = true := by
  decide
private theorem mul288_cert_push : checkPhaseBIoAdd 0x0be0 2 (fifoReg 0) .x0 .x13 = true := by
  decide
private theorem mul288_cert_inc : checkPhaseBAluBlock 0x0be2
    [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩), (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] = true := by decide
private theorem mul288_cert_bne : phaseBFetchDecodeFast 0x0be6 =
    some (4, ⟨.BNE .x6 .x0 (.int64 (-8))⟩) := by decide
private theorem mul288_cert_bne_p : checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0be6) = true := by
  decide

set_option maxRecDepth 2000 in
private theorem mul_inv2_88_load_loop {inPtr : BitVec 32} {inWs : List (BitVec 32)}
    {R : Mem 32 → Prop} (hinL : inWs.length = 8) (hinAl : inPtr.toNat % 4 = 0) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (acc : List (BitVec 32)),
      1 ≤ rem → i + rem = 8 → acc = inWs.take i →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0bde →
      ks.data.regs.get .x6 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x10 = inPtr + BitVec.ofNat 32 (4 * i) →
      (sh.fifos.get 0).entries = acc →
      (ks.data.dmem =⋆ wordsAt inPtr inWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp),
        (∀ clks, clks.length = ((List.replicate rem [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32,
          0x0be6#32]).flatten).length →
          PhaseBExec core sh clks core' sh' ops
            (List.replicate rem [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32, 0x0be6#32]).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0bea ∧
        ks'.data.dmem = ks.data.dmem ∧
        ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
        ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
        ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
        (sh'.fifos.get 0).entries = inWs ∧
        (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    omega
  | succ m ih =>
    intro i core sh ks acc _ hi hacc hrel hloc hro hpc h6 h10 hf0 hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hinAlI : isAligned .W32 (inPtr + BitVec.ofNat 32 (4 * i)) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    -- 1. `0x0bde: lw x13, 0(x10)`
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0be0 ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs = ks.data.regs.set .x13 (inWs[i]'(by omega))) ∧
          st.leak = [.fetch 0x0bde#32 2, .load (inPtr + BitVec.ofNat 32 (4 * i)) .W32])
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0bde }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x10) (imm := 0)
        (base := inPtr) (ws := inWs) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i := i)
        (by decide) hro mul288_cert_lw mul288_cert_lw_p (by rw [h10, h0i, BitVec.add_zero])
        (by omega) (by omega) hinAlI (fperm% hmem) (.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩)
    rw [ms_eta hpc] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hdm1, hrf1⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 hrf1
    -- 2. `0x0be0: c.mv x16, x13` (push `inWs[i]` to FIFO 0)
    obtain ⟨core2, sh2, ks2, hEx2, hrel2, hloc2, hro2, hpc2, hdm2, hrf2, hf0_2, hfo_2⟩ :=
      phaseB_push_ex (off := 0x0be0) (sz := 2) (fid := 0) (rs := .x13) hrel1 hloc1 hro1 hpc1
        (by decide) mul288_cert_push (by decide)
        (fifo_writable_of_lt (by
          rw [hfif1, hf0, hacc, List.length_take_of_le (by omega)]
          omega))
    -- 3. `0x0be2..0x0bea`: `addi x10, x10, 4; addi x6, x6, -1; bne x6, x0, -8`
    have h6dec : (evalAluBlock 0x0be2 [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
        (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks2.data.regs).get .x6 = BitVec.ofNat 32 m := by
      rw [hrf2, hrf1]
      rf_norm [h6]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have h10inc : (evalAluBlock 0x0be2 [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
        (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks2.data.regs).get .x10 =
        inPtr + BitVec.ofNat 32 (4 * (i + 1)) := by
      rw [hrf2, hrf1]
      rf_norm [h10]
      exact bv32_addr_step4' inPtr i
    have hf0Next : (sh2.fifos.get 0).entries = inWs.take (i + 1) := by
      rw [hf0_2, hfif1, hf0, hacc, hrf1]
      have h13 : (ks.data.regs.set .x13 (inWs[i]'(by omega))).get .x13 = inWs[i]'(by omega) := by
        rf_norm
      rw [h13, List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    cases m with
    | zero =>
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0bea ∧
            (st.ms.data.dmem = ks2.data.dmem ∧
             st.ms.data.regs = evalAluBlock 0x0be2 [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
               (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks2.data.regs) ∧
            st.leak = [.fetch 0x0be2#32 2, .fetch 0x0be4#32 2, .fetch 0x0be6#32 4, .branch false])
          ⟨{ data := ks2.data, pc := Int64.ofNat 0x0be2 }, []⟩ := by
        refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
          (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)]) hro2 mul288_cert_inc
          (P := fun rf => rf = evalAluBlock 0x0be2 [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
            (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks2.data.regs) rfl fun rf3 hrf3 => ?_
        rw [show blockBytes [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩), (2,
          ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] = 4 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-8)))
          (taken := false) (tgt := 0x0bde) (by decide) (by
            exact hro2) mul288_cert_bne mul288_cert_bne_p
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [hrf3, h6dec, rf_get_x0]
            decide)⟩)⟩
          (fun h => absurd h (by decide)) (.done _ ⟨rfl, ⟨rfl, hrf3⟩, rfl⟩)
      rw [ms_eta hpc2] at hev3
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hrf3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift hrel2 hloc2 hro2 hev3
      dsimp only at hdm3 hrf3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show fetchPcsOfLeak [.fetch 0x0bde#32 2, .load (inPtr + BitVec.ofNat 32 (4 * i)) .W32] =
          [0x0bde#32] from rfl,
        show fetchPcsOfLeak [.fetch 0x0be2#32 2, .fetch 0x0be4#32 2,
          .fetch 0x0be6#32 4, .branch false] = [0x0be2#32, 0x0be4#32, 0x0be6#32] from rfl] at hExAll
      change ∀ clks, clks.length =
          (List.replicate 1 [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32,
            0x0be6#32]).flatten.length →
        PhaseBExec core sh clks core3 sh3 _
          (List.replicate 1 [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32,
            0x0be6#32]).flatten at hExAll
      refine ⟨core3, sh3, ks3, _, hExAll, hrel3, hloc3, hro3, hpc3, hdm3.trans (hdm2.trans hdm1),
        by
          rw [hrf3, hrf2, hrf1]
          rf_norm,
        by
          rw [hrf3, hrf2, hrf1]
          rf_norm,
        by
          rw [hrf3, hrf2, hrf1]
          rf_norm,
        by rw [hfif3, hf0Next, show i + 1 = 8 by omega, List.take_of_length_le (by omega)],
        fun f hf => by rw [hfif3, hfo_2 f hf, hfif1]⟩
    | succ m' =>
      have hne0 : (BitVec.ofNat 32 (m' + 1) != 0#32) = true := by
        rw [bne_iff_ne]
        intro h
        have hn := congrArg BitVec.toNat h
        simp at hn
        omega
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0bde ∧
            (st.ms.data.dmem = ks2.data.dmem ∧
             st.ms.data.regs = evalAluBlock 0x0be2 [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
               (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks2.data.regs) ∧
            st.leak = [.fetch 0x0be2#32 2, .fetch 0x0be4#32 2, .fetch 0x0be6#32 4, .branch true])
          ⟨{ data := ks2.data, pc := Int64.ofNat 0x0be2 }, []⟩ := by
        refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
          (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)]) hro2 mul288_cert_inc
          (P := fun rf => rf = evalAluBlock 0x0be2 [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩),
            (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] ks2.data.regs) rfl fun rf3 hrf3 => ?_
        rw [show blockBytes [(2, ⟨.ADDI .x10 .x10 (.int64 4)⟩), (2,
          ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)] = 4 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-8)))
          (taken := true) (tgt := 0x0bde) (by decide) (by
            exact hro2) mul288_cert_bne mul288_cert_bne_p
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, (by
            rw [hrf3, h6dec, rf_get_x0]
            exact hne0.symm)⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩) (.done _ ⟨rfl, ⟨rfl, hrf3⟩, rfl⟩)
      rw [ms_eta hpc2] at hev3
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3, ⟨hdm3, hrf3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift hrel2 hloc2 hro2 hev3
      dsimp only at hdm3 hrf3
      obtain ⟨coreF, shF, ksF, opsF, hExF, hrelF, hlocF, hroF, hpcF, hdmF, hF1, hF2, hF11, hf0F,
        hfoF⟩ :=
        ih (i + 1) core3 sh3 ks3 (inWs.take (i + 1)) (by omega) (by omega) rfl hrel3 hloc3 hro3
          hpc3 (by
            rw [hrf3]
            exact h6dec) (by
              rw [hrf3]
              exact h10inc)
          (by
            rw [hfif3]
            exact hf0Next) (by
              rw [hdm3, hdm2, hdm1]
              exact hmem)
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show fetchPcsOfLeak [.fetch 0x0bde#32 2, .load (inPtr + BitVec.ofNat 32 (4 * i)) .W32] =
          [0x0bde#32] from rfl,
        show fetchPcsOfLeak [.fetch 0x0be2#32 2, .fetch 0x0be4#32 2,
          .fetch 0x0be6#32 4, .branch true] = [0x0be2#32, 0x0be4#32, 0x0be6#32] from rfl] at hExAll
      rw [show [0x0bde#32] ++ [0x0be0#32] ++ [0x0be2#32, 0x0be4#32, 0x0be6#32] ++
          (List.replicate (m' + 1) [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32,
            0x0be6#32]).flatten =
          (List.replicate (m' + 1 + 1)
            [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32, 0x0be6#32]).flatten from by
        rw [List.replicate_succ, List.flatten_cons]
        rfl] at hExAll
      refine ⟨coreF, shF, ksF, _, hExAll, hrelF, hlocF, hroF, hpcF,
        hdmF.trans (hdm3.trans (hdm2.trans hdm1)),
        by
          rw [hF1, hrf3, hrf2, hrf1]
          rf_norm,
        by
          rw [hF2, hrf3, hrf2, hrf1]
          rf_norm,
        by
          rw [hF11, hrf3, hrf2, hrf1]
          rf_norm, hf0F,
        fun f hf => by rw [hfoF f hf, hfif3, hfo_2 f hf, hfif1]⟩

noncomputable def mul24InitA : List (Nat × Instr) := [
  (4, ⟨.MUL .x8 .x13 .x14⟩),
  (4, ⟨.SLLI .x8 .x8 8⟩),
  (4, ⟨.SRLI .x8 .x8 8⟩),
  (4, ⟨.LUI .x12 (.int64 1)⟩),
  (4, ⟨.ADDI .x12 .x12 (.int64 (-292))⟩)
]

noncomputable def mul24InitB : List (Nat × Instr) := [
  (4, ⟨.MUL .x9 .x8 .x15⟩),
  (4, ⟨.MULHU .x5 .x8 .x15⟩),
  (4, ⟨.ADD .x26 .x13 .x9⟩),
  (4, ⟨.SLTU .x15 .x26 .x9⟩),
  (2, ⟨.ADD .x5 .x5 .x15⟩)
]

noncomputable def mul24InitC : List (Nat × Instr) := [
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (2, ⟨.ADDI .x6 .x0 (.int64 7)⟩)
]

noncomputable def mul24BodyA : List (Nat × Instr) := [
  (4, ⟨.MUL .x9 .x8 .x15⟩),
  (4, ⟨.MULHU .x15 .x8 .x15⟩)
]

noncomputable def mul24BodyB : List (Nat × Instr) := [
  (4, ⟨.SLTU .x3 .x13 .x9⟩),
  (2, ⟨.ADD .x13 .x13 .x5⟩),
  (4, ⟨.SLTU .x5 .x13 .x5⟩),
  (2, ⟨.ADD .x5 .x5 .x15⟩),
  (2, ⟨.ADD .x5 .x5 .x3⟩)
]

noncomputable def mul24BodyC : List (Nat × Instr) := [
  (4, ⟨.SRLI .x26 .x26 24⟩),
  (4, ⟨.SLLI .x15 .x13 8⟩),
  (4, ⟨.OR .x26 .x26 .x15⟩)
]

noncomputable def mul24BodyD : List (Nat × Instr) := [
  (2, ⟨.ADD .x26 .x0 .x13⟩),
  (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩),
  (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩),
  (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩)
]

noncomputable def mul24FinA : List (Nat × Instr) := [
  (4, ⟨.SRLI .x26 .x26 24⟩),
  (4, ⟨.SLLI .x15 .x5 8⟩),
  (4, ⟨.OR .x26 .x26 .x15⟩)
]

private theorem mul_inv2_88_red24_loop {outPtr m : BitVec 32} {tWs : List (BitVec 32)}
    {R : Mem 32 → Prop} (htL : tWs.length = 8) (hoAl : outPtr.toNat % 4 = 0)
    (_hm24 : m.toNat < 2 ^ 24) :
    ∀ (rem i : Nat) (core : BioCoreState) (sh : BioSharedState) (ks : MachineState 32)
      (outCur : List (BitVec 32)),
      1 ≤ rem → 1 ≤ i → i + rem = 8 → outCur.length = 8 →
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks →
      BioLocalSramDom ks.data.dmem → RodataInv ks.data.dmem →
      ks.pc = Int64.ofNat 0x0c30 →
      ks.data.regs.get .x6 = BitVec.ofNat 32 rem →
      ks.data.regs.get .x8 = m →
      ks.data.regs.get .x11 = outPtr + BitVec.ofNat 32 (4 * (i - 1)) →
      ks.data.regs.get .x12 = 0x0edc#32 + BitVec.ofNat 32 (4 * i) →
      (sh.fifos.get 0).entries = tWs.drop i →
      (2 ^ 24 * evalWords32 (outCur.take (i - 1)) +
        2 ^ (32 * (i - 1)) * (2 ^ 24 * ((ks.data.regs.get .x26).toNat / 2 ^ 24) +
          2 ^ 32 * (ks.data.regs.get .x5).toNat) =
        evalWords32 (tWs.take i) + m.toNat * evalWords32 (phaseBNWords.take i)) →
      (ks.data.dmem =⋆ wordsAt outPtr outCur ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) →
      ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32) (ops : List BioIoOp)
        (outMid : List (BitVec 32)),
        (∀ clks, clks.length = ((List.replicate rem [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32,
          0x0c3e#32, 0x0c42#32, 0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32,
          0x0c54#32, 0x0c58#32, 0x0c5c#32, 0x0c5e#32, 0x0c60#32, 0x0c62#32,
            0x0c64#32]).flatten).length →
          PhaseBExec core sh clks core' sh' ops
            (List.replicate rem [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
              0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32,
              0x0c5c#32, 0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten) ∧
        BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
        BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
        ks'.pc = Int64.ofNat 0x0c68 ∧
        ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
        ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
        ks'.data.regs.get .x11 = outPtr + BitVec.ofNat 32 (4 * 7) ∧
        outMid.length = 8 ∧
        (2 ^ 24 * evalWords32 (outMid.take 7) +
          2 ^ (32 * 7) * (2 ^ 24 * ((ks'.data.regs.get .x26).toNat / 2 ^ 24) +
            2 ^ 32 * (ks'.data.regs.get .x5).toNat) =
          evalWords32 tWs + m.toNat * n256) ∧
        (ks'.data.dmem =⋆ wordsAt outPtr outMid ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
        (sh'.fifos.get 0).entries = [] ∧
        (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _ _ _ h
    omega
  | succ r ih =>
    intro i core sh ks outCur _ hi1 hi hoL hrel hloc hro hpc h6 h8 h11 h12 hf0 hInv hmem
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hnAlI : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    have hoAlPrev : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * (i - 1))) = true :=
      isAligned_w32_of_mod (by wnf_omega)
    -- 1. Pure `0x0c30..0x0c3a`: `lw x15, 0(x12); mul x9, x8, x15; mulhu x15, x8, x15`
    let L1 := [.fetch 0x0c30#32 2, .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++
      aluBlockLeak 0x0c32 mul24BodyA
    have hev1 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0c3a ∧
          (st.ms.data.dmem = ks.data.dmem ∧
           st.ms.data.regs = evalAluBlock 0x0c32 mul24BodyA
             (ks.data.regs.set .x15 (phaseBRodataWords[4 + i]'(by
               simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
               omega)))) ∧
          st.leak = L1)
        ⟨{ data := ks.data, pc := Int64.ofNat 0x0c30 }, []⟩ := by
      refine pure_step_lw (sz := 2) (rd := .x15) (rs1 := .x12) (imm := 0)
        (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr outCur ⋆ R) (i := 4 + i)
        (by decide) hro (by decide) (by decide)
        (by
          rw [h12, h0i, BitVec.add_zero]
          exact rodata_n_addr' i)
        (by
          simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
          omega) (by decide) hnAlI
        (fperm% hmem) ?_
      refine aluBlockPure_sound (block := mul24BodyA) hro (by decide) ?_
      rw [show blockBytes mul24BodyA = 8 by decide]
      exact .done _ ⟨rfl, ⟨rfl, rfl⟩, by simp [L1]⟩
    rw [ms_eta hpc] at hev1
    obtain ⟨core1, sh1, ks1, hEx1, hrel1, hloc1, hro1, hpc1, ⟨hdm1, hrf1⟩, hfif1, _, _⟩ :=
      phaseB_pure_lift hrel hloc hro hev1
    dsimp only at hdm1 hrf1
    -- 2. `0x0c3a: add x13, x9, x16` (pop `tWs[i]` from FIFO 0)
    have hf0drop : tWs.drop i = tWs[i]'(by omega) :: tWs.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hpop := fun clk => phaseB_step_add_fifoPop (off := 0x0c3a) (sz := 4)
      (rd := .x13) (rs1 := .x9) (fid := 0) (v := tWs[i]'(by omega)) (rest := tWs.drop (i + 1))
      clk hrel1 hro1 (corePc_of_rel_ofNat (by decide) hrel1 hpc1)
      (by decide) (by decide) (by decide) (by decide) (by rw [hfif1, hf0, hf0drop])
    obtain ⟨_, hrel2, hro2, hf0_2, hfo_2⟩ := hpop 0#30
    have hEx2 := phaseB_single_any (fun clk => (hpop clk).1)
    -- 3. Pure `0x0c3e..0x0c68` (`mul24BodyB`, `mul24BodyC`, `sw`, `mul24BodyD`, `bne`)
    have hks2pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0c3a + 4)).zeroExtend 64) =
      Int64.ofNat 0x0c3e := by decide
    have hnEq := phaseBRodata_n_idx i (by omega)
    let n_i := phaseBNWords[i]'(by
      simp [phaseBNWords]
      omega)
    let rfPop := ks1.data.regs.set .x13 (ks1.data.regs.get .x9 + tWs[i]'(by omega))
    let rfB := evalAluBlock 0x0c3e mul24BodyB rfPop
    let rfC := evalAluBlock (0x0c3e + 14) mul24BodyC rfB
    let rfD := evalAluBlock (0x0c3e + 14 + 12 + 4) mul24BodyD rfC
    have hloEq : rfC.get .x13 = m * n_i + tWs[i]'(by omega) + ks.data.regs.get .x5 := by
      rf_norm [rfC, rfB, rfPop, mul24BodyC, mul24BodyB]
      rw [hrf1]
      rf_norm [mul24BodyA]
      rw [h8, hnEq]
    have hcEq : rfC.get .x5 = rvMulhu m n_i +
        (if (m * n_i + tWs[i]'(by omega)).ult (m * n_i) then 1#32 else 0#32) +
        (if (m * n_i + tWs[i]'(by omega) + ks.data.regs.get .x5).ult (ks.data.regs.get .x5)
          then 1#32 else 0#32) := by
      rf_norm [rfC, rfB, rfPop, mul24BodyC, mul24BodyB]
      rw [hrf1]
      rf_norm [mul24BodyA]
      rw [h8, hnEq]
      ac_rfl
    have hwEq : rfC.get .x26 = (((ks.data.regs.get .x26) >>> 24) ||| ((rfC.get .x13) <<< 8)) := by
      rf_norm [rfC, rfB, rfPop, mul24BodyC, mul24BodyB]
      rw [hrf1]
      rf_norm [mul24BodyA]
      rfl
    have hD6 : rfD.get .x6 = BitVec.ofNat 32 r := by
      rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
      rw [hrf1]
      rf_norm [mul24BodyA, h6]
      exact bv32_add_neg1_eq (by omega) (by omega)
    have hD11 : rfD.get .x11 = outPtr + BitVec.ofNat 32 (4 * i) := by
      rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
      rw [hrf1]
      rf_norm [mul24BodyA, h11]
      simpa only [Nat.sub_add_cancel hi1] using bv32_addr_step4' outPtr (i - 1)
    have hD12 : rfD.get .x12 = 0x0edc#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
      rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
      rw [hrf1]
      rf_norm [mul24BodyA, h12]
      exact bv32_addr_step4' 0x0edc#32 i
    have hInv' : 2 ^ 24 * evalWords32 ((outCur.set (i - 1) (rfC.get .x26)).take i) +
        2 ^ (32 * i) * (2 ^ 24 * ((rfD.get .x26).toNat / 2 ^ 24) + 2 ^ 32 * (rfD.get .x5).toNat) =
        evalWords32 (tWs.take (i + 1)) + m.toNat * evalWords32 (phaseBNWords.take (i + 1)) := by
      have hstep := mn_dense_step_exact m n_i (tWs[i]'(by omega)) (ks.data.regs.get .x5)
      dsimp only at hstep
      have hcomb := shift24_limb_combine_u (ks.data.regs.get .x26) (rfC.get .x13)
      have htake : (outCur.set (i - 1) (rfC.get .x26)).take (i - 1) = outCur.take (i - 1) := by
        apply List.ext_getElem (by simp)
        intro k hk _
        have hklt : k < i - 1 := by
          simp only [List.length_take, List.length_set] at hk
          omega
        simp only [List.getElem_take, List.getElem_set_ne (by omega : i - 1 ≠ k)]
      have hD26 : rfD.get .x26 = rfC.get .x13 := by
        rf_norm [rfD, mul24BodyD, BitVec.zero_add]
      have hD5 : rfD.get .x5 = rfC.get .x5 := by rf_norm [rfD, mul24BodyD]
      have hiEq : i = (i - 1) + 1 := by omega
      have hEvalO : evalWords32 ((outCur.set (i - 1) (rfC.get .x26)).take i) =
          evalWords32 (outCur.take (i - 1)) + 2 ^ (32 * (i - 1)) * (rfC.get .x26).toNat := by
        rw [show (outCur.set (i - 1) (rfC.get .x26)).take i =
          (outCur.set (i - 1) (rfC.get .x26)).take ((i - 1) + 1) by rw [← hiEq]]
        rw [evalWords32_take_succ _ (by
          simp [hoL]
          omega), htake,
          List.getElem_set_self (by
            simp [hoL]
            omega)]
      rw [hEvalO, evalWords32_take_succ tWs (by omega),
        evalWords32_take_succ phaseBNWords (by
          simp [phaseBNWords]
          omega),
        hwEq, hcomb, hD26, hD5, hloEq, hcEq]
      have hpow : 2 ^ (32 * i) = 2 ^ (32 * (i - 1)) * 2 ^ 32 := by
        conv =>
          lhs
          rw [hiEq]
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow]
      generalize 2 ^ (32 * (i - 1)) = P at hInv ⊢
      generalize (m * n_i + tWs[i]'(by omega) + ks.data.regs.get .x5).toNat = lo at hstep ⊢
      generalize (rvMulhu m n_i +
          (if (m * n_i + tWs[i]'(by omega)).ult (m * n_i) then 1#32 else 0#32) +
          (if (m * n_i + tWs[i]'(by omega) + ks.data.regs.get .x5).ult (ks.data.regs.get .x5)
            then 1#32 else 0#32)).toNat = cout at hstep ⊢
      have hsplit : lo = lo % 2 ^ 24 + 2 ^ 24 * (lo / 2 ^ 24) := by omega
      have h256 : 2 ^ 24 * 256 = 2 ^ 32 := by decide
      have hmul1 := congrArg (P * 2 ^ 32 * ·) hstep
      have hsplitP : P * 2 ^ 32 * lo =
          2 ^ 24 * (P * (256 * (lo % 2 ^ 24))) + P * 2 ^ 32 * (2 ^ 24 * (lo / 2 ^ 24)) := by
        conv =>
          lhs
          rw [hsplit]
        rw [Nat.mul_add]
        congr 1
        rw [← h256]
        ac_rfl
      have hcommA : 2 ^ 24 * (P * ((ks.data.regs.get .x26).toNat / 2 ^ 24)) =
          P * (2 ^ 24 * ((ks.data.regs.get .x26).toNat / 2 ^ 24)) := by ac_rfl
      have hcommB : P * (2 ^ 32 * (ks.data.regs.get .x5).toNat) =
          P * 2 ^ 32 * (ks.data.regs.get .x5).toNat := by ac_rfl
      have hcommC : P * 2 ^ 32 * (m.toNat * n_i.toNat) =
          m.toNat * (P * 2 ^ 32 * n_i.toNat) := by ac_rfl
      simp only [Nat.mul_add] at hInv hmul1 ⊢
      rw [hsplitP, hcommC] at hmul1
      rw [hcommB] at hInv
      rw [hcommA]
      dsimp only [n_i] at hmul1 ⊢
      omega
    cases r with
    | zero =>
      have hi7 : i = 7 := by omega
      let L3 := aluBlockLeak 0x0c3e mul24BodyB ++ aluBlockLeak 0x0c4c mul24BodyC ++
        [.fetch 0x0c58#32 4, .store (outPtr + BitVec.ofNat 32 (4 * (i - 1))) .W32] ++
        aluBlockLeak 0x0c5c mul24BodyD ++ [.fetch 0x0c64#32 4, .branch false]
      have hD1 : rfD.get .x1 = ks.data.regs.get .x1 := by
        rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA]
      have hD2 : rfD.get .x2 = ks.data.regs.get .x2 := by
        rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA]
      have hD26' : rfD.get .x26 = rfC.get .x13 := by
        rf_norm [rfD, mul24BodyD, BitVec.zero_add]
      have hD5' : rfD.get .x5 = rfC.get .x5 := by rf_norm [rfD, mul24BodyD]
      have hC11 : rfC.get .x11 = outPtr + BitVec.ofNat 32 (4 * (i - 1)) := by
        rf_norm [rfC, rfB, rfPop, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA, h11]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0c68 ∧
            (st.ms.data.regs.get .x1 = ks.data.regs.get .x1 ∧
             st.ms.data.regs.get .x2 = ks.data.regs.get .x2 ∧
             st.ms.data.regs.get .x11 = outPtr + BitVec.ofNat 32 (4 * i) ∧
             st.ms.data.regs.get .x26 = rfC.get .x13 ∧
             st.ms.data.regs.get .x5 = rfC.get .x5 ∧
             (st.ms.data.dmem =⋆ wordsAt outPtr (outCur.set (i - 1) (rfC.get .x26)) ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := { ks1.data with regs := rfPop }, pc := Int64.ofNat 0x0c3e }, []⟩ := by
        refine aluBlockPure_bindM (block := mul24BodyB) hro2 (by decide) (P := fun rf => rf = rfB)
          rfl fun rf1 hrf1B => ?_
        subst hrf1B
        rw [show blockBytes mul24BodyB = 14 by decide]
        refine aluBlockPure_bindM (block := mul24BodyC) hro2 (by decide) (P := fun rf => rf = rfC)
          rfl fun rf2 hrf2C => ?_
        subst hrf2C
        rw [show blockBytes mul24BodyC = 12 by decide]
        refine pure_step_sw (sz := 4) (rs2 := .x26) (rs1 := .x11) (imm := 0)
          (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i :=
            i - 1)
          (by decide) (by decide) (by decide) (by rw [hC11, h0i, BitVec.add_zero])
          (by omega) (by omega) hoAlPrev (by
            rw [hdm1]
            fperm hmem)
          fun dm3 hdm3 => ⟨⟨wordsAt outPtr (outCur.set (i - 1) (rfC.get .x26)) ⋆ R, fperm% hdm3⟩,
            ?_⟩
        have hro3 : RodataInv dm3 := ⟨wordsAt outPtr (outCur.set (i - 1) (rfC.get .x26)) ⋆ R,
          fperm% hdm3⟩
        refine aluBlockPure_bindM (block := mul24BodyD) hro3 (by decide) (P := fun rf => rf = rfD)
          rfl fun rf3 hrf3D => ?_
        subst hrf3D
        rw [show blockBytes mul24BodyD = 8 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-52)))
          (taken := false) (tgt := 0x0c30) (by decide) hro3 (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [hD6, show rfD.get .x0 = 0#32 from by rf_norm [rfD, mul24BodyD]]
            decide⟩)⟩
          (fun h => absurd h (by decide))
          (.done _ ⟨rfl, ⟨hD1, hD2, hD11, hD26', hD5', fperm% hdm3⟩,
            by
              dsimp only [L3]
              simp only [List.append_assoc, List.cons_append, List.nil_append]⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3,
        ⟨h3_1, h3_2, h3_11, h3_26, h3_5, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
      dsimp only at h3_1 h3_2 h3_11 h3_26 h3_5 hdm3
      have hExAll := phaseB_seq (phaseB_seq hEx1 hEx2) hEx3
      rw [show fetchPcsOfLeak L1 = [0x0c30#32, 0x0c32#32, 0x0c36#32] from rfl,
        show fetchPcsOfLeak L3 = [0x0c3e#32, 0x0c42#32, 0x0c44#32, 0x0c48#32, 0x0c4a#32,
          0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32, 0x0c5e#32, 0x0c60#32,
          0x0c62#32, 0x0c64#32] from rfl] at hExAll
      change ∀ clks, clks.length =
          (List.replicate 1 [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
            0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32,
            0x0c5c#32, 0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten.length →
        PhaseBExec core sh clks core3 sh3 _
          (List.replicate 1 [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
            0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32,
            0x0c5c#32, 0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten at hExAll
      rw [hi7] at hInv' h3_11
      rw [List.take_of_length_le (by omega : tWs.length ≤ 8),
        List.take_of_length_le (by decide : phaseBNWords.length ≤ 8), phaseBNWords_eval] at hInv'
      refine ⟨core3, sh3, ks3, _, outCur.set (i - 1) (rfC.get .x26), hExAll, hrel3, hloc3, hro3,
        hpc3, h3_1, h3_2, h3_11, by simp [hoL],
        by
          rw [h3_26, h3_5, ← hD26', ← hD5']
          simpa only [hi7] using hInv', hdm3,
        by rw [hfif3, hf0_2, hi7, List.drop_of_length_le (by omega)],
        fun f hf => by rw [hfif3, hfo_2 f hf, hfif1]⟩
    | succ r' =>
      have hne0 : (BitVec.ofNat 32 (r' + 1) != 0#32) = true := by
        rw [bne_iff_ne]
        intro h
        have hn := congrArg BitVec.toNat h
        simp at hn
        omega
      let L3 := aluBlockLeak 0x0c3e mul24BodyB ++ aluBlockLeak 0x0c4c mul24BodyC ++
        [.fetch 0x0c58#32 4, .store (outPtr + BitVec.ofNat 32 (4 * (i - 1))) .W32] ++
        aluBlockLeak 0x0c5c mul24BodyD ++ [.fetch 0x0c64#32 4, .branch true]
      have hD1 : rfD.get .x1 = ks.data.regs.get .x1 := by
        rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA]
      have hD2 : rfD.get .x2 = ks.data.regs.get .x2 := by
        rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA]
      have hD8 : rfD.get .x8 = m := by
        rf_norm [rfD, rfC, rfB, rfPop, mul24BodyD, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA, h8]
      have hD26' : rfD.get .x26 = rfC.get .x13 := by
        rf_norm [rfD, mul24BodyD, BitVec.zero_add]
      have hD5' : rfD.get .x5 = rfC.get .x5 := by rf_norm [rfD, mul24BodyD]
      have hC11 : rfC.get .x11 = outPtr + BitVec.ofNat 32 (4 * (i - 1)) := by
        rf_norm [rfC, rfB, rfPop, mul24BodyC, mul24BodyB]
        rw [hrf1]
        rf_norm [mul24BodyA, h11]
      have hev3 : Eventually byteStepCTPure
          (fun st => st.ms.pc = Int64.ofNat 0x0c30 ∧
            (st.ms.data.regs.get .x1 = ks.data.regs.get .x1 ∧
             st.ms.data.regs.get .x2 = ks.data.regs.get .x2 ∧
             st.ms.data.regs.get .x6 = BitVec.ofNat 32 (r' + 1) ∧
             st.ms.data.regs.get .x8 = m ∧
             st.ms.data.regs.get .x11 = outPtr + BitVec.ofNat 32 (4 * i) ∧
             st.ms.data.regs.get .x12 = 0x0edc#32 + BitVec.ofNat 32 (4 * (i + 1)) ∧
             st.ms.data.regs.get .x26 = rfC.get .x13 ∧
             st.ms.data.regs.get .x5 = rfC.get .x5 ∧
             (st.ms.data.dmem =⋆ wordsAt outPtr (outCur.set (i - 1) (rfC.get .x26)) ⋆
               wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
            st.leak = L3)
          ⟨{ data := { ks1.data with regs := rfPop }, pc := Int64.ofNat 0x0c3e }, []⟩ := by
        refine aluBlockPure_bindM (block := mul24BodyB) hro2 (by decide) (P := fun rf => rf = rfB)
          rfl fun rf1 hrf1B => ?_
        subst hrf1B
        rw [show blockBytes mul24BodyB = 14 by decide]
        refine aluBlockPure_bindM (block := mul24BodyC) hro2 (by decide) (P := fun rf => rf = rfC)
          rfl fun rf2 hrf2C => ?_
        subst hrf2C
        rw [show blockBytes mul24BodyC = 12 by decide]
        refine pure_step_sw (sz := 4) (rs2 := .x26) (rs1 := .x11) (imm := 0)
          (base := outPtr) (ws := outCur) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) (i :=
            i - 1)
          (by decide) (by decide) (by decide) (by rw [hC11, h0i, BitVec.add_zero])
          (by omega) (by omega) hoAlPrev (by
            rw [hdm1]
            fperm hmem)
          fun dm3 hdm3 => ⟨⟨wordsAt outPtr (outCur.set (i - 1) (rfC.get .x26)) ⋆ R, fperm% hdm3⟩,
            ?_⟩
        have hro3 : RodataInv dm3 := ⟨wordsAt outPtr (outCur.set (i - 1) (rfC.get .x26)) ⋆ R,
          fperm% hdm3⟩
        refine aluBlockPure_bindM (block := mul24BodyD) hro3 (by decide) (P := fun rf => rf = rfD)
          rfl fun rf3 hrf3D => ?_
        subst hrf3D
        rw [show blockBytes mul24BodyD = 8 by decide]
        refine pure_step_branch (sz := 4) (op := .BNE .x6 .x0 (.int64 (-52)))
          (taken := true) (tgt := 0x0c30) (by decide) hro3 (by decide) (by decide)
          ⟨.x6, .x0, Or.inr (Or.inl ⟨rfl, by
            rw [hD6, show rfD.get .x0 = 0#32 from by rf_norm [rfD, mul24BodyD]]
            exact hne0.symm⟩)⟩
          (fun _ => ⟨by decide, by decide, by decide⟩)
          (.done _ ⟨rfl, ⟨hD1, hD2, hD6, hD8, hD11, hD12, hD26', hD5', fperm% hdm3⟩,
            by
              dsimp only [L3]
              simp only [List.append_assoc, List.cons_append, List.nil_append]⟩)
      obtain ⟨core3, sh3, ks3, hEx3, hrel3, hloc3, hro3, hpc3,
        ⟨h3_1, h3_2, h3_6, h3_8, h3_11, h3_12, h3_26, h3_5, hdm3⟩, hfif3, _, _⟩ :=
        phaseB_pure_lift (rel_pc_cast hks2pc hrel2) hloc1 hro2 hev3
      dsimp only at h3_1 h3_2 h3_6 h3_8 h3_11 h3_12 h3_26 h3_5 hdm3
      obtain ⟨coreF, shF, ksF, opsF, outMid, hExF, hrelF, hlocF, hroF, hpcF, hF1, hF2, hF11,
        hoMidL, hInvF, hdmF, hf0F, hfoF⟩ :=
        ih (i + 1) core3 sh3 ks3 (outCur.set (i - 1) (rfC.get .x26)) (by omega) (by omega)
          (by omega) (by simp [hoL]) hrel3 hloc3 hro3 hpc3 h3_6 h3_8 h3_11 h3_12
          (by rw [hfif3, hf0_2]) (by
            rw [h3_26, h3_5, ← hD26', ← hD5']
            exact hInv') hdm3
      have hExAll := phaseB_seq (phaseB_seq (phaseB_seq hEx1 hEx2) hEx3) hExF
      rw [show fetchPcsOfLeak L1 = [0x0c30#32, 0x0c32#32, 0x0c36#32] from rfl,
        show fetchPcsOfLeak L3 = [0x0c3e#32, 0x0c42#32, 0x0c44#32, 0x0c48#32, 0x0c4a#32,
          0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32, 0x0c5e#32, 0x0c60#32,
          0x0c62#32, 0x0c64#32] from rfl] at hExAll
      rw [show [0x0c30#32, 0x0c32#32, 0x0c36#32] ++ [0x0c3a#32] ++
          [0x0c3e#32, 0x0c42#32, 0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32,
           0x0c54#32, 0x0c58#32, 0x0c5c#32, 0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32] ++
          (List.replicate (r' + 1) _).flatten =
          (List.replicate (r' + 1 + 1)
            [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32, 0x0c44#32,
             0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32,
             0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten from by
        rw [List.replicate_succ, List.flatten_cons]
        rfl] at hExAll
      refine ⟨coreF, shF, ksF, _, outMid, hExAll, hrelF, hlocF, hroF, hpcF,
        hF1.trans h3_1, hF2.trans h3_2, hF11, hoMidL, hInvF, hdmF, hf0F,
        fun f hf => by rw [hfoF f hf, hfif3, hfo_2 f hf, hfif1]⟩

private theorem mul288_cert_setup : checkPhaseBAluBlock 0x0bea
    [(4, ⟨.LUI .x14 (.int64 974860)⟩), (4, ⟨.ADDI .x14 .x14 (.int64 (-945))⟩),
     (2, ⟨.ADDI .x27 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)] = true := by decide
private theorem mul288_cert_jal1 : phaseBFetchDecodeFast 0x0bf6 =
    some (4, ⟨.JAL .x7 (.int64 (-278))⟩) := by decide
private theorem mul288_cert_jal1_p :
    checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0bf6) = true := by decide
private theorem mul288_cert_jal2 : phaseBFetchDecodeFast 0x0bfc =
    some (4, ⟨.JAL .x7 (.int64 (-284))⟩) := by decide
private theorem mul288_cert_jal2_p :
    checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0bfc) = true := by decide
private theorem mul288_cert_iA : checkPhaseBAluBlock 0x0c02 mul24InitA = true := by decide
private theorem mul288_cert_iLw : phaseBFetchDecodeFast 0x0c16 =
    some (4, ⟨.LW .x15 ⟨.x12, .int64 0⟩⟩) := by decide
private theorem mul288_cert_iLw_p :
    checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0c16) = true := by decide
private theorem mul288_cert_iB : checkPhaseBAluBlock 0x0c1a mul24InitB = true := by decide
private theorem mul288_cert_iC : checkPhaseBAluBlock 0x0c2c mul24InitC = true := by decide
private theorem mul288_cert_finA : checkPhaseBAluBlock 0x0c68 mul24FinA = true := by decide
private theorem mul288_cert_finSw : phaseBFetchDecodeFast 0x0c74 =
    some (4, ⟨.SW .x26 ⟨.x11, .int64 0⟩⟩) := by decide
private theorem mul288_cert_finSw_p :
    checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0c74) = true := by decide
private theorem mul288_cert_finJr : phaseBFetchDecodeFast 0x0c78 =
    some (2, ⟨.JALR .x0 .x1 (.int64 0)⟩) := by decide
private theorem mul288_cert_finJr_p :
    checkPureAndPrecondAtPc (BitVec.ofNat 32 0x0c78) = true := by decide

private theorem mul24_init_inv_core (c0 m24 n0 : BitVec 32)
    (hlo24Mod : (c0 + m24 * n0).toNat % 2 ^ 24 = 0) :
    2 ^ 24 * ((c0 + m24 * n0).toNat / 2 ^ 24) +
      2 ^ 32 * (rvMulhu m24 n0 + if (c0 + m24 * n0).ult (m24 * n0) then 1#32 else 0#32).toNat =
      c0.toNat + m24.toNat * n0.toNat := by
  have hsplit : 2 ^ 24 * ((c0 + m24 * n0).toNat / 2 ^ 24) = (c0 + m24 * n0).toNat := by
    have hdm := Nat.div_add_mod (c0 + m24 * n0).toNat (2 ^ 24)
    rw [hlo24Mod, Nat.add_zero] at hdm
    exact hdm
  rw [hsplit, BitVec.add_comm c0 (m24 * n0)]
  have hm0 := mn_dense_step_exact m24 n0 c0 0#32
  dsimp only at hm0
  have h0u : ∀ w : BitVec 32, w.ult 0#32 = false := fun w => by simp [BitVec.ult]
  simp only [BitVec.add_zero, h0u, Bool.false_eq_true, ↓reduceIte,
    show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at hm0
  exact hm0

private theorem mul24_init_inv (outWs : List (BitVec 32))
    (c0 c1 c2 c3 c4 c5 c6 c7 m24 : BitVec 32)
    (hlo24Mod : (c0 + m24 * (phaseBNWords[0]'(by decide))).toNat % 2 ^ 24 = 0) :
    let lo24_0 := c0 + m24 * (phaseBNWords[0]'(by decide))
    let c24_0 := rvMulhu m24 (phaseBNWords[0]'(by decide)) +
      (if lo24_0.ult (m24 * (phaseBNWords[0]'(by decide))) then 1#32 else 0#32)
    2 ^ 24 * evalWords32 (outWs.take 0) +
      2 ^ (32 * 0) * (2 ^ 24 * (lo24_0.toNat / 2 ^ 24) + 2 ^ 32 * c24_0.toNat) =
      evalWords32 ([c0, c1, c2, c3, c4, c5, c6, c7].take 1) +
      m24.toNat * evalWords32 (phaseBNWords.take 1) := by
  dsimp only
  have htakeC : evalWords32 ([c0, c1, c2, c3, c4, c5, c6, c7].take 1) = c0.toNat := by
    simp [evalWords32_cons, evalWords32_nil]
  have htakeN : evalWords32 (phaseBNWords.take 1) = (phaseBNWords[0]'(by decide)).toNat := by
    simp [phaseBNWords, evalWords32_cons, evalWords32_nil]
  rw [List.take_zero, evalWords32_nil, Nat.mul_zero, Nat.zero_add,
    show 2 ^ (32 * 0) = 1 from rfl, Nat.one_mul, htakeC, htakeN]
  exact mul24_init_inv_core c0 m24 (phaseBNWords[0]'(by decide)) hlo24Mod

private theorem mul_inv2_88_24pass
    {core5 : BioCoreState} {sh5 : BioSharedState} {ks5 : MachineState 32}
    {outPtr retPc c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 32}
    {outWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hoL : outWs.length = 8) (hoAl : outPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hcLt : evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] < n256)
    (hrel5 : BioKrakenRelScratch 0 phaseBTextImg 0#32 core5 sh5 ks5)
    (hloc5 : BioLocalSramDom ks5.data.dmem) (hro5 : RodataInv ks5.data.dmem)
    (hpc5 : ks5.pc = Int64.ofNat 0x0c00)
    (h5_1 : ks5.data.regs.get .x1 = retPc)
    (h5_11 : ks5.data.regs.get .x11 = outPtr)
    (h5_14 : ks5.data.regs.get .x14 = 0xee00bc4f#32)
    (hf0_5 : (sh5.fifos.get 0).entries = [c0, c1, c2, c3, c4, c5, c6, c7])
    (hmem5 : ks5.data.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    let pcs24 :=
      [0x0c00#32, 0x0c02#32, 0x0c06#32, 0x0c0a#32, 0x0c0e#32, 0x0c12#32, 0x0c16#32, 0x0c1a#32,
       0x0c1e#32, 0x0c22#32, 0x0c26#32, 0x0c2a#32, 0x0c2c#32, 0x0c2e#32] ++
      (List.replicate 7 [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
        0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32,
        0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten ++
      [0x0c68#32, 0x0c6c#32, 0x0c70#32, 0x0c74#32, 0x0c78#32]
    ∃ (core8 : BioCoreState) (sh8 : BioSharedState) (ks8 : MachineState 32)
      (ops : List BioIoOp) (outFin : List (BitVec 32)),
      (∀ clks, clks.length = pcs24.length → PhaseBExec core5 sh5 clks core8 sh8 ops pcs24) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core8 sh8 ks8 ∧
      BioLocalSramDom ks8.data.dmem ∧ RodataInv ks8.data.dmem ∧
      ks8.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
      ks8.data.regs.get .x1 = retPc ∧
      ks8.data.regs.get .x2 = ks5.data.regs.get .x2 ∧
      outFin.length = 8 ∧
      evalWords32 outFin = montRed24N (evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7]) ∧
      evalWords32 outFin < n256 ∧
      (ks8.data.dmem =⋆ wordsAt outPtr outFin ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
      (sh8.fifos.get 0).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → sh8.fifos.get f = sh5.fifos.get f) := by
  intro pcs24
  obtain ⟨core6a, sh6a, ks6a, hEx6a, hrel6a, hloc6a, hro6a, hpc6a, hdm6a, hrf6a, hf0_6a, hfo_6a⟩ :=
    phaseB_pop_ex (off := 0x0c00) (sz := 2) (rd := .x13) (rs1 := .x0) (fid := 0)
      (v := c0) (rest := [c1, c2, c3, c4, c5, c6, c7]) hrel5 hloc5 hro5 hpc5 (by decide)
      (by decide) (by decide) (by decide) (by decide) hf0_5
  let m24 := ((c0 * 0xee00bc4f#32) <<< 8) >>> 8
  have hm24Lt : m24.toNat < 2 ^ 24 := by
    dsimp only [m24]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have h1 : ((c0 * 0xee00bc4f#32).toNat * 2 ^ 8) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hm24Eq : m24.toNat = ((evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] % 2 ^ 24) *
      n256MontN0_32) % 2 ^ 24 := by
    have hmod24 : evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] % 2 ^ 24 = c0.toNat % 2 ^ 24 := by
      rw [evalWords32_8_nat]
      omega
    rw [hmod24]
    dsimp only [m24]
    rw [bv32_shl8_shr8 (c0 * 0xee00bc4f#32), BitVec.toNat_mul,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 24 ∣ 2 ^ 32)]
    change (c0.toNat * n256MontN0_32) % 2 ^ 24 = ((c0.toNat % 2 ^ 24) * n256MontN0_32) % 2 ^ 24
    rw [Nat.mul_mod (c0.toNat % 2 ^ 24), Nat.mod_mod, ← Nat.mul_mod]
  let L6b := aluBlockLeak 0x0c02 mul24InitA ++ [.fetch 0x0c16#32 4,
    .load (0x0ecc#32 + 16#32) .W32] ++
    aluBlockLeak 0x0c1a mul24InitB ++ aluBlockLeak 0x0c2c mul24InitC
  let lo24_0 := c0 + m24 * (phaseBNWords[0]'(by decide))
  let c24_0 := rvMulhu m24 (phaseBNWords[0]'(by decide)) +
    (if lo24_0.ult (m24 * (phaseBNWords[0]'(by decide))) then 1#32 else 0#32)
  have hev6b : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0c30 ∧
        (st.ms.data.dmem = ks6a.data.dmem ∧
         st.ms.data.regs.get .x1 = retPc ∧
         st.ms.data.regs.get .x2 = ks5.data.regs.get .x2 ∧
         st.ms.data.regs.get .x6 = 7#32 ∧
         st.ms.data.regs.get .x8 = m24 ∧
         st.ms.data.regs.get .x11 = outPtr ∧
         st.ms.data.regs.get .x12 = 0x0edc#32 + 4#32 ∧
         st.ms.data.regs.get .x26 = lo24_0 ∧
         st.ms.data.regs.get .x5 = c24_0) ∧
        st.leak = L6b)
      ⟨{ data := ks6a.data, pc := Int64.ofNat 0x0c02 }, []⟩ := by
    refine aluBlockPure_bindM (block := mul24InitA) hro6a mul288_cert_iA
      (P := fun rf => rf.get .x1 = retPc ∧ rf.get .x2 = ks5.data.regs.get .x2 ∧
        rf.get .x8 = m24 ∧ rf.get .x11 = outPtr ∧ rf.get .x12 = 0x0edc#32 ∧ rf.get .x13 = c0)
      ⟨(by
        dsimp only [mul24InitA]
        rw [hrf6a]
        rf_norm [h5_1]),
       by
         dsimp only [mul24InitA]
         rw [hrf6a]
         rf_norm,
       by
         dsimp only [mul24InitA, m24]
         rw [hrf6a]
         rf_norm [BitVec.zero_add, h5_14]
         rfl,
       by
         dsimp only [mul24InitA]
         rw [hrf6a]
         rf_norm [h5_11],
       by
         dsimp only [mul24InitA]
         rw [hrf6a]
         rf_norm
         decide,
       by
         dsimp only [mul24InitA]
         rw [hrf6a]
         rf_norm [BitVec.zero_add]⟩
      fun rfA ⟨hA1, hA2, hA8, hA11, hA12, hA13⟩ => ?_
    rw [show blockBytes mul24InitA = 20 by decide]
    refine pure_step_lw (sz := 4) (rd := .x15) (rs1 := .x12) (imm := 0)
      (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := wordsAt outPtr outWs ⋆ R) (i := 4)
      (by decide) (by exact hro6a) mul288_cert_iLw mul288_cert_iLw_p (by
        rw [hA12]
        decide)
      (by decide) (by decide) (by decide) (by
        rw [hdm6a]
        fperm hmem5) ?_
    refine aluBlockPure_bindM (block := mul24InitB) (by exact hro6a) mul288_cert_iB
      (P := fun rf => rf.get .x1 = retPc ∧ rf.get .x2 = ks5.data.regs.get .x2 ∧
        rf.get .x8 = m24 ∧ rf.get .x11 = outPtr ∧ rf.get .x12 = 0x0edc#32 ∧
        rf.get .x26 = lo24_0 ∧ rf.get .x5 = c24_0)
      ⟨by rf_norm [mul24InitB, hA1],
       by rf_norm [mul24InitB, hA2],
       by rf_norm [mul24InitB, hA8],
       by rf_norm [mul24InitB, hA11],
       by rf_norm [mul24InitB, hA12],
       by
         rf_norm [mul24InitB, lo24_0, hA8, hA13]
         rfl,
       by
         rf_norm [mul24InitB, c24_0, lo24_0, hA8, hA13]
         rfl⟩
      fun rfB ⟨hB1, hB2, hB8, hB11, hB12, hB26, hB5⟩ => ?_
    rw [show blockBytes mul24InitB = 18 by decide]
    refine aluBlockPure_sound (block := mul24InitC) (by exact hro6a) mul288_cert_iC ?_
    rw [show blockBytes mul24InitC = 4 by decide]
    refine .done _ ⟨rfl, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rf_norm [mul24InitC, hB1]
    · rf_norm [mul24InitC, hB2]
    · rf_norm [mul24InitC]
      decide
    · rf_norm [mul24InitC, hB8]
    · rf_norm [mul24InitC, hB11]
    · rf_norm [mul24InitC, hB12]
      decide
    · rf_norm [mul24InitC, hB26]
    · rf_norm [mul24InitC, hB5]
    · dsimp only [L6b]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [ms_eta hpc6a] at hev6b
  obtain ⟨core6b, sh6b, ks6b, hEx6b, hrel6b, hloc6b, hro6b, hpc6b,
    ⟨hdm6b, h6b_1, h6b_2, h6b_6, h6b_8, h6b_11, h6b_12, h6b_26, h6b_5⟩, hfif6b, _, _⟩ :=
    phaseB_pure_lift hrel6a hloc6a hro6a hev6b
  dsimp only at hdm6b h6b_1 h6b_2 h6b_6 h6b_8 h6b_11 h6b_12 h6b_26 h6b_5
  have hlo24Mod : lo24_0.toNat % 2 ^ 24 = 0 := by
    have hspec24 := (montRed24N_spec hcLt).1
    rw [← hm24Eq] at hspec24
    have hdiv24 : (evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] + m24.toNat * n256) % 2 ^ 24 =
      0 := by
      rw [← hspec24, Nat.mul_mod_right]
    have hc0mod : (c0.toNat + m24.toNat * (phaseBNWords[0]'(by decide)).toNat) % 2 ^ 24 = 0 := by
      have h1 : evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] % 2 ^ 24 = c0.toNat % 2 ^ 24 := by
        rw [evalWords32_8_nat]
        omega
      have h2 : n256 % 2 ^ 24 = (phaseBNWords[0]'(by decide)).toNat % 2 ^ 24 := by decide
      rw [Nat.add_mod, h1, Nat.mul_mod, h2, ← Nat.mul_mod, ← Nat.add_mod] at hdiv24
      exact hdiv24
    have hlo : lo24_0.toNat = (c0.toNat + m24.toNat * (phaseBNWords[0]'(by
      decide)).toNat) % 2 ^ 32 := by
      dsimp only [lo24_0]
      rw [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hlo, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 24 ∣ 2 ^ 32)]
    exact hc0mod
  have hInv24_0 := mul24_init_inv outWs c0 c1 c2 c3 c4 c5 c6 c7 m24 hlo24Mod
  dsimp only at hInv24_0
  obtain ⟨core7, sh7, ks7, ops7, outMid, hEx7, hrel7, hloc7, hro7, hpc7, h7_1, h7_2, h7_11,
    hoMidL, hInv7, hdm7, hf0_7, hfo_7⟩ :=
    mul_inv2_88_red24_loop (tWs := [c0, c1, c2, c3, c4, c5, c6, c7]) (R := R)
      rfl hoAl hm24Lt 7 1 core6b sh6b ks6b outWs (by decide) (by decide) rfl hoL
      hrel6b hloc6b hro6b hpc6b h6b_6 h6b_8
      (by
        rw [h6b_11]
        simp [BitVec.add_zero]) h6b_12
      (by
        rw [hfif6b, hf0_6a]
        rfl) (by
          rw [h6b_26, h6b_5]
          exact hInv24_0)
      (by
        rw [hdm6b, hdm6a]
        exact hmem5)
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hoAl7 : isAligned .W32 (outPtr + BitVec.ofNat 32 (4 * 7)) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  let w7 := ((ks7.data.regs.get .x26) >>> 24) ||| ((ks7.data.regs.get .x5) <<< 8)
  let L8 := aluBlockLeak 0x0c68 mul24FinA ++
    [.fetch 0x0c74#32 4, .store (outPtr + BitVec.ofNat 32 (4 * 7)) .W32,
     .fetch 0x0c78#32 2, .jalr retPc]
  have hev8 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        (st.ms.data.regs.get .x1 = retPc ∧ st.ms.data.regs.get .x2 = ks5.data.regs.get .x2 ∧
         (st.ms.data.dmem =⋆ wordsAt outPtr (outMid.set 7 w7) ⋆
           wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)) ∧
        st.leak = L8)
      ⟨{ data := ks7.data, pc := Int64.ofNat 0x0c68 }, []⟩ := by
    refine aluBlockPure_bindM (block := mul24FinA) hro7 mul288_cert_finA
      (P := fun rf => rf.get .x1 = retPc ∧ rf.get .x2 = ks5.data.regs.get .x2 ∧
        rf.get .x11 = outPtr + BitVec.ofNat 32 (4 * 7) ∧ rf.get .x26 = w7)
      ⟨by rf_norm [mul24FinA, h7_1, h6b_1],
       by rf_norm [mul24FinA, h7_2, h6b_2],
       by rf_norm [mul24FinA, h7_11],
       by
         rf_norm [mul24FinA, w7]
         rfl⟩
      fun rf8 ⟨hF1, hF2, hF11, hF26⟩ => ?_
    rw [show blockBytes mul24FinA = 12 by decide]
    refine pure_step_sw (sz := 4) (rs2 := .x26) (rs1 := .x11) (imm := 0)
      (base := outPtr) (ws := outMid) (R := wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R)
      (i := 7) (by decide) mul288_cert_finSw mul288_cert_finSw_p
      (by rw [hF11, h0i, BitVec.add_zero])
      (by omega) (by omega) hoAl7 (fperm% hdm7) fun dm8 hdm8 =>
      ⟨⟨wordsAt outPtr (outMid.set 7 _) ⋆ R, fperm% hdm8⟩, ?_⟩
    have hro8 : RodataInv dm8 := ⟨wordsAt outPtr (outMid.set 7 _) ⋆ R, fperm% hdm8⟩
    refine pure_step_jr (sz := 2) (rs1 := .x1) (by decide) (by exact hro8) mul288_cert_finJr
      mul288_cert_finJr_p hF1 hev (.done _ ⟨rfl, ⟨hF1, hF2, ?_⟩, ?_⟩)
    · rw [hF26] at hdm8
      fperm hdm8
    · dsimp only [L8]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [ms_eta hpc7] at hev8
  obtain ⟨core8, sh8, ks8, hEx8, hrel8, hloc8, hro8, hpc8, ⟨h8_1, h8_2, hdm8⟩, hfif8, _, _⟩ :=
    phaseB_pure_lift hrel7 hloc7 hro7 hev8
  dsimp only at h8_1 h8_2 hdm8
  have hExec24 := phaseB_seq (phaseB_seq hEx6a hEx6b) (phaseB_seq hEx7 hEx8)
  rw [show fetchPcsOfLeak L6b = [0x0c02#32, 0x0c06#32, 0x0c0a#32, 0x0c0e#32, 0x0c12#32,
      0x0c16#32, 0x0c1a#32, 0x0c1e#32, 0x0c22#32, 0x0c26#32, 0x0c2a#32, 0x0c2c#32,
      0x0c2e#32] from rfl,
    show fetchPcsOfLeak L8 = [0x0c68#32, 0x0c6c#32, 0x0c70#32, 0x0c74#32,
      0x0c78#32] from rfl] at hExec24
  have hpcs24 : ([0x0c00#32] ++ [0x0c02#32, 0x0c06#32, 0x0c0a#32, 0x0c0e#32, 0x0c12#32,
        0x0c16#32, 0x0c1a#32, 0x0c1e#32, 0x0c22#32, 0x0c26#32, 0x0c2a#32, 0x0c2c#32,
        0x0c2e#32]) ++
      ((List.replicate 7 [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
        0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32,
        0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten ++
        [0x0c68#32, 0x0c6c#32, 0x0c70#32, 0x0c74#32, 0x0c78#32]) = pcs24 := by
    dsimp only [pcs24]
    simp only [List.append_assoc]
    rfl
  rw [hpcs24] at hExec24
  have houtFinEq : evalWords32 (outMid.set 7 w7) =
      montRed24N (evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7]) ∧
      evalWords32 (outMid.set 7 w7) < n256 := by
    have hspec24 := montRed24N_spec hcLt
    have h1 := hspec24.1
    have h2 := hspec24.2.1
    rw [← hm24Eq] at h1
    have hpow224 : 2 ^ 224 * 2 ^ 32 = 2 ^ 256 := by rw [← Nat.pow_add]
    have hpow24 : 2 ^ 24 * 256 = 2 ^ 32 := by decide
    have hc5Lt : (ks7.data.regs.get .x5).toNat < 2 ^ 24 := by
      have hsumLt : evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] + m24.toNat * n256 <
          2 ^ 24 * 2 ^ 256 := by
        rw [← h1]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_trans h2 n256_lt_pow256) (by decide)
      have hle : 2 ^ 256 * (ks7.data.regs.get .x5).toNat ≤
          evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] + m24.toNat * n256 := by
        rw [← hInv7]
        refine Nat.le_trans ?_ (Nat.le_add_left _ _)
        rw [show 32 * 7 = 224 from rfl, Nat.mul_add, ← Nat.mul_assoc (2 ^ 224) (2 ^ 32), hpow224]
        exact Nat.le_add_left _ _
      have hlt : 2 ^ 256 * (ks7.data.regs.get .x5).toNat < 2 ^ 256 * 2 ^ 24 := by
        rw [Nat.mul_comm (2 ^ 256) (2 ^ 24)]
        exact Nat.lt_of_le_of_lt hle hsumLt
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hw7Nat : w7.toNat = (ks7.data.regs.get .x26).toNat / 2 ^ 24 +
        256 * (ks7.data.regs.get .x5).toNat := by
      have hc := shift24_limb_combine_u (ks7.data.regs.get .x26) (ks7.data.regs.get .x5)
      rw [Nat.mod_eq_of_lt hc5Lt] at hc
      exact hc
    have htake7 : (outMid.set 7 w7).take 7 = outMid.take 7 := by
      apply List.ext_getElem (by simp)
      intro k hk _
      have hk7 : k < 7 := by
        simp only [List.length_take, List.length_set] at hk
        omega
      simp only [List.getElem_take, List.getElem_set_ne (by omega : 7 ≠ k)]
    have hEv8 : evalWords32 (outMid.set 7 w7) = evalWords32
      (outMid.take 7) + 2 ^ 224 * w7.toNat := by
      have h := evalWords32_take_succ (outMid.set 7 w7) (j := 7) (by simp [hoMidL])
      rw [List.take_of_length_le (by simp [hoMidL]), htake7,
        List.getElem_set_self (by simp [hoMidL])] at h
      exact h
    have h24 : 2 ^ 24 * evalWords32 (outMid.set 7 w7) =
        2 ^ 24 * montRed24N (evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7]) := by
      rw [h1, ← hInv7, hEv8, hw7Nat, show 32 * 7 = 224 from rfl, Nat.mul_add]
      apply congrArg (2 ^ 24 * evalWords32 (outMid.take 7) + ·)
      rw [Nat.mul_left_comm (2 ^ 24) (2 ^ 224)]
      apply congrArg (2 ^ 224 * ·)
      rw [Nat.mul_add, ← Nat.mul_assoc (2 ^ 24) 256, hpow24]
    have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 24) h24
    exact ⟨heq, heq.symm ▸ h2⟩
  exact ⟨core8, sh8, ks8, _, outMid.set 7 w7, hExec24, hrel8, hloc8, hro8, hpc8, h8_1, h8_2,
    by simp [hoMidL], houtFinEq.1, houtFinEq.2, hdm8, by rw [hfif8, hf0_7],
    fun f hf => by rw [hfif8, hfo_7 f hf, hfif6b, hfo_6a f hf]⟩

set_option maxRecDepth 4000 in
/-- Exact CT machine-code spec for `mul_inv2_88_n` (`0x0bdc..0x0c7a`):
given `inWs` with `evalWords32 inWs < n256` and empty FIFO 0, writes `outWs'` to `outPtr`
satisfying `evalWords32 outWs' = montRed24N (montRed32N (montRed32N (evalWords32 inWs))) < n256`,
leaves FIFO 0 empty and FIFOs 1..3 untouched, with secret-independent PC trace `mulInv288Pcs`. -/
theorem mul_inv2_88_n_spec {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {inPtr outPtr retPc : BitVec 32} {inWs outWs : List (BitVec 32)} {R : Mem 32 → Prop}
    (hinL : inWs.length = 8) (hoL : outWs.length = 8)
    (hinAl : inPtr.toNat % 4 = 0) (hoAl : outPtr.toNat % 4 = 0) (hev : retPc.toNat % 2 = 0)
    (hinLt : evalWords32 inWs < n256)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat 0x0bdc)
    (h1 : ks.data.regs.get .x1 = retPc)
    (h10 : ks.data.regs.get .x10 = inPtr) (h11 : ks.data.regs.get .x11 = outPtr)
    (hf0 : (sh.fifos.get 0).entries = [])
    (hmem : ks.data.dmem =⋆ wordsAt inPtr inWs ⋆ wordsAt outPtr outWs ⋆
      wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp) (outFin : List (BitVec 32)),
      (∀ clks, clks.length = mulInv288Pcs.length →
        PhaseBExec core sh clks core' sh' ops mulInv288Pcs) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
      ks'.data.regs.get .x1 = retPc ∧
      ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
      outFin.length = 8 ∧
      evalWords32 outFin = montRed24N (montRed32N (montRed32N (evalWords32 inWs))) ∧
      evalWords32 outFin < n256 ∧
      (ks'.data.dmem =⋆ wordsAt inPtr inWs ⋆ wordsAt outPtr outFin ⋆
        wordsAt 0x0ecc#32 phaseBRodataWords ⋆ R) ∧
      (sh'.fifos.get 0).entries = [] ∧
      (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  -- 1. `0x0bdc: li x6, 8` + load 8w to FIFO 0
  have hev0 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0bde ∧
        (st.ms.data.dmem = ks.data.dmem ∧
         st.ms.data.regs = evalAluBlock 0x0bdc [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)] ks.data.regs) ∧
        st.leak = [.fetch 0x0bdc#32 2])
      ⟨{ data := ks.data, pc := Int64.ofNat 0x0bdc }, []⟩ := by
    refine aluBlockPure_sound (block := [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)]) hro (by decide) ?_
    rw [show blockBytes [(2, ⟨.ADDI .x6 .x0 (.int64 8)⟩)] = 2 by decide]
    exact .done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
  rw [ms_eta hpc] at hev0
  obtain ⟨core0, sh0, ks0, hEx0, hrel0, hloc0, hro0, hpc0, ⟨hdm0, hrf0⟩, hfif0, _, _⟩ :=
    phaseB_pure_lift hrel hloc hro hev0
  dsimp only at hdm0 hrf0
  obtain ⟨core1, sh1, ks1, ops1, hEx1, hrel1, hloc1, hro1, hpc1, hdm1, h1_1, h1_2, h1_11, hf0_1,
    hfo_1⟩ :=
    mul_inv2_88_load_loop (R := wordsAt outPtr outWs ⋆ R) hinL hinAl 8 0 core0 sh0 ks0 []
      (by decide) rfl rfl hrel0 hloc0 hro0 hpc0
      (by
        rw [hrf0]
        rf_norm
        decide)
      (by
        rw [hrf0]
        rf_norm [h10]
        simp [BitVec.add_zero])
      (by rw [hfif0, hf0]) (by
        rw [hdm0]
        fperm hmem)
  -- 2. `0x0bea..0x0bfa`: setup `x14 = 0xee00bc4f, x27 = 0, x10 = 0, jal x7, .Lmn_red_1step`
  let setupBlk : List (Nat × Instr) := [
    (4, ⟨.LUI .x14 (.int64 974860)⟩),
    (4, ⟨.ADDI .x14 .x14 (.int64 (-945))⟩),
    (2, ⟨.ADDI .x27 .x0 (.int64 0)⟩),
    (2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)
  ]
  have hev2 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0ae0 ∧
        (st.ms.data.dmem = ks1.data.dmem ∧
         st.ms.data.regs = (evalAluBlock 0x0bea setupBlk ks1.data.regs).set .x7 0x0bfa#32) ∧
        st.leak = aluBlockLeak 0x0bea setupBlk ++ [.fetch 0x0bf6#32 4, .jump])
      ⟨{ data := ks1.data, pc := Int64.ofNat 0x0bea }, []⟩ := by
    refine aluBlockPure_bindM (block := setupBlk) hro1 mul288_cert_setup
      (P := fun rf => rf = evalAluBlock 0x0bea setupBlk ks1.data.regs) rfl fun rf2 hrf2 => ?_
    rw [show blockBytes setupBlk = 12 by decide]
    refine pure_step_jal (sz := 4) (tgt := 0x0ae0) (rd := .x7) (imm := -278)
      (by decide) (by exact hro1) mul288_cert_jal1 mul288_cert_jal1_p
      (by decide) (by decide) (by decide)
      (.done _ ⟨rfl, ⟨rfl, congrArg (fun rf => rf.set .x7 0x0bfa#32) hrf2⟩, rfl⟩)
  rw [ms_eta hpc1] at hev2
  obtain ⟨core2, sh2, ks2, hEx2, hrel2, hloc2, hro2, hpc2, ⟨hdm2, hrf2⟩, hfif2, _, _⟩ :=
    phaseB_pure_lift hrel1 hloc1 hro1 hev2
  dsimp only at hdm2 hrf2
  -- First call to `.Lmn_red_1step`
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hinEq⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, inWs = [a0, a1, a2, a3, a4, a5, a6, a7] :=
    ⟨inWs[0]'(by omega), inWs[1]'(by omega), inWs[2]'(by omega), inWs[3]'(by omega),
     inWs[4]'(by omega), inWs[5]'(by omega), inWs[6]'(by omega), inWs[7]'(by omega), by
      apply List.ext_getElem (by simp [hinL])
      intro j hj _
      match j, (by omega : j < 8) with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl⟩
  subst hinEq
  ·
    obtain ⟨core3, sh3, ks3, ops3, b0, b1, b2, b3, b4, b5, b6, b7, b8,
      hEx3, hrel3, hloc3, hro3, hpc3, hdm3, h3_1, h3_2, h3_11, h3_14, _, h3_27, hMont1, hf0_3,
        hfo_3⟩ :=
      mn_red_1step_spec (t0 := a0) (t1 := a1) (t2 := a2) (t3 := a3) (t4 := a4) (t5 := a5)
        (t6 := a6) (t7 := a7) (t8 := 0#32) (t9 := 0#32) (retPc := 0x0bfa#32)
        hrel2 hloc2 hro2 hpc2 (by decide) (by rw [hfif2, hf0_1])
        (by
          rw [hrf2]
          rf_norm)
        (by
          rw [hrf2]
          rf_norm [setupBlk]
          decide)
        (by
          rw [hrf2]
          rf_norm [setupBlk]
          decide)
        (by
          rw [hrf2]
          rf_norm [setupBlk]
          decide)
        (by decide)
    have hT1lt : montRed32N (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7]) < n256 :=
      montRed32N_lt_n256 hinLt
    have hb8zero : b8 = 0#32 := by
      simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hMont1
      have hnLt : n256 < 2 ^ 256 := n256_lt_pow256
      have hb8N : b8.toNat = 0 := by omega
      exact BitVec.eq_of_toNat_eq hb8N
    -- 3. `0x0bfa..0x0c00`: `li x10, 0; jal x7, .Lmn_red_1step`
    have hpc3Nat : ks3.pc = Int64.ofNat 0x0bfa :=
      hpc3.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    have hev4 : Eventually byteStepCTPure
        (fun st => st.ms.pc = Int64.ofNat 0x0ae0 ∧
          (st.ms.data.dmem = ks3.data.dmem ∧
           st.ms.data.regs = (evalAluBlock 0x0bfa [(2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)]
             ks3.data.regs).set .x7 0x0c00#32) ∧
          st.leak = [.fetch 0x0bfa#32 2, .fetch 0x0bfc#32 4, .jump])
        ⟨{ data := ks3.data, pc := Int64.ofNat 0x0bfa }, []⟩ := by
      refine aluBlockPure_bindM (block := [(2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)]) hro3 (by decide)
        (P := fun rf => rf = evalAluBlock 0x0bfa [(2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)] ks3.data.regs)
        rfl fun rf4 hrf4 => ?_
      rw [show blockBytes [(2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)] = 2 by decide]
      refine pure_step_jal (sz := 4) (tgt := 0x0ae0) (rd := .x7) (imm := -284)
        (by decide) (by exact hro3) mul288_cert_jal2 mul288_cert_jal2_p
        (by decide) (by decide) (by decide)
        (.done _ ⟨rfl, ⟨rfl, congrArg (fun rf => rf.set .x7 0x0c00#32) hrf4⟩, rfl⟩)
    rw [ms_eta hpc3Nat] at hev4
    obtain ⟨core4, sh4, ks4, hEx4, hrel4, hloc4, hro4, hpc4, ⟨hdm4, hrf4⟩, hfif4, _, _⟩ :=
      phaseB_pure_lift hrel3 hloc3 hro3 hev4
    dsimp only at hdm4 hrf4
    -- Second call to `.Lmn_red_1step`
    obtain ⟨core5, sh5, ks5, ops5, c0, c1, c2, c3, c4, c5, c6, c7, c8,
      hEx5, hrel5, hloc5, hro5, hpc5, hdm5, h5_1, h5_2, h5_11, h5_14, _, h5_27, hMont2, hf0_5,
        hfo_5⟩ :=
      mn_red_1step_spec (t0 := b0) (t1 := b1) (t2 := b2) (t3 := b3) (t4 := b4) (t5 := b5)
        (t6 := b6) (t7 := b7) (t8 := 0#32) (t9 := 0#32) (retPc := 0x0c00#32)
        hrel4 hloc4 hro4 hpc4 (by decide) (by rw [hfif4, hf0_3])
        (by
          rw [hrf4]
          rf_norm) (by
            rw [hrf4]
            rf_norm [h3_14])
        (by
          rw [hrf4]
          rf_norm [h3_27, hb8zero])
        (by
          rw [hrf4]
          rf_norm
          decide) (by decide)
    have hT2Eq : evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] =
        montRed32N (montRed32N (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])) ∧
        evalWords32 [c0, c1, c2, c3, c4, c5, c6, c7] < n256 := by
      simp only [hb8zero, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.mul_zero,
        Nat.add_zero] at hMont1 hMont2
      rw [hMont1] at hMont2
      have hlt2 : montRed32N (montRed32N (evalWords32 [a0, a1, a2, a3, a4, a5, a6, a7])) < n256 :=
        montRed32N_lt_n256 (montRed32N_lt_n256 hinLt)
      have hnLt : n256 < 2 ^ 256 := n256_lt_pow256
      have hc80 : c8.toNat = 0 := by omega
      rw [hc80, Nat.mul_zero, Nat.add_zero] at hMont2
      exact ⟨hMont2, hMont2.symm ▸ hlt2⟩
    -- 4–5. 24-bit Montgomery pass & epilogue (`0x0c00..0x0c7a`) via `mul_inv2_88_24pass`
    have hpc5Nat : ks5.pc = Int64.ofNat 0x0c00 :=
      hpc5.trans (int64_ofBitVec_zeroExtend_ofNat (by decide))
    have h5_1' : ks5.data.regs.get .x1 = retPc := by
      rw [h5_1, hrf4]
      rf_norm [h3_1, hrf2]
      rf_norm [setupBlk]
      rw [h1_1, hrf0]
      rf_norm [h1]
    have h5_2' : ks5.data.regs.get .x2 = ks.data.regs.get .x2 := by
      rw [h5_2, hrf4]
      rf_norm [h3_2, hrf2]
      rf_norm [setupBlk]
      rw [h1_2, hrf0]
      rf_norm
    have h5_11' : ks5.data.regs.get .x11 = outPtr := by
      rw [h5_11, hrf4]
      rf_norm [h3_11, hrf2]
      rf_norm [setupBlk]
      rw [h1_11, hrf0]
      rf_norm [h11]
    have hmem5 : ks5.data.dmem =⋆ wordsAt outPtr outWs ⋆ wordsAt 0x0ecc#32 phaseBRodataWords ⋆
        (wordsAt inPtr [a0, a1, a2, a3, a4, a5, a6, a7] ⋆ R) := by
      rw [hdm5, hdm4, hdm3, hdm2, hdm1, hdm0]
      fperm hmem
    obtain ⟨core8, sh8, ks8, ops24, outFin, hEx24, hrel8, hloc8, hro8, hpc8, h8_1, h8_2,
      hoFinL, houtEq, houtLt, hdm8, hf0_8, hfo_8⟩ :=
      mul_inv2_88_24pass hoL hoAl hev hT2Eq.2 hrel5 hloc5 hro5 hpc5Nat h5_1' h5_11' h5_14 hf0_5
        hmem5
    have hExecA := phaseB_seq (phaseB_seq hEx0 hEx1) (phaseB_seq hEx2 hEx3)
    have hExecAll := phaseB_seq (phaseB_seq hExecA (phaseB_seq hEx4 hEx5)) hEx24
    rw [show fetchPcsOfLeak [.fetch 0x0bdc#32 2] = [0x0bdc#32] from rfl,
      show fetchPcsOfLeak (aluBlockLeak 0x0bea setupBlk ++ [.fetch 0x0bf6#32 4, .jump]) =
        [0x0bea#32, 0x0bee#32, 0x0bf2#32, 0x0bf4#32, 0x0bf6#32] from rfl,
      show fetchPcsOfLeak [.fetch 0x0bfa#32 2, .fetch 0x0bfc#32 4, .jump] =
        [0x0bfa#32, 0x0bfc#32] from rfl] at hExecAll
    have hpcs : ((([0x0bdc#32] ++
          (List.replicate 8 [0x0bde#32, 0x0be0#32, 0x0be2#32, 0x0be4#32, 0x0be6#32]).flatten) ++
        ([0x0bea#32, 0x0bee#32, 0x0bf2#32, 0x0bf4#32, 0x0bf6#32] ++ mnRed1StepPcs)) ++
        ([0x0bfa#32, 0x0bfc#32] ++ mnRed1StepPcs)) ++
        ([0x0c00#32, 0x0c02#32, 0x0c06#32, 0x0c0a#32, 0x0c0e#32, 0x0c12#32, 0x0c16#32, 0x0c1a#32,
          0x0c1e#32, 0x0c22#32, 0x0c26#32, 0x0c2a#32, 0x0c2c#32, 0x0c2e#32] ++
          (List.replicate 7 [0x0c30#32, 0x0c32#32, 0x0c36#32, 0x0c3a#32, 0x0c3e#32, 0x0c42#32,
            0x0c44#32, 0x0c48#32, 0x0c4a#32, 0x0c4c#32, 0x0c50#32, 0x0c54#32, 0x0c58#32, 0x0c5c#32,
            0x0c5e#32, 0x0c60#32, 0x0c62#32, 0x0c64#32]).flatten ++
          [0x0c68#32, 0x0c6c#32, 0x0c70#32, 0x0c74#32, 0x0c78#32]) = mulInv288Pcs := by
      dsimp only [mulInv288Pcs]
      simp only [List.append_assoc]
    rw [hpcs] at hExecAll
    rw [hT2Eq.1] at houtEq
    refine ⟨core8, sh8, ks8, _, outFin, hExecAll, hrel8, hloc8, hro8, hpc8, h8_1, h8_2.trans h5_2',
      hoFinL, houtEq, houtLt, fperm% hdm8, hf0_8,
      fun f hf => by rw [hfo_8 f hf, hfo_5 f hf, hfif4, hfo_3 f hf, hfif2, hfo_1 f hf, hfif0]⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
