/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsVFinLoops
import Kraken.RISCV.Regs

/-!
# Core 0 Command 12 `.L_cmd_v_finalize` (`MlKem3Prod.Core0CmdsVFin`)

Zero-Kraken-TCB `Core0HostExec` verification for CMD 12 `.L_cmd_v_finalize` (`0x8d8..0x974`) across
all 3 modes (`mode = 0` enc, `mode = 1` fo, `mode = 2` dec_m), returning to `.L_cmd_loop` (`0x020`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- **CMD 12 `.L_cmd_v_finalize` (`0x8d8..0x974`) Full `Core0HostExec` Theorem:**
- `mode = 0` (`enc`): pops `0` + 32 CBD2 words + 8 message words, runs `CBD2(add)` +
  `Decompress_1` add + `.L_comp_pack(4, false)` (pushes 32 `ct_v` words), returns to `0x020`.
- `mode = 1` (`fo`): pops `1` + 32 CBD2 words + 8 message words + 32 expected `ct_v` words,
  runs `CBD2(add)` + `Decompress_1` add + `.L_comp_pack(4, true)` (pushes `diff`), returns to
  `0x020`.
- `mode = 2` (`dec_m`): pops `2` + 32 `ct_v` words, runs `Decompress_4(sub)` + `Compress_1`
  (pushes 8 decoded message words), waits on `FIFO0`-empty, returns to `0x020`. -/
theorem c0_cmd_v_finalize_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf inWs msgWs expWs : List (BitVec 32)} {mode : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x8d8#32) (hmode : mode = 0 ∨ mode = 1 ∨ mode = 2)
    (hinL : inWs.length = 32) (hmsgL : mode ≠ 2 → msgWs.length = 8)
    (hexpL : mode = 1 → expWs.length = 32)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries =
      BitVec.ofNat 32 mode ::
        if mode = 2 then inWs
        else inWs ++ msgWs ++ if mode = 1 then expWs else [])
    (hready : (0x01000000#32 &&&
      ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents) ≠ 0#32) :
    let evEmpty := ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents
    let pOut :=
      if mode = 2 then (decompDLoop 4 true 256 0 polyA 0#32 0 inWs).1
      else decomp1ApplyWords 0 msgWs (cbd2ApplyWords true polyA inWs)
    let ops :=
      [.fifoPop ⟨0, by decide⟩ (BitVec.ofNat 32 mode)] ++
      if mode = 2 then
        inWs.map (BioIoOp.fifoPop ⟨0, by decide⟩) ++
        (comp1ExtractWords pOut).map (BioIoOp.fifoPush ⟨0, by decide⟩) ++
        [.evWait 0x01000000#32 evEmpty]
      else
        let res := compPackLoop 4 (mode == 1) pOut 256 0 0#32 0 0#32 expWs
        inWs.map (BioIoOp.fifoPop ⟨0, by decide⟩) ++
        msgWs.map (BioIoOp.fifoPop ⟨0, by decide⟩) ++
        res.1 ++ (if !(mode == 1) then [] else [.fifoPush ⟨0, by decide⟩ res.2]) ++
        [.evWait 0x01000000#32 evEmpty]
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState) (stF : List (BitVec 32)),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (c0CmdVFinalizePcs mode) ∧
      Core0SramState c₁ sh₁ stF pOut vecBuf ∧
      (∀ i < 2, stF.getD i 0#32 = st.getD i 0#32) ∧
      Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = [] ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1
  have hpL := hs₀.2.2.2.2.1
  have hvL := hs₀.2.2.2.2.2.1
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x8d8 4
    (.ADDI .x10 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c₀ .x10 (BitVec.ofNat 32 mode) with pc := 0x8dc#32 }
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop0 : ∀ clk, CoreIoExec 0 c₀ sh₀ [clk] cP shP
      [.fifoPop ⟨0, by decide⟩ (BitVec.ofNat 32 mode)] [0x8d8#32] :=
    fun clk => by
      have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x10) (isAdd := false) clk
        hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
      rw [hpc, hsz0,
        show ((0x8d8#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x8dc#32 by decide] at h
      exact h
  have hsP : Core0SramState cP shP st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  have hregP : Core0RegInv cP.regs := hreg₀
  let st1 := st.set 2 (BitVec.ofNat 32 mode)
  let dispPc : BitVec 32 := if mode = 2 then 0x93c#32 else 0x8e4#32
  obtain ⟨cD, shD, stD, pD, vbD, rfD, hDisp, hsD, hpcD, hregD, _, _,
      ⟨hstD, hpD, hvbD, hDpres⟩, hfD, heD, hfeD⟩ :=
    c0_lift_subr_pcs (lo := 0x8dc) (hi := 0x8e4) (pc₀ := 0x8dc) (ra := dispPc)
      (L := [.fetch 0x8dc#32 2, .store (c0StackBase + 8#32) .W32, .fetch 0x8de#32 2,
             .fetch 0x8e0#32 4, .branch (decide (mode = 2))])
      (fun rf st' p' vb' => st' = st1 ∧ p' = polyA ∧ vb' = vecBuf ∧
        ∀ r : Reg, r ≠ .x11 → rf.get r = cP.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x8dc#32, 0x8de#32, 0x8e0#32].all c0PcPure) = true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hsP rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          exact hregP.1
        have hx10' : dr.get .x10 = BitVec.ofNat 32 mode := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          rfl
        bct_step ⟨.SW .x10 ⟨.x2, .int64 8⟩⟩
        rw [hx2', hx10', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
        refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 2)
          (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
        bct_step ⟨.ADDI .x11 .x0 (.int64 2)⟩
        bct_step ⟨.BEQ .x10 .x11 (.int64 92)⟩
        rw [hx10']
        rcases hmode with rfl | rfl | rfl
        · simp only [show (BitVec.ofNat 32 0 == 0#32 + 2#32) = false by decide,
            Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
              simp only [dispPc]
              exact (int64_ofNat_eq_zeroExtend 0x8e4 (by decide)).symm,
            ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, by dsimp only [st1]; ecancel,
              rfl, rfl, rfl, fun r hr => by
                dsimp only
                rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩
        · simp only [show (BitVec.ofNat 32 1 == 0#32 + 2#32) = false by decide,
            Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
              simp only [dispPc]
              exact (int64_ofNat_eq_zeroExtend 0x8e4 (by decide)).symm,
            ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, by dsimp only [st1]; ecancel,
              rfl, rfl, rfl, fun r hr => by
                dsimp only
                rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩
        · simp only [show (BitVec.ofNat 32 2 == 0#32 + 2#32) = true by decide, ↓reduceIte]
          bct_jmp 0x8e0 0x8e4 92 0x93c
          refine .done _ ⟨by
              simp only [dispPc]
              exact (int64_ofNat_eq_zeroExtend 0x93c (by decide)).symm,
            ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, by dsimp only [st1]; ecancel,
              rfl, rfl, rfl, fun r hr => by
                dsimp only
                rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩)
  rw [hstD, hpD, hvbD] at hsD
  have hDrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [11] → cD.regs.get r = cP.regs.get r :=
    fun r hr hnm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      rw [hregD r hr, hDpres r (reg_ne_of_toNat_ne hnm), cP.toScratchRegFile_get_lt16 hr]
  have hregD' := core0RegInv_of_pres hregP hDrc
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfD0 : (shD.fifos.get ⟨0, by decide⟩).entries =
      if mode = 2 then inWs else inWs ++ msgWs ++ if mode = 1 then expWs else [] := by
    rw [hfD]
    dsimp only [shP]
    rw [Vec4.get_set_same]
    cases hf : sh₀.fifos.get ⟨0, by decide⟩ with
    | mk es lr =>
      simp only [hf] at hf0
      simp [BioFifo.pop, hf0]
  have hPreD := (Core0HostExec.of_single hPop0).trans (Core0HostExec.of_coreIoExec hDisp)
  by_cases hm2 : mode = 2
  · subst hm2
    simp only [↓reduceIte] at hfD0 ⊢
    obtain ⟨c1, sh1, st1', p1, vb1, rf1, hSet2, hs1, hpc1, hreg1, _, _,
        ⟨hst1', hp1, hvb1, h1x1, h1x10, h1x15, h1pres⟩, hf1, he1, hfe1⟩ :=
      c0_lift_subr_pcs (lo := 0x93c) (hi := 0x944) (pc₀ := 0x93c) (ra := 0x0f8#32)
        (L := [.fetch 0x93c#32 2, .fetch 0x93e#32 2, .fetch 0x940#32 4, .jump])
        (fun rf st' p' vb' => st' = st1 ∧ p' = polyA ∧ vb' = vecBuf ∧
          rf.get .x1 = 0x944#32 ∧ rf.get .x10 = BitVec.ofNat 32 4 ∧ rf.get .x15 = 1#32 ∧
          ∀ r : Reg, r.toNat ∉ [1, 10, 15] → rf.get r = cD.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x93c#32, 0x93e#32, 0x940#32].all c0PcPure) = true) pc
          (by simpa [fetchPcsOfLeak] using hpc'))
        hsD (by simpa [dispPc] using hpcD)
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          bct_step ⟨.ADDI .x10 .x0 (.int64 4)⟩
          bct_step ⟨.ADDI .x15 .x0 (.int64 1)⟩
          bct_step ⟨.JAL .x1 (.int64 (-2120))⟩
          bct_jmp 0x940 0x944 (-2120) 0x0f8
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x0f8 (by decide)).symm,
            ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
    rw [hst1', hp1, hvb1] at hs1
    have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 10, 15] → c1.regs.get r = cD.regs.get r :=
      fun r hr hnm => by rw [hreg1 r hr, h1pres r hnm, cD.toScratchRegFile_get_lt16 hr]
    have hreg1' := core0RegInv_of_pres hregD' h1rc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c2, sh2, hDec, hs2, hreg2, hpc2, hf20, hf2Oth, he2, hfe2⟩ :=
      c0_decomp_d_exec (bits := 4) (mode := true) (rest := []) hs1 hreg1' hpc1
        ((hreg1 .x1 (by decide)).trans h1x1) (by decide) (Or.inl rfl)
        ((hreg1 .x10 (by decide)).trans h1x10) ((hreg1 .x15 (by decide)).trans h1x15)
        hinL (by rw [hf1, hfD0, List.append_nil])
    let pDec := (decompDLoop 4 true 256 0 polyA 0#32 0 inWs).1
    let stDec := (st1.set 4 1#32).set 3 ((1#32 <<< 4) >>> 1)
    have hstDecL : stDec.length = 16 := by simp [stDec, st1, hstL]
    have hpDecL : pDec.length = 128 := hs2.2.2.2.2.1
    obtain ⟨c3, sh3, st3, p3, vb3, rf3, hC1Pre, hs3, hpc3, hreg3, _, _,
        ⟨hst3, hp3, hvb3, h3x11, h3x13, h3x14, h3pres⟩, hf3, he3, hfe3⟩ :=
      c0_lift_subr_pcs (lo := 0x944) (hi := 0x94c) (pc₀ := 0x944) (ra := 0x94c#32)
        (L := [.fetch 0x944#32 2, .fetch 0x946#32 2, .fetch 0x948#32 4])
        (fun rf st' p' vb' => st' = stDec ∧ p' = pDec ∧ vb' = vecBuf ∧
          rf.get .x11 = c0PolyABase ∧ rf.get .x13 = 8#32 ∧ rf.get .x14 = 1664#32 ∧
          ∀ r : Reg, r.toNat ∉ [11, 13, 14] → rf.get r = c2.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x944#32, 0x946#32, 0x948#32].all c0PcPure) = true) pc
          (by simpa [fetchPcsOfLeak] using hpc'))
        hs2 hpc2
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          have hx2' : dr.get .x2 = c0StackBase := by
            rw [hregs, c2.toScratchRegFile_get_lt16 (by decide)]
            exact hreg2.1
          bct_step ⟨.ADDI .x11 .x2 (.int64 64)⟩
          rw [hx2',
            show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
          bct_step ⟨.ADDI .x13 .x0 (.int64 8)⟩
          bct_step ⟨.ADDI .x14 .x0 (.int64 1664)⟩
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x94c (by decide)).symm,
            ⟨stDec, pDec, vecBuf, hstDecL, hpDecL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
    rw [hst3, hp3, hvb3] at hs3
    have h3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [11, 13, 14] → c3.regs.get r = c2.regs.get r :=
      fun r hr hnm => by rw [hreg3 r hr, h3pres r hnm, c2.toScratchRegFile_get_lt16 hr]
    have hreg3' := core0RegInv_of_pres hreg2 h3rc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c4, sh4, hC1, hs4, hreg4, hpc4, hf40, hf4Oth, he4, hfe4⟩ :=
      c0_vfin_c1_words_exec 8 0 c3 sh3 rfl (by decide) hs3 hreg3' hpc3
        (by change c3.regs.get .x11 = _; rw [hreg3 .x11 (by decide), h3x11]; simp)
        ((hreg3 .x13 (by decide)).trans h3x13) ((hreg3 .x14 (by decide)).trans h3x14)
        (by rw [hf3]; exact hf20)
    obtain ⟨cJw, shJw, hJw, hsJw, hregJw, hpcJw, _, _, _, _, hfJw, heJw, hfeJw⟩ :=
      c0_jal_exec (pcNat := 0x970) (sz := 4) (tgt := 0x04c) (off := -2340) (rd := .x0)
        hs4 hreg4 hpc4 (Or.inr rfl) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
        (by decide) (c0_jal32_fd 0x970 (-2340) .x0 (by decide) (by decide) (by decide) (by decide))
        (by decide)
    have haggEq : shJw.aggregatedEvents =
        ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents
      rw [heJw, he4, he3, he2, he1, heD, hfeJw, hfe4, hfe3, hfe2, hfe1, hfeD]
      congr 1
      apply evalFifoEventBits_eq_of_len
      intro fid
      by_cases h0 : fid = ⟨0, by decide⟩
      · subst h0
        rw [hfJw, hf40, Vec4.get_set_same]
      · rw [hfJw, hf4Oth fid h0, hf3, hf2Oth fid h0, hf1, hfD]
        dsimp only [shP]
        rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0)]
    obtain ⟨cF, shF, hWait, hsF, hregF, hpcF, hfF, heF, hfeF⟩ :=
      c0_wait_fifo_empty_exec hsJw hregJw hpcJw (by rw [haggEq]; exact hready)
    refine ⟨cF, shF, stDec, ?_, hsF, ?_, hregF, hpcF, by rw [hfF, hfJw]; exact hf40,
      fun fid h0 => by
        rw [hfF, hfJw, hf4Oth fid h0, hf3, hf2Oth fid h0, hf1, hfD]
        dsimp only [shP]
        exact Vec4.get_set_of_ne _ (Ne.symm h0) _,
      by rw [heF, heJw, he4, he3, he2, he1, heD],
      by rw [hfeF, hfeJw, hfe4, hfe3, hfe2, hfe1, hfeD]⟩
    · have hWaitH :=
        Core0HostExec.of_coreIoExec (pcs := [0x04c#32, 0x050#32, 0x054#32, 0x056#32]) hWait
      have hAll := (((((hPreD.trans (Core0HostExec.of_coreIoExec hSet2)).trans
        (Core0HostExec.of_coreIoExec hDec)).trans (Core0HostExec.of_coreIoExec hC1Pre)).trans
        hC1).trans (Core0HostExec.of_single hJw)).trans hWaitH
      rw [haggEq] at hAll
      simp only [c0CmdVFinalizePcs, comp1ExtractWords, Nat.zero_add, ↓reduceIte, fetchPcsOfLeak,
        List.append_nil, List.nil_append, List.cons_append, List.append_assoc] at hAll ⊢
      exact hAll
    · intro i hi
      rw [← getElem_eq_getD_of_lt stDec i 0#32 (by omega)]
      simp [stDec, st1, List.getElem_set_ne (by omega : 3 ≠ i),
        List.getElem_set_ne (by omega : 4 ≠ i), List.getElem_set_ne (by omega : 2 ≠ i),
        getElem_eq_getD_of_lt st i 0#32 (by omega)]
  · have hmode01 : mode = 0 ∨ mode = 1 := by rcases hmode with rfl | rfl | rfl <;> simp_all
    simp only [hm2, ↓reduceIte] at hfD0 ⊢
    obtain ⟨c1, sh1, st1', p1, vb1, rf1, hSet1, hs1, hpc1, hreg1, _, _,
        ⟨hst1', hp1, hvb1, h1x1, h1x15, h1pres⟩, hf1, he1, hfe1⟩ :=
      c0_lift_subr_pcs (lo := 0x8e4) (hi := 0x8ec) (pc₀ := 0x8e4) (ra := 0x180#32)
        (L := [.fetch 0x8e4#32 4, .fetch 0x8e8#32 4, .jump])
        (fun rf st' p' vb' => st' = st1 ∧ p' = polyA ∧ vb' = vecBuf ∧
          rf.get .x1 = 0x8ec#32 ∧ rf.get .x15 = 1#32 ∧
          ∀ r : Reg, r.toNat ∉ [1, 15] → rf.get r = cD.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x8e4#32, 0x8e8#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
        hsD (by simpa [dispPc, hm2] using hpcD)
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          bct_step ⟨.ADDI .x15 .x0 (.int64 1)⟩
          bct_step ⟨.JAL .x1 (.int64 (-1896))⟩
          bct_jmp 0x8e8 0x8ec (-1896) 0x180
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x180 (by decide)).symm,
            ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, rfl⟩)
    rw [hst1', hp1, hvb1] at hs1
    have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 15] → c1.regs.get r = cD.regs.get r :=
      fun r hr hnm => by rw [hreg1 r hr, h1pres r hnm, cD.toScratchRegFile_get_lt16 hr]
    have hreg1' := core0RegInv_of_pres hregD' h1rc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c2, sh2, hCbd, hs2, hreg2, hpc2, hf20, hf2Oth, he2, hfe2⟩ :=
      c0_cbd2_poly_a_exec (mode := true) (rest := msgWs ++ if mode = 1 then expWs else [])
        hs1 hreg1' hpc1 ((hreg1 .x1 (by decide)).trans h1x1) (by decide)
        ((hreg1 .x15 (by decide)).trans h1x15) hinL (by rw [hf1, hfD0, List.append_assoc])
    let pCbd := cbd2ApplyWords true polyA inWs
    have hpCbdL : pCbd.length = 128 := hs2.2.2.2.2.1
    obtain ⟨c3, sh3, st3, p3, vb3, rf3, hD1Pre, hs3, hpc3, hreg3, _, _,
        ⟨hst3, hp3, hvb3, h3x11, h3x12, h3x14, h3pres⟩, hf3, he3, hfe3⟩ :=
      c0_lift_subr_pcs (lo := 0x8ec) (hi := 0x8f8) (pc₀ := 0x8ec) (ra := 0x8f8#32)
        (L := [.fetch 0x8ec#32 4, .fetch 0x8f0#32 4, .fetch 0x8f4#32 4])
        (fun rf st' p' vb' => st' = st1 ∧ p' = pCbd ∧ vb' = vecBuf ∧
          rf.get .x11 = c0PolyABase ∧ rf.get .x12 = c0PolyABase + 512#32 ∧
          rf.get .x14 = 1665#32 ∧
          ∀ r : Reg, r.toNat ∉ [11, 12, 14] → rf.get r = c2.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x8ec#32, 0x8f0#32, 0x8f4#32].all c0PcPure) = true) pc
          (by simpa [fetchPcsOfLeak] using hpc'))
        hs2 hpc2
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          have hx2' : dr.get .x2 = c0StackBase := by
            rw [hregs, c2.toScratchRegFile_get_lt16 (by decide)]
            exact hreg2.1
          bct_step ⟨.ADDI .x11 .x2 (.int64 64)⟩
          rw [hx2',
            show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
          bct_step ⟨.ADDI .x12 .x11 (.int64 512)⟩
          rw [show BitVec.setWidth 32 (Int64.toBitVec 512) = 512#32 by decide]
          bct_step ⟨.ADDI .x14 .x0 (.int64 1665)⟩
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x8f8 (by decide)).symm,
            ⟨st1, pCbd, vecBuf, by simp [st1, hstL], hpCbdL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
    rw [hst3, hp3, hvb3] at hs3
    have h3rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [11, 12, 14] → c3.regs.get r = c2.regs.get r :=
      fun r hr hnm => by rw [hreg3 r hr, h3pres r hnm, c2.toScratchRegFile_get_lt16 hr]
    have hreg3' := core0RegInv_of_pres hreg2 h3rc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c4, sh4, hD1, hs4, hreg4, hpc4, hf40, hf4Oth, he4, hfe4⟩ :=
      c0_vfin_d1_words_exec (expTail := if mode = 1 then expWs else []) 8 0 pCbd msgWs c3 sh3
        rfl (by decide) (hmsgL hm2) hs3 hreg3' hpc3
        (by change c3.regs.get .x11 = _; rw [hreg3 .x11 (by decide), h3x11]; simp)
        ((hreg3 .x12 (by decide)).trans h3x12) ((hreg3 .x14 (by decide)).trans h3x14)
        (by rw [hf3]; exact hf20)
    let pD1 := decomp1ApplyWords 0 msgWs pCbd
    obtain ⟨c5, sh5, st5, p5, vb5, rf5, hTail, hs5, hpc5, hreg5, _, _,
        ⟨hst5, hp5, hvb5, h5x10, h5x11, h5pres⟩, hf5, he5, hfe5⟩ :=
      c0_lift_subr_pcs (lo := 0x934) (hi := 0x93c) (pc₀ := 0x934) (ra := 0x614#32)
        (L := [.fetch 0x934#32 4, .load (c0StackBase + 8#32) .W32, .fetch 0x938#32 2,
               .fetch 0x93a#32 2, .jump])
        (fun rf st' p' vb' => st' = st1 ∧ p' = pD1 ∧ vb' = vecBuf ∧
          rf.get .x10 = BitVec.ofNat 32 4 ∧
          rf.get .x11 = (if (mode == 1) then 1#32 else 0#32) ∧
          ∀ r : Reg, r.toNat ∉ [10, 11] → rf.get r = c4.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x934#32, 0x938#32, 0x93a#32].all c0PcPure) = true) pc
          (by simpa [fetchPcsOfLeak] using hpc'))
        hs4 hpc4
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          have hx2' : dr.get .x2 = c0StackBase := by
            rw [hregs, c4.toScratchRegFile_get_lt16 (by decide)]
            exact hreg4.1
          bct_step ⟨.LW .x11 ⟨.x2, .int64 8⟩⟩
          rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
            words32_load32_sep (ws := st1) (base := c0StackBase) (i := 2)
              (by simp [st1, hstL]) (by simp [st1, hstL]) (by decide) (by decide) (by ecancel)]
          simp only [st1, List.getElem_set_self]
          bct_step ⟨.ADDI .x10 .x0 (.int64 4)⟩
          bct_step ⟨.JAL .x0 (.int64 (-806))⟩
          bct_jmp 0x93a 0x93c (-806) 0x614
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x614 (by decide)).symm,
            ⟨st1, pD1, vecBuf, by simp [st1, hstL], hs4.2.2.2.2.1, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_same],
              by
                simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
                  not_false_eq_true]
                rcases hmode01 with rfl | rfl <;> decide,
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)), hregs]⟩, by simp⟩)
    rw [hst5, hp5, hvb5] at hs5
    have h5rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11] → c5.regs.get r = c4.regs.get r :=
      fun r hr hnm => by rw [hreg5 r hr, h5pres r hnm, c4.toScratchRegFile_get_lt16 hr]
    have hreg5' := core0RegInv_of_pres hreg4 h5rc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hagg5 : ({ sh5 with fifos := sh5.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents =
        ({ sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ {} }).aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents
      rw [he5, he4, he3, he2, he1, heD, hfe5, hfe4, hfe3, hfe2, hfe1, hfeD]
      congr 1
      apply evalFifoEventBits_eq_of_len
      intro fid
      by_cases h0 : fid = ⟨0, by decide⟩
      · subst h0
        simp [Vec4.get_set_same]
      · rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0),
          hf5, hf4Oth fid h0, hf3, hf2Oth fid h0, hf1, hfD]
        dsimp only [shP]
        rw [Vec4.get_set_of_ne _ (Ne.symm h0)]
    obtain ⟨c6, sh6, hComp, hs6, hreg6, hpc6, hf60, hf6Oth, he6, hfe6⟩ :=
      c0_comp_pack_exec (bits := 4) (fo := mode == 1) (expWs := expWs) hs5 hreg5' hpc5 (Or.inl rfl)
        ((hreg5 .x10 (by decide)).trans h5x10) ((hreg5 .x11 (by decide)).trans h5x11)
        (by rw [hf5, hf40]; rcases hmode01 with rfl | rfl <;> rfl)
        (fun h => hexpL (beq_iff_eq.mp h)) (by rw [hagg5]; exact hready)
    refine ⟨c6, sh6, st1.set 3 (if (mode == 1) then 1#32 else 0#32), ?_, hs6, ?_, hreg6, hpc6,
      hf60, fun fid h0 => (hf6Oth fid h0).trans (by
        rw [hf5, hf4Oth fid h0, hf3, hf2Oth fid h0, hf1, hfD]
        dsimp only [shP]
        exact Vec4.get_set_of_ne _ (Ne.symm h0) _),
      by rw [he6, he5, he4, he3, he2, he1, heD],
      by rw [hfe6, hfe5, hfe4, hfe3, hfe2, hfe1, hfeD]⟩
    · have hAll := (((((hPreD.trans (Core0HostExec.of_coreIoExec hSet1)).trans
        (Core0HostExec.of_coreIoExec hCbd)).trans (Core0HostExec.of_coreIoExec hD1Pre)).trans
        hD1).trans (Core0HostExec.of_coreIoExec hTail)).trans hComp
      rw [hagg5] at hAll
      simp only [c0CmdVFinalizePcs, hm2, ↓reduceIte, fetchPcsOfLeak, List.append_nil,
        List.nil_append, List.cons_append, List.append_assoc] at hAll ⊢
      exact hAll
    · intro i hi
      rw [← getElem_eq_getD_of_lt _ i 0#32 (by simp [st1, hstL]; omega)]
      simp [st1, List.getElem_set_ne (by omega : 3 ≠ i), List.getElem_set_ne (by omega : 2 ≠ i),
        getElem_eq_getD_of_lt st i 0#32 (by omega)]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
