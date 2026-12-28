/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23BioOps
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 Chunked FIFO-SRAM Loops & Event Helpers (`Ecdsa4Bio.Core23FifoLoops`)

Generic, Kahn-resumable (`1 ≤ k ≤ 8` words per wave, bounded depth-8 FIFO safe!) contracts for:
1. `bioFifoPushChunk_io`: `lw x(16+fid), 0(a0); addi a0, a0, 4; addi a2, a2, -1; bne a2, x0, -8`
   (serves C2 `c2_push16_n`, C2 inline `s -> x18`, C3 `const_N -> x19`, C3 `Q3 -> x18`).
2. `bioFifoPopChunk_io`: `sw x(16+fid), 0(a0); addi a0, a0, 4; addi a2, a2, -1; bne a2, x0, -8`
   (serves C2 `c2_pop18_n`, C2 `c2_pop19_n`, C3 `raw k <- x19`, C3 `ZZ <- x16`).
3. `c2WaitEv1_io` (`0x0884 .. 0x088c`): Core 2's wait-and-clear `ev1` subroutine.
4. `bioInlineWaitEv_io`: generic 3-instruction `mv x27, a0; mv a1, x30; mv x29, a0`.
5. `bioCopyWordsLoop_io`: generic 8-word SRAM copy loop (C3 `256(sp) -> 36(sp)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_fl {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem bv32_ne_zero_fl {m : Nat} (h1 : 0 < m) (h2 : m < 2 ^ 32) :
    BitVec.ofNat 32 m ≠ 0#32 := fun heq => by
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.toNat_zero] at this; omega

private theorem bv32_even_fl {h0 : Nat} (hlt : 2 * h0 < 2 ^ 32) :
    (0#32 + BitVec.ofNat 32 (2 * h0)).toNat % 2 = 0 := by
  rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

/-! ## 1. Generic Chunked FIFO-SRAM Push & Pop Loops (`k` Words, Resumable!) -/

noncomputable def fifoLoopStepBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) ]

noncomputable def fifoLoopIterPcs (h0 : Nat) : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * h0), BitVec.ofNat 32 (2 * (h0 + 2))
  , BitVec.ofNat 32 (2 * (h0 + 3)), BitVec.ofNat 32 (2 * (h0 + 4)) ]

noncomputable def fifoLoopPcs (h0 k : Nat) : List (BitVec 32) :=
  (List.replicate k (fifoLoopIterPcs h0)).flatten

/-- Execute `k` iterations (`1 ≤ k ≤ rem`) of a 4-instruction FIFO push loop at `h0`:
`lw x(16+fid), 0(a0); addi a0, a0, 4; addi a2, a2, -1; bne a2, x0, -8`.
When `rem = k`, exits to `2 * (h0 + 5)`; when `rem > k`, pauses cleanly at `2 * h0` for Kahn
interleaving with the consumer core (FIFO depth `es.length + ws.length ≤ 8`). -/
theorem bioFifoPushChunk_io {cid : CoreId} {fid : FifoId} {h0 rem : Nat}
    {ptr sp ra : BitVec 32} {ws es : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hh0Lt : 2 * (h0 + 5) < 4096)
    (hLw : checkBioInsnAt (c23TextWords cid) h0 4 (.LW (fifoReg fid) ⟨.a0, .int64 0⟩) = true)
    (hStep : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 2))
      fifoLoopStepBody = true)
    (hBne : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 4))
      [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true)
    (hAl : isAligned .W32 ptr = true)
    (hne : ws ≠ []) (hrem : ws.length ≤ rem) (hremLt : rem ≤ 64)
    (hcap : es.length + ws.length ≤ 8)
    (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr ws ⋆ R)
    (hent : (shared₀.fifos.get fid).entries = es) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs h0 ws.length).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          (ws.map (.fifoPush fid)) (fifoLoopPcs h0 ws.length)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == ws.length then 2 * (h0 + 5) else 2 * h0) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * ws.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - ws.length) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get fid).entries = es ++ ws ∧
      (∀ f : FifoId, f ≠ fid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  induction ws generalizing rem ptr es R core₀ shared₀ ks₀ with
  | nil => exact absurd rfl hne
  | cons w rest ih =>
    have h0Eq : ptr + (0 : Int64).toBitVec.setWidth 32 = ptr := BitVec.add_zero ptr
    have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
    have hDec : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (rem - 1) := by
      have hr : rem = (rem - 1) + 1 := by simp only [List.length_cons] at hrem; omega
      rw [show BitVec.ofNat 32 rem = BitVec.ofNat 32 ((rem - 1) + 1) from congrArg _ hr,
        show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
        BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
    have hmem1 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec w).At (ks₀.data.regs.get .a0 +
      (0 : Int64).toBitVec.setWidth 32)) ⋆
        (WordsAt (ptr + 4#32) rest ⋆ R) := by
      rw [ha0, h0Eq]; simp only [WordsAt] at hmem; exact (congrFun (by ac_rfl) _).mp hmem
    obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hd1, hf1, hf1o, hev1, hfl1, hoff1⟩ :=
      step_lwPushFifo_ex hrel₀ hpc₀ hLw (by decide) hmem1 (by rw [ha0, h0Eq]; exact hAl)
        hent (by simp only [List.length_cons] at hcap; omega)
    have hr1 : ks1.data.regs = ks₀.data.regs := congrArg MachineData.regs hd1
    have hdm1 : ks1.data.dmem = ks₀.data.dmem := congrArg MachineData.dmem hd1
    have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm1])
    obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, ha0_2, ha2_2, hsp2, hra2⟩, _, hoff2⟩ :=
      step_pureSL hR1 hloc1 (hpc1.trans (pcAt_eq_fl (by omega))) hStep (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * (h0 + 4)) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs.get .a0 = ptr + 4#32 ∧ ms.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
        ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
        unfold fifoLoopStepBody
        refine sl_addi (v := ptr + 4#32) (by rw [hr1, ha0, h4Eq]) fun q1 hq1 => ?_
        refine sl_addi (v := BitVec.ofNat 32 (rem - 1))
          (by rw [hq1]; rget_simp; rw [hr1, ha2]; exact hDec) fun q2 hq2 => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_fl (by omega), hdm1,
          by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp,
          by rw [hq2, hq1]; rget_simp; rw [hr1]; exact hsp,
          by rw [hq2, hq1]; rget_simp; rw [hr1]; exact hra⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    have ⟨hf2, hev2, hfl2⟩ := coreIoExec_comm_nil hE2
    have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
      (by intro a; rw [hdm2])
    have htgt : (0#32 + BitVec.ofNat 32 (2 * (h0 + 4))) + (-8 : Int64).toBitVec.setWidth 32 =
        0#32 + BitVec.ofNat 32 (2 * h0) := by
      rw [BitVec.zero_add, BitVec.zero_add,
        show 2 * (h0 + 4) = 2 * h0 + 8 by omega, BitVec.ofNat_add,
        BitVec.add_assoc,
          show (8#32 : BitVec 32) + (-8 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]
    have hevTgt : (0#32 + BitVec.ofNat 32 (2 * h0)).toNat % 2 = 0 := bv32_even_fl (by omega)
    obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
      step_pureBne hR2 hloc2 hpc2 hBne (tgtOff := 2 * h0) htgt hevTgt
    have ⟨hf3, hev3, hfl3⟩ := coreIoExec_comm_nil hE3
    have hE123 := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3
    have hP1 : ([BitVec.ofNat 32 (2 * h0)] ++ blockPcs 0#32 (2 * (h0 + 2)) fifoLoopStepBody) ++
        [BitVec.ofNat 32 (2 * (h0 + 4))] = fifoLoopIterPcs h0 := by
      simp only [fifoLoopStepBody, fifoLoopIterPcs, blockPcs, List.cons_append, List.nil_append,
        BitVec.zero_add]
      rw [show 2 * (h0 + 2) + 2 = 2 * (h0 + 3) by omega]
    have hhoff3 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh3 :=
      bioOffDmemPreserved_trans'' (by intro a; rw [hdm2]) (by rw [hfl2, hfl1])
        (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hfl1 hoff1 hoff2) hoff3
    cases rest with
    | nil =>
      have hpc3' : ks3.pc = pcAt 0#32 (if rem == 1 then 2 * (h0 + 5) else 2 * h0) := by
        rw [hpc3, ha2_2, RegFile.get_x0]
        by_cases hr1' : rem = 1
        · subst hr1'
          rewrite [show (1 - 1 : Nat) = 0 from rfl, show ((1 == 1) : Bool) = true from rfl,
            show ((0#32 : BitVec 32) != 0#32) = false from rfl,
            ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
          exact pcAt_eq_fl (by omega)
        · have hne0 : BitVec.ofNat 32 (rem - 1) ≠ 0#32 :=
            bv32_ne_zero_fl (by simp only [List.length_singleton] at hrem; omega) (by omega)
          have hbne : (BitVec.ofNat 32 (rem - 1) != 0#32) = true := by
            simp [bne,
            beq_false_of_ne hne0]
          have hbe : (rem == 1) = false := beq_false_of_ne hr1'
          rw [hbne, hbe, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      have hPcs1 : fifoLoopIterPcs h0 = fifoLoopPcs h0 1 := by
        simp only [fifoLoopPcs, List.replicate_one, List.flatten_singleton]
      exact ⟨c3, sh3, ks3, fun clks hlen =>
          coreIoExec_castPcs (hE123 clks (by rw [hP1, hPcs1]; exact hlen)) (hP1.trans hPcs1),
        hR3, hpc3', by rw [hd3, hdm2], by rw [hd3]; exact ha0_2, by rw [hd3]; exact ha2_2,
        by rw [hd3]; exact hsp2, by rw [hd3]; exact hra2,
        by rw [hf3, hf2]; exact hf1, fun f hf => by rw [hf3, hf2]; exact hf1o f hf,
        by rw [hev3, hev2]; exact hev1, by rw [hfl3, hfl2]; exact hfl1, hhoff3⟩
    | cons w2 rest2 =>
      have hne0 : BitVec.ofNat 32 (rem - 1) ≠ 0#32 :=
        bv32_ne_zero_fl (by simp only [List.length_cons] at hrem; omega) (by omega)
      have hbne : (BitVec.ofNat 32 (rem - 1) != 0#32) = true := by simp [bne, beq_false_of_ne hne0]
      have hpc3' : ks3.pc = pcAt 0#32 (2 * h0) := by
        rw [hpc3, ha2_2, RegFile.get_x0, hbne,
        ite_eq_left rfl]
      have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
        (by intro a; rw [hd3, hdm2])
      obtain ⟨cF, shF, ksF, hEF, hRF, hpcF, hdmF, ha0F, ha2F, hspF, hraF, hfF, hfFo, hevF, hflF,
        hoffF⟩ :=
        ih (rem := rem - 1) (ptr := ptr + 4#32) (es := es ++ [w])
          (R := Eq ((UInt32.ofBitVec w).At ptr) ⋆ R)
          hR3 hloc3 hpc3' (isAligned_w32_add hAl 4 (by decide)) (by simp)
          (by simp only [List.length_cons] at hrem ⊢; omega) (by omega)
          (by simp only [List.length_append, List.length_cons] at hcap ⊢; simp at hcap ⊢; omega)
          (by rw [hd3]; exact ha0_2) (by rw [hd3]; exact ha2_2)
          (by rw [hd3]; exact hsp2) (by rw [hd3]; exact hra2)
          (by rw [hd3, hdm2]; rw [WordsAt] at hmem; exact (congrFun (by ac_rfl) _).mp hmem)
          (by rw [hf3, hf2]; exact hf1)
      have hEall := coreIoExec_chain (fun clks hlen =>
        coreIoExec_castPcs (hE123 clks (by rw [hP1]; exact hlen)) hP1) hEF
      have hPcsAll : fifoLoopIterPcs h0 ++ fifoLoopPcs h0 (w2 :: rest2).length =
          fifoLoopPcs h0 (w :: w2 :: rest2).length := by
        simp only [fifoLoopPcs, List.length_cons, List.replicate_succ, List.flatten_cons]
      have hBeq : (rem - 1 == (w2 :: rest2).length) = (rem == (w :: w2 :: rest2).length) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, List.length_cons]
        simp only [List.length_cons] at hrem; omega
      have hPtr : ptr + 4#32 + BitVec.ofNat 32 (4 * (w2 :: rest2).length) =
          ptr + BitVec.ofNat 32 (4 * (w :: w2 :: rest2).length) := by
        rw [BitVec.add_assoc, show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
          ← BitVec.ofNat_add,
          show 4 + 4 * (w2 :: rest2).length =
            4 * (w :: w2 :: rest2).length by simp only [List.length_cons]; omega]
      exact ⟨cF, shF, ksF, fun clks hlen =>
          coreIoExec_castPcs (hEall clks (by rw [hPcsAll]; exact hlen)) hPcsAll,
        hRF, by rw [hpcF, hBeq], by rw [hdmF, hd3, hdm2], ha0F.trans hPtr,
        by rw [ha2F]; congr 1; simp only [List.length_cons]; omega, hspF, hraF,
        by rw [hfF, List.append_assoc]; rfl,
        fun f hf => by rw [hfFo f hf, hf3, hf2]; exact hf1o f hf,
        by rw [hevF, hev3, hev2]; exact hev1, by rw [hflF, hfl3, hfl2]; exact hfl1,
        bioOffDmemPreserved_trans'' (by intro a; rw [hd3, hdm2])
          (by rw [hfl3, hfl2, hfl1]) hhoff3 hoffF⟩

/-- Execute `k` iterations (`1 ≤ k ≤ rem`) of a 4-instruction FIFO pop loop at `h0`:
`sw x(16+fid), 0(a0); addi a0, a0, 4; addi a2, a2, -1; bne a2, x0, -8`. -/
theorem bioFifoPopChunk_io {cid : CoreId} {fid : FifoId} {h0 rem : Nat}
    {ptr sp ra : BitVec 32} {olds vs rest : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hh0Lt : 2 * (h0 + 5) < 4096)
    (hSw : checkBioInsnAt (c23TextWords cid) h0 4 (.SW (fifoReg fid) ⟨.a0, .int64 0⟩) = true)
    (hStep : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 2))
      fifoLoopStepBody = true)
    (hBne : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + 4))
      [(2, ⟨.BNE .a2 .x0 (.int64 (-8))⟩)] = true)
    (hAl : isAligned .W32 ptr = true)
    (hne : vs ≠ []) (hEq : olds.length = vs.length) (hrem : vs.length ≤ rem) (hremLt : rem ≤ 64)
    (ha0 : ks₀.data.regs.get .a0 = ptr)
    (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt ptr olds ⋆ R)
    (hent : (shared₀.fifos.get fid).entries = vs ++ rest) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fifoLoopPcs h0 vs.length).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          (vs.map (.fifoPop fid)) (fifoLoopPcs h0 vs.length)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == vs.length then 2 * (h0 + 5) else 2 * h0) ∧
      (ks'.data.dmem =⋆ WordsAt ptr vs ⋆ R) ∧
      ks'.data.regs.get .a0 = ptr + BitVec.ofNat 32 (4 * vs.length) ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 (rem - vs.length) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (shared'.fifos.get fid).entries = rest ∧
      (∀ f : FifoId, f ≠ fid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  induction vs generalizing rem ptr olds R core₀ shared₀ ks₀ with
  | nil => exact absurd rfl hne
  | cons v vs' ih =>
    cases olds with
    | nil => simp at hEq
    | cons o os =>
      have h0Eq : ptr + (0 : Int64).toBitVec.setWidth 32 = ptr := BitVec.add_zero ptr
      have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hDec : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (rem - 1) := by
        have hr : rem = (rem - 1) + 1 := by simp only [List.length_cons] at hrem; omega
        rw [show BitVec.ofNat 32 rem = BitVec.ofNat 32 ((rem - 1) + 1) from congrArg _ hr,
          show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      have hmem1 : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec o).At (ks₀.data.regs.get .a0 +
        (0 : Int64).toBitVec.setWidth 32)) ⋆
          (WordsAt (ptr + 4#32) os ⋆ R) := by
        rw [ha0, h0Eq]; simp only [WordsAt] at hmem; exact (congrFun (by ac_rfl) _).mp hmem
      obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hf1, _, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
        step_swPopFifo_ex hrel₀ hlocal₀ hpc₀ (Or.inr rfl) hSw (by decide) hmem1
          (by rw [ha0, h0Eq]; exact hAl) (by simpa using hent)
      rw [ha0, h0Eq] at hdm1
      have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
      obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, ha0_2, ha2_2, hsp2, hra2⟩, _, hoff2⟩ :=
        step_pureSL hR1 hloc1 (hpc1.trans (pcAt_eq_fl (by omega))) hStep (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * (h0 + 4)) ∧ ms.data.dmem = ks1.data.dmem ∧
          ms.data.regs.get .a0 = ptr + 4#32 ∧ ms.data.regs.get .a2 = BitVec.ofNat 32 (rem - 1) ∧
          ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
          unfold fifoLoopStepBody
          refine sl_addi (v := ptr + 4#32) (by rw [hr1, ha0, h4Eq]) fun q1 hq1 => ?_
          refine sl_addi (v := BitVec.ofNat 32 (rem - 1))
            (by rw [hq1]; rget_simp; rw [hr1, ha2]; exact hDec) fun q2 hq2 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_fl (by omega), rfl,
            by rw [hq2, hq1]; rget_simp, by rw [hq2]; rget_simp,
            by rw [hq2, hq1]; rget_simp; rw [hr1]; exact hsp,
            by rw [hq2, hq1]; rget_simp; rw [hr1]; exact hra⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨hf2, hev2, hfl2⟩ := coreIoExec_comm_nil hE2
      have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm2])
      have htgt : (0#32 + BitVec.ofNat 32 (2 * (h0 + 4))) + (-8 : Int64).toBitVec.setWidth 32 =
          0#32 + BitVec.ofNat 32 (2 * h0) := by
        rw [BitVec.zero_add, BitVec.zero_add,
          show 2 * (h0 + 4) = 2 * h0 + 8 by omega, BitVec.ofNat_add,
          BitVec.add_assoc,
            show (8#32 : BitVec 32) + (-8 : Int64).toBitVec.setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
      have hevTgt : (0#32 + BitVec.ofNat 32 (2 * h0)).toNat % 2 = 0 := bv32_even_fl (by omega)
      obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
        step_pureBne hR2 hloc2 hpc2 hBne (tgtOff := 2 * h0) htgt hevTgt
      have ⟨hf3, hev3, hfl3⟩ := coreIoExec_comm_nil hE3
      have hE123 := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3
      have hP1 : ([BitVec.ofNat 32 (2 * h0)] ++ blockPcs 0#32 (2 * (h0 + 2)) fifoLoopStepBody) ++
          [BitVec.ofNat 32 (2 * (h0 + 4))] = fifoLoopIterPcs h0 := by
        simp only [fifoLoopStepBody, fifoLoopIterPcs, blockPcs, List.cons_append, List.nil_append,
          BitVec.zero_add]
        rw [show 2 * (h0 + 2) + 2 = 2 * (h0 + 3) by omega]
      have hhoff3 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh3 :=
        bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdom1 a]) (by rw [hfl2, hfl1])
          (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3
      cases vs' with
      | nil =>
        cases os with
        | cons _ _ => simp at hEq
        | nil =>
          have hpc3' : ks3.pc = pcAt 0#32 (if rem == 1 then 2 * (h0 + 5) else 2 * h0) := by
            rw [hpc3, ha2_2, RegFile.get_x0]
            by_cases hr1' : rem = 1
            · subst hr1'
              rewrite [show (1 - 1 : Nat) = 0 from rfl, show ((1 == 1) : Bool) = true from rfl,
                show ((0#32 : BitVec 32) != 0#32) = false from rfl,
                ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
              exact pcAt_eq_fl (by omega)
            · have hne0 : BitVec.ofNat 32 (rem - 1) ≠ 0#32 :=
                bv32_ne_zero_fl (by simp only [List.length_singleton] at hrem; omega) (by omega)
              have hbne : (BitVec.ofNat 32 (rem - 1) != 0#32) = true := by
                simp [bne,
                beq_false_of_ne hne0]
              have hbe : (rem == 1) = false := beq_false_of_ne hr1'
              rw [hbne, hbe, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
          have hPcs1 : fifoLoopIterPcs h0 = fifoLoopPcs h0 1 := by
            simp only [fifoLoopPcs, List.replicate_one, List.flatten_singleton]
          exact ⟨c3, sh3, ks3, fun clks hlen =>
              coreIoExec_castPcs (hE123 clks (by rw [hP1, hPcs1]; exact hlen)) (hP1.trans hPcs1),
            hR3, hpc3',
            by rw [hd3, hdm2]; simp only [WordsAt] at hdm1 ⊢; exact (congrFun
                (by ac_rfl) _).mp hdm1,
            by rw [hd3]; exact ha0_2, by rw [hd3]; exact ha2_2,
            by rw [hd3]; exact hsp2, by rw [hd3]; exact hra2,
            by rw [hf3, hf2]; exact hf1, fun f hf => by rw [hf3, hf2]; exact hf1o f hf,
            by rw [hev3, hev2]; exact hev1, by rw [hfl3, hfl2]; exact hfl1,
            fun a => by rw [hd3, hdm2, hdom1 a], hhoff3⟩
      | cons v2 vs2 =>
        have hne0 : BitVec.ofNat 32 (rem - 1) ≠ 0#32 :=
          bv32_ne_zero_fl (by simp only [List.length_cons] at hrem; omega) (by omega)
        have hbne : (BitVec.ofNat 32 (rem - 1) != 0#32) = true := by
          simp [bne, beq_false_of_ne hne0]
        have hpc3' : ks3.pc = pcAt 0#32 (2 * h0) := by
          rw [hpc3, ha2_2, RegFile.get_x0, hbne,
          ite_eq_left rfl]
        have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc1
          (by intro a; rw [hd3, hdm2])
        obtain ⟨cF, shF, ksF, hEF, hRF, hpcF, hdmF, ha0F, ha2F, hspF, hraF, hfF, hfFo, hevF, hflF,
          hdomF, hoffF⟩ :=
          ih (rem := rem - 1) (ptr := ptr + 4#32) (olds := os)
            (R := Eq ((UInt32.ofBitVec v).At ptr) ⋆ R)
            hR3 hloc3 hpc3' (isAligned_w32_add hAl 4 (by decide)) (by simp)
            (by simpa using hEq) (by simp only [List.length_cons] at hrem ⊢; omega) (by omega)
            (by rw [hd3]; exact ha0_2) (by rw [hd3]; exact ha2_2)
            (by rw [hd3]; exact hsp2) (by rw [hd3]; exact hra2)
            (by rw [hd3, hdm2]; exact (congrFun (by ac_rfl) _).mp hdm1)
            (by rw [hf3, hf2]; exact hf1)
        have hEall := coreIoExec_chain (fun clks hlen =>
          coreIoExec_castPcs (hE123 clks (by rw [hP1]; exact hlen)) hP1) hEF
        have hPcsAll : fifoLoopIterPcs h0 ++ fifoLoopPcs h0 (v2 :: vs2).length =
            fifoLoopPcs h0 (v :: v2 :: vs2).length := by
          simp only [fifoLoopPcs, List.length_cons, List.replicate_succ, List.flatten_cons]
        have hBeq : (rem - 1 == (v2 :: vs2).length) = (rem == (v :: v2 :: vs2).length) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, List.length_cons]
          simp only [List.length_cons] at hrem; omega
        have hPtr : ptr + 4#32 + BitVec.ofNat 32 (4 * (v2 :: vs2).length) =
            ptr + BitVec.ofNat 32 (4 * (v :: v2 :: vs2).length) := by
          rw [BitVec.add_assoc, show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
            ← BitVec.ofNat_add,
            show 4 + 4 * (v2 :: vs2).length =
              4 * (v :: v2 :: vs2).length by simp only [List.length_cons]; omega]
        exact ⟨cF, shF, ksF, fun clks hlen =>
            coreIoExec_castPcs (hEall clks (by rw [hPcsAll]; exact hlen)) hPcsAll,
          hRF, by rw [hpcF, hBeq],
          by rw [WordsAt]; exact (congrFun (by ac_rfl) _).mp hdmF,
          ha0F.trans hPtr, by rw [ha2F]; congr 1; simp only [List.length_cons]; omega, hspF, hraF,
          hfF, fun f hf => by rw [hfFo f hf, hf3, hf2]; exact hf1o f hf,
          by rw [hevF, hev3, hev2]; exact hev1, by rw [hflF, hfl3, hfl2]; exact hfl1,
          fun a => by rw [hdomF a, hd3, hdm2, hdom1 a],
          bioOffDmemPreserved_trans'' (fun a =>
            by rw [hd3, hdm2, hdom1 a]) (by rw [hfl3, hfl2, hfl1]) hhoff3 hoffF⟩

/-! ## 2. Inline Wait-and-Clear Event Helper & Core 2 `c2_wait_ev1` (`0x0884..0x088c`) -/

noncomputable def inlineWaitEvPcs (h0 : Nat) : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * h0), BitVec.ofNat 32 (2 * (h0 + 1)), BitVec.ofNat 32 (2 * (h0 + 2)) ]

/-- Generic 3-instruction inline `mv x27, rs; mv rd, x30; mv x29, rs` (`2B` each). -/
theorem bioInlineWaitEv_io {cid : CoreId} {h0 : Nat} {rs rd : Reg} {mask sp ra : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hMask : checkBioInsnAt (c23TextWords cid) h0 2 (.ADD .x27 .x0 rs) = true)
    (hWait : checkBioInsnAt (c23TextWords cid) (h0 + 1) 2 (.ADD rd .x0 .x30) = true)
    (hClr : checkBioInsnAt (c23TextWords cid) (h0 + 2) 2 (.ADD .x29 .x0 rs) = true)
    (hrs : rs.toNat < 16) (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hneRs : rd ≠ rs) (hneSp : rd ≠ .sp) (hneRa : rd ≠ .ra)
    (hval : ks₀.data.regs.get rs = mask)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hready : mask = 0#32 ∨ (mask &&& shared₀.aggregatedEvents) ≠ 0#32) :
    let m24 := mask.extractLsb' 0 24
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (inlineWaitEvPcs h0).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.evWait mask shared₀.aggregatedEvents, .evClr m24] (inlineWaitEvPcs h0)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (h0 + 3)) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~m24 ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hevm1, hsh1, hoff1⟩ :=
    step_evMask_ex hrel₀ hpc₀ (Or.inl rfl) hMask hrs hval
  subst hsh1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hsh2, hoff2⟩ :=
    step_evWait_ex hR1 (hpc1.trans (pcAt_eq_fl (by omega))) (Or.inl rfl) hWait hrd0 hrd16
      (by rw [hevm1]; exact hready)
  subst hsh2
  have hne27 : Reg.x27 ≠ rs := fun h => by subst h; exact absurd hrs (by decide)
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, hf3, hev3, hfl3, hoff3⟩ :=
    step_evClr_ex (v := mask) hR2 (hpc2.trans (pcAt_eq_fl (by omega))) (Or.inl rfl) hClr hrs
      (by rw [hr2, RegFile.get_set_of_ne _ hneRs, hr1, RegFile.get_set_of_ne _ hne27]; exact hval)
  rw [hevm1] at hE2
  have hE := coreIoExec_chain (coreIoExec_chain_nilL hE1 hE2) hE3
  have hr3 : ks3.data.regs = ks2.data.regs := congrArg MachineData.regs hd3
  have hdm3 : ks3.data.dmem = ks2.data.dmem := congrArg MachineData.dmem hd3
  have hPcs : ([BitVec.ofNat 32 (2 * h0)] ++ [BitVec.ofNat 32 (2 * (h0 + 1))]) ++
      [BitVec.ofNat 32 (2 * (h0 + 2))] = inlineWaitEvPcs h0 := rfl
  exact ⟨c3, sh3, ks3, fun clks hlen =>
      coreIoExec_castPcs (hE clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, hpc3.trans (pcAt_eq_fl (by omega)), by rw [hdm3, hdm2, hdm1],
    by rw [hr3, hr2, RegFile.get_set_of_ne _ hneSp, hr1, RegFile.get_set_of_ne _
        (by decide)]; exact hsp,
    by rw [hr3, hr2, RegFile.get_set_of_ne _ hneRa, hr1, RegFile.get_set_of_ne _
        (by decide)]; exact hra,
    hf3, hev3, hfl3,
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) rfl
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) rfl hoff1 hoff2) hoff3⟩

noncomputable def c2WaitEv1Pcs : List (BitVec 32) :=
  [BitVec.ofNat 32 (2 * 1090)] ++ inlineWaitEvPcs 1091 ++ [BitVec.ofNat 32 (2 * 1094)]

private theorem c2_waitEv1_chks :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1090)
      [(2, ⟨.ADDI .a3 .x0 (.int64 2)⟩)] = true ∧
    checkBioInsnAt (c23TextWords 2) 1091 2 (.ADD .x27 .x0 .a3) = true ∧
    checkBioInsnAt (c23TextWords 2) 1092 2 (.ADD .a4 .x0 .x30) = true ∧
    checkBioInsnAt (c23TextWords 2) 1093 2 (.ADD .x29 .x0 .a3) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 2)).drop 1094)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by decide +kernel

/-- Core 2 `c2_wait_ev1` (`0x0884 .. 0x088c`): wait and clear event bit 1 (`mask = 2`). -/
theorem c2WaitEv1_io {sp ra : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1090))
    (hraEven : ra.getLsbD 0 = false)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hready : (2#32 &&& shared₀.aggregatedEvents) ≠ 0#32) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c2WaitEv1Pcs.length →
        CoreIoExec 2 core₀ shared₀ clks core' shared'
          [.evWait 2#32 shared₀.aggregatedEvents, .evClr 2#24] c2WaitEv1Pcs) ∧
      BioKrakenRelScratch 2 (c23TextBytes 2) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~2#24 ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 2 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cLi, cMask, cWait, cClr, cRet⟩ := c2_waitEv1_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha3_1, hsp1, hra1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLi (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 1091) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a3 = 2#32 ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      refine sl_addi (v := 2#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_fl rfl, rfl, by rw [hq1]; rget_simp,
        by rw [hq1]; rget_simp; exact hsp, by rw [hq1]; rget_simp; exact hra⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hf1, hev1, hfl1⟩ := coreIoExec_comm_nil hE1
  have hagg1 : sh1.aggregatedEvents = shared₀.aggregatedEvents := by
    have hcomm := (hE1 [0#30] rfl).comm_eq
    simp only [applyBioIoOps_nil] at hcomm
    simp only [BioSharedState.aggregatedEvents, hcomm.1, hcomm.2.1, hcomm.2.2.1]
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, hsp2, hra2, hf2, hev2, hfl2, hoff2⟩ :=
    bioInlineWaitEv_io hR1 hpc1 cMask cWait cClr (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ha3_1 hsp1 hra1 (Or.inr (by rw [hagg1]; exact hready))
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
    step_pureJr hR2 hloc2 hpc2 cRet hra2 hraEven
  have ⟨hf3, hev3, hfl3⟩ := coreIoExec_comm_nil hE3
  rw [hagg1] at hE2
  have hEall := coreIoExec_chain_nilR (coreIoExec_chain_nilL hE1 hE2) hE3
  have hPcs : (blockPcs 0#32 (2 * 1090) [(2, ⟨.ADDI .a3 .x0 (.int64 2)⟩)] ++
    inlineWaitEvPcs 1091) ++
      [BitVec.ofNat 32 (2 * 1094)] = c2WaitEv1Pcs := by
    simp only [c2WaitEv1Pcs, blockPcs, BitVec.zero_add, List.append_assoc]
  exact ⟨c3, sh3, ks3, fun clks hlen =>
      coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR3, hpc3, by rw [hd3, hdm2, hdm1], by rw [hd3]; exact hsp2, by rw [hd3]; exact hra2,
    by rw [hf3, hf2, hf1], by rw [hev3, hev2, hev1]; rfl, by rw [hfl3, hfl2, hfl1],
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) (by rw [hfl2, hfl1])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hfl1 hoff1 hoff2) hoff3⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
