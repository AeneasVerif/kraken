/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2CmdNttPolyOp
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 4. `.Lcmd_load` (`0x13c → 0x070`) & `.Lcmd_store` (`0x160 → 0x06c`) -/

/-- Exact secret-independent PC trace of `.Lcmd_load` (`0x13c → 0x070`). -/
noncomputable def c2CmdLoadPcs (buf : Bool) (src : Fin 3) : List (BitVec 32) :=
  [0x13c#32, 0x140#32] ++ (if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32]
    else [0x0e4#32, 0x0ec#32, 0x0ee#32]) ++
  [0x144#32, 0x148#32, 0x14c#32] ++
  ((List.range 128).map fun _ =>
    [0x150#32] ++ c2ReadFifoSelPcs src ++ [0x154#32, 0x156#32, 0x158#32]).flatten ++
  [0x15c#32]

/-- Functional stack update of `.Lcmd_load`: writes 128 words `ws` into `POLY{0,1}` (`buf`). -/
noncomputable def swarLoadBufStack (buf : Bool) (ws : List (BitVec 32))
    (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 := fun i =>
  if polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128 then
    ws.getD (i.val - polyBufWordOff buf) 0#32
  else st i

/-- **`.Lcmd_load` (`0x13c → 0x070`) Full 128-Word `Core2StreamExec` Spec:**
Streams 128 words `ws` from `FIFO[src]` (`src : Fin 3`, strictly `≠ FIFO3`) into `POLY{0,1}`
(`buf`), requiring only 1 free FIFO slot (`entries = []` at each word boundary), preserving
`FIFO3`, `eventBits`, `Core2ImemLoaded`, and all stack slots outside `buf`. -/
theorem core2_cmd_load_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32} {ws : List (BitVec 32)}
    (hws : ws.length = 128)
    (hsrcLt : ((arg.ushiftRight 1) &&& 3#32).toNat < 3)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x13c#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty : (sh₀.fifos.get ⟨((arg.ushiftRight 1) &&& 3#32).toNat, by omega⟩).entries = []) :
    let buf := (arg &&& 1#32) != 0#32
    let src : Fin 3 := ⟨((arg.ushiftRight 1) &&& 3#32).toNat, hsrcLt⟩
    let st' := swarLoadBufStack buf ws st
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ (ws.map fun w => (core2SrcFifoId src, w)) [] ops
        (c2CmdLoadPcs buf src) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x070#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st' ∧
      (sh₁.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  let buf := (arg &&& 1#32) != 0#32
  let src : Fin 3 := ⟨((arg.ushiftRight 1) &&& 3#32).toNat, hsrcLt⟩
  let base := polyBufWordOff buf
  have hBufAddr : polyBufAddr buf = 0x09e0#32 + BitVec.ofNat 32 (4 * base) :=
    (show ∀ b : Bool, polyBufAddr b = 0x09e0#32 +
      BitVec.ofNat 32 (4 * polyBufWordOff b) by decide) buf
  have hBufEnd : polyBufAddr buf + 512#32 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
    (show ∀ b : Bool, polyBufAddr b + 512#32 =
      0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff b + 128)) by decide) buf
  have hBaseLe : base + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  -- Prologue `0x13c → 0x150`
  have hx2' : c₀.toScratchRegFile.get .x2 = 0x09e0#32 := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx2
  have hx3' : c₀.toScratchRegFile.get .x3 = 3329#32 := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx3
  have hx12' : c₀.toScratchRegFile.get .x12 = arg := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx12
  have h1Imm : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have p0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x10)
    (v := arg &&& 1#32) (by decide) (c2_fd 0x13c 4 ⟨.ANDI .x10 .x12 (.int64 1)⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 1, rfl, by rw [hx12', h1Imm]⟩)))))
  let r1 := c₀.toScratchRegFile.set .x10 (arg &&& 1#32)
  have p1 := c2_step_jal (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0e4) (by decide) (by decide)
    (by decide) (c2_fd 0x140 4 ⟨.JAL .x26 (.int64 (-92))⟩ (by decide)) (by decide)
  let r2 := r1.set .x26 0x144#32
  have h10Eq : r2.get .x10 = if buf then 1#32 else 0#32 := by
    dsimp only [r2, r1, buf]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    have hBit : (arg &&& 1#32).toNat < 2 := by wnf_omega
    by_cases h0 : arg &&& 1#32 = 0#32
    · simp [h0]
    · have h1 : arg &&& 1#32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq; have hne : (arg &&& 1#32).toNat ≠ 0 := by
          intro hz; exact h0 (BitVec.eq_of_toNat_eq hz)
        simp only [BitVec.toNat_ofNat]; omega
      simp [h1]
  have p2 := c2_get_buf_ptr_spec (regs := r2) (st := st) (csrs := {}) (buf := buf) (ra := 0x144#32)
    (by dsimp only [r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact hx2')
    h10Eq (RegFile.get_set_same _ (by decide) _) (by decide)
  let r3 := r2.set .x10 (polyBufAddr buf)
  have p3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, {}⟩) (rd := .x7) (v := arg.ushiftRight 1)
    (by decide) (c2_fd 0x144 4 ⟨.SRLI .x7 .x12 1⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x12, 1, rfl, by decide, by
      dsimp only [r3, r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
      rw [hx12']⟩))))))
  let r4 := r3.set .x7 (arg.ushiftRight 1)
  have hSrcBv : (arg.ushiftRight 1) &&& 3#32 = BitVec.ofNat 32 src.val := by
    apply BitVec.eq_of_toNat_eq; dsimp only [src]; rw [BitVec.toNat_ofNat]; omega
  have h3Imm : (3 : Int64).toBitVec.setWidth 32 = 3#32 := by decide
  have p4 := c2_step_imm (d := ⟨r4, mkCore2Mem st, {}⟩) (rd := .x7) (v := BitVec.ofNat 32 src.val)
    (by decide) (c2_fd 0x148 4 ⟨.ANDI .x7 .x7 (.int64 3)⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x7, 3, rfl, by
      rw [RegFile.get_set_same _ (by decide), h3Imm, hSrcBv]⟩)))))
  let r5 := r4.set .x7 (BitVec.ofNat 32 src.val)
  have p5 := c2_step_imm (d := ⟨r5, mkCore2Mem st, {}⟩) (rd := .x11)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128))) (by decide)
    (c2_fd 0x14c 4 ⟨.ADDI .x11 .x10 (.int64 512)⟩ (by decide))
    (Or.inl ⟨.x10, 512, rfl, by
      dsimp only [r5, r4]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
      rw [RegFile.get_set_same _ (by decide)]; exact hBufEnd.symm⟩)
  let r6 := r5.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)))
  have hPreSafe : C2LeakSafe
      ((((([.fetch 0x13c#32 4] ++ [.fetch 0x140#32 4, .jump]) ++ c2GetBufPtrLeak buf 0x144#32) ++
        [.fetch 0x144#32 4]) ++ [.fetch 0x148#32 4]) ++ [.fetch 0x14c#32 4]) :=
    c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_append
      (c2LeakSafe_check_events _ (by decide +kernel)) (c2GetBufPtrLeak_safe buf 0x144#32))
      (c2LeakSafe_check_events _ (by decide +kernel))) (c2LeakSafe_check_events _
                                       (by decide +kernel)))
      (c2LeakSafe_check_events _ (by decide +kernel))
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
      (((((p0.trans p1).trans p2).trans p3).trans p4).trans p5) hPreSafe
  -- 128-iteration streaming loop (`0x150 → 0x15c`)
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun k c sh =>
    ∃ stK : Fin 392 → BitVec 32,
      c.trapped = false ∧ c.pendingWb = none ∧
      c.pc = BitVec.ofNat 32 (if k = 128 then 0x15c else 0x150) ∧
      c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
      c.regs.get .x7 = BitVec.ofNat 32 src.val ∧
      c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + k)) ∧
      c.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) ∧
      Core2ImemLoaded sh.imems ∧
      readBioWords 2 sh 0x09e0#32 392 = List.ofFn stK ∧
      (sh.fifos.get (core2SrcFifoId src)).entries = [] ∧
      (∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh.fifos.get f' = sh₀.fifos.get f') ∧
      sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents ∧
      (∀ i : Fin 392, stK i = if base ≤ i.val ∧
        i.val < base + k then ws.getD (i.val - base) 0#32 else st i)
  have hInit : Inv 0 cA shA :=
    ⟨st, hntA, hnpA, hpcA,
      by rw [hregA .x2 (by decide)]; dsimp only [r6, r5, r4, r3, r2, r1]
         repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx2',
      by rw [hregA .x3 (by decide)]; dsimp only [r6, r5, r4, r3, r2, r1]
         repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx3',
      by rw [hregA .x7 (by decide)]; dsimp only [r6]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
      by rw [hregA .x10 (by decide)]; dsimp only [r6, r5, r4]
         repeat rw [RegFile.get_set_of_ne _ (by decide)]
         rw [RegFile.get_set_same _ (by decide), hBufAddr]; simp,
      by rw [hregA .x11 (by decide)]; exact RegFile.get_set_same _ (by decide) _,
      himA, hstA, by rw [hfifA]; exact hempty, fun f' _ => by rw [hfifA], hevA, hfevA,
      fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨cL, shL, hInvL, hLoopS⟩ := core2StreamExec_loop (n := 128) (Inv := Inv)
    (inF := fun k => [(core2SrcFifoId src, ws.getD k 0#32)])
    (outF := fun _ => [])
    (opsF := fun k => [.fifoPop (core2SrcFifoId src) (ws.getD k 0#32)])
    (pcsF := fun _ => [0x150#32] ++ c2ReadFifoSelPcs src ++ [0x154#32, 0x156#32, 0x158#32])
    hInit fun k hk c sh hs => by
      rcases hs with ⟨stK, hntK, hnpK, hpcK, h2K, h3K, h7K, h10K, h11K, himK, hstK, hEmpK, hOthK,
        hevK, hfevK, hStK⟩
      simp only [show k ≠ 128 by omega, ↓reduceIte] at hpcK
      let w := ws.getD k 0#32
      let shP : BioSharedState :=
        { sh with fifos := sh.fifos.set (core2SrcFifoId src) ((sh.fifos.get
          (core2SrcFifoId src)).push w) }
      have hPushStep : Core2StreamExec c sh c shP [(core2SrcFifoId src, w)] [] [] [] :=
        Core2StreamExec.peerPush (core2SrcFifoId_ne_3 src) (by rw [hEmpK]; decide)
      have hJal := c2_step_jal (d := ⟨c.toScratchRegFile, mkCore2Mem stK, {}⟩) (tgt := 0x0cc)
        (by decide) (by decide) (by decide)
        (c2_fd 0x150 4 ⟨.JAL .x26 (.int64 (-132))⟩ (by decide)) (by decide)
      obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, h26_1, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
        c2Reach_to_coreIoExec (core₀ := c) (sh₀ := shP) (by decide) (by decide) (by decide)
          hntK hnpK hpcK himK hstK hJal (c2LeakSafe_check_events _ (by decide +kernel))
      have hEnt1 : (sh1.fifos.get (core2SrcFifoId src)).entries = [w] := by
        rw [hfif1]; dsimp only [shP]; rw [Vec4.get_set_same]
        cases hf : sh.fifos.get (core2SrcFifoId src) with
        | mk es lr =>
          simp only [hf] at hEmpK; subst hEmpK; simp [BioFifo.push, BioFifo.writable, bioFifoDepth]
      obtain ⟨c2, sh2, hEx2, hSafe2, hnt2, hnp2, hpc2, h15_2, hPres2, _, _, him2, hst2, hEnt2,
        hOth2, hev2, hfev2⟩ := core2_read_fifo_sel_exec (c₀ := c1) (sh₀ := sh1) (st := stK)
        (src := src) (v := w) (rest := []) (ra := 0x154) hnt1 hnp1 hpc1
        (by rw [hreg1 .x7 (by decide), RegFile.get_set_of_ne _ (by decide),
              BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h7K])
        (by rw [h26_1, RegFile.get_set_same _ (by decide)])
        (by decide) (by decide) him1 hst1 hEnt1
      have hOth2' : ∀ f' : FifoId, f' ≠ core2SrcFifoId src → sh2.fifos.get f' = sh₀.fifos.get f' :=
        fun f' hf' => by
          rw [hOth2 f' hf', hfif1]; dsimp only [shP]
          rw [Vec4.get_set_of_ne _ hf'.symm, hOthK f' hf']
      -- Post-pop store + increment + loop branch (`0x154..0x158`)
      let ik : Fin 392 := ⟨base + k, by omega⟩
      have h2_10 : c2.toScratchRegFile.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + k)) := by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hPres2 .x10 (by decide) (by decide), hreg1 .x10 (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          h10K]
      have h2_11 : c2.toScratchRegFile.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
        by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hPres2 .x11 (by decide) (by decide), hreg1 .x11 (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          h11K]
      have h2_15 : c2.toScratchRegFile.get .x15 = w := by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact h15_2
      have q0 := c2_step_sw_stack (regs := c2.toScratchRegFile) (st := stK) (csrs := {}) (idx := ik)
        (by decide) (c2_fd 0x154 2 ⟨.SW .x15 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [h2_10]; simp [ik])
      rw [h2_15] at q0
      let stK' := c2StackSet stK ik w
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1)))
      have hAdd10 : (0x09e0#32 + BitVec.ofNat 32 (4 * (base + k))) + 4#32 = n10 := by
        dsimp only [n10]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have q1 := c2_step_imm (d := ⟨c2.toScratchRegFile, mkCore2Mem stK', {}⟩) (rd := .x10)
        (v := n10) (by decide) (c2_fd 0x156 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x10, 4, rfl, by rw [h2_10]; exact hAdd10.symm⟩)
      let rq1 := c2.toScratchRegFile.set .x10 n10
      have hbne : (rq1.get .x10 != rq1.get .x11) = decide (k + 1 ≠ 128) := by
        dsimp only [rq1]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), h2_11]
        dsimp only [n10]
        by_cases he : k + 1 = 128
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have q2 := c2_step_branch (d := ⟨rq1, mkCore2Mem stK', {}⟩) (tgt := 0x150)
        (taken := decide (k + 1 ≠ 128)) (by decide) (by decide) (by decide)
        (c2_fd 0x158 4 ⟨.BNE .x10 .x11 (.int64 (-8))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x11, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (k + 1 ≠ 128) = true then 0x150 else 0x158 + 4) =
          if k + 1 = 128 then 0x15c else 0x150 := by by_cases h : k + 1 = 128 <;> simp [h]
      rw [hPcIf] at q2
      have hAddrIk : 0x09e0 ≤ (0x09e0#32 + BitVec.ofNat 32 (4 * ik.val)).toNat ∧
          (0x09e0#32 + BitVec.ofNat 32 (4 * ik.val)).toNat < 0x1000 := by
        dsimp only [ik]; constructor <;> wnf_omega
      have hPostSafe : C2LeakSafe
          ((([.fetch 0x154#32 2, .store (0x09e0#32 + BitVec.ofNat 32 (4 * ik.val)) .W32] ++
            [.fetch 0x156#32 2]) ++ [.fetch 0x158#32 4, .branch (decide (k + 1 ≠ 128))])) :=
        c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
          (c2LeakSafe_cons hAddrIk
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
                (c2LeakSafe_cons trivial c2LeakSafe_nil))))
      obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, _, _, him3, hst3, hfif3, hev3, hfev3⟩ :=
        c2Reach_to_coreIoExec (core₀ := c2) (sh₀ := sh2) (by decide) (by decide)
          (by split <;> decide) hnt2 hnp2 hpc2 him2 hst2 ((q0.trans q1).trans q2) hPostSafe
      refine ⟨c3, sh3, ⟨stK', hnt3, hnp3, hpc3, ?_, ?_, ?_, ?_, ?_, him3, hst3,
        by rw [hfif3]; exact hEnt2, fun f' hf' => by rw [hfif3]; exact hOth2' f' hf',
        hev3.trans (hev2.trans (hev1.trans hevK)),
        hfev3.trans (hfev2.trans (hfev1.trans hfevK)), fun i => ?_⟩, ?_⟩
      · rw [hreg3 .x2 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hPres2 .x2 (by decide) (by decide), hreg1 .x2 (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          h2K]
      · rw [hreg3 .x3 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hPres2 .x3 (by decide) (by decide), hreg1 .x3 (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          h3K]
      · rw [hreg3 .x7 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          hPres2 .x7 (by decide) (by decide), hreg1 .x7 (by decide),
          RegFile.get_set_of_ne _ (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide),
          h7K]
      · rw [hreg3 .x10 (by decide), RegFile.get_set_same _ (by decide)]
      · rw [hreg3 .x11 (by decide), RegFile.get_set_of_ne _ (by decide), h2_11]
      · dsimp only [stK']
        by_cases hi : i = ik
        · subst hi; rw [c2StackSet_same, ite_eq_left (by dsimp only [ik]; omega)]
          dsimp only [ik, w]; congr 1; omega
        · rw [c2StackSet_ne _ hi, hStK i]
          have hne : i.val ≠ base + k := fun h => hi (Fin.ext h)
          by_cases hc : base ≤ i.val ∧ i.val < base + k
          · rw [ite_eq_left hc, ite_eq_left (by omega)]
          · rw [ite_eq_right hc, ite_eq_right (by omega)]
      · have hB1 := Core2StreamExec.coreBurst hEx1 core2SafeOps_nil
        have hB2 := Core2StreamExec.coreBurst hEx2 hSafe2
        have hB3 := Core2StreamExec.coreBurst hEx3 core2SafeOps_nil
        have hS := ((hPushStep.trans hB1).trans hB2).trans hB3
        simpa [w, fetchPcsOfLeak, List.append_assoc] using hS
  -- Final jump `0x15c → 0x070`
  rcases hInvL with ⟨stF, hntF, hnpF, hpcF, h2F, h3F, _, _, _, himF, hstF, hEmpF, hOthF, hevF,
    hfevF, hStF⟩
  simp only [↓reduceIte] at hpcF
  have hstFEq : stF = swarLoadBufStack buf ws st := funext hStF
  rw [hstFEq] at hstF
  have hJmp := c2_step_jal (d := ⟨cL.toScratchRegFile, mkCore2Mem (swarLoadBufStack buf ws st), {}⟩)
    (tgt := 0x070) (by decide) (by decide) (by decide)
    (c2_fd 0x15c 4 ⟨.JAL .x0 (.int64 (-236))⟩ (by decide)) (by decide)
  rw [RegFile.set_x0] at hJmp
  obtain ⟨cEnd, shEnd, hExEnd, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (core₀ := cL) (sh₀ := shL) (by decide) (by decide) (by decide)
      hntF hnpF hpcF himF hstF hJmp (c2LeakSafe_check_events _ (by decide +kernel))
  have hInEq : ((List.range 128).map fun k => [(core2SrcFifoId src, ws.getD k 0#32)]).flatten =
      ws.map fun w => (core2SrcFifoId src, w) := by
    have hfl : ∀ l : List Nat,
        (l.map fun j => [(core2SrcFifoId src, ws.getD j 0#32)]).flatten =
        l.map fun j => (core2SrcFifoId src, ws.getD j 0#32) := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ihtl => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ihtl]
    rw [hfl]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hws])
    intro k hk _
    have hk128 : k < 128 := by rw [List.length_map, List.length_range] at hk; exact hk
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    exact congrArg (fun v => (core2SrcFifoId src, v))
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
  have hPrePcs : fetchPcsOfLeak
      ((((([.fetch 0x13c#32 4] ++ [.fetch 0x140#32 4, .jump]) ++ c2GetBufPtrLeak buf 0x144#32) ++
        [.fetch 0x144#32 4]) ++ [.fetch 0x148#32 4]) ++ [.fetch 0x14c#32 4]) =
      [0x13c#32, 0x140#32] ++ (if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32]
        else [0x0e4#32, 0x0ec#32, 0x0ee#32]) ++ [0x144#32, 0x148#32, 0x14c#32] := by
    cases buf <;> decide
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoopS).trans
    (Core2StreamExec.coreBurst hExEnd core2SafeOps_nil)
  have hOutNil : ((List.range 128).map fun _ : Nat => ([] : List (BitVec 32))).flatten = [] := by
    decide
  have hTot' : Core2StreamExec c₀ sh₀ cEnd shEnd (ws.map fun w => (core2SrcFifoId src, w)) []
      ([] ++ ((List.range 128).map fun k => [.fifoPop (core2SrcFifoId src)
        (ws.getD k 0#32)]).flatten ++ [])
      (c2CmdLoadPcs buf src) := by
    rw [hPrePcs, hInEq, hOutNil] at hTot
    simpa only [c2CmdLoadPcs, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.append_assoc] using hTot
  exact ⟨cEnd, shEnd, _, hTot', hntE, hnpE, hpcE,
    by rw [hregE .x2 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2F],
    by rw [hregE .x3 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h3F],
    himE, hstE, by rw [hfifE]; exact hEmpF, fun f' hf' => by rw [hfifE]; exact hOthF f' hf',
    hevE.trans hevF, hfevE.trans hfevF⟩

/-- Exact secret-independent PC trace of `.Lcmd_store` (`0x160 → 0x06c`). -/
noncomputable def c2CmdStorePcs (buf : Bool) : List (BitVec 32) :=
  [0x160#32, 0x164#32] ++ (if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32]
    else [0x0e4#32, 0x0ec#32, 0x0ee#32]) ++
  [0x168#32] ++
  ((List.range 128).map fun _ => [0x16c#32, 0x170#32, 0x172#32, 0x174#32]).flatten ++
  [0x178#32]

/-- **`.Lcmd_store` (`0x160 → 0x06c`) Full 128-Word `Core2StreamExec` Spec:**
Streams all 128 words of `POLY{0,1}` (`buf`) out through `FIFO2` (host-draining 1 word per step,
depth `≤ 1 < bioFifoDepth`), preserving stack, `FIFO3`, `eventBits`, and `Core2ImemLoaded`. -/
theorem core2_cmd_store_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st : Fin 392 → BitVec 32} {arg : BitVec 32}
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0x160#32)
    (hx2 : c₀.regs.get .x2 = 0x09e0#32) (hx3 : c₀.regs.get .x3 = 3329#32)
    (hx12 : c₀.regs.get .x12 = arg)
    (him : Core2ImemLoaded sh₀.imems)
    (hst : readBioWords 2 sh₀ 0x09e0#32 392 = List.ofFn st)
    (hempty2 : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    let buf := (arg &&& 1#32) != 0#32
    ∃ c₁ sh₁ ops,
      Core2StreamExec c₀ sh₀ c₁ sh₁ [] (c2PolyWords st buf) ops (c2CmdStorePcs buf) ∧
      c₁.trapped = false ∧ c₁.pendingWb = none ∧ c₁.pc = 0x06c#32 ∧
      c₁.regs.get .x2 = 0x09e0#32 ∧ c₁.regs.get .x3 = 3329#32 ∧
      Core2ImemLoaded sh₁.imems ∧
      readBioWords 2 sh₁ 0x09e0#32 392 = List.ofFn st ∧
      (sh₁.fifos.get ⟨2, by decide⟩).entries = [] ∧
      (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  let buf := (arg &&& 1#32) != 0#32
  let base := polyBufWordOff buf
  have hBufAddr : polyBufAddr buf = 0x09e0#32 + BitVec.ofNat 32 (4 * base) :=
    (show ∀ b : Bool, polyBufAddr b = 0x09e0#32 +
      BitVec.ofNat 32 (4 * polyBufWordOff b) by decide) buf
  have hBufEnd : polyBufAddr buf + 512#32 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
    (show ∀ b : Bool, polyBufAddr b + 512#32 =
      0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff b + 128)) by decide) buf
  have hBaseLe : base + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  have hx2' : c₀.toScratchRegFile.get .x2 = 0x09e0#32 := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx2
  have hx3' : c₀.toScratchRegFile.get .x3 = 3329#32 := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx3
  have hx12' : c₀.toScratchRegFile.get .x12 = arg := by
    rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]; exact hx12
  have h1Imm : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have p0 := c2_step_imm (d := ⟨c₀.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x10)
    (v := arg &&& 1#32) (by decide) (c2_fd 0x160 4 ⟨.ANDI .x10 .x12 (.int64 1)⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x12, 1, rfl, by rw [hx12', h1Imm]⟩)))))
  let r1 := c₀.toScratchRegFile.set .x10 (arg &&& 1#32)
  have p1 := c2_step_jal (d := ⟨r1, mkCore2Mem st, {}⟩) (tgt := 0x0e4) (by decide) (by decide)
    (by decide) (c2_fd 0x164 4 ⟨.JAL .x26 (.int64 (-128))⟩ (by decide)) (by decide)
  let r2 := r1.set .x26 0x168#32
  have h10Eq : r2.get .x10 = if buf then 1#32 else 0#32 := by
    dsimp only [r2, r1, buf]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
    have hBit : (arg &&& 1#32).toNat < 2 := by wnf_omega
    by_cases h0 : arg &&& 1#32 = 0#32
    · simp [h0]
    · have h1 : arg &&& 1#32 = 1#32 := by
        apply BitVec.eq_of_toNat_eq; have hne : (arg &&& 1#32).toNat ≠ 0 := by
          intro hz; exact h0 (BitVec.eq_of_toNat_eq hz)
        simp only [BitVec.toNat_ofNat]; omega
      simp [h1]
  have p2 := c2_get_buf_ptr_spec (regs := r2) (st := st) (csrs := {}) (buf := buf) (ra := 0x168#32)
    (by dsimp only [r2, r1]; repeat rw [RegFile.get_set_of_ne _ (by decide)]
        exact hx2')
    h10Eq (RegFile.get_set_same _ (by decide) _) (by decide)
  let r3 := r2.set .x10 (polyBufAddr buf)
  have p3 := c2_step_imm (d := ⟨r3, mkCore2Mem st, {}⟩) (rd := .x11)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128))) (by decide)
    (c2_fd 0x168 4 ⟨.ADDI .x11 .x10 (.int64 512)⟩ (by decide))
    (Or.inl ⟨.x10, 512, rfl, by rw [RegFile.get_set_same _ (by decide)]; exact hBufEnd.symm⟩)
  let r4 := r3.set .x11 (0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)))
  have hPreSafe : C2LeakSafe
      ((([.fetch 0x160#32 4] ++ [.fetch 0x164#32 4, .jump]) ++ c2GetBufPtrLeak buf 0x168#32) ++
        [.fetch 0x168#32 4]) :=
    c2LeakSafe_append (c2LeakSafe_append (c2LeakSafe_check_events _ (by decide +kernel))
      (c2GetBufPtrLeak_safe buf 0x168#32)) (c2LeakSafe_check_events _ (by decide +kernel))
  obtain ⟨cA, shA, hExA, hntA, hnpA, hpcA, hregA, _, _, himA, hstA, hfifA, hevA, hfevA⟩ :=
    c2Reach_to_coreIoExec (by decide) (by decide) (by decide) hnt hnp hpc him hst
      (((p0.trans p1).trans p2).trans p3) hPreSafe
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun k c sh =>
    c.trapped = false ∧ c.pendingWb = none ∧
    c.pc = BitVec.ofNat 32 (if k = 128 then 0x178 else 0x16c) ∧
    c.regs.get .x2 = 0x09e0#32 ∧ c.regs.get .x3 = 3329#32 ∧
    c.regs.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + k)) ∧
    c.regs.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) ∧
    Core2ImemLoaded sh.imems ∧
    readBioWords 2 sh 0x09e0#32 392 = List.ofFn st ∧
    (sh.fifos.get ⟨2, by decide⟩).entries = [] ∧
    (∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh.fifos.get f' = sh₀.fifos.get f') ∧
    sh.eventBits = sh₀.eventBits ∧ sh.fifoEvents = sh₀.fifoEvents
  have hInit : Inv 0 cA shA :=
    ⟨hntA, hnpA, hpcA,
      by rw [hregA .x2 (by decide)]; dsimp only [r4, r3, r2, r1]
         repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx2',
      by rw [hregA .x3 (by decide)]; dsimp only [r4, r3, r2, r1]
         repeat rw [RegFile.get_set_of_ne _ (by decide)]
         exact hx3',
      by rw [hregA .x10 (by decide)]; dsimp only [r4]
         rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
                                           hBufAddr]; simp,
      by rw [hregA .x11 (by decide)]; exact RegFile.get_set_same _ (by decide) _,
      himA, hstA, by rw [hfifA]; exact hempty2, fun f' _ => by rw [hfifA], hevA, hfevA⟩
  obtain ⟨cL, shL, hInvL, hLoopS⟩ := core2StreamExec_loop (n := 128) (Inv := Inv)
    (inF := fun _ => [])
    (outF := fun k => [(c2PolyWords st buf).getD k 0#32])
    (opsF := fun k => [.fifoPush ⟨2, by decide⟩ ((c2PolyWords st buf).getD k 0#32)])
    (pcsF := fun _ => [0x16c#32, 0x170#32, 0x172#32, 0x174#32])
    hInit fun k hk c sh hs => by
      rcases hs with ⟨hntK, hnpK, hpcK, h2K, h3K, h10K, h11K, himK, hstK, hEmpK, hOthK, hevK, hfevK⟩
      simp only [show k ≠ 128 by omega, ↓reduceIte] at hpcK
      let ik : Fin 392 := ⟨base + k, by omega⟩
      have hWget : (c2PolyWords st buf).getD k 0#32 = st ik := c2PolyWords_getD st buf hk
      have q0 := c2_step_lw_stack (regs := c.toScratchRegFile) (st := st) (csrs := {}) (idx := ik)
        (by decide) (c2_fd 0x16c 4 ⟨.LW .x15 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10K]; simp [ik])
      obtain ⟨c1, sh1, hEx1, hnt1, hnp1, hpc1, hreg1, _, _, him1, hst1, hfif1, hev1, hfev1⟩ :=
        c2Reach_to_coreIoExec (core₀ := c) (sh₀ := sh) (by decide) (by decide) (by decide)
          hntK hnpK hpcK himK hstK q0
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons trivial c2LeakSafe_nil))
      have h15_1 : c1.regs.get .x15 = st ik := by
        rw [hreg1 .x15 (by decide), RegFile.get_set_same _ (by decide)]
      have hPush := fun clk => core2_io_fifoPush2 (c := c1) (sh := sh1) (pc := 0x170) (sz := 2)
        (rs := .x15) (es := []) (ins := ⟨.ADD .x18 .x0 .x15⟩) clk hnt1 hnp1 hpc1 him1 (by decide)
        (Or.inr rfl) (by decide) (by rw [hfif1]; exact hEmpK) (by decide)
      let c2 : BioCoreState :=
        { c1 with pc := ((BitVec.ofNat 32 0x170 &&& ~~~1#32) + 2#32) &&& ~~~1#32 }
      let sh2 : BioSharedState :=
        { sh1 with fifos := sh1.fifos.set ⟨2, by decide⟩ ((sh1.fifos.get ⟨2,
                                                   by decide⟩).push (c1.regs.get .x15)) }
      have hEnt2 : (sh2.fifos.get ⟨2, by decide⟩).entries = [st ik] :=
        (hPush 0#30).2.2.1.trans (by rw [h15_1]; rfl)
      let sh2D : BioSharedState :=
        { sh2 with fifos := sh2.fifos.set ⟨2, by decide⟩ ((sh2.fifos.get ⟨2, by decide⟩).pop.2) }
      have hDrain : Core2StreamExec c2 sh2 c2 sh2D [] [st ik] [] [] :=
        Core2StreamExec.hostDrain2 hEnt2
      have hEmp2D : (sh2D.fifos.get ⟨2, by decide⟩).entries = [] := by
        dsimp only [sh2D]; rw [Vec4.get_set_same]
        cases hA : sh2.fifos.get ⟨2, by decide⟩ with
        | mk es _ => simp only [hA] at hEnt2; simp [BioFifo.pop, hEnt2]
      have hOth2D : ∀ f' : FifoId, f' ≠ ⟨2, by decide⟩ → sh2D.fifos.get f' = sh₀.fifos.get f' :=
        fun f' hf' => by
          dsimp only [sh2D]; rw [Vec4.get_set_of_ne _ hf'.symm]
          rw [(hPush 0#30).2.2.2.1 f' hf', hfif1, hOthK f' hf']
      -- Increment + branch (`0x172..0x174`)
      have h2_10 : c2.toScratchRegFile.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + k)) := by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
        dsimp only [c2]; rw [hreg1 .x10 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h10K]
      have h2_11 : c2.toScratchRegFile.get .x11 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
        by
        rw [BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
        dsimp only [c2]; rw [hreg1 .x11 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h11K]
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1)))
      have hAdd10 : (0x09e0#32 + BitVec.ofNat 32 (4 * (base + k))) + 4#32 = n10 := by
        dsimp only [n10]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have q1 := c2_step_imm (d := ⟨c2.toScratchRegFile, mkCore2Mem st, {}⟩) (rd := .x10)
        (v := n10) (by decide) (c2_fd 0x172 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x10, 4, rfl, by rw [h2_10]; exact hAdd10.symm⟩)
      let rq1 := c2.toScratchRegFile.set .x10 n10
      have hbne : (rq1.get .x10 != rq1.get .x11) = decide (k + 1 ≠ 128) := by
        dsimp only [rq1]
        rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), h2_11]
        dsimp only [n10]
        by_cases he : k + 1 = 128
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have q2 := c2_step_branch (d := ⟨rq1, mkCore2Mem st, {}⟩) (tgt := 0x16c)
        (taken := decide (k + 1 ≠ 128)) (by decide) (by decide) (by decide)
        (c2_fd 0x174 4 ⟨.BNE .x10 .x11 (.int64 (-8))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x11, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (k + 1 ≠ 128) = true then 0x16c else 0x174 + 4) =
          if k + 1 = 128 then 0x178 else 0x16c := by by_cases h : k + 1 = 128 <;> simp [h]
      rw [hPcIf] at q2
      obtain ⟨c3, sh3, hEx3, hnt3, hnp3, hpc3, hreg3, _, _, him3, hst3, hfif3, hev3, hfev3⟩ :=
        c2Reach_to_coreIoExec (core₀ := c2) (sh₀ := sh2D) (by decide) (by decide)
          (by split <;> decide) hnt1 hnp1 (by dsimp only [c2]; decide) him1 hst1 (q1.trans q2)
          (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
            (c2LeakSafe_cons (isCore2PurePc_of_check (by decide +kernel))
              (c2LeakSafe_cons trivial c2LeakSafe_nil)))
      refine ⟨c3, sh3, ⟨hnt3, hnp3, hpc3, ?_, ?_, ?_, ?_, him3, hst3,
        by rw [hfif3]; exact hEmp2D, fun f' hf' => by rw [hfif3]; exact hOth2D f' hf',
        hev3.trans (hev1.trans hevK), hfev3.trans (hfev1.trans hfevK)⟩, ?_⟩
      · rw [hreg3 .x2 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
        dsimp only [c2]; rw [hreg1 .x2 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2K]
      · rw [hreg3 .x3 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide)]
        dsimp only [c2]; rw [hreg1 .x3 (by decide), RegFile.get_set_of_ne _ (by decide),
          BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h3K]
      · rw [hreg3 .x10 (by decide), RegFile.get_set_same _ (by decide)]
      · rw [hreg3 .x11 (by decide), RegFile.get_set_of_ne _ (by decide), h2_11]
      · have hB1 := Core2StreamExec.coreBurst hEx1 core2SafeOps_nil
        have hB2 := Core2StreamExec.coreBurst (pcs := [c1.pc]) (fun clks hcl => by
          rcases clks with _ | ⟨clk, _ | _⟩
          · simp at hcl
          · exact (hPush clk).1
          · simp at hcl) (hPush 0#30).2.1
        have hB3 := Core2StreamExec.coreBurst hEx3 core2SafeOps_nil
        have hS := ((hB1.trans hB2).trans hDrain).trans hB3
        have hpc1' : c1.pc = 0x170#32 := hpc1
        have hExEq : Core2StreamExec c sh c3 sh3 [] [st ik]
            [.fifoPush ⟨2, by decide⟩ (st ik)] [0x16c#32, 0x170#32, 0x172#32, 0x174#32] := by
          simpa only [h15_1, hpc1', fetchPcsOfLeak, List.nil_append, List.append_nil,
            List.cons_append, List.append_assoc] using hS
        rwa [hWget]
  rcases hInvL with ⟨hntF, hnpF, hpcF, h2F, h3F, _, _, himF, hstF, hEmpF, hOthF, hevF, hfevF⟩
  simp only [↓reduceIte] at hpcF
  have hJmp := c2_step_jal (d := ⟨cL.toScratchRegFile, mkCore2Mem st, {}⟩) (tgt := 0x06c)
    (by decide) (by decide) (by decide) (c2_fd 0x178 4 ⟨.JAL .x0 (.int64 (-268))⟩ (by decide))
    (by decide)
  rw [RegFile.set_x0] at hJmp
  obtain ⟨cEnd, shEnd, hExEnd, hntE, hnpE, hpcE, hregE, _, _, himE, hstE, hfifE, hevE, hfevE⟩ :=
    c2Reach_to_coreIoExec (core₀ := cL) (sh₀ := shL) (by decide) (by decide) (by decide)
      hntF hnpF hpcF himF hstF hJmp (c2LeakSafe_check_events _ (by decide +kernel))
  have hLenP : (c2PolyWords st buf).length = 128 := by
    unfold c2PolyWords c2StackSlice; exact List.length_ofFn
  have hOutEq : ((List.range 128).map fun k => [(c2PolyWords st buf).getD k 0#32]).flatten =
      c2PolyWords st buf := by
    have hfl : ∀ l : List Nat,
        (l.map fun j => [(c2PolyWords st buf).getD j 0#32]).flatten =
        l.map fun j => (c2PolyWords st buf).getD j 0#32 := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ihtl => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ihtl]
    rw [hfl]
    apply List.ext_getElem (by rw [List.length_map, List.length_range, hLenP])
    intro k hk _
    have hk128 : k < 128 := by rw [List.length_map, List.length_range] at hk; exact hk
    rw [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hLenP]; exact hk128)]
    rfl
  have hInNil : ((List.range 128).map fun _ : Nat => ([] : List (FifoId × BitVec 32))).flatten =
    [] := by
    decide
  have hPrePcs : fetchPcsOfLeak
      ((([.fetch 0x160#32 4] ++ [.fetch 0x164#32 4, .jump]) ++ c2GetBufPtrLeak buf 0x168#32) ++
        [.fetch 0x168#32 4]) =
      [0x160#32, 0x164#32] ++ (if buf then [0x0e4#32, 0x0e8#32, 0x0ea#32]
        else [0x0e4#32, 0x0ec#32, 0x0ee#32]) ++ [0x168#32] := by
    cases buf <;> decide
  have hTot := ((Core2StreamExec.coreBurst hExA core2SafeOps_nil).trans hLoopS).trans
    (Core2StreamExec.coreBurst hExEnd core2SafeOps_nil)
  have hTot' : Core2StreamExec c₀ sh₀ cEnd shEnd [] (c2PolyWords st buf)
      ([] ++ ((List.range 128).map fun k => [.fifoPush ⟨2,
        by decide⟩ ((c2PolyWords st buf).getD k 0#32)]).flatten ++ [])
      (c2CmdStorePcs buf) := by
    rw [hPrePcs, hOutEq, hInNil] at hTot
    simpa only [c2CmdStorePcs, fetchPcsOfLeak, List.nil_append, List.append_nil,
      List.append_assoc] using hTot
  exact ⟨cEnd, shEnd, _, hTot', hntE, hnpE, hpcE,
    by rw [hregE .x2 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h2F],
    by rw [hregE .x3 (by decide), BioCoreState.toScratchRegFile_get_lt16 _ (by decide), h3F],
    himE, hstE, by rw [hfifE]; exact hEmpF, fun f' hf' => by rw [hfifE]; exact hOthF f' hf',
    hevE.trans hevF, hfevE.trans hfevF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
