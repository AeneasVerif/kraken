/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBm
import Kraken.RISCV.Regs

/-!
# Core 0 Command 7 `.L_cmd_samplentt_mac` (`MlKem3Prod.Core0CmdsSample`)

Zero-Kraken-TCB `Core0HostExec` verification for CMD 7 `.L_cmd_samplentt_mac` (`0x73c..0x7c0`),
which rejection-samples 256 canonical (`< 3329`) 12-bit coefficients from a host-fed SHAKE-128
XOF word stream (`nwords` words on `FIFO0`), executes `.L_bm_pair` for all 128 pairs
(`mac = arg >>> 16`), drains all remaining XOF words in `.L_sn_drain`, and returns to
`.L_cmd_loop` (`0x020`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Pure Rejection-Sampling + BaseMul-MAC Recurrence -/

/-- State of `.L_cmd_samplentt_mac` at `.L_sn_lp` (`0x754`). -/
structure SampleNttState where
  pA : List (BitVec 32)
  idx : Nat
  a0 : Option Nat
  bb : BitVec 32
  nb : Nat
  remW : Nat
  ws : List (BitVec 32)

/-- PC trace of a single `.L_sn_lp` (`0x754`) iteration. -/
noncomputable def sampleNttStepPcs (macZero : Bool) (idx nb : Nat) (cand : BitVec 32)
  (hasA0 : Bool) :
    List (BitVec 32) :=
  [0x754#32, 0x758#32] ++
  (if nb < 12 then
    [0x75c#32, 0x75e#32, 0x760#32, 0x762#32, 0x764#32, 0x768#32,
     0x76c#32, 0x770#32, 0x774#32, 0x778#32, 0x77c#32]
   else [0x780#32, 0x784#32, 0x786#32]) ++
  [0x788#32, 0x78c#32, 0x790#32] ++
  if 3329 ≤ cand.toNat then []
  else if !hasA0 then [0x794#32, 0x7bc#32, 0x7be#32]
  else [0x794#32, 0x798#32] ++ fetchPcsOfLeak (bmPairLeak 0x79c#32 idx macZero) ++
    [0x79c#32, 0x79e#32, 0x7a0#32, 0x7a2#32, 0x7a4#32, 0x7a8#32]

/-- Single step of `.L_sn_lp` returning `(nextState, pcs, done)`. -/
noncomputable def sampleNttStep (mac : BitVec 32) (vecBuf : List (BitVec 32)) (s : SampleNttState) :
    SampleNttState × List (BitVec 32) × Bool :=
  let (cand, bb1, nb1, remW1, ws1) :=
    if s.nb < 12 then
      match s.ws with
      | [] => (0#32, s.bb, s.nb, s.remW, [])
      | w :: rest =>
        ((s.bb ||| (w <<< s.nb)) &&& 0xfff#32, w >>> (12 - s.nb), s.nb + 20, s.remW - 1, rest)
    else
      (s.bb &&& 0xfff#32, s.bb >>> 12, s.nb - 12, s.remW, s.ws)
  let pcs := sampleNttStepPcs (mac == 0#32) s.idx s.nb cand s.a0.isSome
  if 3329 ≤ cand.toNat then
    ({ s with bb := bb1, nb := nb1, remW := remW1, ws := ws1 }, pcs, false)
  else
    match s.a0 with
    | none =>
      ({ s with a0 := some cand.toNat, bb := bb1, nb := nb1, remW := remW1, ws := ws1 }, pcs, false)
    | some a0 =>
      let pA' := bmPairUpdate mac a0 cand.toNat s.idx s.pA vecBuf
      ({ pA := pA', idx := s.idx + 1, a0 := none, bb := bb1, nb := nb1, remW := remW1, ws := ws1 },
       pcs, s.idx + 1 == 128)

/-- Fuel-bounded execution of `.L_sn_lp`, returning `(finalState, loopPcs, completed)`. -/
noncomputable def sampleNttRun (mac : BitVec 32) (vecBuf : List (BitVec 32)) :
    Nat → SampleNttState → SampleNttState × List (BitVec 32) × Bool
  | 0, s => (s, [], false)
  | fuel + 1, s =>
    let (s', pcs1, done) := sampleNttStep mac vecBuf s
    if done then (s', pcs1, true)
    else
      let (sF, pcsR, ok) := sampleNttRun mac vecBuf fuel s'
      (sF, pcs1 ++ pcsR, ok)

def sampleNttDrainPcs : Nat → List (BitVec 32)
  | 0 => [0x7ac#32, 0x7b0#32]
  | n + 1 => [0x7ac#32, 0x7b0#32, 0x7b4#32, 0x7b6#32, 0x7b8#32, 0x7ba#32] ++ sampleNttDrainPcs n

/-- Exact PC trace of CMD 7 `.L_cmd_samplentt_mac` (`0x73c..0x7c0`). -/
noncomputable def c0CmdSampleNttMacPcs (arg : BitVec 32) (polyA vecBuf ws : List (BitVec 32))
  (fuel : Nat) :
    List (BitVec 32) :=
  let mac := arg >>> 16
  let nwords := (arg &&& c0Mask16).toNat
  let init : SampleNttState :=
    { pA := polyA, idx := 0, a0 := none, bb := 0#32, nb := 0, remW := nwords, ws := ws }
  let (sF, lpPcs, _) := sampleNttRun mac vecBuf fuel init
  [0x73c#32, 0x73e#32, 0x740#32, 0x744#32, 0x748#32, 0x74a#32,
   0x74c#32, 0x74e#32, 0x750#32, 0x752#32] ++ lpPcs ++ sampleNttDrainPcs sF.remW

/-- Valid-stream predicate: `fuel` steps of `sampleNttRun` complete all 128 pairs without
underflowing `ws` (`remW` always tracks `ws.length`). -/
def SampleNttValid (mac : BitVec 32) (vecBuf : List (BitVec 32)) :
    Nat → SampleNttState → Prop
  | 0, _ => False
  | fuel + 1, s =>
    s.idx < 128 ∧ s.nb < 32 ∧ s.ws.length = s.remW ∧ s.remW < 65536 ∧
    (∀ a, s.a0 = some a → a < 3329) ∧
    (s.nb < 12 → s.ws ≠ []) ∧
    let (s', _, done) := sampleNttStep mac vecBuf s
    done = true ∨ SampleNttValid mac vecBuf fuel s'

/-! ## 2. Single-Step `.L_sn_lp` & Drain Loop `.L_sn_drain` Execution -/

private def optA0Bv : Option Nat → BitVec 32
  | none => 0xffffffff#32
  | some a => BitVec.ofNat 32 a

private theorem c0_samplentt_fetch12_exec {c : BioCoreState} {sh : BioSharedState}
    {st vecBuf rest : List (BitVec 32)} {s : SampleNttState}
    (hs : Core0SramState c sh st s.pA vecBuf) (hreg : Core0RegInv c.regs)
    (hnb : s.nb < 32) (hwsL : s.ws.length = s.remW) (hremLt : s.remW < 65536)
    (hne : s.nb < 12 → s.ws ≠ [])
    (hst2 : st[2]'(by have := hs.2.2.2.1; omega) = BitVec.ofNat 32 s.remW)
    (hpc : c.pc = 0x754#32)
    (hx13 : c.regs.X13 = s.bb) (hx26 : c.gpioMask = BitVec.ofNat 32 s.nb)
    (hx27 : c.eventMask = BitVec.ofNat 32 s.idx)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = s.ws ++ rest) :
    ∃ (cM : BioCoreState) (shM : BioSharedState) (rawV bb1 : BitVec 32) (nb1 remW1 : Nat)
      (ws1 : List (BitVec 32)) (opsM : List BioIoOp),
      Core0HostExec c sh cM shM opsM
        ([0x754#32, 0x758#32] ++
          if s.nb < 12 then
            [0x75c#32, 0x75e#32, 0x760#32, 0x762#32, 0x764#32, 0x768#32,
             0x76c#32, 0x770#32, 0x774#32, 0x778#32, 0x77c#32]
          else [0x780#32, 0x784#32, 0x786#32]) ∧
      Core0SramState cM shM (st.set 2 (BitVec.ofNat 32 remW1)) s.pA vecBuf ∧
      Core0RegInv cM.regs ∧ cM.pc = 0x788#32 ∧
      cM.regs.X10 = rawV ∧ cM.regs.X13 = bb1 ∧ cM.gpioMask = BitVec.ofNat 32 nb1 ∧
      (∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13] → cM.regs.get r = c.regs.get r) ∧
      cM.eventMask = BitVec.ofNat 32 s.idx ∧
      (shM.fifos.get ⟨0, by decide⟩).entries = ws1 ++ rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shM.fifos.get fid = sh.fifos.get fid) ∧
      shM.eventBits = sh.eventBits ∧ shM.fifoEvents = sh.fifoEvents ∧
      (opsM = if s.nb < 12 then
        match s.ws with | w :: _ => [.fifoPop ⟨0, by decide⟩ w] | [] => []
        else []) ∧
      ((rawV &&& 0xfff#32, bb1, nb1, remW1, ws1) =
        if s.nb < 12 then
          match s.ws with
          | [] => (0#32, s.bb, s.nb, s.remW, [])
          | w :: wr =>
            ((s.bb ||| (w <<< s.nb)) &&& 0xfff#32, w >>> (12 - s.nb), s.nb + 20, s.remW - 1, wr)
        else (s.bb &&& 0xfff#32, s.bb >>> 12, s.nb - 12, s.remW, s.ws)) := by
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  have hsge : (!((BitVec.ofNat 32 s.nb).slt 12#32)) = decide (12 ≤ s.nb) := by
    simp only [BitVec.slt, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : s.nb < 2 ^ 32), show (12#32 : BitVec 32).toNat = 12 from rfl]
    have h1 : Int.bmod ((s.nb : Nat) : Int) (2 ^ 32) = ((s.nb : Nat) : Int) := by
      rw [Int.bmod_def]; split <;> omega
    have h2 : Int.bmod ((12 : Nat) : Int) (2 ^ 32) = 12 := by decide
    rw [h1, h2]; by_cases h : 12 ≤ s.nb <;> (simp [h]; omega)
  let brPc : BitVec 32 := if s.nb < 12 then 0x75c#32 else 0x780#32
  obtain ⟨cB, shB, stB, pB, vbB, rfB, hBr, hsB, hpcB, hregB, hgpB, hevB,
      ⟨hstB, hpB, hvbB, hBx5, hBpres⟩, hfB, heB, hfeB⟩ :=
    c0_lift_subr_pcs (lo := 0x754) (hi := 0x75c) (pc₀ := 0x754) (ra := brPc)
      (L := [.fetch 0x754#32 4, .fetch 0x758#32 4, .branch (decide (12 ≤ s.nb))])
      (fun rf st' p' vb' => st' = st ∧ p' = s.pA ∧ vb' = vecBuf ∧ rf.get .x5 = 12#32 ∧
        ∀ r : Reg, r ≠ .x5 → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide : ([0x754#32, 0x758#32].all c0PcPure) =
        true) pc
        (by simpa [fetchPcsOfLeak] using hpc'))
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx26' : dr.get .x26 = BitVec.ofNat 32 s.nb := by
          rw [hregs, c.toScratchRegFile_get_x26]
          exact hx26
        bct_step ⟨.ADDI .x5 .x0 (.int64 12)⟩
        rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 12) = 12#32 by decide]
        bct_step ⟨.BGE .x26 .x5 (.int64 40)⟩; rw [hx26', hsge]
        by_cases hlt : s.nb < 12
        · simp only [show decide (12 ≤ s.nb) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
            Kraken.Effects.All]
          refine .done _ ⟨by
            simp only [brPc, hlt,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x75c (by decide)).symm,
            ⟨st, s.pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
            by simp⟩
        · simp only [show decide (12 ≤ s.nb) = true by simp; omega, ↓reduceIte]
          bct_jmp 0x758 0x75c 40 0x780
          refine .done _ ⟨by
            simp only [brPc, hlt,
              ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x780 (by decide)).symm,
            ⟨st, s.pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
            by simp⟩)
  rw [hstB, hpB, hvbB] at hsB
  have hBrc : ∀ r : Reg, r.toNat < 16 → r ≠ .x5 → cB.regs.get r = c.regs.get r := fun r hr h5 => by
    rw [hregB r hr, hBpres r h5, c.toScratchRegFile_get_lt16 hr]
  have hBgp : cB.gpioMask = BitVec.ofNat 32 s.nb := by
    rw [hgpB, hBpres .x26 (by decide), c.toScratchRegFile_get_x26]; exact hx26
  have hBev : cB.eventMask = BitVec.ofNat 32 s.idx := by
    rw [hevB, hBpres .x27 (by decide), c.toScratchRegFile_get_x27]; exact hx27
  by_cases hlt : s.nb < 12
  · cases hwsC : s.ws with
    | nil => exact absurd hwsC (hne hlt)
    | cons w wsRest =>
      have hremPos : 1 ≤ s.remW := by rw [hwsC] at hwsL; simp at hwsL; omega
      have hpcB' : cB.pc = 0x75c#32 := by simpa [brPc, hlt] using hpcB
      obtain ⟨dP, hdecP, hszP, hopP, hwfP⟩ := c0_bioDecode_spec hsB.2.2.1 0x75c 2
        (.ADD .x6 .x0 .x16) (Or.inl rfl) (by decide) (by decide) (by decide)
      rw [← hpcB'] at hdecP
      let cP : BioCoreState := { setBioScratch cB .x6 w with pc := 0x75e#32 }
      let shP : BioSharedState :=
        { shB with fifos := shB.fifos.set ⟨0, by decide⟩ (shB.fifos.get ⟨0, by decide⟩).pop.2 }
      have hPop : ∀ clk, CoreIoExec 0 cB shB [clk] cP shP [.fifoPop ⟨0, by decide⟩ w] [0x75c#32] :=
        fun clk => by
          have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x6) (isAdd := true) clk
            hsB.1 hsB.2.1 hdecP hwfP (by simpa [fifoReg] using hopP) (by decide) (by decide)
            (by rw [hfB, hf0, hwsC]; rfl)
          rw [hpcB', hszP, show ((0x75c#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
            0x75e#32 by decide] at h
          exact h
      have hsP : Core0SramState cP shP st s.pA vecBuf :=
        ⟨hsB.1, hsB.2.1, hsB.2.2.1, hstL, hpL, hvL,
         hsB.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2⟩
      have hremSub : BitVec.ofNat 32 s.remW + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
          BitVec.ofNat 32 (s.remW - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (BitVec.setWidth 32 (Int64.toBitVec (-1))).toNat = 2 ^ 32 - 1 by decide]; omega
      have hsh1 : (BitVec.ofNat 32 s.nb).toNat % 32 = s.nb := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s.nb < 2 ^ 32), Nat.mod_eq_of_lt hnb]
      have hsub1 : (12#32 : BitVec 32) - BitVec.ofNat 32 s.nb = BitVec.ofNat 32 (12 - s.nb) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hsh2 : (BitVec.ofNat 32 (12 - s.nb)).toNat % 32 = 12 - s.nb := by
        rw [BitVec.toNat_ofNat]
        omega
      have hsub2 : (32#32 : BitVec 32) - BitVec.ofNat 32 (12 - s.nb) = BitVec.ofNat 32 (s.nb +
        20) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      let st' := st.set 2 (BitVec.ofNat 32 (s.remW - 1))
      obtain ⟨cM, shM, stM, pM, vbM, rfM, hRef, hsM, hpcM, hregM, hgpM, hevM,
          ⟨hstM, hpM, hvbM, hMx10, hMx13, hMx26, hMpres⟩, hfM, heM, hfeM⟩ :=
        c0_lift_subr_pcs (lo := 0x75e) (hi := 0x780) (pc₀ := 0x75e) (ra := 0x788#32)
          (L := [.fetch 0x75e#32 2, .load (c0StackBase + 8#32) .W32, .fetch 0x760#32 2,
                 .fetch 0x762#32 2, .store (c0StackBase + 8#32) .W32, .fetch 0x764#32 4,
                 .fetch 0x768#32 4, .fetch 0x76c#32 4, .fetch 0x770#32 4, .fetch 0x774#32 4,
                 .fetch 0x778#32 4, .fetch 0x77c#32 4, .jump])
          (fun rf st1' p' vb' => st1' = st' ∧ p' = s.pA ∧ vb' = vecBuf ∧
            rf.get .x10 = s.bb ||| (w <<< s.nb) ∧ rf.get .x13 = w >>> (12 - s.nb) ∧
            rf.get .x26 = BitVec.ofNat 32 (s.nb + 20) ∧
            ∀ r : Reg, r.toNat ∉ [7, 10, 13, 26] → rf.get r = cP.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x75e#32, 0x760#32, 0x762#32, 0x764#32, 0x768#32, 0x76c#32, 0x770#32, 0x774#32,
              0x778#32, 0x77c#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
          hsP rfl
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx2' : dr.get .x2 = c0StackBase := by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              exact (hBrc .x2 (by decide) (by decide)).trans hreg.1
            have hx5' : dr.get .x5 = 12#32 := by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              exact (hregB .x5 (by decide)).trans hBx5
            have hx6' : dr.get .x6 = w := by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              rfl
            have hx13' : dr.get .x13 = s.bb := by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              exact (hBrc .x13 (by decide) (by decide)).trans hx13
            have hx26' : dr.get .x26 = BitVec.ofNat 32 s.nb := by
              rw [hregs, cP.toScratchRegFile_get_x26]
              exact hBgp
            bct_step ⟨.LW .x7 ⟨.x2, .int64 8⟩⟩
            rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
              words32_load32_sep (ws := st) (base := c0StackBase) (i := 2)
                (by omega) (by omega) (by decide) (by decide) (by ecancel), hst2]
            bct_step ⟨.ADDI .x7 .x7 (.int64 (-1))⟩; rw [hremSub]
            bct_step ⟨.SW .x7 ⟨.x2, .int64 8⟩⟩
            rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
            refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 2)
              (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
            have hdm1' : dm1 =⋆ Eq ((words32ToBytes st').At c0StackBase) ⋆
                (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
                  (Eq ((words32ToBytes s.pA).At c0PolyABase) ⋆
                    (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) :=
                      hdm1
            bct_step ⟨.SLL .x7 .x6 .x26⟩; rw [hx6', hx26', hsh1]
            bct_step ⟨.OR .x10 .x13 .x7⟩; rw [hx13']
            bct_step ⟨.SUB .x7 .x5 .x26⟩; rw [hx5', hx26', hsub1]
            bct_step ⟨.SRL .x13 .x6 .x7⟩; rw [hx6', hsh2]
            bct_step ⟨.ADDI .x26 .x0 (.int64 32)⟩
            rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 32) = 32#32 by decide]
            bct_step ⟨.SUB .x26 .x26 .x7⟩; rw [hsub2]
            bct_step ⟨.JAL .x0 (.int64 12)⟩
            bct_jmp 0x77c 0x780 12 0x788
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x788 (by decide)).symm,
              ⟨st', s.pA, vecBuf, by simp [st', hstL], hpL, hvL, by ecancel, rfl, rfl, rfl,
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                by simp [RegFile.get_set_same],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, by simp⟩)
      rw [hstM, hpM, hvbM] at hsM
      have hMrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13] → cM.regs.get r =
        c.regs.get r :=
        fun r hr hnm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
          rw [hregM r hr, hMpres r (by simp [hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2]; omega),
            cP.toScratchRegFile_get_lt16 hr]
          have hPc : cP.regs.get r = cB.regs.get r := by
            cases r <;> first | rfl | exact absurd rfl hnm.2.1 | exact absurd hr (by decide)
          rw [hPc, hBrc r hr (reg_ne_of_toNat_ne hnm.1)]
      refine ⟨cM, shM, s.bb ||| (w <<< s.nb), w >>> (12 - s.nb), s.nb + 20, s.remW - 1, wsRest,
        [.fifoPop ⟨0, by decide⟩ w],
        by
          simpa [hlt, fetchPcsOfLeak] using ((Core0HostExec.of_coreIoExec hBr).trans
            (Core0HostExec.of_single hPop)).trans (Core0HostExec.of_coreIoExec hRef),
        hsM, core0RegInv_of_pres hreg hMrc (by decide) (by decide) (by decide) (by decide)
          (by decide),
        hpcM, (hregM .x10 (by decide)).trans hMx10, (hregM .x13 (by decide)).trans hMx13,
        hgpM.trans hMx26, hMrc,
        by rw [hevM, hMpres .x27 (by decide), cP.toScratchRegFile_get_x27]; exact hBev,
        by rw [hfM]; dsimp only [shP]; rw [Vec4.get_set_same, hfB]
           cases hf : sh.fifos.get ⟨0, by decide⟩ with
           | mk es lr => simp only [hf] at hf0; rw [hwsC] at hf0; simp [BioFifo.pop, hf0],
        fun fid h0 => by rw [hfM]; dsimp only [shP]; rw [Vec4.get_set_of_ne _ (Ne.symm h0), hfB],
        heM.trans heB, hfeM.trans hfeB, by simp [hlt], by simp [hlt]⟩
  · have hpcB' : cB.pc = 0x780#32 := by simpa [brPc, hlt] using hpcB
    have hsub12 : BitVec.ofNat 32 s.nb + BitVec.setWidth 32 (Int64.toBitVec (-12)) =
        BitVec.ofNat 32 (s.nb - 12) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (BitVec.setWidth 32 (Int64.toBitVec (-12))).toNat = 2 ^ 32 - 12 by decide]; omega
    obtain ⟨cM, shM, stM, pM, vbM, rfM, hHave, hsM, hpcM, hregM, hgpM, hevM,
        ⟨hstM, hpM, hvbM, hMx10, hMx13, hMx26, hMpres⟩, hfM, heM, hfeM⟩ :=
      c0_lift_subr_pcs (lo := 0x780) (hi := 0x788) (pc₀ := 0x780) (ra := 0x788#32)
        (L := [.fetch 0x780#32 4, .fetch 0x784#32 2, .fetch 0x786#32 2])
        (fun rf st' p' vb' => st' = st ∧ p' = s.pA ∧ vb' = vecBuf ∧
          rf.get .x10 = s.bb ∧ rf.get .x13 = s.bb >>> 12 ∧ rf.get .x26 =
            BitVec.ofNat 32 (s.nb - 12) ∧
          ∀ r : Reg, r.toNat ∉ [10, 13, 26] → rf.get r = cB.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x780#32, 0x784#32, 0x786#32].all c0PcPure) =
            true) pc (by simpa [fetchPcsOfLeak] using hpc'))
        hsB hpcB'
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
          have hx13' : dr.get .x13 = s.bb := by
            rw [hregs, cB.toScratchRegFile_get_lt16 (by decide), hBrc .x13 (by decide) (by decide)]
            exact hx13
          have hx26' : dr.get .x26 = BitVec.ofNat 32 s.nb := by
            rw [hregs, cB.toScratchRegFile_get_x26]
            exact hBgp
          bct_step ⟨.ADDI .x10 .x13 (.int64 0)⟩; rw [hx13']
          bct_step ⟨.SRLI .x13 .x13 12⟩; rw [hx13']
          bct_step ⟨.ADDI .x26 .x26 (.int64 (-12))⟩; rw [hx26', hsub12]
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x788 (by decide)).symm,
            ⟨st, s.pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
    rw [hstM, hpM, hvbM] at hsM
    have hMrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 7, 10, 13] → cM.regs.get r =
      c.regs.get r :=
      fun r hr hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
        rw [hregM r hr, hMpres r (by simp [hnm.2.2.2.1, hnm.2.2.2.2]; omega),
          cB.toScratchRegFile_get_lt16 hr, hBrc r hr (reg_ne_of_toNat_ne hnm.1)]
    have hstEq : st.set 2 (BitVec.ofNat 32 s.remW) = st := by
      rw [← hst2]; exact List.set_getElem_self (by omega)
    refine ⟨cM, shM, s.bb, s.bb >>> 12, s.nb - 12, s.remW, s.ws, [],
      by
        simpa [hlt, fetchPcsOfLeak] using (Core0HostExec.of_coreIoExec hBr).trans
          (Core0HostExec.of_coreIoExec hHave),
      by rwa [hstEq],
        core0RegInv_of_pres hreg hMrc (by decide) (by decide) (by decide) (by decide) (by decide),
      hpcM, (hregM .x10 (by decide)).trans hMx10, (hregM .x13 (by decide)).trans hMx13,
      hgpM.trans hMx26, hMrc,
      by rw [hevM, hMpres .x27 (by decide), cB.toScratchRegFile_get_x27]; exact hBev,
      by rw [hfM, hfB]; exact hf0, fun fid _ => by rw [hfM, hfB],
      heM.trans heB, hfeM.trans hfeB, by simp [hlt], by simp [hlt]⟩

private theorem c0_samplentt_step_exec {c : BioCoreState} {sh : BioSharedState}
    {st vecBuf rest : List (BitVec 32)} {mac : BitVec 32} {s : SampleNttState}
    (hs : Core0SramState c sh st s.pA vecBuf) (hreg : Core0RegInv c.regs)
    (hidx : s.idx < 128) (hnb : s.nb < 32) (hwsL : s.ws.length = s.remW) (hremLt : s.remW < 65536)
    (ha0Lt : ∀ a, s.a0 = some a → a < 3329) (hne : s.nb < 12 → s.ws ≠ [])
    (hst2 : st[2]'(by have := hs.2.2.2.1; omega) = BitVec.ofNat 32 s.remW)
    (hpc : c.pc = 0x754#32)
    (hx11 : c.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * s.idx))
    (hx12 : c.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * s.idx))
    (hx13 : c.regs.X13 = s.bb) (hx14 : c.regs.X14 = optA0Bv s.a0)
    (hx15 : c.regs.X15 = mac) (hx26 : c.gpioMask = BitVec.ofNat 32 s.nb)
    (hx27 : c.eventMask = BitVec.ofNat 32 s.idx)
    (hf0 : (sh.fifos.get ⟨0, by decide⟩).entries = s.ws ++ rest) :
    let stepRes := sampleNttStep mac vecBuf s
    let s' := stepRes.1
    let ops := if s.nb < 12 then
      match s.ws with | w :: _ => [.fifoPop ⟨0, by decide⟩ w] | [] => []
      else []
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c sh c₁ sh₁ ops stepRes.2.1 ∧
      Core0SramState c₁ sh₁ (st.set 2 (BitVec.ofNat 32 s'.remW)) s'.pA vecBuf ∧
      Core0RegInv c₁.regs ∧
      c₁.pc = (if stepRes.2.2 then 0x7ac#32 else 0x754#32) ∧
      c₁.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * s'.idx) ∧
      c₁.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * s'.idx) ∧
      c₁.regs.X13 = s'.bb ∧ c₁.regs.X14 = optA0Bv s'.a0 ∧ c₁.regs.X15 = mac ∧
      c₁.gpioMask = BitVec.ofNat 32 s'.nb ∧ c₁.eventMask = BitVec.ofNat 32 s'.idx ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = s'.ws ++ rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh.fifos.get fid) ∧
      sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
  obtain ⟨cM, shM, rawV, bb1, nb1, remW1, ws1, opsM, hPreM, hsM, hregM, hpcM, hMx10, hMx13, hMx26,
      hMrc, hMev, hfM0, hfMOth, heM, hfeM, hopsM, hTupleEq⟩ :=
    c0_samplentt_fetch12_exec hs hreg hnb hwsL hremLt hne hst2 hpc hx13 hx26 hx27 hf0
  -- Mask + reject + save/pair (`0x788..0x7ac` / `0x7bc..0x7c0`)
  let cand := rawV &&& 0xfff#32
  let st1 := st.set 2 (BitVec.ofNat 32 remW1)
  have hst1L : st1.length = 16 := by simp [st1, hstL]
  have hbgeu : (!(cand.ult c0Q)) = decide (3329 ≤ cand.toNat) := by
    simp only [BitVec.ult, show c0Q.toNat = 3329 by decide]
    by_cases h : 3329 ≤ cand.toNat
    · rw [decide_eq_false (by omega), decide_eq_true h]
      rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]
      rfl
  have hbltz : ((optA0Bv s.a0).slt 0#32) = !s.a0.isSome := by
    rw [BitVec.slt_zero_eq_msb]
    cases ha : s.a0 with
    | none => decide
    | some a =>
      have haLt := ha0Lt a ha
      simp only [optA0Bv, Option.isSome_some, Bool.not_true, BitVec.msb_eq_getLsbD_last,
        show 32 - 1 = 31 from rfl, BitVec.getLsbD, BitVec.toNat_ofNat,
        Nat.testBit_eq_decide_div_mod_eq]
      rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32), show a / 2 ^ 31 = 0 by omega]
      rfl
  by_cases hrej : 3329 ≤ cand.toNat
  · obtain ⟨cR, shR, stR, pR, vbR, rfR, hRej, hsR, hpcR, hregR, hgpR, hevR,
        ⟨hstR, hpR, hvbR, hRpres⟩, hfR, heR, hfeR⟩ :=
      c0_lift_subr_pcs (lo := 0x788) (hi := 0x794) (pc₀ := 0x788) (ra := 0x754#32)
        (L := [.fetch 0x788#32 4, .fetch 0x78c#32 4, .fetch 0x790#32 4, .branch true])
        (fun rf st' p' vb' => st' = st1 ∧ p' = s.pA ∧ vb' = vecBuf ∧
          ∀ r : Reg, r.toNat ∉ [6, 10] → rf.get r = cM.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide :
          ([0x788#32, 0x78c#32, 0x790#32].all c0PcPure) =
            true) pc (by simpa [fetchPcsOfLeak] using hpc'))
        hsM hpcM
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
          have hx3' : dr.get .x3 = c0Q := by
            rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
            exact hregM.2.1
          have hx9' : dr.get .x9 = c0Mask16 := by
            rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
            exact hregM.2.2.2.2
          have hx10' : dr.get .x10 = rawV := by
            rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
            exact hMx10
          bct_step ⟨.SRLI .x6 .x9 4⟩; rw [hx9', show c0Mask16 >>> 4 = 0xfff#32 by decide]
          bct_step ⟨.AND .x10 .x10 .x6⟩; rw [hx10']
          bct_step ⟨.BGEU .x10 .x3 (.int64 (-60))⟩; rw [hx3', hbgeu, decide_eq_true hrej]
          simp only [↓reduceIte]; bct_jmp 0x790 0x794 (-60) 0x754
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x754 (by decide)).symm,
            ⟨st1, s.pA, vecBuf, hst1L, hpL, hvL, hmem, rfl, rfl, rfl,
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
    rw [hstR, hpR, hvbR] at hsR
    have hRrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [6, 10] → cR.regs.get r = cM.regs.get r :=
      fun r hr hnm => by rw [hregR r hr, hRpres r hnm, cM.toScratchRegFile_get_lt16 hr]
    have hStepEq : sampleNttStep mac vecBuf s =
        ({ s with bb := bb1, nb := nb1, remW := remW1, ws := ws1 },
         sampleNttStepPcs (mac == 0#32) s.idx s.nb cand s.a0.isSome, false) := by
      unfold sampleNttStep
      rw [← hTupleEq]
      simp only [cand] at hrej ⊢
      simp only [hrej, ↓reduceIte]
    rw [hStepEq]
    refine ⟨cR, shR, ?_, hsR,
      core0RegInv_of_pres hregM hRrc (by decide) (by decide) (by decide) (by decide) (by decide),
      hpcR,
        (hRrc .x11 (by decide) (by decide)).trans ((hMrc .x11 (by decide) (by decide)).trans hx11),
      (hRrc .x12 (by decide) (by decide)).trans ((hMrc .x12 (by decide) (by decide)).trans hx12),
      (hRrc .x13 (by decide) (by decide)).trans hMx13,
      (hRrc .x14 (by decide) (by decide)).trans ((hMrc .x14 (by decide) (by decide)).trans hx14),
      (hRrc .x15 (by decide) (by decide)).trans ((hMrc .x15 (by decide) (by decide)).trans hx15),
      by rw [hgpR, hRpres .x26 (by decide), cM.toScratchRegFile_get_x26]; exact hMx26,
      by rw [hevR, hRpres .x27 (by decide), cM.toScratchRegFile_get_x27]; exact hMev,
      by rw [hfR]; exact hfM0, fun fid h0 => by rw [hfR]; exact hfMOth fid h0,
      heR.trans heM, hfeR.trans hfeM⟩
    have hAll := hPreM.trans (Core0HostExec.of_coreIoExec hRej)
    rw [hopsM] at hAll
    simp only [sampleNttStepPcs, hrej, ↓reduceIte, fetchPcsOfLeak, List.append_nil,
      List.append_assoc] at hAll ⊢
    exact hAll
  · -- Accepted (`cand < 3329`): either save `a0` (`s.a0 = none`) or pair (`s.a0 = some a0`)
    have hcandLt : cand.toNat < 3329 := by omega
    cases ha : s.a0 with
    | none =>
      obtain ⟨cA, shA, stA, pA', vbA, rfA, hChk, hsA, hpcA, hregA, hgpA, hevA,
          ⟨hstA, hpA', hvbA, hAx10, hApres⟩, hfA, heA, hfeA⟩ :=
        c0_lift_subr_pcs (lo := 0x788) (hi := 0x798) (pc₀ := 0x788) (ra := 0x7bc#32)
          (L := [.fetch 0x788#32 4, .fetch 0x78c#32 4, .fetch 0x790#32 4, .branch false,
                 .fetch 0x794#32 4, .branch true])
          (fun rf st' p' vb' => st' = st1 ∧ p' = s.pA ∧ vb' = vecBuf ∧ rf.get .x10 = cand ∧
            ∀ r : Reg, r.toNat ∉ [6, 10] → rf.get r = cM.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x788#32, 0x78c#32, 0x790#32, 0x794#32].all c0PcPure) = true) pc
            (by simpa [fetchPcsOfLeak] using hpc'))
          hsM hpcM
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx3' : dr.get .x3 = c0Q := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
              exact hregM.2.1
            have hx9' : dr.get .x9 = c0Mask16 := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
              exact hregM.2.2.2.2
            have hx10' : dr.get .x10 = rawV := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
              exact hMx10
            have hx14' : dr.get .x14 = optA0Bv s.a0 := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide),
                hMrc .x14 (by decide) (by decide)]
              exact hx14
            bct_step ⟨.SRLI .x6 .x9 4⟩; rw [hx9', show c0Mask16 >>> 4 = 0xfff#32 by decide]
            bct_step ⟨.AND .x10 .x10 .x6⟩; rw [hx10']
            bct_step ⟨.BGEU .x10 .x3 (.int64 (-60))⟩; rw [hx3', hbgeu, decide_eq_false hrej]
            simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            bct_step ⟨.BLT .x14 .x0 (.int64 40)⟩; rw [hx14', hbltz, ha]
            simp only [Option.isSome_none, Bool.not_false, ↓reduceIte]
            bct_jmp 0x794 0x798 40 0x7bc
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x7bc (by decide)).symm,
              ⟨st1, s.pA, vecBuf, hst1L, hpL, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same, cand],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
      rw [hstA, hpA', hvbA] at hsA
      have hArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [6, 10] → cA.regs.get r = cM.regs.get r :=
        fun r hr hnm => by rw [hregA r hr, hApres r hnm, cM.toScratchRegFile_get_lt16 hr]
      obtain ⟨cSv, shSv, stSv, pSv, vbSv, rfSv, hSv, hsSv, hpcSv, hregSv, hgpSv, hevSv,
          ⟨hstSv, hpSv, hvbSv, hSvx14, hSvpres⟩, hfSv, heSv, hfeSv⟩ :=
        c0_lift_subr_pcs (lo := 0x7bc) (hi := 0x7c0) (pc₀ := 0x7bc) (ra := 0x754#32)
          (L := [.fetch 0x7bc#32 2, .fetch 0x7be#32 2, .jump])
          (fun rf st' p' vb' => st' = st1 ∧ p' = s.pA ∧ vb' = vecBuf ∧ rf.get .x14 = cand ∧
            ∀ r : Reg, r ≠ .x14 → rf.get r = cA.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x7bc#32, 0x7be#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
          hsA hpcA
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx10' : dr.get .x10 = cand := by
              rw [hregs, cA.toScratchRegFile_get_lt16 (by decide)]
              exact (hregA .x10 (by decide)).trans hAx10
            bct_step ⟨.ADD .x14 .x0 .x10⟩; rw [hx10', BitVec.zero_add]
            bct_step ⟨.JAL .x0 (.int64 (-106))⟩
            bct_jmp 0x7be 0x7c0 (-106) 0x754
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x754 (by decide)).symm,
              ⟨st1, s.pA, vecBuf, hst1L, hpL, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same],
                fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
      rw [hstSv, hpSv, hvbSv] at hsSv
      have hSvrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [6, 10, 14] → cSv.regs.get r =
        cM.regs.get r :=
        fun r hr hnm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnm
          rw [hregSv r hr, hSvpres r (reg_ne_of_toNat_ne hnm.2.2), cA.toScratchRegFile_get_lt16 hr,
            hArc r hr (by simp [hnm.1, hnm.2.1])]
      have hStepEq : sampleNttStep mac vecBuf s =
          ({ s with a0 := some cand.toNat, bb := bb1, nb := nb1, remW := remW1, ws := ws1 },
           sampleNttStepPcs (mac == 0#32) s.idx s.nb cand false, false) := by
        unfold sampleNttStep
        rw [← hTupleEq]
        simp only [cand] at hrej ⊢
        simp only [hrej, ↓reduceIte, ha, Option.isSome_none]
      rw [hStepEq]
      refine ⟨cSv, shSv, ?_, hsSv,
        core0RegInv_of_pres hregM hSvrc (by decide) (by decide) (by decide) (by decide) (by decide),
        hpcSv,
          (hSvrc .x11 (by decide) (by decide)).trans ((hMrc .x11 (by decide)
            (by decide)).trans hx11),
        (hSvrc .x12 (by decide) (by decide)).trans ((hMrc .x12 (by decide) (by decide)).trans hx12),
        (hSvrc .x13 (by decide) (by decide)).trans hMx13,
        by change cSv.regs.get .x14 = _; rw [hregSv .x14 (by decide), hSvx14]; simp [optA0Bv],
        (hSvrc .x15 (by decide) (by decide)).trans ((hMrc .x15 (by decide) (by decide)).trans hx15),
        by rw [hgpSv, hSvpres .x26 (by decide), cA.toScratchRegFile_get_x26, hgpA,
          hApres .x26 (by decide), cM.toScratchRegFile_get_x26]; exact hMx26,
        by rw [hevSv, hSvpres .x27 (by decide), cA.toScratchRegFile_get_x27, hevA,
          hApres .x27 (by decide), cM.toScratchRegFile_get_x27]; exact hMev,
        by rw [hfSv, hfA]; exact hfM0, fun fid h0 => by rw [hfSv, hfA]; exact hfMOth fid h0,
        heSv.trans (heA.trans heM), hfeSv.trans (hfeA.trans hfeM)⟩
      have hAll :=
        (hPreM.trans (Core0HostExec.of_coreIoExec hChk)).trans (Core0HostExec.of_coreIoExec hSv)
      rw [hopsM] at hAll
      simp only [sampleNttStepPcs, hrej, Bool.not_false, ↓reduceIte, fetchPcsOfLeak,
        List.append_nil, List.append_assoc] at hAll ⊢
      exact hAll
    | some a0 =>
      have ha0Lt' : a0 < 3329 := ha0Lt a0 ha
      obtain ⟨cA, shA, stA, pA', vbA, rfA, hChk, hsA, hpcA, hregA, hgpA, hevA,
          ⟨hstA, hpA', hvbA, hAx1, hAx10, hApres⟩, hfA, heA, hfeA⟩ :=
        c0_lift_subr_pcs (lo := 0x788) (hi := 0x79c) (pc₀ := 0x788) (ra := 0x088#32)
          (L := [.fetch 0x788#32 4, .fetch 0x78c#32 4, .fetch 0x790#32 4, .branch false,
                 .fetch 0x794#32 4, .branch false, .fetch 0x798#32 4, .jump])
          (fun rf st' p' vb' => st' = st1 ∧ p' = s.pA ∧ vb' = vecBuf ∧
            rf.get .x1 = 0x79c#32 ∧ rf.get .x10 = cand ∧
            ∀ r : Reg, r.toNat ∉ [1, 6, 10] → rf.get r = cM.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x788#32, 0x78c#32, 0x790#32, 0x794#32, 0x798#32].all c0PcPure) = true) pc
            (by simpa [fetchPcsOfLeak] using hpc'))
          hsM hpcM
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx3' : dr.get .x3 = c0Q := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
              exact hregM.2.1
            have hx9' : dr.get .x9 = c0Mask16 := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
              exact hregM.2.2.2.2
            have hx10' : dr.get .x10 = rawV := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide)]
              exact hMx10
            have hx14' : dr.get .x14 = optA0Bv s.a0 := by
              rw [hregs, cM.toScratchRegFile_get_lt16 (by decide),
                hMrc .x14 (by decide) (by decide)]
              exact hx14
            bct_step ⟨.SRLI .x6 .x9 4⟩; rw [hx9', show c0Mask16 >>> 4 = 0xfff#32 by decide]
            bct_step ⟨.AND .x10 .x10 .x6⟩; rw [hx10']
            bct_step ⟨.BGEU .x10 .x3 (.int64 (-60))⟩; rw [hx3', hbgeu, decide_eq_false hrej]
            simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            bct_step ⟨.BLT .x14 .x0 (.int64 40)⟩; rw [hx14', hbltz, ha]
            simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Kraken.Effects.All]
            bct_step ⟨.JAL .x1 (.int64 (-1808))⟩
            bct_jmp 0x798 0x79c (-1808) 0x088
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x088 (by decide)).symm,
              ⟨st1, s.pA, vecBuf, hst1L, hpL, hvL, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same],
                by simp [RegFile.get_set_of_ne, RegFile.get_set_same, cand],
                fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                  rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2)),
                    RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, rfl⟩)
      rw [hstA, hpA', hvbA] at hsA
      have hArc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [1, 6, 10] → cA.regs.get r = cM.regs.get r :=
        fun r hr hnm => by rw [hregA r hr, hApres r hnm, cM.toScratchRegFile_get_lt16 hr]
      have hregA' :=
        core0RegInv_of_pres hregM hArc (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨cBm, shBm, hBm, hsBm, hregBm, hpcBm, hBmrc, hBmgp, hBmev, hfBm, heBm, hfeBm⟩ :=
        c0_bm_pair_exec (ra := 0x79c#32) (mac := mac) (a0 := a0) (a1 := cand.toNat) (idx := s.idx)
          hsA hregA' hpcA (by decide) (by omega) (by omega) hidx
          ((hregA .x1 (by decide)).trans hAx1)
          (by change cA.regs.get .x10 = _; rw [hregA .x10 (by decide),
            hAx10]; exact BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt cand.isLt]))
          ((hArc .x11 (by decide) (by decide)).trans ((hMrc .x11 (by decide)
            (by decide)).trans hx11))
          ((hArc .x12 (by decide) (by decide)).trans ((hMrc .x12 (by decide)
            (by decide)).trans hx12))
          ((hArc .x14 (by decide) (by decide)).trans ((hMrc .x14 (by decide) (by decide)).trans
            (by change c.regs.X14 = _; rw [hx14, ha]; rfl)))
          ((hArc .x15 (by decide) (by decide)).trans ((hMrc .x15 (by decide)
            (by decide)).trans hx15))
          (by rw [hevA, hApres .x27 (by decide), cM.toScratchRegFile_get_x27]; exact hMev)
      have hpUpdEq : s.pA.set s.idx (if mac == 0#32 then
          bmPairWord a0 cand.toNat (swarLo16 (vecBuf[s.idx]'(by omega)).toNat)
            (swarHi16 (vecBuf[s.idx]'(by omega)).toNat) s.idx
        else bmPairWord a0 cand.toNat (swarLo16 (vecBuf[s.idx]'(by omega)).toNat)
            (swarHi16 (vecBuf[s.idx]'(by omega)).toNat) s.idx + s.pA[s.idx]'(by omega)) =
          bmPairUpdate mac a0 cand.toNat s.idx s.pA vecBuf := by
        unfold bmPairUpdate
        rw [getElem_eq_getD_of_lt vecBuf s.idx 0#32 (by omega),
          getElem_eq_getD_of_lt s.pA s.idx 0#32 (by omega)]
      rw [hpUpdEq] at hsBm
      let nxtPc : BitVec 32 := if s.idx + 1 == 128 then 0x7ac#32 else 0x754#32
      have hidx1 : BitVec.ofNat 32 s.idx + BitVec.setWidth 32 (Int64.toBitVec 1) =
        BitVec.ofNat 32 (s.idx + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (BitVec.setWidth 32 (Int64.toBitVec 1)).toNat = 1 by decide]; omega
      have hbneI : (BitVec.ofNat 32 (s.idx + 1) != 128#32) = !(s.idx + 1 == 128) := by
        by_cases h : s.idx + 1 = 128
        · rw [h]; decide
        · rw [show (s.idx + 1 == 128) = false from beq_false_of_ne h, Bool.not_false, bne_iff_ne]
          intro heq; have hn := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at hn; omega
      obtain ⟨cN, shN, stN, pN, vbN, rfN, hStepN, hsN, hpcN, hregN, hgpN, hevN,
          ⟨hstN, hpN, hvbN, hNx11, hNx12, hNx14, hNx27, hNpres⟩, hfN, heN, hfeN⟩ :=
        c0_lift_subr_pcs (lo := 0x79c) (hi := 0x7ac) (pc₀ := 0x79c) (ra := nxtPc)
          (L := [.fetch 0x79c#32 2, .fetch 0x79e#32 2, .fetch 0x7a0#32 2, .fetch 0x7a2#32 2,
                 .fetch 0x7a4#32 4, .fetch 0x7a8#32 4, .branch (!(s.idx + 1 == 128))])
          (fun rf st' p' vb' => st' = st1 ∧ p' = bmPairUpdate mac a0 cand.toNat s.idx s.pA vecBuf ∧
            vb' = vecBuf ∧ rf.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * (s.idx + 1)) ∧
            rf.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * (s.idx + 1)) ∧
            rf.get .x14 = 0xffffffff#32 ∧ rf.get .x27 = BitVec.ofNat 32 (s.idx + 1) ∧
            ∀ r : Reg, r.toNat ∉ [5, 11, 12, 14, 27] → rf.get r = cBm.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x79c#32, 0x79e#32, 0x7a0#32, 0x7a2#32, 0x7a4#32, 0x7a8#32].all c0PcPure) = true) pc
            (by simpa [fetchPcsOfLeak] using hpc'))
          hsBm hpcBm
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx11'' : dr.get .x11 = c0VecBufBase + BitVec.ofNat 32 (4 * s.idx) := by
              rw [hregs, cBm.toScratchRegFile_get_lt16 (by decide),
                hBmrc .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hArc .x11 (by decide) (by decide), hMrc .x11 (by decide) (by decide)]; exact hx11
            have hx12'' : dr.get .x12 = c0PolyABase + BitVec.ofNat 32 (4 * s.idx) := by
              rw [hregs, cBm.toScratchRegFile_get_lt16 (by decide),
                hBmrc .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                hArc .x12 (by decide) (by decide), hMrc .x12 (by decide) (by decide)]; exact hx12
            have hx27'' : dr.get .x27 = BitVec.ofNat 32 s.idx := by
              rw [hregs, cBm.toScratchRegFile_get_x27, hBmev, hevA, hApres .x27 (by decide),
                cM.toScratchRegFile_get_x27]; exact hMev
            bct_step ⟨.ADDI .x14 .x0 (.int64 (-1))⟩
            rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
              0xffffffff#32 by decide]
            bct_step ⟨.ADDI .x11 .x11 (.int64 4)⟩; rw [hx11'', c0_vecBuf_step s.idx]
            bct_step ⟨.ADDI .x12 .x12 (.int64 4)⟩; rw [hx12'', c0PolyA_step_bv s.idx 1]
            bct_step ⟨.ADDI .x27 .x27 (.int64 1)⟩; rw [hx27'', hidx1]
            bct_step ⟨.ADDI .x5 .x0 (.int64 128)⟩
            rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec 128) =
              128#32 by decide]
            bct_step ⟨.BNE .x27 .x5 (.int64 (-84))⟩; rw [hbneI]
            cases hd : (s.idx + 1 == 128)
            · simp only [Bool.not_false, ↓reduceIte]
              bct_jmp 0x7a8 0x7ac (-84) 0x754
              refine .done _ ⟨by
                simp only [nxtPc, hd, Bool.false_eq_true,
                  ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x754 (by decide)).symm,
                ⟨st1, bmPairUpdate mac a0 cand.toNat s.idx s.pA vecBuf, vecBuf, hst1L,
                  by rw [bmPairUpdate_length]; exact hpL, hvL, hmem, rfl, rfl, rfl,
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                    rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)), hregs]⟩,
                        by simp⟩
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
              refine .done _ ⟨by
                simp only [nxtPc, hd,
                  ↓reduceIte]; exact (int64_ofNat_eq_zeroExtend 0x7ac (by decide)).symm,
                ⟨st1, bmPairUpdate mac a0 cand.toNat s.idx s.pA vecBuf, vecBuf, hst1L,
                  by rw [bmPairUpdate_length]; exact hpL, hvL, hmem, rfl, rfl, rfl,
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
                  fun r hr => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
                    rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                      RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)), hregs]⟩,
                        by simp⟩)
      rw [hstN, hpN, hvbN] at hsN
      have hNrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 11, 12, 14, 27] → cN.regs.get r =
        cBm.regs.get r :=
        fun r hr hnm => by rw [hregN r hr, hNpres r hnm, cBm.toScratchRegFile_get_lt16 hr]
      have hStepEq : sampleNttStep mac vecBuf s =
          ({ pA := bmPairUpdate mac a0 cand.toNat s.idx s.pA vecBuf, idx := s.idx + 1, a0 := none,
             bb := bb1, nb := nb1, remW := remW1, ws := ws1 },
           sampleNttStepPcs (mac == 0#32) s.idx s.nb cand true, s.idx + 1 == 128) := by
        unfold sampleNttStep
        rw [← hTupleEq]
        simp only [cand] at hrej ⊢
        simp only [hrej, ↓reduceIte, ha, Option.isSome_some]
      rw [hStepEq]
      refine ⟨cN, shN, ?_, hsN,
        core0RegInv_of_pres hregBm hNrc (by decide) (by decide) (by decide) (by decide) (by decide),
        hpcN, (hregN .x11 (by decide)).trans hNx11, (hregN .x12 (by decide)).trans hNx12,
        (hNrc .x13 (by decide) (by decide)).trans ((hBmrc .x13 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans ((hArc .x13 (by decide)
            (by decide)).trans hMx13)),
        (hregN .x14 (by decide)).trans hNx14,
        (hNrc .x15 (by decide) (by decide)).trans ((hBmrc .x15 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans ((hArc .x15 (by decide) (by decide)).trans
            ((hMrc .x15 (by decide) (by decide)).trans hx15))),
        by rw [hgpN, hNpres .x26 (by decide), cBm.toScratchRegFile_get_x26, hBmgp, hgpA,
          hApres .x26 (by decide), cM.toScratchRegFile_get_x26]; exact hMx26,
        hevN.trans hNx27,
        by rw [hfN, hfBm, hfA]; exact hfM0, fun fid h0 => by
          rw [hfN, hfBm,
            hfA]; exact hfMOth fid h0,
        heN.trans (heBm.trans (heA.trans heM)), hfeN.trans (hfeBm.trans (hfeA.trans hfeM))⟩
      have hAll := ((hPreM.trans (Core0HostExec.of_coreIoExec hChk)).trans
        (Core0HostExec.of_coreIoExec hBm)).trans (Core0HostExec.of_coreIoExec hStepN)
      rw [hopsM] at hAll
      simp only [sampleNttStepPcs, hrej, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        fetchPcsOfLeak, List.append_nil, List.append_assoc] at hAll ⊢
      exact hAll

private theorem c0_samplentt_drain_exec :
    ∀ (rem : Nat) (st pA vecBuf ws rest : List (BitVec 32)) (c : BioCoreState)
      (sh : BioSharedState),
      ws.length = rem → rem < 65536 →
      (hs : Core0SramState c sh st pA vecBuf) → Core0RegInv c.regs → c.pc = 0x7ac#32 →
      st[2]'(by have := hs.2.2.2.1; omega) = BitVec.ofNat 32 rem →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws ++ rest →
      ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
        Core0HostExec c sh c₁ sh₁ (ws.map (BioIoOp.fifoPop ⟨0,
          by decide⟩)) (sampleNttDrainPcs rem) ∧
        Core0SramState c₁ sh₁ (st.set 2 0#32) pA vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
        (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh.fifos.get fid) ∧
        sh₁.eventBits = sh.eventBits ∧ sh₁.fifoEvents = sh.fifoEvents := by
  intro rem; induction rem with
  | zero =>
    intro st pA vecBuf ws rest c sh hwl _ hs hreg hpc hst2 hf0
    have hNil : ws = [] := List.eq_nil_of_length_eq_zero hwl
    subst hNil
    have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
    obtain ⟨c1, sh1, st1, p1, vb1, rf1, hDone, hs1, hpc1, hreg1, _, _,
        ⟨hst1, hp1, hvb1, h1pres⟩, hf1, he1, hfe1⟩ :=
      c0_lift_subr_pcs (lo := 0x7ac) (hi := 0x7b4) (pc₀ := 0x7ac) (ra := 0x020#32)
        (L := [.fetch 0x7ac#32 4, .load (c0StackBase + 8#32) .W32, .fetch 0x7b0#32 4, .branch true])
        (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧
          ∀ r : Reg, r ≠ .x10 → rf.get r = c.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc' => List.all_eq_true.mp (by decide : ([0x7ac#32, 0x7b0#32].all c0PcPure) =
          true) pc
          (by simpa [fetchPcsOfLeak] using hpc'))
        hs hpc
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
          have hx2' : dr.get .x2 = c0StackBase := by
            rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
            exact hreg.1
          bct_step ⟨.LW .x10 ⟨.x2, .int64 8⟩⟩
          rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
            words32_load32_sep (ws := st) (base := c0StackBase) (i := 2)
              (by omega) (by omega) (by decide) (by decide) (by ecancel), hst2]
          bct_step ⟨.BEQ .x10 .x0 (.int64 (-1936))⟩
          simp only [show (BitVec.ofNat 32 0 == 0#32) = true from rfl, ↓reduceIte]
          bct_jmp 0x7b0 0x7b4 (-1936) 0x020
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x020 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
                by simp⟩)
    rw [hst1, hp1, hvb1] at hs1
    have hstEq : st.set 2 0#32 = st := by rw [← hst2]; exact List.set_getElem_self (by omega)
    have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10] → c1.regs.get r = c.regs.get r :=
      fun r hr hnm => by
        rw [hreg1 r hr,
          h1pres r (reg_ne_of_toNat_ne (show r.toNat ≠ Reg.x10.toNat by
            simp only
              [List.mem_singleton] at hnm; exact hnm)), c.toScratchRegFile_get_lt16 hr]
    exact ⟨c1, sh1, by
      simpa [sampleNttDrainPcs,
        fetchPcsOfLeak] using Core0HostExec.of_coreIoExec hDone,
      by rwa [hstEq],
        core0RegInv_of_pres hreg h1rc (by decide) (by decide) (by decide) (by decide) (by decide),
      hpc1, by rw [hf1]; simpa using hf0, fun fid _ => by rw [hf1], he1, hfe1⟩
  | succ m ih =>
    intro st pA vecBuf ws rest c sh hwl hlt hs hreg hpc hst2 hf0
    match ws, hwl, hf0 with
    | [], hwl, _ => simp at hwl
    | w :: wr, hwl, hf0 =>
      have hstL := hs.2.2.2.1; have hpL := hs.2.2.2.2.1; have hvL := hs.2.2.2.2.2.1
      have hbeq : (BitVec.ofNat 32 (m + 1) == 0#32) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        have hn := congrArg BitVec.toNat (beq_iff_eq.mp h); simp at hn; omega
      obtain ⟨c1, sh1, st1, p1, vb1, rf1, hChk, hs1, hpc1, hreg1, _, _,
          ⟨hst1, hp1, hvb1, h1x10, h1pres⟩, hf1, he1, hfe1⟩ :=
        c0_lift_subr_pcs (lo := 0x7ac) (hi := 0x7b4) (pc₀ := 0x7ac) (ra := 0x7b4#32)
          (L := [.fetch 0x7ac#32 4, .load (c0StackBase + 8#32) .W32, .fetch 0x7b0#32 4,
            .branch false])
          (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧ rf.get .x10 =
            BitVec.ofNat 32 (m + 1) ∧
            ∀ r : Reg, r ≠ .x10 → rf.get r = c.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide : ([0x7ac#32, 0x7b0#32].all c0PcPure) =
            true) pc
            (by simpa [fetchPcsOfLeak] using hpc'))
          hs hpc
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx2' : dr.get .x2 = c0StackBase := by
              rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
              exact hreg.1
            bct_step ⟨.LW .x10 ⟨.x2, .int64 8⟩⟩
            rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide,
              words32_load32_sep (ws := st) (base := c0StackBase) (i := 2)
                (by omega) (by omega) (by decide) (by decide) (by ecancel), hst2]
            bct_step ⟨.BEQ .x10 .x0 (.int64 (-1936))⟩; rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x7b4 (by decide)).symm,
              ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl, by simp [RegFile.get_set_same],
                fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
                  by simp⟩)
      rw [hst1, hp1, hvb1] at hs1
      have h1rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10] → c1.regs.get r = c.regs.get r :=
        fun r hr hnm => by
          rw [hreg1 r hr,
            h1pres r (reg_ne_of_toNat_ne (show r.toNat ≠ Reg.x10.toNat by
              simp only
                [List.mem_singleton] at hnm; exact hnm)), c.toScratchRegFile_get_lt16 hr]
      have hreg1' :=
        core0RegInv_of_pres hreg h1rc (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨dP, hdecP, hszP, hopP, hwfP⟩ := c0_bioDecode_spec hs1.2.2.1 0x7b4 2
        (.ADD .x11 .x0 .x16) (Or.inl rfl) (by decide) (by decide) (by decide)
      rw [← hpc1] at hdecP
      let cP : BioCoreState := { setBioScratch c1 .x11 w with pc := 0x7b6#32 }
      let shP : BioSharedState :=
        { sh1 with fifos := sh1.fifos.set ⟨0, by decide⟩ (sh1.fifos.get ⟨0, by decide⟩).pop.2 }
      have hPop : ∀ clk, CoreIoExec 0 c1 sh1 [clk] cP shP [.fifoPop ⟨0, by decide⟩ w] [0x7b4#32] :=
        fun clk => by
          have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x11) (isAdd := true) clk
            hs1.1 hs1.2.1 hdecP hwfP (by simpa [fifoReg] using hopP) (by decide) (by decide)
            (by rw [hf1]; exact hf0)
          rw [hpc1, hszP, show ((0x7b4#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
            0x7b6#32 by decide] at h
          exact h
      have hsP : Core0SramState cP shP st pA vecBuf :=
        ⟨hs1.1, hs1.2.1, hs1.2.2.1, hstL, hpL, hvL,
         hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩
      have hSub : BitVec.ofNat 32 (m + 1) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
        BitVec.ofNat 32 m := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (BitVec.setWidth 32 (Int64.toBitVec (-1))).toNat = 2 ^ 32 - 1 by decide]; omega
      let stM := st.set 2 (BitVec.ofNat 32 m)
      obtain ⟨c2, sh2, st2, p2, vb2, rf2, hBack, hs2, hpc2, hreg2, _, _,
          ⟨hst2', hp2, hvb2, h2pres⟩, hf2, he2, hfe2⟩ :=
        c0_lift_subr_pcs (lo := 0x7b6) (hi := 0x7bc) (pc₀ := 0x7b6) (ra := 0x7ac#32)
          (L := [.fetch 0x7b6#32 2, .fetch 0x7b8#32 2, .store (c0StackBase + 8#32) .W32,
                 .fetch 0x7ba#32 2, .jump])
          (fun rf st' p' vb' => st' = stM ∧ p' = pA ∧ vb' = vecBuf ∧
            ∀ r : Reg, r ≠ .x10 → rf.get r = cP.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc' => List.all_eq_true.mp (by decide :
            ([0x7b6#32, 0x7b8#32, 0x7ba#32].all c0PcPure) =
              true) pc (by simpa [fetchPcsOfLeak] using hpc'))
          hsP rfl
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
            have hx2' : dr.get .x2 = c0StackBase := by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              exact hreg1'.1
            have hx10' : dr.get .x10 = BitVec.ofNat 32 (m + 1) := by
              rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
              exact (hreg1 .x10 (by decide)).trans h1x10
            bct_step ⟨.ADDI .x10 .x10 (.int64 (-1))⟩; rw [hx10', hSub]
            bct_step ⟨.SW .x10 ⟨.x2, .int64 8⟩⟩
            rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
            refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 2)
              (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
            have hdm1' : dm1 =⋆ Eq ((words32ToBytes stM).At c0StackBase) ⋆
                (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
                  (Eq ((words32ToBytes pA).At c0PolyABase) ⋆
                    (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) :=
                      hdm1
            bct_step ⟨.JAL .x0 (.int64 (-14))⟩
            bct_jmp 0x7ba 0x7bc (-14) 0x7ac
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x7ac (by decide)).symm,
              ⟨stM, pA, vecBuf, by simp [stM, hstL], hpL, hvL, by ecancel, rfl, rfl, rfl,
                fun r hr => by dsimp only; rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩,
                  by simp⟩)
      rw [hst2', hp2, hvb2] at hs2
      have hregP : Core0RegInv cP.regs := hreg1'
      have h2rc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10] → c2.regs.get r = cP.regs.get r :=
        fun r hr hnm => by
          rw [hreg2 r hr,
            h2pres r (reg_ne_of_toNat_ne (show r.toNat ≠ Reg.x10.toNat by
              simp only
                [List.mem_singleton] at hnm; exact hnm)), cP.toScratchRegFile_get_lt16 hr]
      have hreg2' :=
        core0RegInv_of_pres hregP h2rc (by decide) (by decide) (by decide) (by decide) (by decide)
      have hf20 : (sh2.fifos.get ⟨0, by decide⟩).entries = wr ++ rest := by
        rw [hf2]; dsimp only [shP]; rw [Vec4.get_set_same, hf1]
        cases hf : sh.fifos.get ⟨0, by decide⟩ with
        | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
      obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
        ih stM pA vecBuf wr rest c2 sh2 (by simp only [List.length_cons] at hwl; omega) (by omega)
          hs2 hreg2' hpc2 (by simp [stM]) hf20
      have hstSet : stM.set 2 0#32 = st.set 2 0#32 := by simp [stM]
      rw [hstSet] at hsF
      refine ⟨cF, shF, ?_, hsF, hregF, hpcF, hfF0,
        fun fid h0 =>
          (hfFOth fid h0).trans (by
            rw [hf2]; dsimp only [shP]; rw [Vec4.get_set_of_ne _
              (Ne.symm h0), hf1]),
        heF.trans (he2.trans he1), hfeF.trans (hfe2.trans hfe1)⟩
      have hAll := (((Core0HostExec.of_coreIoExec hChk).trans (Core0HostExec.of_single hPop)).trans
        (Core0HostExec.of_coreIoExec hBack)).trans hRest
      simp only [sampleNttDrainPcs, List.map_cons, fetchPcsOfLeak, List.append_nil,
        List.nil_append, List.append_assoc] at hAll ⊢
      exact hAll

/-! ## 3. Full CMD 7 `.L_cmd_samplentt_mac` (`0x73c..0x7c0`) Theorem -/

/-- **CMD 7 `.L_cmd_samplentt_mac` (`0x73c..0x7c0`) Full `Core0HostExec` Theorem:**
pops `arg` (`lo16 = nwords`, `hi16 = mac`) + all `nwords` XOF words `ws` from `FIFO0`,
rejection-samples 256 canonical `< 3329` coefficients and runs 128 `.L_bm_pair` base-multiplies
into `polyA`, drains any unused XOF words, and returns to `.L_cmd_loop` (`0x020`). -/
theorem c0_cmd_samplentt_mac_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {st polyA vecBuf ws rest : List (BitVec 32)} {arg : BitVec 32} {fuel : Nat}
    (hs₀ : Core0SramState c₀ sh₀ st polyA vecBuf) (hreg₀ : Core0RegInv c₀.regs)
    (hpc : c₀.pc = 0x73c#32)
    (_hws : ws.length = (arg &&& c0Mask16).toNat)
    (hf0 : (sh₀.fifos.get ⟨0, by decide⟩).entries = arg :: (ws ++ rest))
    (hvalid : SampleNttValid (arg >>> 16) vecBuf fuel
      { pA := polyA, idx := 0, a0 := none, bb := 0#32, nb := 0,
        remW := (arg &&& c0Mask16).toNat, ws := ws }) :
    let init : SampleNttState :=
      { pA := polyA, idx := 0, a0 := none, bb := 0#32, nb := 0,
        remW := (arg &&& c0Mask16).toNat, ws := ws }
    let sF := (sampleNttRun (arg >>> 16) vecBuf fuel init).1
    let ops := [.fifoPop ⟨0, by decide⟩ arg] ++ ws.map (BioIoOp.fifoPop ⟨0, by decide⟩)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      Core0HostExec c₀ sh₀ c₁ sh₁ ops (c0CmdSampleNttMacPcs arg polyA vecBuf ws fuel) ∧
      Core0SramState c₁ sh₁ (st.set 2 0#32) sF.pA vecBuf ∧ Core0RegInv c₁.regs ∧ c₁.pc = 0x020#32 ∧
      (sh₁.fifos.get ⟨0, by decide⟩).entries = rest ∧
      (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → sh₁.fifos.get fid = sh₀.fifos.get fid) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  dsimp only
  have hstL := hs₀.2.2.2.1; have hpL := hs₀.2.2.2.2.1; have hvL := hs₀.2.2.2.2.2.1
  let mac := arg >>> 16
  let nwords := (arg &&& c0Mask16).toNat
  have hnwEq : arg &&& c0Mask16 = BitVec.ofNat 32 nwords := by
    apply BitVec.eq_of_toNat_eq; simp [nwords]
  obtain ⟨d0, hdec0, hsz0, hop0, hwf0⟩ := c0_bioDecode_spec hs₀.2.2.1 0x73c 2
    (.ADD .x10 .x0 .x16) (Or.inl rfl) (by decide) (by decide) (by decide)
  rw [← hpc] at hdec0
  let cP : BioCoreState := { setBioScratch c₀ .x10 arg with pc := 0x73e#32 }
  let shP : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨0, by decide⟩ (sh₀.fifos.get ⟨0, by decide⟩).pop.2 }
  have hPop0 : ∀ clk, CoreIoExec 0 c₀ sh₀ [clk] cP shP [.fifoPop ⟨0, by decide⟩ arg] [0x73c#32] :=
    fun clk => by
      have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x10) (isAdd := true) clk
        hs₀.1 hs₀.2.1 hdec0 hwf0 (by simpa [fifoReg] using hop0) (by decide) (by decide) hf0
      rw [hpc, hsz0, show ((0x73c#32 &&& ~~~1#32) + BitVec.ofNat 32 2) &&& ~~~1#32 =
        0x73e#32 by decide] at h
      exact h
  have hsP : Core0SramState cP shP st polyA vecBuf :=
    ⟨hs₀.1, hs₀.2.1, hs₀.2.2.1, hstL, hpL, hvL,
     hs₀.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.1, hs₀.2.2.2.2.2.2.2.2⟩
  have hregP : Core0RegInv cP.regs := hreg₀
  let st1 := st.set 2 (BitVec.ofNat 32 nwords)
  obtain ⟨cI, shI, stI, pI, vbI, rfI, hInit, hsI, hpcI, hregI, hgpI, hevI,
      ⟨hstI, hpI, hvbI, hIx11, hIx12, hIx13, hIx14, hIx15, hIx26, hIx27, hIpres⟩, hfI, heI, hfeI⟩ :=
    c0_lift_subr_pcs (lo := 0x73e) (hi := 0x754) (pc₀ := 0x73e) (ra := 0x754#32)
      (L := [.fetch 0x73e#32 2, .fetch 0x740#32 4, .fetch 0x744#32 4, .fetch 0x748#32 2,
             .fetch 0x74a#32 2, .store (c0StackBase + 8#32) .W32, .fetch 0x74c#32 2,
             .fetch 0x74e#32 2, .fetch 0x750#32 2, .fetch 0x752#32 2])
      (fun rf st' p' vb' => st' = st1 ∧ p' = polyA ∧ vb' = vecBuf ∧
        rf.get .x11 = c0VecBufBase ∧ rf.get .x12 = c0PolyABase ∧ rf.get .x13 = 0#32 ∧
        rf.get .x14 = 0xffffffff#32 ∧ rf.get .x15 = mac ∧ rf.get .x26 = 0#32 ∧ rf.get .x27 = 0#32 ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 12, 13, 14, 15, 26, 27] → rf.get r =
          cP.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide :
        ([0x73e#32, 0x740#32, 0x744#32, 0x748#32, 0x74a#32, 0x74c#32, 0x74e#32, 0x750#32,
          0x752#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc'))
      hsP rfl
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩; dsimp only at hregs hmem ⊢
        have hx2' : dr.get .x2 = c0StackBase := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          exact hregP.1
        have hx9' : dr.get .x9 = c0Mask16 := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          exact hregP.2.2.2.2
        have hx10' : dr.get .x10 = arg := by
          rw [hregs, cP.toScratchRegFile_get_lt16 (by decide)]
          rfl
        bct_step ⟨.ADDI .x11 .x2 (.int64 576)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 576) =
          c0VecBufBase by decide]
        bct_step ⟨.SRLI .x15 .x10 16⟩; rw [hx10']
        bct_step ⟨.ADDI .x12 .x2 (.int64 64)⟩
        rw [hx2', show c0StackBase + BitVec.setWidth 32 (Int64.toBitVec 64) = c0PolyABase by decide]
        bct_step ⟨.AND .x10 .x10 .x9⟩; rw [hx10', hx9', hnwEq]
        bct_step ⟨.SW .x10 ⟨.x2, .int64 8⟩⟩
        rw [hx2', show BitVec.setWidth 32 (Int64.toBitVec 8) = 8#32 by decide]
        refine words32_store32_sep_cont (ws := st) (base := c0StackBase) (i := 2)
          (by omega) (by omega) (by decide) (by decide) (by ecancel) fun dm1 hdm1 => ?_
        have hdm1' : dm1 =⋆ Eq ((words32ToBytes st1).At c0StackBase) ⋆
            (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              (Eq ((words32ToBytes polyA).At c0PolyABase) ⋆
                (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) := hdm1
        bct_step ⟨.ADDI .x27 .x0 (.int64 0)⟩
        bct_step ⟨.ADDI .x14 .x0 (.int64 (-1))⟩
        rw [show (0#32 : BitVec 32) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
          0xffffffff#32 by decide]
        bct_step ⟨.ADDI .x13 .x0 (.int64 0)⟩
        bct_step ⟨.ADDI .x26 .x0 (.int64 0)⟩
        refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x754 (by decide)).symm,
          ⟨st1, polyA, vecBuf, by simp [st1, hstL], hpL, hvL, by ecancel, rfl, rfl, rfl,
            by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true],
            by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true],
            by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true],
            by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true],
            by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true]; rfl,
            by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
            by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true],
            fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; dsimp only
              rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.2.2)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2.1)),
                RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)), hregs]⟩, by simp⟩)
  rw [hstI, hpI, hvbI] at hsI
  have hIrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 12, 13, 14, 15, 26, 27] →
      cI.regs.get r = cP.regs.get r := fun r hr hnm => by
    rw [hregI r hr, hIpres r hnm, cP.toScratchRegFile_get_lt16 hr]
  have hregI' :=
    core0RegInv_of_pres hregP hIrc (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfI0 : (shI.fifos.get ⟨0, by decide⟩).entries = ws ++ rest := by
    rw [hfI]; dsimp only [shP]; rw [Vec4.get_set_same]
    cases hf : sh₀.fifos.get ⟨0, by decide⟩ with
    | mk es lr => simp only [hf] at hf0; simp [BioFifo.pop, hf0]
  -- Induction on `fuel`: executes `.L_sn_lp` until done, then `.L_sn_drain`
  have hRun : ∀ (f : Nat) (s : SampleNttState) (stCur : List (BitVec 32))
      (c : BioCoreState) (sh : BioSharedState),
      SampleNttValid mac vecBuf f s →
      (hs : Core0SramState c sh stCur s.pA vecBuf) → Core0RegInv c.regs →
      stCur[2]'(by have := hs.2.2.2.1; omega) = BitVec.ofNat 32 s.remW →
      c.pc = 0x754#32 →
      c.regs.X11 = c0VecBufBase + BitVec.ofNat 32 (4 * s.idx) →
      c.regs.X12 = c0PolyABase + BitVec.ofNat 32 (4 * s.idx) →
      c.regs.X13 = s.bb → c.regs.X14 = optA0Bv s.a0 → c.regs.X15 = mac →
      c.gpioMask = BitVec.ofNat 32 s.nb → c.eventMask = BitVec.ofNat 32 s.idx →
      (sh.fifos.get ⟨0, by decide⟩).entries = s.ws ++ rest →
      let r := sampleNttRun mac vecBuf f s
      ∃ (cF : BioCoreState) (shF : BioSharedState),
        Core0HostExec c sh cF shF (s.ws.map (BioIoOp.fifoPop ⟨0, by decide⟩))
          (r.2.1 ++ sampleNttDrainPcs r.1.remW) ∧
        Core0SramState cF shF (stCur.set 2 0#32) r.1.pA vecBuf ∧ Core0RegInv cF.regs ∧
        cF.pc = 0x020#32 ∧ (shF.fifos.get ⟨0, by decide⟩).entries = rest ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shF.fifos.get fid = sh.fifos.get fid) ∧
        shF.eventBits = sh.eventBits ∧ shF.fifoEvents = sh.fifoEvents := by
    intro f; induction f with
    | zero => intro _ _ _ _ hv; exact False.elim hv
    | succ f' ih =>
      intro s stCur c sh hv hs hreg hst2 hpc' hx11' hx12' hx13' hx14' hx15' hx26' hx27' hf0C
      rcases hv with ⟨hidx, hnb, hwsL, hremLt, ha0Lt, hne, hNext⟩
      obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x11, h1x12, h1x13, h1x14, h1x15, h1x26, h1x27,
          hf10, hf1Oth, he1, hfe1⟩ :=
        c0_samplentt_step_exec hs hreg hidx hnb hwsL hremLt ha0Lt hne hst2 hpc' hx11' hx12'
          hx13' hx14' hx15' hx26' hx27' hf0C
      let stepRes := sampleNttStep mac vecBuf s
      have hOpsSplit : s.ws.map (BioIoOp.fifoPop ⟨0, by decide⟩) =
          (if s.nb < 12 then
            match s.ws with | w :: _ => [.fifoPop ⟨0, by decide⟩ w] | [] => []
            else []) ++
          stepRes.1.ws.map (BioIoOp.fifoPop ⟨0, by decide⟩) := by
        dsimp only [stepRes, sampleNttStep]
        by_cases hlt : s.nb < 12
        · cases hwsC : s.ws with
          | nil => exact absurd hwsC (hne hlt)
          | cons w wr =>
            simp only [hlt, ↓reduceIte, List.map_cons, List.cons_append, List.nil_append]
            split
            · rfl
            · cases s.a0 <;> rfl
        · simp only [hlt, ↓reduceIte, List.nil_append]
          split
          · rfl
          · cases s.a0 <;> rfl
      have hRemEq : stepRes.1.ws.length = stepRes.1.remW ∧ stepRes.1.remW < 65536 := by
        dsimp only [stepRes, sampleNttStep]
        by_cases hlt : s.nb < 12
        · cases hwsC : s.ws with
          | nil => exact absurd hwsC (hne hlt)
          | cons w wr =>
            rw [hwsC] at hwsL
            simp only [List.length_cons] at hwsL
            simp only [hlt, ↓reduceIte]
            split
            · dsimp only
              omega
            · cases s.a0 <;> (dsimp only; omega)
        · simp only [hlt, ↓reduceIte]
          split
          · dsimp only
            omega
          · cases s.a0 <;> (dsimp only; omega)
      have hstSet : (stCur.set 2 (BitVec.ofNat 32 stepRes.1.remW)).set 2 0#32 = stCur.set 2 0#32 :=
        by simp
      cases hdone : (sampleNttStep mac vecBuf s).2.2
      · have hVal' : SampleNttValid mac vecBuf f' stepRes.1 := by
          rcases hNext with hd | hv'
          · exact absurd (hd.symm.trans hdone) (by decide)
          · exact hv'
        obtain ⟨cF, shF, hRest, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
          ih stepRes.1 (stCur.set 2 (BitVec.ofNat 32 stepRes.1.remW)) c1 sh1 hVal' hs1 hreg1
            (by simp) (by
              rw [hdone]
                at hpc1; exact hpc1) h1x11 h1x12 h1x13 h1x14 h1x15 h1x26 h1x27 hf10
        rw [hstSet] at hsF
        refine ⟨cF, shF, ?_, by simpa [sampleNttRun, stepRes, hdone] using hsF, hregF, hpcF, hfF0,
          fun fid h0 => (hfFOth fid h0).trans (hf1Oth fid h0), heF.trans he1, hfeF.trans hfe1⟩
        have hAll := hStep.trans hRest
        rw [hOpsSplit]
        simpa [sampleNttRun, stepRes, hdone, List.append_assoc] using hAll
      · obtain ⟨cF, shF, hDr, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
          c0_samplentt_drain_exec stepRes.1.remW (stCur.set 2 (BitVec.ofNat 32 stepRes.1.remW))
            stepRes.1.pA vecBuf stepRes.1.ws rest c1 sh1 hRemEq.1 hRemEq.2 hs1 hreg1
            (by rw [hdone] at hpc1; exact hpc1) (by simp) hf10
        rw [hstSet] at hsF
        refine ⟨cF, shF, ?_, by simpa [sampleNttRun, stepRes, hdone] using hsF, hregF, hpcF, hfF0,
          fun fid h0 => (hfFOth fid h0).trans (hf1Oth fid h0), heF.trans he1, hfeF.trans hfe1⟩
        have hAll := hStep.trans hDr
        rw [hOpsSplit]
        simpa [sampleNttRun, stepRes, hdone, List.append_assoc] using hAll
  obtain ⟨cF, shF, hRunEx, hsF, hregF, hpcF, hfF0, hfFOth, heF, hfeF⟩ :=
    hRun fuel { pA := polyA, idx := 0, a0 := none, bb := 0#32, nb := 0, remW := nwords, ws := ws }
      st1 cI shI hvalid hsI hregI' (by simp [st1]) hpcI
      (by change cI.regs.get .x11 = _; rw [hregI .x11 (by decide), hIx11]; simp)
      (by change cI.regs.get .x12 = _; rw [hregI .x12 (by decide), hIx12]; simp)
      ((hregI .x13 (by decide)).trans hIx13) ((hregI .x14 (by decide)).trans hIx14)
      ((hregI .x15 (by decide)).trans hIx15) (hgpI.trans hIx26) (hevI.trans hIx27) hfI0
  have hstF : st1.set 2 0#32 = st.set 2 0#32 := by simp [st1]
  rw [hstF] at hsF
  refine ⟨cF, shF, ?_, hsF, hregF, hpcF, hfF0,
    fun fid h0 =>
      (hfFOth fid h0).trans (by
        rw [hfI]; dsimp only [shP]; exact Vec4.get_set_of_ne _
          (Ne.symm h0) _),
    heF.trans heI, hfeF.trans hfeI⟩
  have hAll :=
    ((Core0HostExec.of_single hPop0).trans (Core0HostExec.of_coreIoExec hInit)).trans hRunEx
  simp only [c0CmdSampleNttMacPcs, mac, nwords, fetchPcsOfLeak, List.append_nil, List.nil_append,
    List.cons_append] at hAll ⊢
  exact hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
