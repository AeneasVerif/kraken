/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.Core2DoNttLayer
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Core 2 Full Forward NTT (`do_ntt`, `0x194 → ra`) (`Core2DoNtt`)

End-to-end Kraken `CTByteSem` (`CtProfile.bao1x`, 3-deep nested `c2Reach_loop`) proof for
`do_ntt` (`0x194..0x222`) in `baoweb_2k1p_768_c2`: `+7q` first-half pre-bias + 7 SWAR Plantard
CT NTT layers matching `BoringSsl.Ref.MlKem768.ntt` mod `3329` with output range `[7, 49931]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-- Functional stack update of `.Lntt_bias`: adds `0x5b075b07` (`7*q` per lane) to words `0..63`
of polynomial buffer `buf`. -/
noncomputable def swarNttBiasUpdate (buf : Bool) (st : Fin 392 → BitVec 32) : Fin 392 → BitVec 32 :=
  fun i => if polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 64 then
    st i + 0x5b075b07#32 else st i

/-- Full 7-layer SWAR Plantard CT NTT state transformation on stack `st` for buffer `buf`. -/
noncomputable def swarDoNttStack (buf : Bool) (ra : BitVec 32) (st : Fin 392 → BitVec 32) :
    Fin 392 → BitVec 32 :=
  let stHdr := c2StackSet (c2StackSet st ⟨1, by decide⟩ ra) ⟨6, by decide⟩ (polyBufAddr buf)
  let stBias := swarNttBiasUpdate buf stHdr
  (List.range 7).foldl (fun acc L => swarNttLayerUpdate buf L acc) stBias

/-- Prologue + `.Lntt_bias` + layer setup (`0x194 → 0x1bc`). -/
private theorem c2_do_ntt_bias_part {regs : RegFile 32} {st : Fin 392 →
  BitVec 32} {csrs : CsrFile 32}
    {buf : Bool} {ra : BitVec 32}
    (hx1 : regs.get .x1 = ra) (hx2 : regs.get .x2 = 0x09e0#32)
    (hx3 : regs.get .x3 = 3329#32) (hx10 : regs.get .x10 = polyBufAddr buf)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32) :
    let stBias := swarNttBiasUpdate buf
      (c2StackSet (c2StackSet st ⟨1, by decide⟩ ra) ⟨6, by decide⟩ (polyBufAddr buf))
    let lk :=
      [ .fetch 0x194#32 2, .store 0x09e4#32 .W32, .fetch 0x196#32 2, .store 0x09f8#32 .W32
      , .fetch 0x198#32 2, .load 0x09f0#32 .W32, .fetch 0x19a#32 2, .load 0x0768#32 .W32
      , .fetch 0x19c#32 4 ] ++ ((List.range 64).map (c2NttBiasIterLeak buf)).flatten ++
      [ .fetch 0x1ac#32 4, .fetch 0x1b0#32 4, .load 0x0758#32 .W32
      , .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .fetch 0x1b8#32 4 ]
    ∃ rL4,
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x194⟩
        ⟨⟨rL4, mkCore2Mem stBias, csrs⟩, Int64.ofNat 0x1bc⟩ lk ∧
      rL4.get .x2 = 0x09e0#32 ∧ rL4.get .x3 = 3329#32 ∧ rL4.get .x8 = regs.get .x8 ∧
      rL4.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rL4.get .x26 = 0xFFFF#32 ∧
      rL4.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 1)) ∧ rL4.get .x5 = 256#32 := by
  let base := polyBufWordOff buf
  have hBaseLe : base + 128 ≤ 392 := by cases buf <;> decide
  have hBufAddr : polyBufAddr buf = 0x09e0#32 + BitVec.ofNat 32 (4 * base) := by
    cases buf <;> decide
  let st1 := c2StackSet st ⟨1, by decide⟩ ra
  let st2 := c2StackSet st1 ⟨6, by decide⟩ (polyBufAddr buf)
  have p0 := c2_step_sw_stack (regs := regs) (st := st) (csrs := csrs) (idx := ⟨1, by decide⟩)
    (by decide) (c2_fd 0x194 2 ⟨.SW .x1 { base := .x2, offset := .int64 4 }⟩ (by decide))
    (by rw [hx2]; decide)
  rw [hx1] at p0
  have p1 := c2_step_sw_stack (regs := regs) (st := st1) (csrs := csrs) (idx := ⟨6, by decide⟩)
    (by decide) (c2_fd 0x196 2 ⟨.SW .x10 { base := .x2, offset := .int64 24 }⟩ (by decide))
    (by rw [hx2]; decide)
  rw [hx10] at p1
  have hst2_4 : st2 ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [st2, st1]; rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst4]
  have p2 := c2_step_lw_stack (regs := regs) (st := st2) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x198 2 ⟨.LW .x11 { base := .x2, offset := .int64 16 }⟩ (by decide))
    (by rw [hx2]; decide)
  rw [hst2_4] at p2
  let r1 := regs.set .x11 0x0758#32
  have hro4 : core2RodataWords.getD 4 0#32 = 0x5b075b07#32 := by decide
  have p3 := c2_step_lw_rodata (regs := r1) (st := st2) (csrs := csrs) (idx := ⟨4, by decide⟩)
    (by decide) (c2_fd 0x19a 2 ⟨.LW .x12 { base := .x11, offset := .int64 16 }⟩ (by decide))
    (by rw [RegFile.get_set_same _ (by decide)]; decide)
  rw [hro4] at p3
  let r2 := r1.set .x12 0x5b075b07#32
  have p4 := c2_step_imm (d := ⟨r2, mkCore2Mem st2, csrs⟩) (rd := .x13)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 64))) (by decide)
    (c2_fd 0x19c 4 ⟨.ADDI .x13 .x10 (.int64 256)⟩ (by decide))
    (Or.inl ⟨.x10, 256, rfl, by
      dsimp only [r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                             RegFile.get_set_of_ne _ (by decide),
        hx10, hBufAddr]; cases buf <;> decide⟩)
  let r3 := r2.set .x13 (0x09e0#32 + BitVec.ofNat 32 (4 * (base + 64)))
  let InvB : Nat → MachineState 32 → Prop := fun k s =>
    ∃ rf stB, s = ⟨⟨rf, mkCore2Mem stB, csrs⟩, Int64.ofNat (if k = 64 then 0x1ac else 0x1a0)⟩ ∧
      rf.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + k)) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x14 → rf.get r = r3.get r) ∧
      (∀ i : Fin 392, stB i =
        if base ≤ i.val ∧ i.val < base + k then st2 i + 0x5b075b07#32 else st2 i)
  have hInitB : InvB 0 ⟨⟨r3, mkCore2Mem st2, csrs⟩, Int64.ofNat 0x1a0⟩ :=
    ⟨r3, st2, rfl, by
      dsimp only [r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hx10, hBufAddr]
      simp, fun _ _ _ => rfl, fun i => by rw [ite_eq_right (by omega)]⟩
  obtain ⟨sB, hInvB, hLoopB⟩ := c2Reach_loop (n := 64) (Inv := InvB) (Δf := c2NttBiasIterLeak buf)
    hInitB fun k hk s hs => by
      rcases hs with ⟨rf, stB, rfl, h10, hPres, hStB⟩
      simp only [show k ≠ 64 by omega, ↓reduceIte]
      have h12 : rf.get .x12 = 0x5b075b07#32 :=
        (hPres .x12 (by decide) (by decide)).trans
          (by dsimp only [r3, r2]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_same _ (by decide)])
      have h13 : rf.get .x13 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 64)) :=
        (hPres .x13 (by decide) (by decide)).trans (RegFile.get_set_same _ (by decide) _)
      let ik : Fin 392 := ⟨base + k, by omega⟩
      have hstk : stB ik = st2 ik := by rw [hStB ik, ite_eq_right (by dsimp only [ik]; omega)]
      have b0 := c2_step_lw_stack (regs := rf) (st := stB) (csrs := csrs) (idx := ik) (by decide)
        (c2_fd 0x1a0 2 ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by rw [h10]; simp [ik])
      rw [hstk] at b0; let rf1 := rf.set .x14 (st2 ik)
      have b1 := c2_step_alu3 (d := ⟨rf1, mkCore2Mem stB, csrs⟩) (rd := .x14)
        (v := st2 ik + 0x5b075b07#32) (by decide)
        (c2_fd 0x1a2 2 ⟨.ADD .x14 .x14 .x12⟩ (by decide))
        (Or.inl ⟨.x14, .x12, rfl, by
          rw [RegFile.get_set_same _ (by decide), RegFile.get_set_of_ne _ (by decide), h12]⟩)
      let rf2 := rf1.set .x14 (st2 ik + 0x5b075b07#32)
      have b2 := c2_step_sw_stack (regs := rf2) (st := stB) (csrs := csrs) (idx := ik) (by decide)
        (c2_fd 0x1a4 2 ⟨.SW .x14 { base := .x10, offset := .int64 0 }⟩ (by decide))
        (by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h10]; simp [ik])
      rw [RegFile.get_set_same _ (by decide)] at b2
      let stB1 := c2StackSet stB ik (st2 ik + 0x5b075b07#32)
      let n10 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1)))
      have b3 := c2_step_imm (d := ⟨rf2, mkCore2Mem stB1, csrs⟩) (rd := .x10) (v := n10)
        (by decide) (c2_fd 0x1a6 2 ⟨.ADDI .x10 .x10 (.int64 4)⟩ (by decide))
        (Or.inl ⟨.x10, 4, rfl, by
          dsimp only [rf2, rf1, n10]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), h10]; wnf_omega⟩)
      let rf3 := rf2.set .x10 n10
      have hbne : (rf3.get .x10 != rf3.get .x13) = decide (k + 1 ≠ 64) := by
        rw [RegFile.get_set_same _ (by decide), show rf3.get .x13 = rf.get .x13 by
            dsimp only [rf3, rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)], h13]
        dsimp only [n10]
        by_cases he : k + 1 = 64
        · rw [he]; simp
        · have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (k + 1))) ≠
              0x09e0#32 + BitVec.ofNat 32 (4 * (base + 64)) := by
            intro h; have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
          simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
      have b4 := c2_step_branch (d := ⟨rf3, mkCore2Mem stB1, csrs⟩) (tgt := 0x1a0)
        (taken := decide (k + 1 ≠ 64)) (by decide) (by decide) (by decide)
        (c2_fd 0x1a8 4 ⟨.BNE .x10 .x13 (.int64 (-8))⟩ (by decide))
        (Or.inr (Or.inl ⟨.x10, .x13, rfl, hbne⟩)) (by decide)
      have hPcIf : (if decide (k + 1 ≠ 64) = true then 0x1a0 else 0x1a8 + 4) =
          if k + 1 = 64 then 0x1ac else 0x1a0 := by by_cases h : k + 1 = 64 <;> simp [h]
      rw [hPcIf] at b4
      refine ⟨_, ⟨rf3, stB1, rfl, RegFile.get_set_same _ (by decide) _, fun r h10r h14r => ?_,
                                                               fun i => ?_⟩, ?_⟩
      · dsimp only [rf3, rf2, rf1]
        rw [RegFile.get_set_of_ne _ h10r.symm, RegFile.get_set_of_ne _ h14r.symm,
          RegFile.get_set_of_ne _ h14r.symm]
        exact hPres r h10r h14r
      · dsimp only [stB1]
        by_cases hi : i = ik
        · subst hi; rw [c2StackSet_same, ite_eq_left (by dsimp only [ik]; omega)]
        · rw [c2StackSet_ne _ hi, hStB i]
          have hne : i.val ≠ base + k := fun h => hi (Fin.ext h)
          by_cases hlt : base ≤ i.val ∧ i.val < base + k
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      · have hAll := (((b0.trans b1).trans b2).trans b3).trans b4
        have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 :=
          fun h e => e ▸ h
        exact hCast hAll (by simp only [c2NttBiasIterLeak, ik, base, List.cons_append,
                               List.nil_append])
  rcases hInvB with ⟨rfB, stB, rfl, _, hPresB, hStB⟩
  simp only [↓reduceIte] at hLoopB
  have hstBEq : stB = swarNttBiasUpdate buf st2 := funext hStB
  rw [hstBEq] at hLoopB
  let stBias := swarNttBiasUpdate buf st2
  have hrfB11 : rfB.get .x11 = 0x0758#32 :=
    (hPresB .x11 (by decide) (by decide)).trans
      (by dsimp only [r3, r2, r1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
  have q0 := c2_step_imm (d := ⟨rfB, mkCore2Mem stBias, csrs⟩) (rd := .x4)
    (v := 0x0758#32 + BitVec.ofNat 32 (2 * 53)) (by decide)
    (c2_fd 0x1ac 4 ⟨.ADDI .x4 .x11 (.int64 106)⟩ (by decide))
    (Or.inl ⟨.x11, 106, rfl, by rw [hrfB11]; decide⟩)
  let rL0 := rfB.set .x4 (0x0758#32 + BitVec.ofNat 32 (2 * 53))
  have hro0 : core2RodataWords.getD 0 0#32 = BitVec.ofNat 32 mlkemQInv32 := by decide
  have q1 := c2_step_lw_rodata (regs := rL0) (st := stBias) (csrs := csrs) (idx := ⟨0, by decide⟩)
    (by decide) (c2_fd 0x1b0 4 ⟨.LW .x9 { base := .x11, offset := .int64 0 }⟩ (by decide))
    (by rw [RegFile.get_set_of_ne _ (by decide), hrfB11]; decide)
  rw [hro0] at q1; let rL1 := rL0.set .x9 (BitVec.ofNat 32 mlkemQInv32)
  have q2 := c2_step_imm (d := ⟨rL1, mkCore2Mem stBias, csrs⟩) (rd := .x26) (v := 0x10000#32)
    (by decide) (c2_fd 0x1b4 2 ⟨.LUI .x26 (.int64 16)⟩ (by decide))
    (Or.inr (Or.inl ⟨16, rfl, by decide⟩))
  let rL2 := rL1.set .x26 0x10000#32
  have q3 := c2_step_imm (d := ⟨rL2, mkCore2Mem stBias, csrs⟩) (rd := .x26) (v := 0xFFFF#32)
    (by decide) (c2_fd 0x1b6 2 ⟨.ADDI .x26 .x26 (.int64 (-1))⟩ (by decide))
    (Or.inl ⟨.x26, -1, rfl, by rw [RegFile.get_set_same _ (by decide)]; decide⟩)
  let rL3 := rL2.set .x26 0xFFFF#32
  have q4 := c2_step_imm (d := ⟨rL3, mkCore2Mem stBias, csrs⟩) (rd := .x5) (v := 256#32)
    (by decide) (c2_fd 0x1b8 4 ⟨.ADDI .x5 .x0 (.int64 256)⟩ (by decide))
    (Or.inl ⟨.x0, 256, rfl, by rw [RegFile.get_x0]; decide⟩)
  let rL4 := rL3.set .x5 256#32
  have hPres0 : ∀ r : Reg, r ≠ .x4 → r ≠ .x5 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x14 → r ≠ .x26 → rL4.get r = regs.get r :=
        fun r h4 h5 h9 h10 h11 h12 h13 h14 h26 => by
    dsimp only [rL4, rL3, rL2, rL1, rL0]
    rw [RegFile.get_set_of_ne _ h5.symm, RegFile.get_set_of_ne _ h26.symm,
      RegFile.get_set_of_ne _ h26.symm, RegFile.get_set_of_ne _ h9.symm,
      RegFile.get_set_of_ne _ h4.symm, hPresB r h10 h14]
    dsimp only [r3, r2, r1]
    rw [RegFile.get_set_of_ne _ h13.symm, RegFile.get_set_of_ne _ h12.symm,
      RegFile.get_set_of_ne _ h11.symm]
  refine ⟨rL4, ?_,
    (hPres0 .x2 (by decide) (by decide) (by decide) (by decide) (by
                                                                   decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans hx2,
    (hPres0 .x3 (by decide) (by decide) (by decide) (by decide) (by
                                                                   decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans hx3,
    hPres0 .x8 (by decide) (by decide) (by decide) (by decide) (by
                                                                  decide)
                                                                    (by decide) (by decide)
                                                                          (by decide) (by decide),
    by dsimp only [rL4, rL3, rL2, rL1]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                                      RegFile.get_set_same _ (by decide)],
    by dsimp only [rL4, rL3]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)],
    by dsimp only [rL4, rL3, rL2, rL1, rL0]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    RegFile.get_set_same _ (by decide) _⟩
  have hAll := (((((((((p0.trans p1).trans p2).trans p3).trans p4).trans hLoopB).trans q0).trans
    q1).trans q2).trans q3).trans q4
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  exact hCast hAll (by
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨1, by decide⟩ : Fin 392).val)) = 0x09e4#32 by decide,
      show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨4, by decide⟩ : Fin 392).val)) = 0x09f0#32 by decide,
      show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨6, by decide⟩ : Fin 392).val)) = 0x09f8#32 by decide,
      show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨0, by decide⟩ : Fin 90).val)) = 0x0758#32 by decide,
      show (0x0758#32 + BitVec.ofNat 32 (4 * (⟨4, by decide⟩ : Fin 90).val)) = 0x0768#32 by decide])

/-- Pure arithmetic facts for `L < 7` (kept outside `C2Reach` contexts so `rcases` never
abstracts over loop proofs or `List.foldl` terms). -/
private theorem ntt_layer_arith (L : Nat) (hL : L < 7) :
    2 ^ L * (2 * (64 / 2 ^ L)) = 128 ∧ 0 < 64 / 2 ^ L ∧ 4 * (64 / 2 ^ L) < 512 ∧
    0 ≠ 2 ^ L ∧ 2 ^ L ≤ 64 ∧
    (BitVec.ofNat 32 (4 * (64 / 2 ^ L))).ushiftRight 1 =
      BitVec.ofNat 32 (if L + 1 = 7 then 2 else 4 * (64 / 2 ^ (L + 1))) ∧
    (!(BitVec.ofNat 32 (if L + 1 = 7 then 2 else 4 * (64 / 2 ^ (L + 1)))).slt 4#32) =
      decide (L + 1 < 7) ∧
    (if decide (L + 1 < 7) = true then 0x1bc else 0x21c + 4) =
      if L + 1 = 7 then 0x220 else 0x1bc := by
  have h : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Single block `blk < 2 ^ L` of one SWAR CT NTT layer (`0x1c4 → 0x1c4` or `0x214`). -/
private theorem c2_do_ntt_one_block {rfM : RegFile 32} {stB : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {buf : Bool} {L blk : Nat} (hL : L < 7) (hblk : blk < 2 ^ L)
    (m2 : rfM.get .x2 = 0x09e0#32) (m3 : rfM.get .x3 = 3329#32)
    (m9 : rfM.get .x9 = BitVec.ofNat 32 mlkemQInv32) (m26 : rfM.get .x26 = 0xFFFF#32)
    (m5 : rfM.get .x5 = BitVec.ofNat 32 (4 * (64 / 2 ^ L)))
    (m6 : rfM.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf + 128)))
    (m4 : rfM.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 2 ^ L + blk)))
    (m10 : rfM.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff buf +
      blk * (2 * (64 / 2 ^ L))))) :
    let base := polyBufWordOff buf
    let step := 2 ^ L
    let lenW := 64 / step
    let zu := BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)
    let stB' := swarNttBlockUpdate base lenW blk zu stB
    ∃ rm6,
      C2Reach ⟨⟨rfM, mkCore2Mem stB, csrs⟩, Int64.ofNat 0x1c4⟩
        ⟨⟨rm6, mkCore2Mem stB', csrs⟩, Int64.ofNat (if blk + 1 = step then 0x214 else 0x1c4)⟩
        (c2NttStartIterLeak buf L blk) ∧
      rm6.get .x2 = 0x09e0#32 ∧ rm6.get .x3 = 3329#32 ∧ rm6.get .x8 = rfM.get .x8 ∧
      rm6.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rm6.get .x26 = 0xFFFF#32 ∧
      rm6.get .x5 = BitVec.ofNat 32 (4 * lenW) ∧
      rm6.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) ∧
      rm6.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + (blk + 1))) ∧
      rm6.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (blk + 1) * (2 * lenW))) := by
  let base := polyBufWordOff buf
  let step := 2 ^ L
  let lenW := 64 / step
  have hBaseLe : base + 128 ≤ 392 :=
    (show ∀ b : Bool, polyBufWordOff b + 128 ≤ 392 by decide) buf
  obtain ⟨hSL1, hSL2, _, _, hStepLe64, _, _, _⟩ := ntt_layer_arith L hL
  have hzIdx : 52 + step + blk < 180 := by dsimp only [step] at hblk ⊢; omega
  have hsbLt : step + blk < 128 := by dsimp only [step] at hblk ⊢; omega
  have hZ16 : (c2RodataGet16 ⟨52 + step + blk, hzIdx⟩).zeroExtend 32 =
      BitVec.ofNat 32 (core2ZetaU16 (step + blk)) := by
    have h1 := c2RodataGet16_zeta ⟨step + blk, hsbLt⟩
    have h2' : (⟨52 + (step + blk), by omega⟩ : Fin 180) = ⟨52 + step + blk, hzIdx⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [← h2']; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, h1, BitVec.toNat_ofNat]
  have m0 := c2_step_lhu_rodata (regs := rfM) (st := stB) (csrs := csrs)
    (h := ⟨52 + step + blk, hzIdx⟩) (by decide)
    (c2_fd 0x1c4 4 ⟨.LHU .x27 { base := .x4, offset := .int64 0 }⟩ (by decide))
    (by rw [m4]; simp [step])
  rw [hZ16] at m0; let rm1 := rfM.set .x27 (BitVec.ofNat 32 (core2ZetaU16 (step + blk)))
  have hAdd4 : (0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + blk))) + 2#32 =
      0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + (blk + 1))) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have m1 := c2_step_imm (d := ⟨rm1, mkCore2Mem stB, csrs⟩) (rd := .x4)
    (v := 0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + (blk + 1)))) (by decide)
    (c2_fd 0x1c8 4 ⟨.ADDI .x4 .x4 (.int64 2)⟩ (by decide))
    (Or.inl ⟨.x4, 2, rfl, by rw [RegFile.get_set_of_ne _ (by decide), m4]; exact hAdd4.symm⟩)
  let rm2 := rm1.set .x4 (0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + (blk + 1))))
  let zu := BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)
  have hzuMul : BitVec.ofNat 32 (core2ZetaU16 (step + blk)) * BitVec.ofNat 32 mlkemQInv32 = zu := by
    rw [← BitVec.ofNat_mul]; dsimp only [zu]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
  have m2s := c2_step_alu3 (d := ⟨rm2, mkCore2Mem stB, csrs⟩) (rd := .x27) (v := zu)
    (by decide) (c2_fd 0x1cc 4 ⟨.MUL .x27 .x27 .x9⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨.x27, .x9, rfl, by
      dsimp only [rm2, rm1]; rw [RegFile.get_set_of_ne _ (by decide),
                                                               RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), m9,
                                      hzuMul]⟩)))))))))
  let rm3 := rm2.set .x27 zu
  let p11 := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + lenW))
  have hAddP11 : (0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW)))) +
      BitVec.ofNat 32 (4 * lenW) = p11 := by
    dsimp only [p11]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have m3s := c2_step_alu3 (d := ⟨rm3, mkCore2Mem stB, csrs⟩) (rd := .x11) (v := p11)
    (by decide) (c2_fd 0x1d0 4 ⟨.ADD .x11 .x10 .x5⟩ (by decide))
    (Or.inl ⟨.x10, .x5, rfl, by
      dsimp only [rm3, rm2, rm1]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), m10,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), m5]
      exact hAddP11.symm⟩)
  let rm4 := rm3.set .x11 p11
  have m4s := c2_step_imm (d := ⟨rm4, mkCore2Mem stB, csrs⟩) (rd := .x7) (v := p11)
    (by decide) (c2_fd 0x1d4 4 ⟨.ADDI .x7 .x11 (.int64 0)⟩ (by decide))
    (Or.inl ⟨.x11, 0, rfl, by rw [RegFile.get_set_same _ (by decide)]; simp⟩)
  let rm5 := rm4.set .x7 p11
  have hBlkFit : blk * (2 * lenW) + 2 * lenW ≤ 128 := by
    have h1 : (blk + 1) * (2 * lenW) ≤ step * (2 * lenW) := Nat.mul_le_mul_right _ hblk
    rw [hSL1, Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hRm5Pres : ∀ r : Reg, r ≠ .x4 → r ≠ .x7 → r ≠ .x11 → r ≠ .x27 → rm5.get r = rfM.get r := by
    intro r h4r h7r h11r h27r; dsimp only [rm5, rm4, rm3, rm2, rm1]
    rw [RegFile.get_set_of_ne _ h7r.symm, RegFile.get_set_of_ne _ h11r.symm,
      RegFile.get_set_of_ne _ h27r.symm, RegFile.get_set_of_ne _ h4r.symm,
      RegFile.get_set_of_ne _ h27r.symm]
  obtain ⟨rfJ, hJReach, hJ11, hJPres⟩ := c2_ntt_j_loop (regs := rm5) (st := stB)
    (csrs := csrs) (buf := buf) (lenW := lenW) (blk := blk) (zu := zu) hSL2 hBlkFit
    ((hRm5Pres .x3 (by decide) (by decide) (by decide) (by decide)).trans m3)
    ((hRm5Pres .x26 (by decide) (by decide) (by decide) (by decide)).trans m26)
    (by dsimp only [rm5, rm4]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)])
    ((hRm5Pres .x10 (by decide) (by decide) (by decide) (by decide)).trans m10)
    (by dsimp only [rm5]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)])
    (RegFile.get_set_same _ (by decide) _)
  let stB' := swarNttBlockUpdate base lenW blk zu stB
  let n10M := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (blk + 1) * (2 * lenW)))
  have hn10Eq : 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW) + 2 * lenW)) = n10M := by
    dsimp only [n10M]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
  have m5s := c2_step_imm (d := ⟨rfJ, mkCore2Mem stB', csrs⟩) (rd := .x10)
    (v := n10M) (by decide) (c2_fd 0x20c 4 ⟨.ADDI .x10 .x11 (.int64 0)⟩ (by decide))
    (Or.inl ⟨.x11, 0, rfl, by rw [hJ11, hn10Eq]; simp⟩)
  let rm6 := rfJ.set .x10 n10M
  have hRm6_6 : rm6.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) := by
    rw [RegFile.get_set_of_ne _ (by decide),
      hJPres .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hRm5Pres .x6 (by decide) (by decide) (by decide) (by decide), m6]
  have hbneM : (rm6.get .x10 != rm6.get .x6) = decide (blk + 1 ≠ step) := by
    rw [RegFile.get_set_same _ (by decide), hRm6_6]; dsimp only [n10M]
    by_cases he : blk + 1 = step
    · rw [he, hSL1]; simp
    · have hlt : (blk + 1) * (2 * lenW) < 128 := by
        have : (blk + 1) < step := by dsimp only [step] at hblk he ⊢; omega
        calc (blk + 1) * (2 * lenW) < step * (2 * lenW) :=
                Nat.mul_lt_mul_of_pos_right this (by dsimp only [lenW, step]; omega)
          _ = 128 := hSL1
      have hne : 0x09e0#32 + BitVec.ofNat 32 (4 * (base + (blk + 1) * (2 * lenW))) ≠
          0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) := by
        intro h; have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
      simp only [hne, he, bne_iff_ne, ne_eq, not_false_eq_true, decide_true]
  have m6s := c2_step_branch (d := ⟨rm6, mkCore2Mem stB', csrs⟩) (tgt := 0x1c4)
    (taken := decide (blk + 1 ≠ step)) (by decide) (by decide) (by decide)
    (c2_fd 0x210 4 ⟨.BNE .x10 .x6 (.int64 (-76))⟩ (by decide))
    (Or.inr (Or.inl ⟨.x10, .x6, rfl, hbneM⟩)) (by decide)
  have hPcIfM : (if decide (blk + 1 ≠ step) = true then 0x1c4 else 0x210 + 4) =
      if blk + 1 = step then 0x214 else 0x1c4 := by by_cases h : blk + 1 = step <;> simp [h]
  rw [hPcIfM] at m6s
  have hKeepM : ∀ r : Reg, r ≠ .x4 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      r ≠ .x14 → r ≠ .x15 → r ≠ .x27 → rm6.get r = rfM.get r :=
        fun r h4r h7r h10r h11r h12r h13r h14r h15r h27r => by
    rw [RegFile.get_set_of_ne _ h10r.symm, hJPres r h10r h11r h12r h13r h14r h15r,
      hRm5Pres r h4r h7r h11r h27r]
  refine ⟨rm6, ?_,
    (hKeepM .x2 (by decide) (by decide) (by decide) (by decide) (by
                                                                   decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans m2,
    (hKeepM .x3 (by decide) (by decide) (by decide) (by decide) (by
                                                                   decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans m3,
    hKeepM .x8 (by decide) (by decide) (by decide) (by decide) (by
                                                                  decide)
                                                                    (by decide) (by decide)
                                                                          (by decide) (by decide),
    (hKeepM .x9 (by decide) (by decide) (by decide) (by decide) (by
                                                                   decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans m9,
    (hKeepM .x26 (by decide) (by decide) (by decide) (by decide) (by
                                                                    decide)
                                                                      (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans
                                                                      m26,
    (hKeepM .x5 (by decide) (by decide) (by decide) (by decide) (by
                                                                   decide)
                                                                     (by decide) (by
                                                            decide) (by
                                                            decide) (by decide)).trans m5,
    hRm6_6,
    by rw [RegFile.get_set_of_ne _ (by decide),
        hJPres .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
       dsimp only [rm5, rm4, rm3, rm2]
       rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)],
    RegFile.get_set_same _ (by decide) _⟩
  have hAllM := ((((((m0.trans m1).trans m2s).trans m3s).trans m4s).trans hJReach).trans m5s).trans
    m6s
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  exact hCast hAllM (by simp only [c2NttStartIterLeak, step, lenW, List.append_assoc,
                          List.cons_append, List.nil_append])

/-- Single layer `L < 7` of the outer SWAR CT NTT loop (`0x1bc → 0x1bc` or `0x220`). -/
private theorem c2_do_ntt_one_layer {rf : RegFile 32} {stL : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {buf : Bool} {L : Nat} (hL : L < 7)
    (h2 : rf.get .x2 = 0x09e0#32) (h3 : rf.get .x3 = 3329#32)
    (h9 : rf.get .x9 = BitVec.ofNat 32 mlkemQInv32) (h26 : rf.get .x26 = 0xFFFF#32)
    (h4 : rf.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 2 ^ L)))
    (h5 : rf.get .x5 = BitVec.ofNat 32 (4 * (64 / 2 ^ L)))
    (hst6 : stL ⟨6, by decide⟩ = polyBufAddr buf) :
    ∃ re2,
      C2Reach ⟨⟨rf, mkCore2Mem stL, csrs⟩, Int64.ofNat 0x1bc⟩
        ⟨⟨re2, mkCore2Mem (swarNttLayerUpdate buf L stL), csrs⟩,
          Int64.ofNat (if L + 1 = 7 then 0x220 else 0x1bc)⟩
        (c2NttLayerLeak buf L) ∧
      re2.get .x2 = 0x09e0#32 ∧ re2.get .x3 = 3329#32 ∧ re2.get .x8 = rf.get .x8 ∧
      re2.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ re2.get .x26 = 0xFFFF#32 ∧
      re2.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 2 ^ (L + 1))) ∧
      re2.get .x5 = BitVec.ofNat 32 (if L + 1 = 7 then 2 else 4 * (64 / 2 ^ (L + 1))) := by
  let base := polyBufWordOff buf
  have hBufAddr : polyBufAddr buf = 0x09e0#32 + BitVec.ofNat 32 (4 * base) :=
    (show ∀ b : Bool, polyBufAddr b = 0x09e0#32 +
      BitVec.ofNat 32 (4 * polyBufWordOff b) by decide) buf
  have hBufEnd : polyBufAddr buf + 512#32 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) :=
    (show ∀ b : Bool, polyBufAddr b + 512#32 =
      0x09e0#32 + BitVec.ofNat 32 (4 * (polyBufWordOff b + 128)) by decide) buf
  let step := 2 ^ L; let lenW := 64 / step
  obtain ⟨_, _, _, hstep0, _, hsrli5, hbgeAr, hPcIfL⟩ := ntt_layer_arith L hL
  have l0 := c2_step_lw_stack (regs := rf) (st := stL) (csrs := csrs) (idx := ⟨6, by decide⟩)
    (by decide) (c2_fd 0x1bc 4 ⟨.LW .x10 { base := .x2, offset := .int64 24 }⟩ (by decide))
    (by rw [h2]; decide)
  rw [hst6] at l0
  let rf1 := rf.set .x10 (polyBufAddr buf)
  have l1 := c2_step_imm (d := ⟨rf1, mkCore2Mem stL, csrs⟩) (rd := .x6)
    (v := 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128))) (by decide)
    (c2_fd 0x1c0 4 ⟨.ADDI .x6 .x10 (.int64 512)⟩ (by decide))
    (Or.inl ⟨.x10, 512, rfl, by rw [RegFile.get_set_same _ (by decide)]; exact hBufEnd.symm⟩)
  let rf2 := rf1.set .x6 (0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)))
  let blkSt : Nat → Fin 392 → BitVec 32 := fun m =>
    (List.range m).foldl (fun acc blk =>
      swarNttBlockUpdate base lenW blk
        (BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)) acc) stL
  let InvM : Nat → MachineState 32 → Prop := fun blk sM =>
    ∃ rfM, sM = ⟨⟨rfM, mkCore2Mem (blkSt blk), csrs⟩,
      Int64.ofNat (if blk = step then 0x214 else 0x1c4)⟩ ∧
      rfM.get .x2 = 0x09e0#32 ∧ rfM.get .x3 = 3329#32 ∧ rfM.get .x8 = rf.get .x8 ∧
      rfM.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rfM.get .x26 = 0xFFFF#32 ∧
      rfM.get .x5 = BitVec.ofNat 32 (4 * lenW) ∧
      rfM.get .x6 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + 128)) ∧
      rfM.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + step + blk)) ∧
      rfM.get .x10 = 0x09e0#32 + BitVec.ofNat 32 (4 * (base + blk * (2 * lenW)))
  have hInitM : InvM 0 ⟨⟨rf2, mkCore2Mem (blkSt 0), csrs⟩, Int64.ofNat 0x1c4⟩ := by
    refine ⟨rf2, by simp [step, hstep0, blkSt],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), h2],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), h3],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide)],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), h9],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), h26],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), h5],
      RegFile.get_set_same _ (by decide) _,
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_of_ne _ (by decide), h4]; simp [step],
      by dsimp only [rf2, rf1]; rw [RegFile.get_set_of_ne _ (by decide),
           RegFile.get_set_same _ (by decide), hBufAddr]; simp⟩
  obtain ⟨sM, hInvM, hLoopM⟩ := c2Reach_loop (n := step) (Inv := InvM)
    (Δf := c2NttStartIterLeak buf L) hInitM fun blk hblk sM hsM => by
      rcases hsM with ⟨rfM, rfl, m2, m3, m8, m9, m26, m5, m6, m4, m10⟩
      simp only [show blk ≠ step by omega, ↓reduceIte]
      obtain ⟨rm6, hR, r2, r3, r8, r9, r26, r5, r6, r4, r10⟩ :=
        c2_do_ntt_one_block hL hblk m2 m3 m9 m26 m5 m6 m4 m10 (stB := blkSt blk) (csrs := csrs)
      have hBlkStepEq : swarNttBlockUpdate base lenW blk
          (BitVec.ofNat 32 ((core2ZetaU16 (step + blk) * mlkemQInv32) % 2 ^ 32)) (blkSt blk) =
          blkSt (blk + 1) := by
        dsimp only [blkSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hBlkStepEq] at hR
      exact ⟨_, ⟨rm6, rfl, r2, r3, r8.trans m8, r9, r26, r5, r6, r4, r10⟩, hR⟩
  rcases hInvM with ⟨rfM, rfl, m2, m3, m8, m9, m26, m5, _, m4, _⟩
  simp only [↓reduceIte] at hLoopM
  have hLayerStepEq : blkSt step = swarNttLayerUpdate buf L stL := rfl
  rw [hLayerStepEq] at hLoopM
  let nextX5 := BitVec.ofNat 32 (if L + 1 = 7 then 2 else 4 * (64 / 2 ^ (L + 1)))
  have e0 := c2_step_imm (d := ⟨rfM, mkCore2Mem (swarNttLayerUpdate buf L stL), csrs⟩) (rd := .x5)
    (v := nextX5) (by decide) (c2_fd 0x214 4 ⟨.SRLI .x5 .x5 1⟩ (by decide))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨.x5, 1, rfl, by decide, by
        rw [m5]
        exact hsrli5.symm⟩))))))
  let re1 := rfM.set .x5 nextX5
  have e1 := c2_step_imm (d := ⟨re1, mkCore2Mem (swarNttLayerUpdate buf L stL),
    csrs⟩) (rd := .x12) (v := 4#32)
    (by decide) (c2_fd 0x218 4 ⟨.ADDI .x12 .x0 (.int64 4)⟩ (by decide))
    (Or.inl ⟨.x0, 4, rfl, by rw [RegFile.get_x0]; decide⟩)
  let re2 := re1.set .x12 4#32
  have hbge : (!(re2.get .x5).slt (re2.get .x12)) = decide (L + 1 < 7) := by
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
      RegFile.get_set_same _ (by decide)]
    exact hbgeAr
  have e2 := c2_step_branch (d := ⟨re2, mkCore2Mem (swarNttLayerUpdate buf L stL),
    csrs⟩) (tgt := 0x1bc)
    (taken := decide (L + 1 < 7)) (by decide) (by decide) (by decide)
    (c2_fd 0x21c 4 ⟨.BGE .x5 .x12 (.int64 (-96))⟩ (by decide))
    (Or.inr (Or.inr (Or.inr ⟨.x5, .x12, rfl, hbge⟩))) (by decide)
  rw [hPcIfL] at e2
  have h4next : 52 + step + step = 52 + 2 ^ (L + 1) := by
    dsimp only [step]; rw [Nat.pow_succ]; omega
  refine ⟨re2, ?_,
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), m2],
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), m3],
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), m8],
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), m9],
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), m26],
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_of_ne _ (by decide), m4, h4next],
    by dsimp only [re2, re1]; rw [RegFile.get_set_of_ne _ (by decide),
         RegFile.get_set_same _ (by decide)]⟩
  have hAllL := ((((l0.trans l1).trans hLoopM).trans e0).trans e1).trans e2
  have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
  exact hCast hAllL (by
    simp only [c2NttLayerLeak, step, List.append_assoc, List.cons_append, List.nil_append,
      show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨6,
        by decide⟩ : Fin 392).val)) = 0x09f8#32 by decide])

/-- Outer 7-layer SWAR CT NTT loop (`0x1bc → 0x220`). -/
private theorem c2_do_ntt_layers_part {rL4 : RegFile 32} {stBias : Fin 392 → BitVec 32}
    {csrs : CsrFile 32} {buf : Bool}
    (h2 : rL4.get .x2 = 0x09e0#32) (h3 : rL4.get .x3 = 3329#32)
    (h9 : rL4.get .x9 = BitVec.ofNat 32 mlkemQInv32) (h26 : rL4.get .x26 = 0xFFFF#32)
    (h4 : rL4.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 1))) (h5 : rL4.get .x5 = 256#32)
    (hst6 : stBias ⟨6, by decide⟩ = polyBufAddr buf) :
    let st7 := (List.range 7).foldl (fun acc l => swarNttLayerUpdate buf l acc) stBias
    ∃ rfL,
      C2Reach ⟨⟨rL4, mkCore2Mem stBias, csrs⟩, Int64.ofNat 0x1bc⟩
        ⟨⟨rfL, mkCore2Mem st7, csrs⟩, Int64.ofNat 0x220⟩
        (((List.range 7).map (c2NttLayerLeak buf)).flatten) ∧
      rfL.get .x2 = 0x09e0#32 ∧ rfL.get .x3 = 3329#32 ∧ rfL.get .x8 = rL4.get .x8 ∧
      (∀ i : Fin 392, ¬ (polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) →
        st7 i = stBias i) := by
  let base := polyBufWordOff buf
  have hBaseGe : 8 ≤ base := by cases buf <;> decide
  let layerSt : Nat → Fin 392 → BitVec 32 := fun L =>
    (List.range L).foldl (fun acc l => swarNttLayerUpdate buf l acc) stBias
  have hLayerOut : ∀ L ≤ 7, ∀ i : Fin 392,
      ¬ (base ≤ i.val ∧ i.val < base + 128) → layerSt L i = stBias i := by
    intro L hL; induction L with
    | zero => intro _ _; rfl
    | succ l ih =>
      intro i hi
      have hEq : layerSt (l + 1) = swarNttLayerUpdate buf l (layerSt l) := by
        dsimp only [layerSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      have hstep : 2 ^ l * (2 * (64 / 2 ^ l)) = 128 := by
        have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hAux : ∀ m ≤ 2 ^ l,
          ((List.range m).foldl (fun acc blk =>
            swarNttBlockUpdate base (64 / 2 ^ l) blk
              (BitVec.ofNat 32 ((core2ZetaU16 (2 ^ l +
                blk) * mlkemQInv32) % 2 ^ 32)) acc) (layerSt l)) i =
            layerSt l i := by
        intro m hm; induction m with
        | zero => rfl
        | succ r ihr =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hrb : (r + 1) * (2 * (64 / 2 ^ l)) ≤ 128 := by
            calc (r + 1) * (2 * (64 / 2 ^ l)) ≤ 2 ^ l * (2 * (64 / 2 ^ l)) :=
              Nat.mul_le_mul_right _ hm
              _ = 128 := hstep
          rw [Nat.add_mul, Nat.one_mul] at hrb
          simp only [swarNttBlockUpdate,
            show ¬ (base + r * (2 * (64 / 2 ^ l)) ≤ i.val ∧
              i.val < base + r * (2 * (64 / 2 ^ l)) + 64 / 2 ^ l) by omega,
            show ¬ (base + r * (2 * (64 / 2 ^ l)) + 64 / 2 ^ l ≤ i.val ∧
              i.val < base + r * (2 * (64 / 2 ^ l)) + 2 * (64 / 2 ^ l)) by omega,
            ↓reduceIte]
          exact ihr (by omega)
      rw [hEq]; exact (hAux (2 ^ l) (Nat.le_refl _)).trans (ih (by omega) i hi)
  let InvL : Nat → MachineState 32 → Prop := fun L s =>
    ∃ rf, s = ⟨⟨rf, mkCore2Mem (layerSt L), csrs⟩, Int64.ofNat (if L = 7 then 0x220 else 0x1bc)⟩ ∧
      rf.get .x2 = 0x09e0#32 ∧ rf.get .x3 = 3329#32 ∧ rf.get .x8 = rL4.get .x8 ∧
      rf.get .x9 = BitVec.ofNat 32 mlkemQInv32 ∧ rf.get .x26 = 0xFFFF#32 ∧
      rf.get .x4 = 0x0758#32 + BitVec.ofNat 32 (2 * (52 + 2 ^ L)) ∧
      rf.get .x5 = BitVec.ofNat 32 (if L = 7 then 2 else 4 * (64 / 2 ^ L))
  have hInitL : InvL 0 ⟨⟨rL4, mkCore2Mem (layerSt 0), csrs⟩, Int64.ofNat 0x1bc⟩ :=
    ⟨rL4, rfl, h2, h3, rfl, h9, h26, h4, h5⟩
  obtain ⟨sL, hInvL, hLoopL⟩ := c2Reach_loop (n := 7) (Inv := InvL) (Δf := c2NttLayerLeak buf)
    hInitL fun L hL s hs => by
      rcases hs with ⟨rf, rfl, h2, h3, h8, h9, h26, h4, h5⟩
      simp only [show L ≠ 7 by omega, ↓reduceIte] at h5 ⊢
      have hst6L : layerSt L ⟨6, by decide⟩ = polyBufAddr buf :=
        (hLayerOut L (by omega) ⟨6, by decide⟩ (by dsimp only; omega)).trans hst6
      obtain ⟨re2, hR, r2, r3, r8, r9, r26, r4, r5⟩ :=
        c2_do_ntt_one_layer hL h2 h3 h9 h26 h4 h5 hst6L (csrs := csrs)
      have hEq : swarNttLayerUpdate buf L (layerSt L) = layerSt (L + 1) := by
        dsimp only [layerSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      rw [hEq] at hR
      exact ⟨_, ⟨re2, rfl, r2, r3, r8.trans h8, r9, r26, r4, r5⟩, hR⟩
  rcases hInvL with ⟨rfL, rfl, hL2, hL3, hL8, _, _, _, _⟩
  simp only [↓reduceIte] at hLoopL
  exact ⟨rfL, hLoopL, hL2, hL3, hL8, hLayerOut 7 (Nat.le_refl _)⟩

/-- **Full `do_ntt` (`0x194 → ra`) `C2Reach` + Functional Correctness + CT Spec:**
On any polynomial buffer `buf : Bool` (`POLY0` or `POLY1`) whose 256 `u16` lanes are `≤ 3332`,
`do_ntt` executes with exact secret-independent leakage `c2DoNttLeak buf ra` (`C2LeakSafe`),
returns to `ra` with `x1 = ra`, `x2 = 0x09e0`, `x3 = 3329`, preserves every stack slot outside
`{1, 6} ∪ buf`, produces output coefficients in `[7, 49931]`, and satisfies
`PolyModEq (c2Poly st' buf) (ntt (c2Poly st buf))`! -/
theorem c2_do_ntt_spec {regs : RegFile 32} {st : Fin 392 → BitVec 32} {csrs : CsrFile 32}
    {buf : Bool} {ra : BitVec 32}
    (hraEven : ra.toNat % 2 = 0)
    (hx1 : regs.get .x1 = ra) (hx2 : regs.get .x2 = 0x09e0#32)
    (hx3 : regs.get .x3 = 3329#32) (hx10 : regs.get .x10 = polyBufAddr buf)
    (hst4 : st ⟨4, by decide⟩ = 0x0758#32)
    (hIn : ∀ (i : Nat) (hi : i < 128),
      let w := st ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff,
                                                Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      swarLo16 w.toNat ≤ 3332 ∧ swarHi16 w.toNat ≤ 3332) :
    let st' := swarDoNttStack buf ra st
    ∃ regs',
      C2Reach ⟨⟨regs, mkCore2Mem st, csrs⟩, Int64.ofNat 0x194⟩
        ⟨⟨regs', mkCore2Mem st', csrs⟩, Int64.ofBitVec (ra.zeroExtend 64)⟩ (c2DoNttLeak buf ra) ∧
      regs'.get .x1 = ra ∧ regs'.get .x2 = 0x09e0#32 ∧ regs'.get .x3 = 3329#32 ∧
      regs'.get .x8 = regs.get .x8 ∧
      st' ⟨4, by decide⟩ = 0x0758#32 ∧
      (∀ i : Fin 392, i.val ≠ 1 → i.val ≠ 6 →
        ¬ (polyBufWordOff buf ≤ i.val ∧ i.val < polyBufWordOff buf + 128) → st' i = st i) ∧
      (∀ (i : Nat) (hi : i < 128),
        let w := st' ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff,
                                                   Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        7 ≤ swarLo16 w.toNat ∧ swarLo16 w.toNat ≤ 49931 ∧
        7 ≤ swarHi16 w.toNat ∧ swarHi16 w.toNat ≤ 49931) ∧
      PolyModEq (c2Poly st' buf) (ntt (c2Poly st buf)) := by
  let base := polyBufWordOff buf
  have hBaseGe : 8 ≤ base := by cases buf <;> decide
  let st1 := c2StackSet st ⟨1, by decide⟩ ra
  let st2 := c2StackSet st1 ⟨6, by decide⟩ (polyBufAddr buf)
  let stBias := swarNttBiasUpdate buf st2
  have hBias1 : stBias ⟨1, by decide⟩ = ra := by
    dsimp only [stBias, swarNttBiasUpdate]; rw [ite_eq_right (by omega)]
    dsimp only [st2, st1]; rw [c2StackSet_ne _ (by decide), c2StackSet_same]
  have hBias4 : stBias ⟨4, by decide⟩ = 0x0758#32 := by
    dsimp only [stBias, swarNttBiasUpdate]; rw [ite_eq_right (by omega)]
    dsimp only [st2, st1]; rw [c2StackSet_ne _ (by decide), c2StackSet_ne _ (by decide), hst4]
  have hBias6 : stBias ⟨6, by decide⟩ = polyBufAddr buf := by
    dsimp only [stBias, swarNttBiasUpdate]; rw [ite_eq_right (by omega)]
    dsimp only [st2]; rw [c2StackSet_same]
  obtain ⟨rL4, hBiasR, hB2, hB3, hB8, hB9, hB26, hB4, hB5⟩ :=
    c2_do_ntt_bias_part hx1 hx2 hx3 hx10 hst4 (csrs := csrs)
  obtain ⟨rfL, hLayersR, hL2, hL3, hL8, hLOut⟩ :=
    c2_do_ntt_layers_part hB2 hB3 hB9 hB26 hB4 hB5 hBias6 (csrs := csrs)
  let layerSt : Nat → Fin 392 → BitVec 32 := fun L =>
    (List.range L).foldl (fun acc l => swarNttLayerUpdate buf l acc) stBias
  have ep0 := c2_step_lw_stack (regs := rfL) (st := layerSt 7) (csrs := csrs) (idx := ⟨1,
    by decide⟩)
    (by decide) (c2_fd 0x220 2 ⟨.LW .x1 { base := .x2, offset := .int64 4 }⟩ (by decide))
    (by rw [hL2]; decide)
  have h1Eq : layerSt 7 ⟨1, by decide⟩ = ra :=
    (hLOut ⟨1, by decide⟩ (by dsimp only; omega)).trans hBias1
  rw [h1Eq] at ep0
  let rfF := rfL.set .x1 ra
  have ep1 := c2_step_jr (d := ⟨rfF, mkCore2Mem (layerSt 7), csrs⟩) (ra := ra) (by decide) hraEven
    (c2_fd 0x222 2 ⟨.JALR .x0 .x1 (.int64 0)⟩ (by decide)) (by
                                                              rw [RegFile.get_set_same _
                                                                (by decide)])
  have hBiasMod : PolyModEq (c2Poly stBias buf) (nttPrefix 0 (c2Poly st buf)) := by
    intro idx hidx
    have hw : idx / 2 < 128 := by dsimp only [mlkemN] at hidx; omega
    have hmap : ((c2Poly st buf).map (· % mlkemQ)).getD idx 0 % mlkemQ =
        (c2Poly st buf).getD idx 0 % mlkemQ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (c2Poly st buf)[idx]? <;> simp
    dsimp only [nttPrefix]; rw [hmap]; dsimp only [c2Poly]
    rw [polyOfWords128_getD _ hidx, polyOfWords128_getD _ hidx,
      c2PolyWords_getD _ buf hw, c2PolyWords_getD _ buf hw]
    let wi : Fin 392 := ⟨polyBufWordOff buf + idx / 2, by cases buf <;> simp only [polyBufWordOff,
                                                            Bool.false_eq_true,
                                                              ↓reduceIte] <;> omega⟩
    have hst2wi : st2 wi = st wi := by
      dsimp only [st2, st1, wi]
      rw [c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
        c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
    have hInW := hIn (idx / 2) hw
    by_cases h64 : idx / 2 < 64
    · have hbw : stBias wi = st wi + 0x5b075b07#32 := by
        dsimp only [stBias, swarNttBiasUpdate, wi]; rw [ite_eq_left (by omega), hst2wi]
      have h7lo : swarLo16 (0x5b075b07#32 : BitVec 32).toNat = 7 * mlkemQ := by decide
      have h7hi : swarHi16 (0x5b075b07#32 : BitVec 32).toNat = 7 * mlkemQ := by decide
      have hadd := swar_bv32_add_lanes (st wi) 0x5b075b07#32
        (by rw [h7lo]; have hq : mlkemQ = 3329 := rfl; dsimp only [wi] at hInW ⊢; omega)
        (by rw [h7hi]; have hq : mlkemQ = 3329 := rfl; dsimp only [wi] at hInW ⊢; omega)
      dsimp only; rw [show (⟨polyBufWordOff buf + idx / 2, _⟩ : Fin 392) = wi from rfl, hbw]
      by_cases he : idx % 2 = 0
      · simp only [he, ↓reduceIte]; rw [hadd.1, h7lo, Nat.add_mul_mod_self_right]
      · simp only [he, ↓reduceIte]; rw [hadd.2, h7hi, Nat.add_mul_mod_self_right]
    · have hbw : stBias wi = st wi := by
        dsimp only [stBias, swarNttBiasUpdate, wi]; rw [ite_eq_right (by omega), hst2wi]
      dsimp only; rw [show (⟨polyBufWordOff buf + idx / 2, _⟩ : Fin 392) = wi from rfl, hbw]
  have hAlg : ∀ L ≤ 7,
      (∀ (i : Nat) (hi : i < 128),
        let w := layerSt L ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff,
                                                         Bool.false_eq_true, ↓reduceIte] <;> omega⟩
        (L = 0 → i < 64 → 7 * mlkemQ ≤ swarLo16 w.toNat ∧ swarLo16 w.toNat ≤ 7 * mlkemQ + 3332 ∧
          7 * mlkemQ ≤ swarHi16 w.toNat ∧ swarHi16 w.toNat ≤ 7 * mlkemQ + 3332) ∧
        (0 < L → 7 * mlkemQ - L * (mlkemQ - 1) ≤ swarLo16 w.toNat ∧
          swarLo16 w.toNat ≤ 7 * mlkemQ + 3332 + L * (mlkemQ - 1) ∧
          7 * mlkemQ - L * (mlkemQ - 1) ≤ swarHi16 w.toNat ∧
          swarHi16 w.toNat ≤ 7 * mlkemQ + 3332 + L * (mlkemQ - 1))) ∧
      PolyModEq (c2Poly (layerSt L) buf) (nttPrefix L (c2Poly st buf)) := by
    intro L hL; induction L with
    | zero =>
      refine ⟨fun i hi => ⟨fun _ h64 => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩, hBiasMod⟩
      let wi : Fin 392 := ⟨polyBufWordOff buf + i, by cases buf <;> simp only [polyBufWordOff,
                                                        Bool.false_eq_true, ↓reduceIte] <;> omega⟩
      have hst2wi : st2 wi = st wi := by
        dsimp only [st2, st1, wi]
        rw [c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          c2StackSet_ne _ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
      have hbw : layerSt 0 wi = st wi + 0x5b075b07#32 := by
        change stBias wi = st wi + 0x5b075b07#32
        dsimp only [stBias, swarNttBiasUpdate, wi]; rw [ite_eq_left (by omega), hst2wi]
      have h7lo : swarLo16 (0x5b075b07#32 : BitVec 32).toNat = 7 * mlkemQ := by decide
      have h7hi : swarHi16 (0x5b075b07#32 : BitVec 32).toNat = 7 * mlkemQ := by decide
      have hInI := hIn i hi
      have hadd := swar_bv32_add_lanes (st wi) 0x5b075b07#32
        (by rw [h7lo]; have hq : mlkemQ = 3329 := rfl; exact by dsimp only [wi] at hInI ⊢; omega)
        (by rw [h7hi]; have hq : mlkemQ = 3329 := rfl; exact by dsimp only [wi] at hInI ⊢; omega)
      show 7 * mlkemQ ≤ swarLo16 (layerSt 0 wi).toNat ∧ _
      rw [hbw, hadd.1, hadd.2, h7lo, h7hi]
      dsimp only [wi] at hInI ⊢; omega
    | succ l ih =>
      obtain ⟨hBndL, hModL⟩ := ih (by omega)
      have hEq : layerSt (l + 1) = swarNttLayerUpdate buf l (layerSt l) := by
        dsimp only [layerSt]; rw [List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
      have hSnd := swarNttLayerUpdate_sound buf l (by omega) (layerSt l) hBndL
      have hL7 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 := by omega
      have hCongr : nttLayer (c2Poly (layerSt l) buf) (2 ^ l) (128 / 2 ^ l) =
          nttLayer (nttPrefix l (c2Poly st buf)) (2 ^ l) (128 / 2 ^ l) :=
        nttLayer_congr_mod (2 ^ l) (128 / 2 ^ l) hModL
          (by rcases hL7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases hL7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      rw [hEq]
      refine ⟨fun i hi => ⟨fun h => absurd h (Nat.succ_ne_zero _), fun _ => hSnd.2.1 i hi⟩, ?_⟩
      intro idx hidx; rw [hSnd.2.2 idx hidx, hCongr]; rfl
  obtain ⟨hBnd7, hMod7⟩ := hAlg 7 (Nat.le_refl _)
  have hStEq : swarDoNttStack buf ra st = layerSt 7 := rfl
  refine ⟨rfF, ?_, RegFile.get_set_same _ (by decide) _,
    by rw [RegFile.get_set_of_ne _ (by decide), hL2],
    by rw [RegFile.get_set_of_ne _ (by decide), hL3],
    by rw [RegFile.get_set_of_ne _ (by decide), hL8, hB8],
    (hLOut ⟨4, by decide⟩ (by dsimp only; omega)).trans hBias4, fun i h1 h6 hOut => ?_,
                    fun i hi => ?_, ?_⟩
  · have hTot := ((hBiasR.trans hLayersR).trans ep0).trans ep1
    have hCast : ∀ {s1 s2 l1 l2}, C2Reach s1 s2 l1 → l1 = l2 → C2Reach s1 s2 l2 := fun h e => e ▸ h
    rw [hStEq]
    exact hCast hTot (by
      simp only [c2DoNttLeak, List.append_assoc, List.cons_append, List.nil_append,
        show (0x09e0#32 + BitVec.ofNat 32 (4 * (⟨1,
          by decide⟩ : Fin 392).val)) = 0x09e4#32 by decide])
  · rw [show swarDoNttStack buf ra st i = stBias i from hLOut i hOut]
    dsimp only [stBias, swarNttBiasUpdate]
    rw [ite_eq_right (by omega)]; dsimp only [st2, st1]
    rw [c2StackSet_ne _ (fun h => h6 (congrArg Fin.val h)),
      c2StackSet_ne _ (fun h => h1 (congrArg Fin.val h))]
  · have hb := (hBnd7 i hi).2 (by decide)
    have hq : mlkemQ = 3329 := rfl
    dsimp only at hb ⊢; rw [hStEq]; omega
  · rw [hStEq, ← nttPrefix_seven]; exact hMod7

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
