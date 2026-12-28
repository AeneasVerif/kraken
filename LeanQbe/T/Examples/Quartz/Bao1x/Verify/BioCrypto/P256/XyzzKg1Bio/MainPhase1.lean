/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.MainPhase1Mmadd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrXyzzDbl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrXyzzMadd
import Kraken.RISCV.Regs

/-!
# Phase-1 Complete Comb Scalar Multiplication (`0x0..0x81c`, 774,536 Steps)

Combines `MainPhase1Prologue` (209 steps), `MainPhase1Mmadd` (5,417 steps), and the 31-step comb
loop (`0x808..0x81c`, 768,910 steps) into the single headline **`phase1_exec`**, proving that for
ANY valid secret scalar `1 ≤ k < n256`, Core 0 reaches `0x81c` with exact Montgomery `(X, ZZ)` at
`st[0..7]` and `st[16..23]` representing `x_affine(k * G)` (`ZZ % p256 ≠ 0`), `FIFO0/1/2 = []`,
and `FIFO3 = [0#2 ++ clks.getD 4 0#30]`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Comb Loop Specs, Static Checks & PC Trace (`0x808..0x81c`) -/

noncomputable def combDecSpecs : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x13 .x13 (.int64 (-1))⟩), (2, ⟨.SW .x13 ⟨.x2, .int64 0xe0⟩⟩)]

private theorem p1_checks_comb :
    checkHalfSpecs 0x808 [(2, ⟨.LW .x13 ⟨.x2, .int64 0xe0⟩⟩)] = true ∧
    checkHalfSpecs 0x80a [(2, ⟨.BEQ .x13 .x0 (.int64 18)⟩)] = true ∧
    checkHalfSpecs 0x80c combDecSpecs = true ∧
    checkHalfSpecs 0x810 [(2, ⟨.JAL .x1 (.int64 (-1980))⟩)] = true ∧
    checkHalfSpecs 0x812 [(2, ⟨.ADDI .x10 .x0 (.int64 1)⟩)] = true ∧
    checkHalfSpecs 0x814 [(2, ⟨.JAL .x1 (.int64 (-1858))⟩)] = true ∧
    checkHalfSpecs 0x816 [(2, ⟨.ADDI .x10 .x0 (.int64 0)⟩)] = true ∧
    checkHalfSpecs 0x818 [(2, ⟨.JAL .x1 (.int64 (-1862))⟩)] = true ∧
    checkHalfSpecs 0x81a [(2, ⟨.JAL .x0 (.int64 (-18))⟩)] = true := by decide +kernel

private theorem p1_pcs_pure_comb :
    checkPcsValidPureFast [0x808, 0x80a, 0x80c, 0x80e, 0x810, 0x812, 0x814, 0x816, 0x818, 0x81a] =
      true := by decide +kernel

noncomputable def combIterPcs (skipYz : Bool) : List (BitVec 32) :=
  [0x808#32, 0x80a#32, 0x80c#32, 0x80e#32, 0x810#32] ++ xyzzDblPcs ++
  [0x812#32, 0x814#32] ++ xyzzMaddPcs false ++
  [0x816#32, 0x818#32] ++ xyzzMaddPcs skipYz ++ [0x81a#32]

noncomputable def p1CombLoopPcs : List (BitVec 32) :=
  repeatPcs 30 (combIterPcs false) ++ combIterPcs true ++ [0x808#32, 0x80a#32]

noncomputable def phase1Pcs : List (BitVec 32) :=
  p1ProloguePcs ++ p1MmaddPcs ++ p1CombLoopPcs

theorem combIterPcs_length (skipYz : Bool) :
    (combIterPcs skipYz).length = if skipYz then 22388 else 24884 := by
  cases skipYz <;>
    simp only [combIterPcs, List.length_append, List.length_cons, List.length_nil,
      xyzzDblPcs_length, xyzzMaddPcs_length, Bool.false_eq_true, ↓reduceIte]

theorem p1CombLoopPcs_length : p1CombLoopPcs.length = 768910 := by
  simp only [p1CombLoopPcs, List.length_append, repeatPcs_length, combIterPcs_length,
    List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte]

theorem phase1Pcs_length : phase1Pcs.length = 774535 := by
  simp only [phase1Pcs, List.length_append, p1ProloguePcs_length, p1MmaddPcs_length,
    p1CombLoopPcs_length]

/-! ## 2. Single Comb Iteration & 31-Step Comb Loop (`0x808..0x81c`) -/

private theorem comb_exit_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x808)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hj0 : st ⟨56, by decide⟩ = 0#32) :
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = 2 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] [0x808#32, 0x80a#32]) ∧
      XyzzRel c₁ sh₁ (regs.set .x13 0#32) st 0x81c ∧
      sh₁.fifos = sh₀.fifos := by
  have hc := p1_checks_comb; have hp := p1_pcs_pure_comb
  have he0i : (0xe0 : Int64).toBitVec.setWidth 32 = 0xe0#32 := by decide
  have ha56 : (0x0efc#32 : BitVec 32) + 0xe0#32 = sgSlotAddr 56 := by decide
  have hb56 := sgSlotAddr_bounds (i := 56) (by decide)
  have hst56 : ∀ h, st ⟨((sgSlotAddr 56).toNat - 0x0efc) / 4, h⟩ = 0#32 := fun h => by
    rw [sgSlotAddr_fin (by decide) h]; exact hj0
  have hx08 : execPureBlock regs st 0x808 [(2, ⟨.LW .x13 ⟨.x2, .int64 0xe0⟩⟩)] =
      some (regs.set .x13 0#32, st, [.fetch 0x808#32 2, .load (sgSlotAddr 56) .W32]) := by
    simp only [execPureBlock, execPureOp, hsp, he0i, ha56, hb56.1, hb56.2.1, hb56.2.2, and_self,
      ↓reduceDIte, hst56, List.append_nil, List.cons_append, List.nil_append]
  have hct08 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.1 hx08) rfl rfl rfl
  have hlk08 := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hx08
  have hfd0a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.1).1
  have hbeqT : ((regs.set .x13 0#32).get .x13 == (regs.set .x13 0#32).get .x0) = true := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]; decide
  have hct0a : CtReach ⟨⟨regs.set .x13 0#32, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x80a⟩
      ⟨⟨regs.set .x13 0#32, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x81c⟩
      [.fetch 0x80a#32 2, .branch true] :=
    ctReach_cast (ct_step_branch (d := ⟨regs.set .x13 0#32, mkXyzzKgMem st, {}⟩)
      (tgt := 0x81c) (taken := true) (by decide) (by decide) (by decide) hfd0a
      (Or.inl ⟨.x13, .x0, 18, rfl, hbeqT, by decide⟩)) rfl rfl rfl
  have h0aP : checkLeakValidPure [.fetch 0x80a#32 2, .branch true] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x80a]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hLp : checkLeakValidPure ([.fetch 0x808#32 2, .load (sgSlotAddr 56) .W32] ++
      [.fetch 0x80a#32 2, .branch true]) = true := by
    simp only [checkLeakValidPure_append, hlk08.1, h0aP]; rfl
  obtain ⟨c1, sh1, e1, rel1, f1⟩ := xyzzExec_of_ctReach hrel₀ (hct08.trans hct0a) hLp
    (by decide) (by decide)
  exact ⟨c1, sh1,
    fun clks hcl => by simpa [fetchPcsOfLeak] using e1 clks (by simpa [fetchPcsOfLeak] using hcl),
    rel1, f1⟩

private theorem comb_iter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {j : Nat}
    (hj1 : 1 ≤ j) (hj31 : j ≤ 31)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x808)
    (hsp : regs.get .x2 = 0x0efc#32)
    (hjSt : st ⟨56, by decide⟩ = BitVec.ofNat 32 j)
    (hf0 : (sh₀.fifos.get 0).entries = [])
    (hf1 : (sh₀.fifos.get 1).entries = [])
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let B := evalStack8 st 57 (by decide)
    let j' := j - 1
    let skipYz := decide (j' = 0)
    let pt1 := xyzzDblMont (stackXyzzPt st)
    let idxH := combColIdx (combColBits B true j')
    let negH := combColNeg (combColBits B true j')
    let yHM := evalWords32 (tbl2x4YWords true idxH)
    let pt2 := xyzzMaddMont pt1 (evalWords32 (tbl2x4XWords true idxH))
      (if negH then fpOpp yHM else yHM)
    let idxL := combColIdx (combColBits B false j')
    let negL := combColNeg (combColBits B false j')
    let yLM := evalWords32 (tbl2x4YWords false idxL)
    let pt3 := xyzzMaddMont pt2 (evalWords32 (tbl2x4XWords false idxL))
      (if negL then fpOpp yLM else yLM)
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = (if skipYz then 22388 else 24884) →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops (combIterPcs skipYz)) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x808 ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      st₁ ⟨56, by decide⟩ = BitVec.ofNat 32 j' ∧
      (∀ i : Fin 65, 57 ≤ i.val → st₁ i = st i) ∧
      (if skipYz then
        slotMod st₁ 0 (by decide) = pt3.X ∧ slotMod st₁ 16 (by decide) = pt3.ZZ
       else stackXyzzPt st₁ = pt3) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  dsimp only
  have hc := p1_checks_comb; have hp := p1_pcs_pure_comb
  have he0i : (0xe0 : Int64).toBitVec.setWidth 32 = 0xe0#32 := by decide
  have ha56 : (0x0efc#32 : BitVec 32) + 0xe0#32 = sgSlotAddr 56 := by decide
  have hb56 := sgSlotAddr_bounds (i := 56) (by decide)
  have hst56 : ∀ h, st ⟨((sgSlotAddr 56).toNat - 0x0efc) / 4, h⟩ = BitVec.ofNat 32 j := fun h => by
    rw [sgSlotAddr_fin (by decide) h]; exact hjSt
  have hsubJ : BitVec.ofNat 32 j + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (j - 1) := by
    have hj' : j = (j - 1) + 1 := by omega
    rw [hj']; exact bv32_sub1_nat (j - 1)
  let st0 := stackSet st ⟨56, by decide⟩ (BitVec.ofNat 32 (j - 1))
  have hupd56 : ∀ h, stackSet st ⟨((sgSlotAddr 56).toNat - 0x0efc) / 4,
    h⟩ (BitVec.ofNat 32 (j - 1)) =
      st0 := fun h => by dsimp only [st0]; rw [sgSlotAddr_fin (by decide) h]
  have hx08 : execPureBlock regs st 0x808 [(2, ⟨.LW .x13 ⟨.x2, .int64 0xe0⟩⟩)] =
      some (regs.set .x13 (BitVec.ofNat 32 j), st,
        [.fetch 0x808#32 2, .load (sgSlotAddr 56) .W32]) := by
    simp only [execPureBlock, execPureOp, hsp, he0i, ha56, hb56.1, hb56.2.1, hb56.2.2, and_self,
      ↓reduceDIte, hst56, List.append_nil, List.cons_append, List.nil_append]
  have hct08 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.1 hx08) rfl rfl rfl
  have hlk08 := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hx08
  have hfd0a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.1).1
  have hbeqF : ((regs.set .x13 (BitVec.ofNat 32 j)).get .x13 ==
      (regs.set .x13 (BitVec.ofNat 32 j)).get .x0) = false := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)] at this
    omega
  have hct0a : CtReach ⟨⟨regs.set .x13 (BitVec.ofNat 32 j), mkXyzzKgMem st, {}⟩, Int64.ofNat 0x80a⟩
      ⟨⟨regs.set .x13 (BitVec.ofNat 32 j), mkXyzzKgMem st, {}⟩, Int64.ofNat 0x80c⟩
      [.fetch 0x80a#32 2, .branch false] :=
    ctReach_cast (ct_step_branch (d := ⟨regs.set .x13 (BitVec.ofNat 32 j), mkXyzzKgMem st, {}⟩)
      (tgt := 0x81c) (taken := false) (by decide) (by decide) (by decide) hfd0a
      (Or.inl ⟨.x13, .x0, 18, rfl, hbeqF, by decide⟩)) rfl rfl rfl
  have h0aP : checkLeakValidPure [.fetch 0x80a#32 2, .branch false] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x80a]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hx0c : execPureBlock (regs.set .x13 (BitVec.ofNat 32 j)) st 0x80c combDecSpecs =
      some ((regs.set .x13 (BitVec.ofNat 32 j)).set .x13 (BitVec.ofNat 32 (j - 1)), st0,
        [.fetch 0x80c#32 2, .fetch 0x80e#32 2, .store (sgSlotAddr 56) .W32]) := by
    simp only [combDecSpecs, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hsp, he0i, ha56, hb56.1, hb56.2.1, hb56.2.2, and_self, ↓reduceDIte, hsubJ, hupd56, ne_eq,
      reduceCtorEq, not_false_eq_true, List.append_nil, List.cons_append, List.nil_append]
  have hct0c := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.1 hx0c) rfl rfl rfl
  have hlk0c := execPureBlock_leak_spec (by decide) (pure_sublist hp (by decide)) hx0c
  let r0 := (regs.set .x13 (BitVec.ofNat 32 j)).set .x13 (BitVec.ofNat 32 (j - 1))
  have hfd10 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.1).1
  have hct10 : CtReach ⟨⟨r0, mkXyzzKgMem st0, {}⟩, Int64.ofNat 0x810⟩
      ⟨⟨r0.set .x1 0x812#32, mkXyzzKgMem st0, {}⟩, Int64.ofNat 0x54⟩ [.fetch 0x810#32 2, .jump] :=
    ctReach_cast (ct_step_jal (d := ⟨r0, mkXyzzKgMem st0, {}⟩) (tgt := 0x54)
      (by decide) (by decide) (by decide) hfd10 (by decide)) rfl rfl rfl
  have h10P : checkLeakValidPure [.fetch 0x810#32 2, .jump] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x810]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hL0p : checkLeakValidPure (((([.fetch 0x808#32 2, .load (sgSlotAddr 56) .W32] ++
      [.fetch 0x80a#32 2, .branch false]) ++
      [.fetch 0x80c#32 2, .fetch 0x80e#32 2, .store (sgSlotAddr 56) .W32]) ++
      [.fetch 0x810#32 2, .jump])) = true := by
    simp only [checkLeakValidPure_append, hlk08.1, h0aP, hlk0c.1, h10P]; rfl
  obtain ⟨cA, shA, eA0, relA, fA⟩ := xyzzExec_of_ctReach hrel₀
    (((hct08.trans hct0a).trans hct0c).trans hct10) hL0p (by decide) (by decide)
  have hL0pcs : fetchPcsOfLeak (((([.fetch 0x808#32 2, .load (sgSlotAddr 56) .W32] ++
      [.fetch 0x80a#32 2, .branch false]) ++
      [.fetch 0x80c#32 2, .fetch 0x80e#32 2, .store (sgSlotAddr 56) .W32]) ++
      [.fetch 0x810#32 2, .jump])) = [0x808#32, 0x80a#32, 0x80c#32, 0x80e#32, 0x810#32] := rfl
  rw [hL0pcs] at eA0
  obtain ⟨cB, shB, rB, stB, _, eB, relB, hBpt, hBsp, _, hBhi, f0B, f1B, f2B, f3B⟩ :=
    xyzzDbl_exec (raPc := 0x812) (by decide) (by decide) relA
      (by simp [r0, RegFile.get_set_of_ne, hsp]) (by simp [RegFile.get_set_same])
      (by rw [fA, hf0]) (by rw [fA, hf1]) (by rw [fA, hf2])
  obtain ⟨cC, shC, eC, relC, fC⟩ := xyzz_setup_and_jal (pc0 := 0x812) (pcJal := 0x814)
    (tgt := 0xd2) (imm := -1858) (r1 := rB.set .x10 1#32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc.2.2.2.2.1 (pure_sublist hp (by decide)) hc.2.2.2.2.2.1 (pure_sublist hp (by decide))
    (by decide) relB [.fetch 0x812#32 2]
    (by simp [execPureBlock, execPureOp, RegFile.get_x0, BitVec.zero_add])
  have hstB56 : stB ⟨56, by decide⟩ = BitVec.ofNat 32 (j - 1) := by
    rw [hBhi ⟨56, by decide⟩ (by decide)]; exact stackSet_same st _ _
  obtain ⟨cD, shD, rD, stD, _, eD, relD, hDpt, hDsp, _, hDhi, f0D, f1D, f2D, f3D⟩ :=
    xyzzMadd_exec (isHi := true) (j := j - 1) (raPc := 0x816) (by omega) (by decide) (by decide)
      relC (by simp [RegFile.get_set_of_ne, hBsp])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; rfl)
      (by simp [RegFile.get_set_same]) hstB56
      (by rw [fC, f0B]) (by rw [fC, f1B]) (by rw [fC, f2B])
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at eD hDpt
  obtain ⟨cE, shE, eE, relE, fE⟩ := xyzz_setup_and_jal (pc0 := 0x816) (pcJal := 0x818)
    (tgt := 0xd2) (imm := -1862) (r1 := rD.set .x10 0#32)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hc.2.2.2.2.2.2.1 (pure_sublist hp (by decide)) hc.2.2.2.2.2.2.2.1 (pure_sublist hp (by decide))
    (by decide) relD [.fetch 0x816#32 2]
    (by simp [execPureBlock, execPureOp, RegFile.get_x0])
  have hstD56 : stD ⟨56, by decide⟩ = BitVec.ofNat 32 (j - 1) := by
    rw [hDhi ⟨56, by decide⟩ (by decide), hstB56]
  obtain ⟨cF, shF, rF, stF, _, eF, relF, hFpt, hFsp, _, hFhi, f0F, f1F, f2F, f3F⟩ :=
    xyzzMadd_exec (isHi := false) (j := j - 1) (raPc := 0x81a) (by omega) (by decide) (by decide)
      relE (by simp [RegFile.get_set_of_ne, hDsp])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]; rfl)
      (by simp [RegFile.get_set_same]) hstD56
      (by rw [fE, f0D]) (by rw [fE, f1D]) (by rw [fE, f2D])
  simp only [Bool.not_false, Bool.true_and] at eF hFpt
  have hfd1a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.2.2.2.2).1
  have hct1a : CtReach ⟨⟨rF, mkXyzzKgMem stF, {}⟩, Int64.ofNat 0x81a⟩
      ⟨⟨rF, mkXyzzKgMem stF, {}⟩, Int64.ofNat 0x808⟩ [.fetch 0x81a#32 2, .jump] :=
    ctReach_cast (ct_step_jal (d := ⟨rF, mkXyzzKgMem stF, {}⟩) (tgt := 0x808)
      (by decide) (by decide) (by decide) hfd1a (by decide))
      rfl (by simp [RegFile.set_x0]) rfl
  have h1aP : checkLeakValidPure [.fetch 0x81a#32 2, .jump] = true :=
    checkLeakValidPure_of_fetch_mem (pure_sublist (xs := [0x81a]) hp (by decide)) (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨cG, shG, eG0, relG, fG⟩ := xyzzExec_of_ctReach relF hct1a h1aP (by decide) (by decide)
  have hPt0 : stackXyzzPt st0 = stackXyzzPt st := by
    have hEq : ∀ s (hs : s + 8 ≤ 56), slotMod st0 s (by omega) = slotMod st s (by omega) :=
      fun s hs => by
        unfold slotMod evalStack8
        rw [stackSlice_congr_eq (by omega) (fun i hi =>
          stackSet_ne st (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) _)]
    unfold stackXyzzPt
    rw [hEq 0 (by decide), hEq 8 (by decide), hEq 16 (by decide), hEq 24 (by decide)]
  have hB0 : evalStack8 st0 57 (by decide) = evalStack8 st 57 (by decide) := by
    unfold evalStack8
    rw [stackSlice_congr_eq (by decide) (fun i hi =>
      stackSet_ne st (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) _)]
  have hBB : evalStack8 stB 57 (by decide) = evalStack8 st 57 (by decide) := by
    rw [← hB0]; unfold evalStack8
    exact congrArg evalWords32 (stackSlice_congr_eq (by decide) (fun i _ =>
      hBhi ⟨57 + i, by omega⟩ (by dsimp only; omega)))
  have hBD : evalStack8 stD 57 (by decide) = evalStack8 st 57 (by decide) := by
    rw [← hBB]; unfold evalStack8
    exact congrArg evalWords32 (stackSlice_congr_eq (by decide) (fun i _ =>
      hDhi ⟨57 + i, by omega⟩ (by dsimp only; omega)))
  rw [hPt0] at hBpt
  rw [hBpt, hBB] at hDpt
  rw [hDpt, hBD] at hFpt
  have eAll := xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec (xyzz_seq_exec
    (xyzz_seq_exec (xyzz_seq_exec eA0 eB) eC) eD) eE) eF) eG0
  have hEx := xyzz_exec_cast eAll
    (n' := if decide (j - 1 = 0) then 22388 else 24884) (pcs' := combIterPcs (decide (j - 1 = 0)))
    (by
      cases decide (j - 1 = 0) <;> simp only [fetchPcsOfLeak, List.length_cons,
        List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega)
    (by
      simp only [combIterPcs, fetchPcsOfLeak, List.append_assoc, List.cons_append, List.nil_append,
        blockPcs, List.map_cons, List.map_nil])
  exact ⟨cG, shG, rF, stF, _, hEx, relG, hFsp,
    by rw [hFhi ⟨56, by decide⟩ (by decide), hstD56],
    fun i hi => (hFhi i (by omega)).trans ((hDhi i (by omega)).trans ((hBhi i (by omega)).trans
      (stackSet_ne st (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) _))),
    hFpt, by rw [fG, f0F], by rw [fG, f1F], by rw [fG, f2F],
    by rw [fG, f3F, fE, f3D, fC, f3B, fA]⟩

private theorem comb_loop_exec (B : Nat)
    (hguardAll : ∀ (n : Nat), 1 ≤ n → n < 32 →
      (2 * combSliceAccAux B 0 32 n + combSliceHi B 0 32 (31 - n)) % (n256 : Int) ≠ 0 ∧
      (2 * combSliceAccAux B 0 32 n - combSliceHi B 0 32 (31 - n)) % (n256 : Int) ≠ 0 ∧
      (2 * combSliceAccAux B 0 32 n + combSliceHi B 0 32 (31 - n) +
        combSliceLo B 0 32 (31 - n)) % (n256 : Int) ≠ 0 ∧
      (2 * combSliceAccAux B 0 32 n + combSliceHi B 0 32 (31 - n) -
        combSliceLo B 0 32 (31 - n)) % (n256 : Int) ≠ 0) :
    ∀ (steps : Nat), steps ≤ 31 →
      ∀ {c₀ : BioCoreState} {sh₀ : BioSharedState}
        {regs : RegFile 32} {st : Fin 65 → BitVec 32} {P : XyzzPt} {xA yA : Nat},
        XyzzRel c₀ sh₀ regs st 0x808 →
        regs.get .x2 = 0x0efc#32 →
        st ⟨56, by decide⟩ = BitVec.ofNat 32 steps →
        evalStack8 st 57 (by decide) = B →
        stackXyzzPt st = xyzzToMont P →
        P.representsAff xA yA →
        p256AffZMul (combSliceAccAux B 0 32 (32 - steps)) G_aff = .pt xA yA →
        (sh₀.fifos.get 0).entries = [] →
        (sh₀.fifos.get 1).entries = [] →
        (sh₀.fifos.get 2).entries = [] →
        ∃ c₁ sh₁ regs₁ st₁ ops, ∃ (Pfin : XyzzPt) (xF yF : Nat),
          (∀ clks : List (BitVec 30),
            clks.length = (if steps = 0 then 2 else (steps - 1) * 24884 + 22388 + 2) →
            XyzzExec c₀ sh₀ clks c₁ sh₁ ops
              (if steps = 0 then [0x808#32, 0x80a#32]
               else repeatPcs (steps - 1) (combIterPcs false) ++ combIterPcs true ++
                 [0x808#32, 0x80a#32])) ∧
          XyzzRel c₁ sh₁ regs₁ st₁ 0x81c ∧
          regs₁.get .x2 = 0x0efc#32 ∧
          slotMod st₁ 0 (by decide) = toMont Pfin.X ∧
          slotMod st₁ 16 (by decide) = toMont Pfin.ZZ ∧
          Pfin.representsAff xF yF ∧
          p256AffZMul (combSliceScalar B 0 32) G_aff = .pt xF yF ∧
          (sh₁.fifos.get 0).entries = [] ∧
          (sh₁.fifos.get 1).entries = [] ∧
          (sh₁.fifos.get 2).entries = [] ∧
          sh₁.fifos.get 3 = sh₀.fifos.get 3 := by
  intro steps
  induction steps with
  | zero =>
    intro _ c₀ sh₀ regs st P xA yA hrel₀ hsp hjSt _ hpt hrep haff hf0 hf1 hf2
    obtain ⟨c1, sh1, e1, rel1, f1⟩ := comb_exit_exec hrel₀ hsp hjSt
    have hX : slotMod st 0 (by decide) = toMont P.X := congrArg XyzzPt.X hpt
    have hZZ : slotMod st 16 (by decide) = toMont P.ZZ := congrArg XyzzPt.ZZ hpt
    exact ⟨c1, sh1, regs.set .x13 0#32, st, [], P, xA, yA, fun clks hcl => e1 clks hcl, rel1,
      by simp [RegFile.get_set_of_ne, hsp], hX, hZZ, hrep, haff,
      by rw [f1, hf0], by rw [f1, hf1], by rw [f1, hf2], by rw [f1]⟩
  | succ s ih =>
    intro hle c₀ sh₀ regs st P xA yA hrel₀ hsp hjSt hB hpt hrep haff hf0 hf1 hf2
    obtain ⟨c1, sh1, r1, st1, ops1, e1, rel1, sp1, hj1, hhi1, hpt1, f0_1, f1_1, f2_1, f3_1⟩ :=
      comb_iter_exec (j := s + 1) (by omega) hle hrel₀ hsp hjSt hf0 hf1 hf2
    rw [hB, hpt] at hpt1
    have hsub : s + 1 - 1 = s := by omega
    rw [hsub] at e1 hj1 hpt1
    have hnDone : 1 ≤ 32 - (s + 1) ∧ 32 - (s + 1) < 32 := by omega
    have hguard := hguardAll (32 - (s + 1)) hnDone.1 hnDone.2
    have hjEq : 31 - (32 - (s + 1)) = s := by omega
    rw [hjEq] at hguard
    have haccNz : (2 * combSliceAccAux B 0 32 (32 - (s + 1))) % (n256 : Int) ≠ 0 := by
      intro h0
      have hdiv : (n256 : Int) ∣ 2 * combSliceAccAux B 0 32 (32 - (s + 1)) :=
        Int.dvd_of_emod_eq_zero h0
      have hcop : Nat.Coprime 2 n256 :=
        (show ∀ p, p % 2 = 1 → Nat.Coprime 2 p from
          fun p ho => by rw [Nat.Coprime, Nat.gcd_rec, ho]; rfl) n256 n256_odd
      have hdivA : (n256 : Int) ∣ combSliceAccAux B 0 32 (32 - (s + 1)) := by
        have h1 : n256 ∣ 2 * (combSliceAccAux B 0 32 (32 - (s + 1))).natAbs := by
          have := Int.ofNat_dvd_left.mp hdiv
          rwa [Int.natAbs_mul] at this
        exact Int.ofNat_dvd_left.mpr (hcop.symm.dvd_of_dvd_mul_left h1)
      have hinf := (p256AffZMul_G_eq_inf_iff _).mpr hdivA
      rw [haff] at hinf; cases hinf
    obtain ⟨x1, y1, _, _, haff1, hrep1⟩ := xyzzDbl_aff_step hrep haff haccNz
    have hLookH := tbl2x4_lookup_spec B true s
    simp only [↓reduceIte] at hLookH
    obtain ⟨_, _, xH, yH, _, _, hxHEq, hyHEq, haffH⟩ := hLookH
    have hyHM_eq : (if combColNeg (combColBits B true s) = true then
        fpOpp (evalWords32 (tbl2x4YWords true (combColIdx (combColBits B true s))))
      else evalWords32 (tbl2x4YWords true (combColIdx (combColBits B true s)))) = toMont yH := by
      have htb := tbl2x4_entry_spec true (combColIdx (combColBits B true s))
      exact if_fpOpp_eq_of_feCnegP htb.2.1 htb.2.2.1 _ hyHEq
    obtain ⟨x2, y2, _, _, haff2, hrep2⟩ :=
      xyzzMadd_aff_step hrep1 haff1 haffH hguard.1 hguard.2.1
    have hLookL := tbl2x4_lookup_spec B false s
    simp only [Bool.false_eq_true, ↓reduceIte] at hLookL
    obtain ⟨_, _, xL, yL, _, _, hxLEq, hyLEq, haffL⟩ := hLookL
    have hyLM_eq : (if combColNeg (combColBits B false s) = true then
        fpOpp (evalWords32 (tbl2x4YWords false (combColIdx (combColBits B false s))))
      else evalWords32 (tbl2x4YWords false (combColIdx (combColBits B false s)))) = toMont yL := by
      have htb := tbl2x4_entry_spec false (combColIdx (combColBits B false s))
      exact if_fpOpp_eq_of_feCnegP htb.2.1 htb.2.2.1 _ hyLEq
    obtain ⟨x3, y3, _, _, haff3, hrep3⟩ :=
      xyzzMadd_aff_step hrep2 haff2 haffL hguard.2.2.1 hguard.2.2.2
    have hMont : xyzzMaddMont (xyzzMaddMont (xyzzDblMont (xyzzToMont P))
        (evalWords32 (tbl2x4XWords true (combColIdx (combColBits B true s))))
        (if combColNeg (combColBits B true s) = true then
          fpOpp (evalWords32 (tbl2x4YWords true (combColIdx (combColBits B true s))))
         else evalWords32 (tbl2x4YWords true (combColIdx (combColBits B true s)))))
        (evalWords32 (tbl2x4XWords false (combColIdx (combColBits B false s))))
        (if combColNeg (combColBits B false s) = true then
          fpOpp (evalWords32 (tbl2x4YWords false (combColIdx (combColBits B false s))))
         else evalWords32 (tbl2x4YWords false (combColIdx (combColBits B false s)))) =
        xyzzToMont (xyzzMadd (xyzzMadd (xyzzDbl P) xH yH) xL yL) := by
      rw [xyzzDblMont_comm, hxHEq, hyHM_eq, xyzzMaddMont_comm, hxLEq, hyLM_eq, xyzzMaddMont_comm]
    rw [hMont] at hpt1
    have haccSucc : 2 * combSliceAccAux B 0 32 (32 - (s + 1)) + combSliceHi B 0 32 s +
        combSliceLo B 0 32 s = combSliceAccAux B 0 32 (32 - s) := by
      have hsEq : 32 - s = (32 - (s + 1)) + 1 := by omega
      have hjEq2 : 32 - 1 - (32 - (s + 1)) = s := by omega
      conv => rhs; rw [hsEq, combSliceAccAux]
      dsimp only; rw [hjEq2]
    rw [haccSucc] at haff3
    cases s with
    | zero =>
      simp only at e1 hpt1
      obtain ⟨c2, sh2, e2, rel2, f2⟩ := comb_exit_exec rel1 sp1 hj1
      have eAll := xyzz_seq_exec e1 e2
      have hEx := xyzz_exec_cast eAll (n' := (1 - 1) * 24884 + 22388 + 2)
        (pcs' := repeatPcs (1 - 1) (combIterPcs false) ++ combIterPcs true ++ [0x808#32, 0x80a#32])
        (by decide) (by simp [repeatPcs])
      exact ⟨c2, sh2, r1.set .x13 0#32, st1, _, xyzzMadd (xyzzMadd (xyzzDbl P) xH yH) xL yL,
        x3, y3, hEx, rel2, by simp [RegFile.get_set_of_ne, sp1],
        hpt1.1, hpt1.2, hrep3, haff3,
        by rw [f2, f0_1], by rw [f2, f1_1], by rw [f2, f2_1], by rw [f2, f3_1]⟩
    | succ s' =>
      have hnz : ¬ (s' + 1 = 0) := by omega
      simp only [hnz, decide_false, Bool.false_eq_true, ↓reduceIte] at e1 hpt1
      have hB1 : evalStack8 st1 57 (by decide) = B := by
        rw [← hB]; unfold evalStack8
        exact congrArg evalWords32 (stackSlice_congr_eq (by decide) (fun i _ =>
          hhi1 ⟨57 + i, by omega⟩ (by dsimp only; omega)))
      obtain ⟨c2, sh2, r2, st2, ops2, Pfin, xF, yF, e2, rel2, sp2, hX2, hZZ2, hrepF, haffF,
        f0_2, f1_2, f2_2, f3_2⟩ :=
        ih (by omega) rel1 sp1 hj1 hB1 hpt1 hrep3 haff3 f0_1 f1_1 f2_1
      simp only [hnz, ↓reduceIte] at e2
      have eAll := xyzz_seq_exec e1 e2
      have hEx := xyzz_exec_cast eAll
        (n' := if s' + 2 = 0 then 2 else (s' + 2 - 1) * 24884 + 22388 + 2)
        (pcs' := if s' + 2 = 0 then [0x808#32, 0x80a#32]
                 else repeatPcs (s' + 2 - 1) (combIterPcs false) ++ combIterPcs true ++
                   [0x808#32, 0x80a#32])
        (by
          have hne0 : ¬ (s' + 2 = 0) := by omega
          simp only [hne0, ↓reduceIte]; omega)
        (by
          have hne0 : ¬ (s' + 2 = 0) := by omega
          simp only [hne0, ↓reduceIte, show s' + 2 - 1 = (s' + 1 - 1) + 1 by omega,
            repeatPcs, List.append_assoc])
      exact ⟨c2, sh2, r2, st2, _, Pfin, xF, yF, hEx, rel2, sp2, hX2, hZZ2,
        hrepF, haffF, f0_2, f1_2, f2_2, f3_2.trans f3_1⟩

/-! ## 3. Complete Phase-1 Theorem (`phase1_exec`, `0x0 -> 0x81c`, 774,536 Steps) -/

/-- **Complete Phase-1 Theorem (`phase1_exec`, `0x0 -> 0x81c`, 774,536 steps):**
For ANY valid secret scalar `kWords` (`1 ≤ k < n256`) and ANY clock schedule `clks` of length
`774,536`, executing `p256_1core_xyzz_kg` from `pc = 0#32` reaches `pc = 0x81c` with:
- `sp = 0x0efc`, `FIFO0/1/2 = []`, `FIFO3 = [0#2 ++ clks.getD 4 0#30]`,
- `st[0..7]` and `st[16..23]` holding Montgomery `(X, ZZ)` with `ZZ % p256 ≠ 0` and
  `(ZZ * (p256ScalarMul k Gx Gy).1) % p256 = X % p256`! -/
theorem phase1_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {kWords : List (BitVec 32)} {clks : List (BitVec 30)}
    (hkLen : kWords.length = 8)
    (hk1 : 1 ≤ evalWords32 kWords) (hkLt : evalWords32 kWords < n256)
    (hcl : clks.length = 774535)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : XyzzKgImemLoaded sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = kWords)
    (hF1 : (sh₀.fifos.get 1).entries = [])
    (hF2 : (sh₀.fifos.get 2).entries = [])
    (hF3 : (sh₀.fifos.get 3).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops X ZZ,
      XyzzExec c₀ sh₀ clks c₁ sh₁ ops phase1Pcs ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x81c ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      ZZ % p256 ≠ 0 ∧
      slotMod st₁ 0 (by decide) = toMont X ∧
      slotMod st₁ 16 (by decide) = toMont ZZ ∧
      (ZZ * (p256ScalarMul (evalWords32 kWords) Gx Gy).1) % p256 = X % p256 ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      (sh₁.fifos.get 3).entries = [0#2 ++ clks.getD 4 0#30] := by
  let k := evalWords32 kWords
  let k' := oddAdjustN256 k
  let B := combBits 256 k'
  have hk'Lt256 : k' < 2 ^ 256 := Nat.lt_trans (oddAdjustN256_spec hk1 hkLt).2.2.1 n256_lt_pow256
  obtain ⟨cP, shP, rP, stP, opsP, eP, relP, spP, hjP, hBP, f0P, f1P, f2P, f3P⟩ :=
    phase1_prologue_exec (clks := clks.take 209) hkLen hk1 hkLt
      (by rw [List.length_take]; omega) hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  obtain ⟨cM, shM, rM, stM, opsM, x1, y1, x2, y2, eM, relM, spM, haff1, haff2, hStep0Pt,
    hMhi, f0M, f1M, f2M, f3M⟩ := p1_mmadd_exec hk'Lt256 relP spP hjP hBP f0P f1P f2P
  have hexFree := comb1Core_exception_free hk1 hkLt
  dsimp only at hexFree
  obtain ⟨x0, y0, _, _, haff0, hrep0⟩ := xyzzMmadd_aff_step haff1 haff2 hexFree.1.1 hexFree.1.2
  have hacc1 : combSliceHi B 0 32 31 + combSliceLo B 0 32 31 = combSliceAccAux B 0 32 1 := by
    simp [combSliceAccAux]
  rw [hacc1] at haff0
  have hjM : stM ⟨56, by decide⟩ = BitVec.ofNat 32 31 := by
    rw [hMhi ⟨56, by decide⟩ (by decide), hjP]
  have hBM : evalStack8 stM 57 (by decide) = B := by
    dsimp only [B, k', k]
    rw [← hBP]; unfold evalStack8
    exact congrArg evalWords32 (stackSlice_congr_eq (by decide) (fun i _ =>
      hMhi ⟨57 + i, by omega⟩ (by dsimp only; omega)))
  obtain ⟨cF, shF, rF, stF, opsF, Pfin, xF, yF, eF, relF, spF, hXF, hZZF, hrepF, haffF,
    f0F, f1F, f2F, f3F⟩ :=
    comb_loop_exec B hexFree.2 31 (Nat.le_refl 31) relM spM hjM hBM hStep0Pt hrep0 haff0 f0M f1M f2M
  have eRest := xyzz_seq_exec eM eF
  have hAll := eP.trans (eRest (clks.drop 209)
    (by simp only [List.length_drop, show (31 : Nat) ≠ 0 by decide, ↓reduceIte]; omega))
  rw [List.take_append_drop] at hAll
  have hPcsEq : p1ProloguePcs ++ (p1MmaddPcs ++
      (if (31 : Nat) = 0 then [0x808#32, 0x80a#32]
       else repeatPcs (31 - 1) (combIterPcs false) ++ combIterPcs true ++ [0x808#32, 0x80a#32])) =
      phase1Pcs := by
    simp only [phase1Pcs, p1CombLoopPcs, List.append_assoc, show (31 : Nat) ≠ 0 by decide,
      ↓reduceIte]
  rw [hPcsEq] at hAll
  have hrec := comb1Core_reconstruct hk1 hkLt
  dsimp only at hrec
  rw [hrec] at haffF
  obtain ⟨xK, yK, haffK, _, _, hxK_eq, _⟩ := p256AffZMul_oddAdjust_x hk1 hkLt
  have hxEq : xF = xK := by
    rw [haffF] at haffK; exact (AffPt.pt.injEq ..).mp haffK |>.1
  have hclk4 : (clks.take 209).getD 4 0#30 = clks.getD 4 0#30 := by
    simp [List.getD_eq_getElem?_getD, show 4 < 209 by decide, show 4 < clks.length by omega]
  refine ⟨cF, shF, rF, stF, _, Pfin.X, Pfin.ZZ, hAll, relF, spF, hrepF.1, hXF, hZZF, ?_,
    f0F, f1F, f2F, by rw [f3F, f3M, f3P, hclk4]⟩
  rw [← hxK_eq, ← hxEq, Nat.mul_comm]
  exact hrepF.2.2.1.symm

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
