/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrSafeGcdMac
import Kraken.RISCV.Regs

/-!
# Constant-Time SafeGCD `(f, g)` Update (`sg_update_fg`, `0xa08..0xa60`)

Exact `XyzzExec` specification for `sg_update_fg(a0 = dst, s0 = u, s1 = v, t1 = n)`
(`0xa08..0xa60`, `30 * n + 29` steps, 0 FIFO I/O, 100% pure CT):
computes exact `out = (u * f + v * g) / 2^30` in `n + 1` signed 32-bit limbs (`1 ≤ n ≤ 8`) at
`st[dst .. dst + n]` for both `dst = 31` (`f_new`) and in-place `dst = 13` (`g`), returning the
top signed word in `x15`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Instruction Specs, Static Checks & PC Trace (`0xa08..0xa60`) -/

noncomputable def sgFgPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x11 .x2 (.int64 36)⟩), (2, ⟨.ADD .x12 .x0 .x2⟩), (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩) ]

noncomputable def sgFgAfter0Specs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x7 .x0 .x15⟩), (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩) ]

noncomputable def sgFgTopLoadSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 ⟨.x11, .int64 0⟩⟩), (2, ⟨.LW .x14 ⟨.x12, .int64 0⟩⟩)
  , (4, ⟨.MUL .x15 .x8 .x13⟩), (4, ⟨.MULH .x3 .x8 .x13⟩)
  , (4, ⟨.MUL .x13 .x9 .x14⟩), (4, ⟨.MULH .x4 .x9 .x14⟩) ]

noncomputable def sgFgShiftA : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x6 .x6 (.int64 (-1))⟩), (4, ⟨.SRLI .x13 .x7 16⟩)
  , (2, ⟨.SRLI .x13 .x13 14⟩), (4, ⟨.SLLI .x14 .x15 2⟩) ]

noncomputable def sgFgShiftB : List (Nat × Instr) :=
  [ (2, ⟨.OR .x13 .x13 .x14⟩), (2, ⟨.SW .x13 ⟨.x10, .int64 0⟩⟩)
  , (2, ⟨.ADD .x7 .x0 .x15⟩), (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩) ]

noncomputable def sgFgEpilSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SRLI .x15 .x7 16⟩), (2, ⟨.SRLI .x15 .x15 14⟩)
  , (4, ⟨.SLLI .x13 .x5 2⟩), (2, ⟨.OR .x15 .x15 .x13⟩), (2, ⟨.SW .x15 ⟨.x10, .int64 0⟩⟩) ]

private theorem fg_checks_1 :
    checkHalfSpecs 0xa08 sgFgPreSpecs = true ∧
    checkHalfSpecs 0xa0e [(4, ⟨.JAL .x26 (.int64 (-56))⟩)] = true ∧
    checkHalfSpecs 0xa12 sgFgAfter0Specs = true ∧
    checkHalfSpecs 0xa16 [(4, ⟨.BEQ .x6 .x0 (.int64 10)⟩)] = true ∧
    checkHalfSpecs 0xa1a [(4, ⟨.JAL .x26 (.int64 (-68))⟩)] = true ∧
    checkHalfSpecs 0xa1e [(2, ⟨.JAL .x0 (.int64 26)⟩)] = true := by decide +kernel

private theorem fg_checks_2 :
    checkHalfSpecs 0xa20 sgFgTopLoadSpecs = true ∧
    checkHalfSpecs 0xa34 [(4, ⟨.JAL .x26 (.int64 (-74))⟩)] = true ∧
    checkHalfSpecs 0xa38 sgFgShiftA = true ∧
    checkHalfSpecs 0xa44 sgFgShiftB = true ∧
    checkHalfSpecs 0xa4c [(4, ⟨.BGE .x6 .x0 (.int64 (-54))⟩)] = true ∧
    checkHalfSpecs 0xa50 sgFgEpilSpecs = true ∧
    checkHalfSpecs 0xa5e [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem fg_pcs_pure_1 :
    checkPcsValidPureFast (blockPcs 0xa08 sgFgPreSpecs) = true ∧
    checkPcsValidPureFast [0xa0e] = true ∧
    checkPcsValidPureFast (blockPcs 0xa12 sgFgAfter0Specs) = true ∧
    checkPcsValidPureFast [0xa16] = true ∧
    checkPcsValidPureFast [0xa1a] = true ∧
    checkPcsValidPureFast [0xa1e] = true := by decide +kernel

private theorem fg_pcs_pure_2 :
    checkPcsValidPureFast (blockPcs 0xa20 sgFgTopLoadSpecs) = true ∧
    checkPcsValidPureFast [0xa34] = true ∧
    checkPcsValidPureFast (blockPcs 0xa38 sgFgShiftA) = true ∧
    checkPcsValidPureFast (blockPcs 0xa44 sgFgShiftB) = true ∧
    checkPcsValidPureFast [0xa4c] = true ∧
    checkPcsValidPureFast (blockPcs 0xa50 sgFgEpilSpecs) = true ∧
    checkPcsValidPureFast [0xa5e] = true := by decide +kernel

noncomputable def sgFgShiftPcs : List (BitVec 32) :=
  (blockPcs 0xa38 sgFgShiftA).map (BitVec.ofNat 32) ++
  (blockPcs 0xa44 sgFgShiftB).map (BitVec.ofNat 32) ++ [0xa4c#32]

noncomputable def sgFgMidIterPcs : List (BitVec 32) :=
  [0xa16#32, 0xa1a#32] ++ sgMacStepPcs ++ [0xa1e#32] ++ sgFgShiftPcs

noncomputable def sgFgLastIterPcs : List (BitVec 32) :=
  [0xa16#32] ++ (blockPcs 0xa20 sgFgTopLoadSpecs).map (BitVec.ofNat 32) ++
  [0xa34#32] ++ sgMacAccPcs ++ sgFgShiftPcs

noncomputable def sgUpdateFgPcs (n : Nat) : List (BitVec 32) :=
  (blockPcs 0xa08 sgFgPreSpecs).map (BitVec.ofNat 32) ++ [0xa0e#32] ++ sgMacStepPcs ++
  (blockPcs 0xa12 sgFgAfter0Specs).map (BitVec.ofNat 32) ++
  repeatPcs (n - 1) sgFgMidIterPcs ++ sgFgLastIterPcs ++
  (blockPcs 0xa50 sgFgEpilSpecs).map (BitVec.ofNat 32) ++ [0xa5e#32]

theorem sgUpdateFgPcs_length (n : Nat) (hn : 1 ≤ n) :
    (sgUpdateFgPcs n).length = 30 * n + 29 := by
  have h1 : sgFgMidIterPcs.length = 30 := by decide
  have h2 : sgFgLastIterPcs.length = 29 := by decide
  simp only [sgUpdateFgPcs, List.length_append, List.length_map, blockPcs_length,
    repeatPcs_length, sgMacStepPcs_length, h1, h2, List.length_cons, List.length_nil,
    sgFgPreSpecs, sgFgAfter0Specs, sgFgEpilSpecs]
  omega

/-! ## 2. Bit-Shift Word Combine & Shift-Step Helper (`0xa38..0xa50`) -/

private theorem stackSlice_succ (st : Fin 65 → BitVec 32) (base n : Nat)
    (h : base + (n + 1) ≤ 65) :
    stackSlice st base (n + 1) h =
      st ⟨base, by omega⟩ :: stackSlice st (base + 1) n (by omega) := by
  apply List.ext_getElem (by simp [stackSlice_length])
  intro i hi _
  rw [stackSlice_length] at hi
  rw [stackSlice_getElem _ _ _ _ hi]
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero]
    exact congrArg st (Fin.ext (by dsimp only; omega))
  | succ k =>
    simp only [List.getElem_cons_succ, stackSlice_getElem _ _ _ _ (by omega : k < n)]
    exact congrArg st (Fin.ext (by dsimp only; omega))

private theorem fg_combine_word (prev cur : BitVec 32) :
    (((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2)).toNat =
      prev.toNat / 2 ^ 30 + 4 * (cur.toNat % 2 ^ 30) := by
  have hp := prev.isLt
  have hc := cur.isLt
  have ha : ((prev.ushiftRight 16).ushiftRight 14).toNat = prev.toNat / 2 ^ 30 := by
    change (prev.toNat >>> 16) >>> 14 = prev.toNat / 2 ^ 30
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  have hb : (cur <<< 2).toNat = 4 * (cur.toNat % 2 ^ 30) := by
    simp only [BitVec.toNat_shiftLeft]
    have hpow : 2 ^ 32 = 4 * 2 ^ 30 := by decide
    have h4 : cur.toNat <<< 2 = 4 * cur.toNat := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [h4, hpow, Nat.mul_mod_mul_left]
  have hdisj : ((prev.ushiftRight 16).ushiftRight 14).toNat &&& (cur <<< 2).toNat = 0 := by
    rw [ha, hb]
    have hlt4 : prev.toNat / 2 ^ 30 < 2 ^ 2 := by omega
    have hmul4 : 4 * (cur.toNat % 2 ^ 30) = (cur.toNat % 2 ^ 30) <<< 2 := by
      rw [Nat.shiftLeft_eq]
      omega
    rw [hmul4]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
    by_cases hk : k < 2
    · simp [show ¬ (2 ≤ k) by omega]
    · have hz : (prev.toNat / 2 ^ 30).testBit k = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hlt4 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)))
      simp [hz]
  have hand : (((prev.ushiftRight 16).ushiftRight 14) &&& (cur <<< 2)) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_and] using hdisj
  have hor := BitVec.add_eq_or_of_and_eq_zero _ _ hand
  rw [← hor, BitVec.toNat_add, ha, hb, Nat.mod_eq_of_lt (by omega)]

private theorem fg_shift_step_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {dst rem : Nat} {prev cur : BitVec 32}
    (hdst : dst < 65) (hremLt : rem < 16)
    (h6 : regs.get .x6 = BitVec.ofNat 32 rem) (h7 : regs.get .x7 = prev)
    (h15 : regs.get .x15 = cur) (h10 : regs.get .x10 = sgSlotAddr dst) :
    let w := ((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2)
    let st' := stackSet st ⟨dst, hdst⟩ w
    let tgt := if decide (rem ≠ 0) then 0xa16 else 0xa50
    ∃ regs₁ L,
      regs₁.get .x6 = (if rem = 0 then BitVec.ofInt 32 (-1) else BitVec.ofNat 32 (rem - 1)) ∧
      regs₁.get .x7 = cur ∧ regs₁.get .x10 = sgSlotAddr (dst + 1) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x5 ∨ r = .x8 ∨ r = .x9 ∨ r = .x11 ∨ r = .x12 →
        regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = sgFgShiftPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa38⟩
        ⟨⟨regs₁, mkXyzzKgMem st', {}⟩, Int64.ofNat tgt⟩ L := by
  dsimp only
  have hc := fg_checks_2
  have hp := fg_pcs_pure_2
  have hm1 : (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofInt 32 (-1) := by
    have h : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  have hsub : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
      if rem = 0 then BitVec.ofInt 32 (-1) else BitVec.ofNat 32 (rem - 1) := by
    by_cases h0 : rem = 0
    · subst h0
      simp only [↓reduceIte, hm1]
      exact BitVec.zero_add _
    · simp only [h0, ↓reduceIte]
      have hr : rem = (rem - 1) + 1 := by omega
      rw [hr]
      exact bv32_sub1_nat (rem - 1)
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have ha0 : sgSlotAddr dst + 0#32 = sgSlotAddr dst := BitVec.add_zero _
  have ha4 : sgSlotAddr dst + 4#32 = sgSlotAddr (dst + 1) := sgSlotAddr_add4 dst
  have hbd := sgSlotAddr_bounds hdst
  obtain ⟨s0, hs0⟩ : ∃ v, (prev.ushiftRight 16).ushiftRight 14 = v := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ v, cur <<< 2 = v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ v, s0 ||| s1 = v := ⟨_, rfl⟩
  obtain ⟨rem', hrem'⟩ : ∃ v,
      (if rem = 0 then BitVec.ofInt 32 (-1) else BitVec.ofNat 32 (rem - 1)) = v := ⟨_, rfl⟩
  have hrunA : ∃ rA LA, execPureBlock regs st 0xa38 sgFgShiftA = some (rA, st, LA) ∧
      rA.get .x6 = rem' ∧ rA.get .x13 = s0 ∧ rA.get .x14 = s1 ∧
      (∀ r : Reg, r ≠ .x6 → r ≠ .x13 → r ≠ .x14 → rA.get r = regs.get r) := by
    simp only [sgFgShiftA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h6, h7, h15, hsub, hrem', hs0, hs1, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT,
      ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h6n h13 h14 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h13), RegFile.get_set_of_ne _ (Ne.symm h6n)]
  obtain ⟨rA, LA, hexA, hA6, hA13, hA14, hpA⟩ := hrunA
  have hA10 : rA.get .x10 = sgSlotAddr dst := by
    rw [hpA .x10 (by decide) (by decide) (by decide), h10]
  have hA15 : rA.get .x15 = cur := by
    rw [hpA .x15 (by decide) (by decide) (by decide), h15]
  have hupd : ∀ h, stackSet st ⟨((sgSlotAddr dst).toNat - 0x0efc) / 4, h⟩ w =
      stackSet st ⟨dst, hdst⟩ w := fun h => by
    rw [sgSlotAddr_fin hdst h]
  have hrunB : ∃ rB LB, execPureBlock rA st 0xa44 sgFgShiftB =
      some (rB, stackSet st ⟨dst, hdst⟩ w, LB) ∧
      rB.get .x7 = cur ∧ rB.get .x10 = sgSlotAddr (dst + 1) ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x7 → r ≠ .x10 → rB.get r = rA.get r) := by
    simp only [sgFgShiftB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, hA13, hA14, hA10, hA15, hw, h0i, h4i, ha0, ha4,
      hbd.1, hbd.2.1, hbd.2.2, and_self, ↓reduceDIte, hupd, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h13 h7n h10n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h10n), RegFile.get_set_of_ne _ (Ne.symm h7n),
      RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨rB, LB, hexB, hB7, hB10, hpB⟩ := hrunB
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.1 hexA)
    rfl (by rw [show 0xa38 + instrsBytes sgFgShiftA = 0xa44 by decide]) rfl
  have hctB := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.1 hexB)
    rfl (by rw [show 0xa44 + instrsBytes sgFgShiftB = 0xa4c by decide]) rfl
  have hlkA := execPureBlock_leak_spec (by decide) hp.2.2.1 hexA
  have hlkB := execPureBlock_leak_spec (by decide) hp.2.2.2.1 hexB
  have hB6 : rB.get .x6 = rem' := by
    rw [hpB .x6 (by decide) (by decide) (by decide), hA6]
  have hge : (!BitVec.slt (rB.get .x6) (rB.get .x0)) = decide (rem ≠ 0) := by
    rw [hB6, ← hrem', RegFile.get_x0]
    by_cases h0 : rem = 0
    · subst h0
      decide
    · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      rw [BitVec.slt_eq_decide]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toInt_zero]
      have hnn : (0 : Int) ≤ (BitVec.ofNat 32 (rem - 1)).toInt := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      omega
  have hfd := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.1).1
  have hbr := ct_step_branch (d := ⟨rB, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w), {}⟩)
    (tgt := 0xa16) (taken := decide (rem ≠ 0)) (by decide) (by decide) (by decide) hfd
    (Or.inr (Or.inr (Or.inr ⟨.x6, .x0, -54, rfl, hge, by decide⟩)))
  have hbr' : CtReach
      ⟨⟨rB, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w), {}⟩, Int64.ofNat 0xa4c⟩
      ⟨⟨rB, mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ w), {}⟩,
        Int64.ofNat (if decide (rem ≠ 0) then 0xa16 else 0xa50)⟩
      [.fetch 0xa4c#32 4, .branch (decide (rem ≠ 0))] :=
    ctReach_cast hbr rfl (by cases decide (rem ≠ 0) <;> rfl) rfl
  have hbrP : checkLeakValidPure [.fetch 0xa4c#32 4, .branch (decide (rem ≠ 0))] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hwEq : w = ((prev.ushiftRight 16).ushiftRight 14) ||| (cur <<< 2) := by
    rw [← hw, ← hs0, ← hs1]
  rw [hwEq] at hctB hbr'
  refine ⟨rB, (LA ++ LB) ++ [.fetch 0xa4c#32 4, .branch (decide (rem ≠ 0))],
    by rw [hB6, ← hrem'], hB7, hB10,
    fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [hpB _ (by decide) (by decide) (by decide),
          hpA _ (by decide) (by decide) (by decide)],
    ?_, ?_, (hctA.trans hctB).trans hbr'⟩
  · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hbrP]
    rfl
  · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, fetchPcsOfLeak, sgFgShiftPcs,
      List.append_assoc]

/-! ## 3. Mid-Loop Induction (`idx = 1 .. n - 1`) & Shift-30 Algebra -/

private theorem fg_mid_loop_ct (cnt : Nat) {regs : RegFile 32} {st0 st : Fin 65 → BitVec 32}
    {dst idx : Nat} {u v prev : BitVec 32}
    (hidx1 : 1 ≤ idx) (hbound : idx + cnt ≤ 8) (hdst : dst = 13 ∨ (31 ≤ dst ∧ dst + 9 ≤ 65))
    (hfAg : ∀ j : Nat, idx ≤ j → (hj : j ≤ 8) → st ⟨22 + j, by omega⟩ = st0 ⟨22 + j, by omega⟩)
    (hgAg : ∀ j : Nat, idx ≤ j → (hj : j ≤ 8) → st ⟨13 + j, by omega⟩ = st0 ⟨13 + j, by omega⟩)
    (h11 : regs.get .x11 = sgSlotAddr (22 + idx)) (h12 : regs.get .x12 = sgSlotAddr (13 + idx))
    (h10 : regs.get .x10 = sgSlotAddr (dst + idx - 1))
    (h6 : regs.get .x6 = BitVec.ofNat 32 cnt) (h7 : regs.get .x7 = prev)
    (h8 : regs.get .x8 = u) (h9 : regs.get .x9 = v)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hc_lo : -(2 ^ 30 : Int) ≤ (regs.get .x5).toInt)
    (hc_hi : (regs.get .x5).toInt < (2 ^ 30 : Int)) :
    ∃ regs₁ st₁ L,
      regs₁.get .x11 = sgSlotAddr (22 + idx + cnt) ∧
      regs₁.get .x12 = sgSlotAddr (13 + idx + cnt) ∧
      regs₁.get .x10 = sgSlotAddr (dst + idx + cnt - 1) ∧
      regs₁.get .x6 = BitVec.ofNat 32 0 ∧
      -(2 ^ 30 : Int) ≤ (regs₁.get .x5).toInt ∧ (regs₁.get .x5).toInt < (2 ^ 30 : Int) ∧
      (∀ s : Fin 65, ¬ (dst + idx - 1 ≤ s.val ∧ s.val < dst + idx + cnt - 1) →
        st₁ s = st s) ∧
      (evalWords32 (stackSlice st₁ (dst + idx - 1) cnt (by omega)) : Int) * (2 ^ 30 : Int) +
        (prev.toNat % 2 ^ 30 : Int) +
        (2 ^ (32 * cnt) : Int) * (((regs₁.get .x7).toNat / 2 ^ 30 : Int) * (2 ^ 30 : Int)) +
        (2 ^ (32 * (cnt + 1)) : Int) * (regs₁.get .x5).toInt =
        (prev.toNat : Int) + (2 ^ 32 : Int) * (regs.get .x5).toInt +
        (2 ^ 32 : Int) * (u.toInt * (evalWords32 (stackSlice st0 (22 + idx) cnt (by omega)) : Int) +
          v.toInt * (evalWords32 (stackSlice st0 (13 + idx) cnt (by omega)) : Int)) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x8 ∨ r = .x9 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs cnt sgFgMidIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa16⟩
        ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat 0xa16⟩ L := by
  induction cnt generalizing regs st idx prev with
  | zero =>
    refine ⟨regs, st, [], by simpa using h11, by simpa using h12, by simpa using h10, h6,
      hc_lo, hc_hi, fun _ _ => rfl, ?_, fun _ _ => rfl, rfl, rfl, .refl _⟩
    have hnil : ∀ (f : Fin 65 → BitVec 32) b h, evalWords32 (stackSlice f b 0 h) = 0 :=
      fun _ _ _ => by simp [stackSlice, evalWords32_nil]
    rw [hnil, hnil, hnil, h7]
    simp only [Nat.mul_zero, Int.pow_zero, Int.one_mul, Nat.zero_add, Int.natCast_zero,
      Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
    omega
  | succ k ih =>
    have hc1 := fg_checks_1
    have hp1 := fg_pcs_pure_1
    have hfd16 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.2.2.1).1
    have hbeqF : (regs.get .x6 == regs.get .x0) = false := by
      rw [h6, RegFile.get_x0, beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 32)] at this
      omega
    have hctBr := ctReach_cast
      (ct_step_branch (d := ⟨regs, mkXyzzKgMem st, {}⟩) (tgt := 0xa20) (taken := false)
        (by decide) (by decide) (by decide) hfd16 (Or.inl ⟨.x6, .x0, 10, rfl, hbeqF, by decide⟩))
      rfl rfl rfl
    have hBrP : checkLeakValidPure [.fetch 0xa16#32 4, .branch false] = true :=
      checkLeakValidPure_of_fetch_mem hp1.2.2.2.1 (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    have hfd1a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.2.2.2.1).1
    have hctJ1 := ct_step_jal (d := ⟨regs, mkXyzzKgMem st, {}⟩) (tgt := 0x9d6)
      (by decide) (by decide) (by decide) hfd1a (by decide)
    have hJ1P : checkLeakValidPure [.fetch 0xa1a#32 4, .jump] = true :=
      checkLeakValidPure_of_fetch_mem hp1.2.2.2.2.1 (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    obtain ⟨r1, LM, hM_eq, hM_clo, hM_chi, hM_11, hM_12, hM_pres, hLMp, hLMpcs, hctM⟩ :=
      sgMacStep_ct (regs := regs.set .x26 (BitVec.ofNat 32 0xa1e)) (st := st)
        (sF := 22 + idx) (sG := 13 + idx) (retPc := 0xa1e)
        (by omega) (by omega) (by decide) (by decide)
        (by rw [RegFile.get_set_of_ne _ (by decide), h11])
        (by rw [RegFile.get_set_of_ne _ (by decide), h12])
        (by simp [RegFile.get_set_same])
        (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), h8, h9]
            exact huv)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hc_lo)
        (by rw [RegFile.get_set_of_ne _ (by decide)]; exact hc_hi)
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_of_ne _ (by decide), h8, h9, hfAg idx (Nat.le_refl _) (by omega),
      hgAg idx (Nat.le_refl _) (by omega)] at hM_eq
    have hfd1e := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.2.2.2.2).1
    have hctJ2 : CtReach ⟨⟨r1, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa1e⟩
        ⟨⟨r1, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa38⟩ [.fetch 0xa1e#32 2, .jump] :=
      ctReach_cast
        (ct_step_jal (d := ⟨r1, mkXyzzKgMem st, {}⟩) (tgt := 0xa38)
          (by decide) (by decide) (by decide) hfd1e (by decide))
        rfl (by simp [RegFile.set_x0]) rfl
    have hJ2P : checkLeakValidPure [.fetch 0xa1e#32 2, .jump] = true :=
      checkLeakValidPure_of_fetch_mem hp1.2.2.2.2.2 (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    have hdstSlot : dst + idx - 1 < 65 := by omega
    obtain ⟨r2, LS, hS_6, hS_7, hS_10, hS_pres, hLSp, hLSpcs, hctS⟩ :=
      fg_shift_step_ct (regs := r1) (st := st) (dst := dst + idx - 1) (rem := k + 1)
        (prev := prev) (cur := r1.get .x15) hdstSlot (by omega)
        (by rw [hM_pres .x6 (by simp), RegFile.get_set_of_ne _ (by decide), h6])
        (by rw [hM_pres .x7 (by simp), RegFile.get_set_of_ne _ (by decide), h7]) rfl
        (by rw [hM_pres .x10 (by simp), RegFile.get_set_of_ne _ (by decide), h10])
    have hS_6' : r2.get .x6 = BitVec.ofNat 32 k := by
      rw [hS_6, ite_eq_right (by omega : ¬ (k + 1 = 0))]
      rfl
    let w0 := ((prev.ushiftRight 16).ushiftRight 14) ||| (r1.get .x15 <<< 2)
    let st' := stackSet st ⟨dst + idx - 1, hdstSlot⟩ w0
    have hctS' : CtReach ⟨⟨r1, mkXyzzKgMem st, {}⟩, Int64.ofNat 0xa38⟩
        ⟨⟨r2, mkXyzzKgMem st', {}⟩, Int64.ofNat 0xa16⟩ LS :=
      ctReach_cast hctS rfl (by
        have hne : decide (k + 1 ≠ 0) = true := decide_eq_true (by omega)
        rw [hne]; rfl) rfl
    have hst'Ne : ∀ s : Fin 65, s.val ≠ dst + idx - 1 → st' s = st s := fun s hs =>
      stackSet_ne st (fun heq => hs (congrArg Fin.val heq)) w0
    have h2_5 : r2.get .x5 = r1.get .x5 := hS_pres .x5 (by simp)
    have h2_8 : r2.get .x8 = u := by
      rw [hS_pres .x8 (by simp), hM_pres .x8 (by simp), RegFile.get_set_of_ne _ (by decide), h8]
    have h2_9 : r2.get .x9 = v := by
      rw [hS_pres .x9 (by simp), hM_pres .x9 (by simp), RegFile.get_set_of_ne _ (by decide), h9]
    have h2_11 : r2.get .x11 = sgSlotAddr (22 + (idx + 1)) := by
      rw [hS_pres .x11 (by simp), hM_11]
      exact congrArg sgSlotAddr (by omega)
    have h2_12 : r2.get .x12 = sgSlotAddr (13 + (idx + 1)) := by
      rw [hS_pres .x12 (by simp), hM_12]
      exact congrArg sgSlotAddr (by omega)
    have h2_10 : r2.get .x10 = sgSlotAddr (dst + (idx + 1) - 1) := by
      rw [hS_10]
      exact congrArg sgSlotAddr (by omega)
    obtain ⟨r3, st1, LR, h3_11, h3_12, h3_10, h3_6, h3_clo, h3_chi, hst1_pres, hmath,
      h3_pres, hLRp, hLRpcs, hctR⟩ :=
      ih (regs := r2) (st := st') (idx := idx + 1) (prev := r1.get .x15)
        (by omega) (by omega)
        (fun j hj1 hj2 => by
          rw [hst'Ne ⟨22 + j, by omega⟩ (by dsimp only; omega)]
          exact hfAg j (by omega) hj2)
        (fun j hj1 hj2 => by
          rw [hst'Ne ⟨13 + j, by omega⟩ (by dsimp only; omega)]
          exact hgAg j (by omega) hj2)
        h2_11 h2_12 h2_10 hS_6' hS_7 h2_8 h2_9 (h2_5 ▸ hM_clo) (h2_5 ▸ hM_chi)
    have hctAll := ((((hctBr.trans hctJ1).trans hctM).trans hctJ2).trans hctS').trans hctR
    have hst1_w0 : st1 ⟨dst + idx - 1, hdstSlot⟩ = w0 := by
      rw [hst1_pres ⟨dst + idx - 1, hdstSlot⟩ (by dsimp only; omega)]
      exact stackSet_same st ⟨dst + idx - 1, hdstSlot⟩ w0
    have hslice_out : stackSlice st1 (dst + idx - 1) (k + 1) (by omega) =
        w0 :: stackSlice st1 (dst + (idx + 1) - 1) k (by omega) := by
      rw [stackSlice_succ, hst1_w0,
        stackSlice_congr_base (b₂ := dst + (idx + 1) - 1) (by omega) (by omega) (by omega)]
    have hslice_f : stackSlice st0 (22 + idx) (k + 1) (by omega) =
        st0 ⟨22 + idx, by omega⟩ :: stackSlice st0 (22 + (idx + 1)) k (by omega) := by
      rw [stackSlice_succ,
        stackSlice_congr_base (b₂ := 22 + (idx + 1)) (by omega) (by omega) (by omega)]
    have hslice_g : stackSlice st0 (13 + idx) (k + 1) (by omega) =
        st0 ⟨13 + idx, by omega⟩ :: stackSlice st0 (13 + (idx + 1)) k (by omega) := by
      rw [stackSlice_succ,
        stackSlice_congr_base (b₂ := 13 + (idx + 1)) (by omega) (by omega) (by omega)]
    refine ⟨r3, st1,
      ((((([.fetch 0xa16#32 4, .branch false] ++ [.fetch 0xa1a#32 4, .jump]) ++ LM) ++
        [.fetch 0xa1e#32 2, .jump]) ++ LS) ++ LR),
      by rw [h3_11]; exact congrArg sgSlotAddr (by omega),
      by rw [h3_12]; exact congrArg sgSlotAddr (by omega),
      by rw [h3_10]; exact congrArg sgSlotAddr (by omega),
      h3_6, h3_clo, h3_chi,
      fun s hs => by rw [hst1_pres s (by omega), hst'Ne s (by omega)],
      ?_,
      fun r hr => by
        rw [h3_pres r hr]
        rcases hr with rfl | rfl | rfl | rfl <;>
          rw [hS_pres _ (by simp), hM_pres _ (by simp), RegFile.get_set_of_ne _ (by decide)],
      ?_, ?_, hctAll⟩
    · rw [hslice_out, hslice_f, hslice_g, evalWords32_cons, evalWords32_cons, evalWords32_cons]
      have hw0N : (w0.toNat : Int) = (prev.toNat / 2 ^ 30 : Int) +
          4 * ((r1.get .x15).toNat % 2 ^ 30 : Int) := by
        have := fg_combine_word prev (r1.get .x15)
        dsimp only [w0]
        omega
      have hdivPrev : (prev.toNat / 2 ^ 30 : Int) * (2 ^ 30 : Int) + (prev.toNat % 2 ^ 30 : Int) =
          (prev.toNat : Int) := by omega
      have hpow1 : (2 ^ (32 * (k + 1)) : Int) = (2 ^ 32 : Int) * (2 ^ (32 * k) : Int) := by
        rw [show 32 * (k + 1) = 32 + 32 * k by omega, Int.pow_add]
      have hpow2 : (2 ^ (32 * (k + 1 + 1)) : Int) =
          (2 ^ 32 : Int) * (2 ^ (32 * (k + 1)) : Int) := by
        rw [show 32 * (k + 1 + 1) = 32 + 32 * (k + 1) by omega, Int.pow_add]
      rw [h2_5] at hmath
      have hscaled := congrArg ((2 ^ 32 : Int) * ·) hmath
      have hM_scaled := congrArg ((2 ^ 32 : Int) * ·) hM_eq
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [hw0N, hpow1, hpow2]
      have h232 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
      rw [h232]
      grind
    · simp only [checkLeakValidPure_append, hBrP, hJ1P, hLMp, hJ2P, hLSp, hLRp]
      rfl
    · simp only [fetchPcsOfLeak_append, hLMpcs, hLSpcs, hLRpcs, fetchPcsOfLeak, repeatPcs,
        sgFgMidIterPcs, List.append_assoc, List.cons_append, List.nil_append]

private theorem fg_telescope_alg (u v f0 fMid fTop g0 gMid gTop p32 pM pN : Int)
    (lo0 lo0Rem c0 outMid x7Div cMid loN loNDiv loNRem cTop : Int)
    (hpowN : pN = p32 * pM) (hp32 : p32 = 2 ^ 32)
    (h0 : lo0 + p32 * c0 = u * f0 + v * g0)
    (hMid : outMid * (2 ^ 30 : Int) + lo0Rem + pM * (x7Div * (2 ^ 30 : Int)) + pN * cMid =
      lo0 + p32 * c0 + p32 * (u * fMid + v * gMid))
    (hTop : loN + p32 * cTop = u * fTop + v * gTop + cMid)
    (hloN : loN = loNDiv * (2 ^ 30 : Int) + loNRem) :
    u * (f0 + p32 * fMid + pN * fTop) + v * (g0 + p32 * gMid + pN * gTop) =
      (outMid + pM * (x7Div + 4 * loNRem)) * (2 ^ 30 : Int) + lo0Rem +
      pN * (2 ^ 30 : Int) * (loNDiv + 4 * cTop) := by
  have h1 := congrArg (pN * ·) hTop
  grind

/-- Pure arithmetic lemma closing `evalSignedStack st1 dst n = S / 2^30` from the combined
telescoping identity `S = lo * 2^30 + rem + 2^(32*n) * 2^30 * topVal`. -/
private theorem fg_shift30_close {n : Nat} {lo : Nat} {rem : Nat} {topW loN cTop : BitVec 32}
    {S : Int}
    (hloLt : lo < 2 ^ (32 * n)) (hremLt : rem < 2 ^ 30)
    (htopW : topW.toNat = loN.toNat / 2 ^ 30 + 4 * (cTop.toNat % 2 ^ 30))
    (_hc_lo : -(2 ^ 30 : Int) ≤ cTop.toInt) (_hc_hi : cTop.toInt < (2 ^ 30 : Int))
    (hS : S = (lo : Int) * (2 ^ 30 : Int) + (rem : Int) +
      (2 ^ (32 * n) : Int) * (2 ^ 30 : Int) * ((loN.toNat / 2 ^ 30 : Int) + 4 * cTop.toInt))
    (hdvd : (2 ^ 30 : Int) ∣ S)
    (hfit_lo : -(2 ^ (32 * (n + 1) - 1) : Int) ≤ S / (2 ^ 30 : Int))
    (hfit_hi : S / (2 ^ 30 : Int) < (2 ^ (32 * (n + 1) - 1) : Int)) :
    (lo : Int) + (2 ^ (32 * n) : Int) * topW.toInt = S / (2 ^ 30 : Int) := by
  let topVal : Int := (loN.toNat / 2 ^ 30 : Int) + 4 * cTop.toInt
  have hrem0 : (rem : Int) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    rw [hq] at hS
    have hdiv : (2 ^ 30 : Int) ∣ (rem : Int) := by
      refine ⟨q - (lo : Int) - (2 ^ (32 * n) : Int) * topVal, ?_⟩
      dsimp only [topVal]
      grind
    omega
  have hdivS : S / (2 ^ 30 : Int) = (lo : Int) + (2 ^ (32 * n) : Int) * topVal := by
    rw [hS, hrem0, Int.add_zero]
    have hfac : (lo : Int) * (2 ^ 30 : Int) + (2 ^ (32 * n) : Int) * (2 ^ 30 : Int) * topVal =
        ((lo : Int) + (2 ^ (32 * n) : Int) * topVal) * (2 ^ 30 : Int) := by grind
    dsimp only [topVal] at hfac ⊢
    rw [hfac, Int.mul_ediv_cancel _ (by decide)]
  rw [hdivS] at hfit_lo hfit_hi ⊢
  have hloI : (lo : Int) < (2 ^ (32 * n) : Int) := by exact_mod_cast hloLt
  have hpowEq : (2 ^ (32 * (n + 1) - 1) : Int) = (2 ^ (32 * n) : Int) * (2 ^ 31 : Int) := by
    rw [show 32 * (n + 1) - 1 = 32 * n + 31 by omega, Int.pow_add]
  rw [hpowEq] at hfit_lo hfit_hi
  have hpowPos : (0 : Int) < (2 ^ (32 * n) : Int) := Int.pow_pos (by decide)
  have htopRng : -(2 ^ 31 : Int) ≤ topVal ∧ topVal < (2 ^ 31 : Int) := by
    constructor
    · exact Classical.byContradiction fun hlt => by
        have hle : topVal ≤ -(2 ^ 31 : Int) - 1 := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hle (by omega : (0 : Int) ≤ 2 ^ (32 * n))
        have : (2 ^ (32 * n) : Int) * topVal ≤
            -(2 ^ (32 * n) : Int) * (2 ^ 31 : Int) - (2 ^ (32 * n) : Int) := by grind
        omega
    · exact Classical.byContradiction fun hge => by
        have hge' : (2 ^ 31 : Int) ≤ topVal := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hge' (by omega : (0 : Int) ≤ 2 ^ (32 * n))
        omega
  have htopEq : topW.toInt = topVal := by
    have hci := cTop.toInt_eq_toNat_cond
    have hcl := cTop.isLt
    have hll := loN.isLt
    have hti := topW.toInt_eq_toNat_cond
    dsimp only [topVal] at htopRng ⊢
    omega
  rw [htopEq]

/-! ## 4. Complete `sg_update_fg` Specification (`0xa08..0xa60`) -/

/-- Exact `XyzzExec` specification for `sg_update_fg(a0 = dst, s0 = u, s1 = v, t1 = n)`
(`0xa08..0xa60`, `30 * n + 29` steps, 0 FIFO I/O, 100% pure CT):
computes exact `out = (u * f + v * g) / 2^30` in `n + 1` signed 32-bit limbs (`1 ≤ n ≤ 8`) at
`st[dst .. dst + n]`, returning the top signed word in `x15` and preserving all other stack words,
`sp`, `ra`, and all FIFOs. -/
theorem sgUpdateFg_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {dst n raPc : Nat} {u v : BitVec 32}
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hdst : dst = 13 ∨ (31 ≤ dst ∧ dst + 9 ≤ 65))
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0xa08)
    (hsp : regs.get .x2 = sgSlotAddr 13) (h10 : regs.get .x10 = sgSlotAddr dst)
    (h6 : regs.get .x6 = BitVec.ofNat 32 n)
    (h8 : regs.get .x8 = u) (h9 : regs.get .x9 = v)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (huv : u.toInt.natAbs + v.toInt.natAbs ≤ 2 ^ 30)
    (hdvd : (2 ^ 30 : Int) ∣
      u.toInt * evalSignedStack st 22 n (by omega) + v.toInt * evalSignedStack st 13 n (by omega))
    (hfit_lo : -(2 ^ (32 * (n + 1) - 1) : Int) ≤
      (u.toInt * evalSignedStack st 22 n (by omega) +
        v.toInt * evalSignedStack st 13 n (by omega)) / (2 ^ 30 : Int))
    (hfit_hi : (u.toInt * evalSignedStack st 22 n (by omega) +
        v.toInt * evalSignedStack st 13 n (by omega)) / (2 ^ 30 : Int) <
      (2 ^ (32 * (n + 1) - 1) : Int)) :
    let target := (u.toInt * evalSignedStack st 22 n (by omega) +
      v.toInt * evalSignedStack st 13 n (by omega)) / (2 ^ 30 : Int)
    ∃ c₁ sh₁ regs₁ st₁,
      (∀ clks : List (BitVec 30), clks.length = 30 * n + 29 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] (sgUpdateFgPcs n)) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ raPc ∧
      evalSignedStack st₁ dst n (by omega) = target ∧
      regs₁.get .x15 = st₁ ⟨dst + n, by omega⟩ ∧
      (∀ s : Fin 65, ¬ (dst ≤ s.val ∧ s.val ≤ dst + n) → st₁ s = st s) ∧
      (∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x8 ∨ r = .x9 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  dsimp only
  have hc1 := fg_checks_1
  have hc2 := fg_checks_2
  have hp1 := fg_pcs_pure_1
  have hp2 := fg_pcs_pure_2
  have h36 : (36 : Int64).toBitVec.setWidth 32 = 36#32 := by decide
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have ha22 : sgSlotAddr 13 + 36#32 = sgSlotAddr 22 := by decide
  have hsubN : BitVec.ofNat 32 n + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (n - 1) := by
    have hn' : n = (n - 1) + 1 := by omega
    rw [hn']
    exact bv32_sub1_nat (n - 1)
  -- Pre (`0xa08..0xa0e`)
  have hrunPre : ∃ r0 L0, execPureBlock regs st 0xa08 sgFgPreSpecs = some (r0, st, L0) ∧
      r0.get .x11 = sgSlotAddr 22 ∧ r0.get .x12 = sgSlotAddr 13 ∧ r0.get .x5 = 0#32 ∧
      (∀ r : Reg, r ≠ .x11 → r ≠ .x12 → r ≠ .x5 → r0.get r = regs.get r) := by
    simp only [sgFgPreSpecs, execPureBlock, execPureOp, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, hsp, h36, h0i, ha22, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h11n h12n h5n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h5n), RegFile.get_set_of_ne _ (Ne.symm h12n),
      RegFile.get_set_of_ne _ (Ne.symm h11n)]
  obtain ⟨r0, L0, hex0, h0_11, h0_12, h0_5, hp0⟩ := hrunPre
  have hct0 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.1 hex0)
    rfl (by rw [show 0xa08 + instrsBytes sgFgPreSpecs = 0xa0e by decide]) rfl
  have hlk0 := execPureBlock_leak_spec (by decide) hp1.1 hex0
  -- `0xa0e`: `jal x26, 0x9d6` (limb 0, ret `0xa12`)
  have hfd0e := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.1).1
  have hctJ0 := ct_step_jal (d := ⟨r0, mkXyzzKgMem st, {}⟩) (tgt := 0x9d6)
    (by decide) (by decide) (by decide) hfd0e (by decide)
  have hJ0P : checkLeakValidPure [.fetch 0xa0e#32 4, .jump] = true :=
    checkLeakValidPure_of_fetch_mem hp1.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨r1, LM0, hM0_eq, hM0_clo, hM0_chi, hM0_11, hM0_12, hM0_pres, hLM0p, hLM0pcs, hctM0⟩ :=
    sgMacStep_ct (regs := r0.set .x26 (BitVec.ofNat 32 0xa12)) (st := st)
      (sF := 22) (sG := 13) (retPc := 0xa12) (by decide) (by decide) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), h0_11])
      (by rw [RegFile.get_set_of_ne _ (by decide), h0_12])
      (by simp [RegFile.get_set_same])
      (by rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        hp0 .x8 (by decide) (by decide) (by decide), hp0 .x9 (by decide) (by decide) (by decide),
        h8, h9]; exact huv)
      (by rw [RegFile.get_set_of_ne _ (by decide), h0_5]; decide)
      (by rw [RegFile.get_set_of_ne _ (by decide), h0_5]; decide)
  rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
    RegFile.get_set_of_ne _ (by decide), hp0 .x8 (by decide) (by decide) (by decide),
    hp0 .x9 (by decide) (by decide) (by decide), h8, h9, h0_5] at hM0_eq
  -- `0xa12..0xa16`: `mv x7, x15; addi x6, -1`
  have hrunA0 : ∃ r2 L2, execPureBlock r1 st 0xa12 sgFgAfter0Specs = some (r2, st, L2) ∧
      r2.get .x7 = r1.get .x15 ∧ r2.get .x6 = BitVec.ofNat 32 (n - 1) ∧
      (∀ r : Reg, r ≠ .x7 → r ≠ .x6 → r2.get r = r1.get r) := by
    have h1_6 : r1.get .x6 = BitVec.ofNat 32 n := by
      rw [hM0_pres .x6 (by simp), RegFile.get_set_of_ne _ (by decide),
        hp0 .x6 (by decide) (by decide) (by decide), h6]
    simp only [sgFgAfter0Specs, execPureBlock, execPureOp, RegFile.get_set_of_ne,
      RegFile.get_x0, BitVec.zero_add, h1_6, hsubN, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h7n h6n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h6n), RegFile.get_set_of_ne _ (Ne.symm h7n)]
  obtain ⟨r2, L2, hex2, h2_7, h2_6, hp2_r⟩ := hrunA0
  have hct2 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.2.2.1 hex2)
    rfl (by rw [show 0xa12 + instrsBytes sgFgAfter0Specs = 0xa16 by decide]) rfl
  have hlk2 := execPureBlock_leak_spec (by decide) hp1.2.2.1 hex2
  -- Mid loop: `n - 1` iterations (`idx = 1 .. n - 1`)
  obtain ⟨r3, stM, LMid, h3_11, h3_12, h3_10, h3_6, h3_clo, h3_chi, hstM_pres, hmathM,
    h3_pres, hLMidp, hLMidpcs, hctMid⟩ :=
    fg_mid_loop_ct (n - 1) (regs := r2) (st0 := st) (st := st) (dst := dst) (idx := 1)
      (prev := r1.get .x15) (by decide) (by omega) hdst
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (by rw [hp2_r .x11 (by decide) (by decide), hM0_11])
      (by rw [hp2_r .x12 (by decide) (by decide), hM0_12])
      (by rw [hp2_r .x10 (by decide) (by decide), hM0_pres .x10 (by simp),
        RegFile.get_set_of_ne _ (by decide), hp0 .x10 (by decide) (by decide) (by decide), h10]
          exact congrArg sgSlotAddr (by omega))
      h2_6 h2_7
      (by rw [hp2_r .x8 (by decide) (by decide), hM0_pres .x8 (by simp),
        RegFile.get_set_of_ne _ (by decide), hp0 .x8 (by decide) (by decide) (by decide), h8])
      (by rw [hp2_r .x9 (by decide) (by decide), hM0_pres .x9 (by simp),
        RegFile.get_set_of_ne _ (by decide), hp0 .x9 (by decide) (by decide) (by decide), h9])
      huv (by rw [hp2_r .x5 (by decide) (by decide)]; exact hM0_clo)
      (by rw [hp2_r .x5 (by decide) (by decide)]; exact hM0_chi)
  -- Final iteration (`i = n`, `x6 = 0`): `0xa16: beq -> 0xa20`
  have hfd16 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.2.2.1).1
  have hbeqT : (r3.get .x6 == r3.get .x0) = true := by
    rw [h3_6, RegFile.get_x0]
    decide
  have hctBrT := ctReach_cast
    (ct_step_branch (d := ⟨r3, mkXyzzKgMem stM, {}⟩) (tgt := 0xa20) (taken := true)
      (by decide) (by decide) (by decide) hfd16 (Or.inl ⟨.x6, .x0, 10, rfl, hbeqT, by decide⟩))
    rfl rfl rfl
  have hBrTP : checkLeakValidPure [.fetch 0xa16#32 4, .branch true] = true :=
    checkLeakValidPure_of_fetch_mem hp1.2.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  -- Signed top limb load + `mul`/`mulh` (`0xa20..0xa34`)
  have h3_11' : r3.get .x11 = sgSlotAddr (22 + n) := by
    rw [h3_11]; exact congrArg sgSlotAddr (by omega)
  have h3_12' : r3.get .x12 = sgSlotAddr (13 + n) := by
    rw [h3_12]; exact congrArg sgSlotAddr (by omega)
  have h3_10' : r3.get .x10 = sgSlotAddr (dst + n - 1) := by
    rw [h3_10]; exact congrArg sgSlotAddr (by omega)
  have h3_8 : r3.get .x8 = u := by
    rw [h3_pres .x8 (by simp), hp2_r .x8 (by decide) (by decide), hM0_pres .x8 (by simp),
      RegFile.get_set_of_ne _ (by decide), hp0 .x8 (by decide) (by decide) (by decide), h8]
  have h3_9 : r3.get .x9 = v := by
    rw [h3_pres .x9 (by simp), hp2_r .x9 (by decide) (by decide), hM0_pres .x9 (by simp),
      RegFile.get_set_of_ne _ (by decide), hp0 .x9 (by decide) (by decide) (by decide), h9]
  have haFn : sgSlotAddr (22 + n) + 0#32 = sgSlotAddr (22 + n) := BitVec.add_zero _
  have haGn : sgSlotAddr (13 + n) + 0#32 = sgSlotAddr (13 + n) := BitVec.add_zero _
  have hbFn := sgSlotAddr_bounds (i := 22 + n) (by omega)
  have hbGn := sgSlotAddr_bounds (i := 13 + n) (by omega)
  obtain ⟨fTop, hfTop⟩ : ∃ w, st ⟨22 + n, by omega⟩ = w := ⟨_, rfl⟩
  obtain ⟨gTop, hgTop⟩ : ∃ w, st ⟨13 + n, by omega⟩ = w := ⟨_, rfl⟩
  have hstFn : ∀ h, stM ⟨((sgSlotAddr (22 + n)).toNat - 0x0efc) / 4, h⟩ = fTop := fun h => by
    rw [sgSlotAddr_fin (by omega) h, hstM_pres ⟨22 + n, by omega⟩ (by dsimp only; omega), hfTop]
  have hstGn : ∀ h, stM ⟨((sgSlotAddr (13 + n)).toNat - 0x0efc) / 4, h⟩ = gTop := fun h => by
    rw [sgSlotAddr_fin (by omega) h, hstM_pres ⟨13 + n, by omega⟩ (by dsimp only; omega), hgTop]
  obtain ⟨t0Lo, ht0Lo⟩ : ∃ w, u * fTop = w := ⟨_, rfl⟩
  obtain ⟨t0Hi, ht0Hi⟩ : ∃ w,
      BitVec.extractLsb' 32 32 (u.signExtend 64 * fTop.signExtend 64) = w := ⟨_, rfl⟩
  obtain ⟨t1Lo, ht1Lo⟩ : ∃ w, v * gTop = w := ⟨_, rfl⟩
  obtain ⟨t1Hi, ht1Hi⟩ : ∃ w,
      BitVec.extractLsb' 32 32 (v.signExtend 64 * gTop.signExtend 64) = w := ⟨_, rfl⟩
  have hrunTop : ∃ r4 L4, execPureBlock r3 stM 0xa20 sgFgTopLoadSpecs = some (r4, stM, L4) ∧
      r4.get .x15 = t0Lo ∧ r4.get .x3 = t0Hi ∧ r4.get .x13 = t1Lo ∧ r4.get .x4 = t1Hi ∧
      (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ .x3 → r ≠ .x4 →
        r4.get r = r3.get r) := by
    simp only [sgFgTopLoadSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      h3_11', h3_12', h3_8, h3_9, h0i, haFn, haGn, hbFn.1, hbFn.2.1, hbFn.2.2, hbGn.1, hbGn.2.1,
      hbGn.2.2, and_self, ↓reduceDIte, hstFn, hstGn, ht0Lo, ht0Hi, ht1Lo, ht1Hi, ne_eq,
      reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h13 h14 h15 h3 h4 => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h4), RegFile.get_set_of_ne _ (Ne.symm h13),
      RegFile.get_set_of_ne _ (Ne.symm h3), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h14), RegFile.get_set_of_ne _ (Ne.symm h13)]
  obtain ⟨r4, L4, hex4, h4_15, h4_3, h4_13, h4_4, hp4⟩ := hrunTop
  have hct4 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.1 hex4)
    rfl (by rw [show 0xa20 + instrsBytes sgFgTopLoadSpecs = 0xa34 by decide]) rfl
  have hlk4 := execPureBlock_leak_spec (by decide) hp2.1 hex4
  -- `0xa34`: `jal x26, 0x9ea` (ret `0xa38`) + `.Lsg_mac_acc`
  have hfd34 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc2.2.1).1
  have hctJ34 := ct_step_jal (d := ⟨r4, mkXyzzKgMem stM, {}⟩) (tgt := 0x9ea)
    (by decide) (by decide) (by decide) hfd34 (by decide)
  have hJ34P : checkLeakValidPure [.fetch 0xa34#32 4, .jump] = true :=
    checkLeakValidPure_of_fetch_mem hp2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  obtain ⟨r5, LAcc, h5_15, h5_5, _, _, hp5, hLAccp, hLAccpcs, hctAcc⟩ :=
    sgMacAcc_ct (regs := r4.set .x26 (BitVec.ofNat 32 0xa38)) (st := stM)
      (sF := 22 + n) (sG := 13 + n) (retPc := 0xa38) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide),
        hp4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), h3_11'])
      (by rw [RegFile.get_set_of_ne _ (by decide),
        hp4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), h3_12'])
      (by simp [RegFile.get_set_same])
  have h4_5 : r4.get .x5 = r3.get .x5 :=
    hp4 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have htp0 := mul_mulh_exact u fTop
  have htp1 := mul_mulh_exact v gTop
  rw [ht0Lo, ht0Hi] at htp0
  rw [ht1Lo, ht1Hi] at htp1
  have hrngT := sgMac_signed_range (fw := fTop) (gw := gTop) huv h3_clo h3_chi
  have haccT := sgMacAcc_exact (p0Lo := t0Lo) (p0Hi := t0Hi) (p1Lo := t1Lo) (p1Hi := t1Hi)
    (c := r3.get .x5) (by omega) hrngT.1 hrngT.2
  dsimp only at haccT
  have h5_eq : ((r5.get .x15).toNat : Int) + (2 ^ 32 : Int) * (r5.get .x5).toInt =
      u.toInt * fTop.toInt + v.toInt * gTop.toInt + (r3.get .x5).toInt := by
    rw [h5_15, h5_5]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      h4_15, h4_13, h4_5, h4_3, h4_4]
    exact haccT.1
  have h5_cB : -(2 ^ 30 : Int) ≤ (r5.get .x5).toInt ∧ (r5.get .x5).toInt < (2 ^ 30 : Int) := by
    rw [h5_5]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      h4_15, h4_13, h4_5, h4_3, h4_4]
    exact haccT.2
  -- Final shift + store (`dst + n - 1`) + `bge` NOT taken -> `0xa50`
  have hdstNm1 : dst + n - 1 < 65 := by omega
  obtain ⟨r6, LSh, _, h6_7, h6_10, hp6, hLShp, hLShpcs, hctSh⟩ :=
    fg_shift_step_ct (regs := r5) (st := stM) (dst := dst + n - 1) (rem := 0)
      (prev := r3.get .x7) (cur := r5.get .x15) hdstNm1 (by decide)
      (by rw [hp5 .x6 (by simp), RegFile.get_set_of_ne _ (by decide),
        hp4 .x6 (by decide) (by decide) (by decide) (by decide) (by decide), h3_6])
      (by rw [hp5 .x7 (by simp), RegFile.get_set_of_ne _ (by decide),
        hp4 .x7 (by decide) (by decide) (by decide) (by decide) (by decide)])
      rfl
      (by rw [hp5 .x10 (by simp), RegFile.get_set_of_ne _ (by decide),
        hp4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), h3_10'])
  let wNm1 := (((r3.get .x7).ushiftRight 16).ushiftRight 14) ||| (r5.get .x15 <<< 2)
  let stA := stackSet stM ⟨dst + n - 1, hdstNm1⟩ wNm1
  have hctSh' : CtReach ⟨⟨r5, mkXyzzKgMem stM, {}⟩, Int64.ofNat 0xa38⟩
      ⟨⟨r6, mkXyzzKgMem stA, {}⟩, Int64.ofNat 0xa50⟩ LSh :=
    ctReach_cast hctSh rfl (by
      have hf : decide ((0 : Nat) ≠ 0) = false := by decide
      rw [hf]; rfl) rfl
  -- Epilogue (`0xa50..0xa5e`): write top word `dst + n`, then `ret` (`0xa5e`)
  have hdstN : dst + n < 65 := by omega
  have h6_10' : r6.get .x10 = sgSlotAddr (dst + n) := by
    rw [h6_10]; exact congrArg sgSlotAddr (by omega)
  have h6_5 : r6.get .x5 = r5.get .x5 := hp6 .x5 (by simp)
  have haN : sgSlotAddr (dst + n) + 0#32 = sgSlotAddr (dst + n) := BitVec.add_zero _
  have hbN := sgSlotAddr_bounds hdstN
  obtain ⟨e0, he0⟩ : ∃ w, ((r5.get .x15).ushiftRight 16).ushiftRight 14 = w := ⟨_, rfl⟩
  obtain ⟨e1, he1⟩ : ∃ w, r5.get .x5 <<< 2 = w := ⟨_, rfl⟩
  obtain ⟨wTop, hwTop⟩ : ∃ w, e0 ||| e1 = w := ⟨_, rfl⟩
  let st1 := stackSet stA ⟨dst + n, hdstN⟩ wTop
  have hupdN : ∀ h, stackSet stA ⟨((sgSlotAddr (dst + n)).toNat - 0x0efc) / 4, h⟩ wTop = st1 :=
    fun h => by dsimp only [st1]; rw [sgSlotAddr_fin hdstN h]
  have hrunEp : ∃ r7 L7, execPureBlock r6 stA 0xa50 sgFgEpilSpecs = some (r7, st1, L7) ∧
      r7.get .x15 = wTop ∧
      (∀ r : Reg, r ≠ .x15 → r ≠ .x13 → r7.get r = r6.get r) := by
    simp only [sgFgEpilSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne,
      h6_7, h6_5, h6_10', h0i, haN, hbN.1, hbN.2.1, hbN.2.2, and_self, ↓reduceDIte,
      he0, he1, hwTop, hupdN, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_same], fun r h15n h13n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h15n), RegFile.get_set_of_ne _ (Ne.symm h13n),
      RegFile.get_set_of_ne _ (Ne.symm h15n), RegFile.get_set_of_ne _ (Ne.symm h15n)]
  obtain ⟨r7, L7, hex7, h7_15, hp7⟩ := hrunEp
  have hct7 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.2.2.2.2.2.1 hex7)
    rfl (by rw [show 0xa50 + instrsBytes sgFgEpilSpecs = 0xa5e by decide]) rfl
  have hlk7 := execPureBlock_leak_spec (by decide) hp2.2.2.2.2.2.1 hex7
  have hpresAll : ∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x8 ∨ r = .x9 → r7.get r = regs.get r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [hp7 _ (by decide) (by decide), hp6 _ (by simp), hp5 _ (by simp),
        RegFile.get_set_of_ne _ (by decide),
        hp4 _ (by decide) (by decide) (by decide) (by decide) (by decide),
        h3_pres _ (by simp), hp2_r _ (by decide) (by decide), hM0_pres _ (by simp),
        RegFile.get_set_of_ne _ (by decide), hp0 _ (by decide) (by decide) (by decide)]
  -- `0xa5e`: `ret`
  have hfd5e := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc2.2.2.2.2.2.2).1
  have hra7 : r7.get .x1 = BitVec.ofNat 32 raPc := by rw [hpresAll .x1 (Or.inl rfl), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r7, mkXyzzKgMem st1, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      hfd5e hra7)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP : checkLeakValidPure [.fetch 0xa5e#32 2, .jalr (BitVec.ofNat 32 raPc)] = true :=
    checkLeakValidPure_of_fetch_mem hp2.2.2.2.2.2.2 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have hctAll :=
    ((((((((((hct0.trans hctJ0).trans hctM0).trans hct2).trans hctMid).trans hctBrT).trans
      hct4).trans hctJ34).trans hctAcc).trans hctSh').trans hct7).trans hctRet
  have hLp : checkLeakValidPure (((((((((((L0 ++ [.fetch 0xa0e#32 4, .jump]) ++ LM0) ++ L2) ++
      LMid) ++ [.fetch 0xa16#32 4, .branch true]) ++ L4) ++ [.fetch 0xa34#32 4, .jump]) ++
      LAcc) ++ LSh) ++ L7) ++ [.fetch 0xa5e#32 2, .jalr (BitVec.ofNat 32 raPc)]) = true := by
    simp only [checkLeakValidPure_append, hlk0.1, hJ0P, hLM0p, hlk2.1, hLMidp, hBrTP,
      hlk4.1, hJ34P, hLAccp, hLShp, hlk7.1, hRetP]
    rfl
  have hPcs : fetchPcsOfLeak (((((((((((L0 ++ [.fetch 0xa0e#32 4, .jump]) ++ LM0) ++ L2) ++
      LMid) ++ [.fetch 0xa16#32 4, .branch true]) ++ L4) ++ [.fetch 0xa34#32 4, .jump]) ++
      LAcc) ++ LSh) ++ L7) ++ [.fetch 0xa5e#32 2, .jalr (BitVec.ofNat 32 raPc)]) =
      sgUpdateFgPcs n := by
    simp only [fetchPcsOfLeak_append, hlk0.2.1, hLM0pcs, hlk2.2.1, hLMidpcs, hlk4.2.1,
      hLAccpcs, hLShpcs, hlk7.2.1, fetchPcsOfLeak, sgUpdateFgPcs, sgFgLastIterPcs,
      List.append_assoc]
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel₀ hctAll hLp hraLt hraEv
  have hst1_top : st1 ⟨dst + n, hdstN⟩ = wTop := stackSet_same stA ⟨dst + n, hdstN⟩ wTop
  have hst1_pres : ∀ s : Fin 65, ¬ (dst ≤ s.val ∧ s.val ≤ dst + n) → st1 s = st s := fun s hs => by
    have h1 : s ≠ ⟨dst + n, hdstN⟩ := fun heq => hs (by rw [heq]; dsimp only; omega)
    have h2 : s ≠ ⟨dst + n - 1, hdstNm1⟩ := fun heq => hs (by rw [heq]; dsimp only; omega)
    dsimp only [st1, stA]
    rw [stackSet_ne _ h1, stackSet_ne _ h2, hstM_pres s (by omega)]
  have hmathFinal : evalSignedStack st1 dst n hdstN =
      (u.toInt * evalSignedStack st 22 n (by omega) +
        v.toInt * evalSignedStack st 13 n (by omega)) / (2 ^ 30 : Int) := by
    have hSplit : ∀ (b : Nat) (hb : b + n < 65),
        evalSignedStack st b n hb = ((st ⟨b, by omega⟩).toNat : Int) +
          (2 ^ 32 : Int) * (evalWords32 (stackSlice st (b + 1) (n - 1) (by omega)) : Int) +
          (2 ^ (32 * n) : Int) * (st ⟨b + n, hb⟩).toInt := fun b hb => by
      unfold evalSignedStack
      have hss : stackSlice st b n (by omega) =
          st ⟨b, by omega⟩ :: stackSlice st (b + 1) (n - 1) (by omega) := by
        rw [stackSlice_congr_len (by omega) (by omega) (show n = (n - 1) + 1 by omega),
          stackSlice_succ]
      rw [hss, evalWords32_cons, Int.natCast_add, Int.natCast_mul]
      omega
    have hF_split := hfTop ▸ hSplit 22 (by omega)
    have hG_split := hgTop ▸ hSplit 13 (by omega)
    have hOut_lo : evalWords32 (stackSlice st1 dst n (by omega)) =
        evalWords32 (stackSlice stM dst (n - 1) (by omega)) + 2 ^ (32 * (n - 1)) * wNm1.toNat := by
      have hss : stackSlice st1 dst n (by omega) =
          stackSlice stM dst (n - 1) (by omega) ++ [wNm1] := by
        apply List.ext_getElem (by simp [stackSlice_length]; omega)
        intro i hi _
        rw [stackSlice_length] at hi
        rw [stackSlice_getElem _ _ _ _ hi]
        by_cases hlt : i < n - 1
        · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hlt),
            stackSlice_getElem _ _ _ _ hlt]
          have hne1 : (⟨dst + i, by omega⟩ : Fin 65) ≠ ⟨dst + n, hdstN⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨dst + i, by omega⟩ : Fin 65) ≠ ⟨dst + n - 1, hdstNm1⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          dsimp only [st1, stA]
          rw [stackSet_ne _ hne1, stackSet_ne _ hne2]
        · have hiEq : i = n - 1 := by omega
          subst hiEq
          rw [List.getElem_append_right (by rw [stackSlice_length]; omega)]
          simp only [stackSlice_length, Nat.sub_self, List.getElem_cons_zero]
          have hne1 : (⟨dst + (n - 1), by omega⟩ : Fin 65) ≠ ⟨dst + n, hdstN⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          dsimp only [st1, stA]
          rw [stackSet_ne _ hne1]
          have hfin : (⟨dst + (n - 1), by omega⟩ : Fin 65) = ⟨dst + n - 1, hdstNm1⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact stackSet_same stM ⟨dst + n - 1, hdstNm1⟩ wNm1
      rw [hss, evalWords32_append, stackSlice_length]
      simp [evalWords32_cons, evalWords32_nil]
    have hwNm1N : (wNm1.toNat : Int) = ((r3.get .x7).toNat / 2 ^ 30 : Int) +
        4 * ((r5.get .x15).toNat % 2 ^ 30 : Int) := by
      have := fg_combine_word (r3.get .x7) (r5.get .x15)
      dsimp only [wNm1]
      omega
    have hwTopN : wTop.toNat =
        (r5.get .x15).toNat / 2 ^ 30 + 4 * ((r5.get .x5).toNat % 2 ^ 30) := by
      rw [← hwTop, ← he0, ← he1]
      exact fg_combine_word (r5.get .x15) (r5.get .x5)
    have hS_total : u.toInt * evalSignedStack st 22 n (by omega) +
        v.toInt * evalSignedStack st 13 n (by omega) =
        (evalWords32 (stackSlice st1 dst n (by omega)) : Int) * (2 ^ 30 : Int) +
        ((r1.get .x15).toNat % 2 ^ 30 : Int) +
        (2 ^ (32 * n) : Int) * (2 ^ 30 : Int) *
          (((r5.get .x15).toNat / 2 ^ 30 : Int) + 4 * (r5.get .x5).toInt) := by
      have h1 : (r2.get .x5).toInt = (r1.get .x5).toInt := by
        rw [hp2_r .x5 (by decide) (by decide)]
      have hM_dst : stackSlice stM (dst + 1 - 1) (n - 1) (by omega) =
          stackSlice stM dst (n - 1) (by omega) :=
        stackSlice_congr_base (by omega) (by omega) (by omega)
      rw [hM_dst, h1] at hmathM
      have hpow_n : (2 ^ (32 * n) : Int) = (2 ^ 32 : Int) * (2 ^ (32 * (n - 1)) : Int) := by
        rw [show 32 * n = 32 + 32 * (n - 1) by omega, Int.pow_add]
      have hpow_np1 : (2 ^ (32 * (n - 1 + 1)) : Int) = (2 ^ (32 * n) : Int) :=
        congrArg (fun e => (2 : Int) ^ e) (by omega)
      rw [hpow_np1] at hmathM
      have hOut_loI : (evalWords32 (stackSlice st1 dst n (by omega)) : Int) =
          (evalWords32 (stackSlice stM dst (n - 1) (by omega)) : Int) +
          (2 ^ (32 * (n - 1)) : Int) * (wNm1.toNat : Int) := by
        rw [hOut_lo, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
        rfl
      have h0_zero : (0#32 : BitVec 32).toInt = 0 := by decide
      rw [h0_zero, Int.add_zero] at hM0_eq
      rw [hF_split, hG_split, hOut_loI, hwNm1N]
      exact fg_telescope_alg u.toInt v.toInt
        ((st ⟨22, by decide⟩).toNat : Int)
        (evalWords32 (stackSlice st (22 + 1) (n - 1) (by omega)) : Int) fTop.toInt
        ((st ⟨13, by decide⟩).toNat : Int)
        (evalWords32 (stackSlice st (13 + 1) (n - 1) (by omega)) : Int) gTop.toInt
        (2 ^ 32 : Int) (2 ^ (32 * (n - 1)) : Int) (2 ^ (32 * n) : Int)
        ((r1.get .x15).toNat : Int) ((r1.get .x15).toNat % 2 ^ 30 : Int) (r1.get .x5).toInt
        (evalWords32 (stackSlice stM dst (n - 1) (by omega)) : Int)
        ((r3.get .x7).toNat / 2 ^ 30 : Int) (r3.get .x5).toInt
        ((r5.get .x15).toNat : Int) ((r5.get .x15).toNat / 2 ^ 30 : Int)
        ((r5.get .x15).toNat % 2 ^ 30 : Int) (r5.get .x5).toInt
        hpow_n rfl hM0_eq hmathM h5_eq (by omega)
    unfold evalSignedStack
    rw [hst1_top]
    have hloLt : evalWords32 (stackSlice st1 dst n (by omega)) < 2 ^ (32 * n) := by
      have h := evalWords32_lt_pow (stackSlice st1 dst n (by omega))
      rwa [stackSlice_length] at h
    exact fg_shift30_close hloLt (Nat.mod_lt _ (by decide)) hwTopN h5_cB.1 h5_cB.2
      hS_total hdvd hfit_lo hfit_hi
  refine ⟨c₁, sh₁, r7, st1, fun clks hcl => ?_, hrel₁, hmathFinal,
    by rw [h7_15, hst1_top], hst1_pres, hpresAll, hfif₁⟩
  rw [← hPcs]
  exact hEx clks (by rw [hPcs, sgUpdateFgPcs_length n hn1]; exact hcl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
