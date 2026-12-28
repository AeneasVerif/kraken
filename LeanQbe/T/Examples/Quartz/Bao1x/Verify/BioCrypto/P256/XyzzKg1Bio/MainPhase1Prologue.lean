/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrSafeGcdMac
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.TablesCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.CurveStepBridge
import Kraken.RISCV.Regs

/-!
# Phase-1 Prologue (`_start` + Odd-Adjust + Right-Shift, `0x0..0x6` & `0x728..0x78a`)

Exact 209-step `XyzzExec` specification **`phase1_prologue_exec`** from reset `pc = 0#32`
(`FIFO0 = kWords`, `1 ≤ k < n256`, `FIFO1/2/3 = []`) to `pc = 0x78a`:
drains `FIFO0` to `[]`, samples `startClk = clks.getD 4 0#30` into `FIFO3`, sets `sp = 0x0efc`,
`st[56] = 31`, and stores `B = combBits 256 (oddAdjustN256 k)` in `st[57..64]`.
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

/-! ## 1. Prologue Instruction Specs, Static Checks & PC Trace (`0x0..0x6`, `0x728..0x78a`) -/

noncomputable def p1OddSetupA : List (Nat × Instr) :=
  [ (4, ⟨.ANDI .x14 .x13 (.int64 1)⟩), (4, ⟨.ADDI .x9 .x14 (.int64 (-1))⟩)
  , (4, ⟨.LUI .x12 (.int64 1)⟩), (4, ⟨.ADDI .x12 .x12 (.int64 (-0x524))⟩) ]

noncomputable def p1OddSetupB : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x2 (.int64 0xe4)⟩), (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩)
  , (2, ⟨.ADDI .x11 .x0 (.int64 8)⟩) ]

noncomputable def p1OddBodyA : List (Nat × Instr) :=
  [ (2, ⟨.LW .x15 ⟨.x12, .int64 0⟩⟩), (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩)
  , (4, ⟨.SLTU .x8 .x15 .x5⟩), (4, ⟨.SUB .x15 .x15 .x5⟩)
  , (4, ⟨.SLTU .x5 .x15 .x13⟩), (2, ⟨.SUB .x15 .x15 .x13⟩) ]

noncomputable def p1OddBodyB : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x5 .x5 .x8⟩), (2, ⟨.XOR .x15 .x15 .x13⟩), (2, ⟨.AND .x15 .x15 .x9⟩)
  , (2, ⟨.XOR .x15 .x15 .x13⟩), (2, ⟨.SW .x15 ⟨.x10, .int64 0⟩⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩), (2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩) ]

noncomputable def p1ShrPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x10 (.int64 (-4))⟩), (2, ⟨.ADDI .x14 .x0 (.int64 1)⟩)
  , (2, ⟨.ADDI .x11 .x0 (.int64 8)⟩) ]

noncomputable def p1ShrBodyA : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 ⟨.x10, .int64 0⟩⟩), (2, ⟨.SLLI .x14 .x14 31⟩)
  , (4, ⟨.SRLI .x15 .x13 1⟩), (2, ⟨.OR .x15 .x15 .x14⟩) ]

noncomputable def p1ShrBodyB : List (Nat × Instr) :=
  [ (2, ⟨.SW .x15 ⟨.x10, .int64 0⟩⟩), (2, ⟨.ADD .x14 .x0 .x13⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 (-4))⟩), (2, ⟨.ADDI .x11 .x11 (.int64 (-1))⟩) ]

noncomputable def p1SetJSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x13 .x0 (.int64 31)⟩), (2, ⟨.SW .x13 ⟨.x2, .int64 0xe0⟩⟩) ]

private theorem p1p_checks_1 :
    checkHalfSpecs 0x0 [(4, ⟨.LUI .x2 (.int64 1)⟩)] = true ∧
    checkHalfSpecs 0x4 [(2, ⟨.JAL .x0 (.int64 0x724)⟩)] = true ∧
    checkHalfSpecs 0x728 [(4, ⟨.ADDI .x2 .x2 (.int64 (-260))⟩)] = true ∧
    checkHalfSpecs 0x730 p1OddSetupA = true ∧
    checkHalfSpecs 0x740 p1OddSetupB = true ∧
    checkHalfSpecs 0x746 [(2, ⟨.JAL .x0 (.int64 4)⟩)] = true := by decide +kernel

private theorem p1p_checks_2 :
    checkHalfSpecs 0x74a p1OddBodyA = true ∧
    checkHalfSpecs 0x75c p1OddBodyB = true ∧
    checkHalfSpecs 0x76a [(2, ⟨.BNE .x11 .x0 (.int64 (-34))⟩)] = true ∧
    checkHalfSpecs 0x76c p1ShrPreSpecs = true ∧
    checkHalfSpecs 0x772 p1ShrBodyA = true ∧
    checkHalfSpecs 0x77c p1ShrBodyB = true ∧
    checkHalfSpecs 0x784 [(2, ⟨.BNE .x11 .x0 (.int64 (-18))⟩)] = true ∧
    checkHalfSpecs 0x786 p1SetJSpecs = true := by decide +kernel

private theorem p1p_io_checks :
    checkBioIoOp 0x72c 2 (.ADD .x13 .x0 .x16) = true ∧
    checkBioIoOp 0x72e 2 (.ADD .x19 .x0 .x31) = true ∧
    checkBioIoOp 0x748 2 (.ADD .x13 .x0 .x16) = true := by decide +kernel

private theorem p1p_pcs_pure_1 :
    checkPcsValidPureFast [0x0] = true ∧
    checkPcsValidPureFast [0x4] = true ∧
    checkPcsValidPureFast [0x728] = true ∧
    checkPcsValidPureFast (blockPcs 0x730 p1OddSetupA) = true ∧
    checkPcsValidPureFast (blockPcs 0x740 p1OddSetupB) = true ∧
    checkPcsValidPureFast [0x746] = true := by decide +kernel

private theorem p1p_pcs_pure_2 :
    checkPcsValidPureFast (blockPcs 0x74a p1OddBodyA) = true ∧
    checkPcsValidPureFast (blockPcs 0x75c p1OddBodyB) = true ∧
    checkPcsValidPureFast [0x76a] = true ∧
    checkPcsValidPureFast (blockPcs 0x76c p1ShrPreSpecs) = true ∧
    checkPcsValidPureFast (blockPcs 0x772 p1ShrBodyA) = true ∧
    checkPcsValidPureFast (blockPcs 0x77c p1ShrBodyB) = true ∧
    checkPcsValidPureFast [0x784] = true ∧
    checkPcsValidPureFast (blockPcs 0x786 p1SetJSpecs) = true := by decide +kernel

noncomputable def p1OddBodyPcs : List (BitVec 32) :=
  (blockPcs 0x74a p1OddBodyA).map (BitVec.ofNat 32) ++
  (blockPcs 0x75c p1OddBodyB).map (BitVec.ofNat 32) ++ [0x76a#32]

noncomputable def p1ShrIterPcs : List (BitVec 32) :=
  (blockPcs 0x772 p1ShrBodyA).map (BitVec.ofNat 32) ++
  (blockPcs 0x77c p1ShrBodyB).map (BitVec.ofNat 32) ++ [0x784#32]

noncomputable def p1ProloguePcs : List (BitVec 32) :=
  [0x0#32, 0x4#32, 0x728#32, 0x72c#32, 0x72e#32] ++
  (blockPcs 0x730 p1OddSetupA).map (BitVec.ofNat 32) ++
  (blockPcs 0x740 p1OddSetupB).map (BitVec.ofNat 32) ++ [0x746#32] ++
  p1OddBodyPcs ++ repeatPcs 7 ([0x748#32] ++ p1OddBodyPcs) ++
  (blockPcs 0x76c p1ShrPreSpecs).map (BitVec.ofNat 32) ++
  repeatPcs 8 p1ShrIterPcs ++
  (blockPcs 0x786 p1SetJSpecs).map (BitVec.ofNat 32)

theorem p1ProloguePcs_length : p1ProloguePcs.length = 209 := by
  have h1 : p1OddBodyPcs.length = 14 := by decide
  have h2 : p1ShrIterPcs.length = 9 := by decide
  simp only [p1ProloguePcs, List.length_append, List.length_map, blockPcs_length, repeatPcs_length,
    h1, h2, List.length_cons, List.length_nil, p1OddSetupA, p1OddSetupB, p1ShrPreSpecs, p1SetJSpecs]

/-! ## 2. Odd-Adjust Loop (`0x74a..0x76c`) & Right-Shift Loop (`0x772..0x786`) -/

private theorem bv32_sub_borrow_step (nW kW borW : BitVec 32) (hbor : borW.toNat ≤ 1) :
    let b1 : BitVec 32 := if BitVec.ult nW borW then 1#32 else 0#32
    let t := nW - borW
    let b2 : BitVec 32 := if BitVec.ult t kW then 1#32 else 0#32
    let diff := t - kW
    let bor' := b2 + b1
    bor'.toNat ≤ 1 ∧
    (diff.toNat : Int) - (2 ^ 32 : Int) * (bor'.toNat : Int) =
      (nW.toNat : Int) - (kW.toNat : Int) - (borW.toNat : Int) := by
  dsimp only
  have hn := nW.isLt; have hk := kW.isLt
  have hsub : ∀ a b : BitVec 32,
      ((a - b).toNat : Int) -
        (2 ^ 32 : Int) * ((if BitVec.ult a b then (1#32 : BitVec 32) else 0#32).toNat : Int) =
      (a.toNat : Int) - (b.toNat : Int) := fun a b => by
    have ha := a.isLt; have hb := b.isLt
    have hs : (a - b).toNat = (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 := BitVec.toNat_sub a b
    by_cases hlt : a.toNat < b.toNat
    · have hu : BitVec.ult a b = true := by simp [BitVec.ult, hlt]
      simp only [hu, ↓reduceIte, BitVec.toNat_ofNat, hs]; omega
    · have hu : BitVec.ult a b = false := by simp [BitVec.ult, hlt]
      simp only [hu, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, hs]; omega
  have h1 := hsub nW borW
  have h2 := hsub (nW - borW) kW
  let b1 : BitVec 32 := if BitVec.ult nW borW then 1#32 else 0#32
  let b2 : BitVec 32 := if BitVec.ult (nW - borW) kW then 1#32 else 0#32
  have hb1 : b1.toNat ≤ 1 := by by_cases h : BitVec.ult nW borW <;> simp [b1, h]
  have hb2 : b2.toNat ≤ 1 := by by_cases h : BitVec.ult (nW - borW) kW <;> simp [b2, h]
  have hnotBoth : ¬ (b1.toNat = 1 ∧ b2.toNat = 1) := by
    rintro ⟨h1e, h2e⟩
    have hu1 : BitVec.ult nW borW = true := by
      by_cases h : BitVec.ult nW borW
      · exact h
      · simp [b1, h] at h1e
    have hu2 : BitVec.ult (nW - borW) kW = true := by
      by_cases h : BitVec.ult (nW - borW) kW
      · exact h
      · simp [b2, h] at h2e
    simp only [BitVec.ult, decide_eq_true_eq] at hu1 hu2
    have hnb : nW.toNat = 0 ∧ borW.toNat = 1 := by omega
    have hsub1 : (nW - borW).toNat = 2 ^ 32 - 1 := by
      rw [BitVec.toNat_sub, hnb.1, hnb.2]
    omega
  have haddB : (b2 + b1).toNat = b2.toNat + b1.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [haddB]; omega, ?_⟩
  dsimp only [b1, b2] at h1 h2 haddB ⊢
  rw [haddB]
  omega

private theorem bv32_cmux_mask (a b : BitVec 32) (sel : Bool) :
    ((a ^^^ b) &&& (if sel then BitVec.allOnes 32 else 0#32)) ^^^ b = if sel then a else b := by
  cases sel
  · simp [BitVec.and_zero, BitVec.zero_xor]
  · simp only [↓reduceIte, BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem p1_odd_step_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {idx cnt : Nat} {kW borW : BitVec 32} {isEven : Bool}
    (hidx : idx < 8) (hcnt1 : 1 ≤ cnt) (hcnt8 : cnt ≤ 8)
    (h12 : regs.get .x12 = 0x0adc#32 + BitVec.ofNat 32 (4 * idx))
    (h10 : regs.get .x10 = sgSlotAddr (57 + idx))
    (h13 : regs.get .x13 = kW) (h5 : regs.get .x5 = borW)
    (h9 : regs.get .x9 = if isEven then BitVec.allOnes 32 else 0#32)
    (h11 : regs.get .x11 = BitVec.ofNat 32 cnt) :
    let nW := rodataConstNWords[idx]'(by rw [rodataConstNWords_length]; exact hidx)
    let b1 : BitVec 32 := if BitVec.ult nW borW then 1#32 else 0#32
    let t := nW - borW
    let b2 : BitVec 32 := if BitVec.ult t kW then 1#32 else 0#32
    let diff := t - kW
    let bor' := b2 + b1
    let outW := if isEven then diff else kW
    let tgt := if decide (cnt ≠ 1) then 0x748 else 0x76c
    ∃ regs₁ L,
      regs₁.get .x12 = 0x0adc#32 + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      regs₁.get .x10 = sgSlotAddr (57 + idx + 1) ∧
      regs₁.get .x5 = bor' ∧
      regs₁.get .x11 = BitVec.ofNat 32 (cnt - 1) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x9 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = p1OddBodyPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x74a⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackSet st ⟨57 + idx, by omega⟩ outW), {}⟩, Int64.ofNat tgt⟩ L := by
  dsimp only
  have hc := p1p_checks_2
  have hp := p1p_pcs_pure_2
  have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have h4i : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  have hroToNat : (0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat = 0x0adc + 4 * idx := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hroNotLo : ¬ (0x0efc ≤ (0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat) := by omega
  have hroOk : 0x0adc ≤ (0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat ∧
      (0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat < 0x0efc ∧
      (0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat % 4 = 0 := by omega
  have haRo0 : (0x0adc#32 + BitVec.ofNat 32 (4 * idx)) + 0#32 =
      0x0adc#32 + BitVec.ofNat 32 (4 * idx) := BitVec.add_zero _
  have haRo4 : (0x0adc#32 + BitVec.ofNat 32 (4 * idx)) + 4#32 =
      0x0adc#32 + BitVec.ofNat 32 (4 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let nW := rodataConstNWords[idx]'(by rw [rodataConstNWords_length]; exact hidx)
  have hroGet : ∀ h,
    xyzzKgRodataWords[((0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat - 0x0adc) / 4]'h =
      nW := fun h => by
    have hi : ((0x0adc#32 + BitVec.ofNat 32 (4 * idx)).toNat - 0x0adc) / 4 = idx := by omega
    have h1 := rodataConstNWords_get ⟨idx, hidx⟩
    simpa only [hi, nW] using h1
  obtain ⟨b1, hb1⟩ : ∃ v : BitVec 32, (if BitVec.ult nW borW then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ v, nW - borW = v := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ v : BitVec 32, (if BitVec.ult t kW then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨diff, hdiff⟩ : ∃ v, t - kW = v := ⟨_, rfl⟩
  obtain ⟨bor', hbor'⟩ : ∃ v, b2 + b1 = v := ⟨_, rfl⟩
  obtain ⟨outW, houtW⟩ : ∃ v,
      ((diff ^^^ kW) &&& (if isEven then BitVec.allOnes 32 else 0#32)) ^^^ kW = v := ⟨_, rfl⟩
  have hrunA : ∃ rA LA, execPureBlock regs st 0x74a p1OddBodyA = some (rA, st, LA) ∧
      rA.get .x12 = 0x0adc#32 + BitVec.ofNat 32 (4 * (idx + 1)) ∧
      rA.get .x8 = b1 ∧ rA.get .x5 = b2 ∧ rA.get .x15 = diff ∧
      (∀ r : Reg, r ≠ .x15 → r ≠ .x12 → r ≠ .x8 → r ≠ .x5 → rA.get r = regs.get r) := by
    simp only [p1OddBodyA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      h12, h5, h13, h0i, h4i, haRo0, haRo4, hroNotLo, false_and, hroOk.1, hroOk.2.1, hroOk.2.2,
      and_self, ↓reduceDIte, hroGet, hb1, ht, hb2, hdiff, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h15 h12n h8 h5n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h5n),
      RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h8),
      RegFile.get_set_of_ne _ (Ne.symm h12n), RegFile.get_set_of_ne _ (Ne.symm h15)]
  obtain ⟨rA, LA, hexA, hA12, hA8, hA5, hA15, hpA⟩ := hrunA
  have hA13 : rA.get .x13 = kW := by
    rw [hpA .x13 (by decide) (by decide) (by decide) (by decide), h13]
  have hA9 : rA.get .x9 = if isEven then BitVec.allOnes 32 else 0#32 := by
    rw [hpA .x9 (by decide) (by decide) (by decide) (by decide), h9]
  have hA10 : rA.get .x10 = sgSlotAddr (57 + idx) := by
    rw [hpA .x10 (by decide) (by decide) (by decide) (by decide), h10]
  have hA11 : rA.get .x11 = BitVec.ofNat 32 cnt := by
    rw [hpA .x11 (by decide) (by decide) (by decide) (by decide), h11]
  have hdst : 57 + idx < 65 := by omega
  have hbd := sgSlotAddr_bounds hdst
  have ha0 : sgSlotAddr (57 + idx) + 0#32 = sgSlotAddr (57 + idx) := BitVec.add_zero _
  have ha4 : sgSlotAddr (57 + idx) + 4#32 = sgSlotAddr (57 + idx + 1) := sgSlotAddr_add4 (57 + idx)
  have hsub : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (cnt - 1) :=
    by
    have h1 : cnt = (cnt - 1) + 1 := by omega
    rw [h1]; exact bv32_sub1_nat (cnt - 1)
  have hupd : ∀ h, stackSet st ⟨((sgSlotAddr (57 + idx)).toNat - 0x0efc) / 4, h⟩ outW =
      stackSet st ⟨57 + idx, hdst⟩ outW := fun h => by rw [sgSlotAddr_fin hdst h]
  have hrunB : ∃ rB LB, execPureBlock rA st 0x75c p1OddBodyB =
      some (rB, stackSet st ⟨57 + idx, hdst⟩ outW, LB) ∧
      rB.get .x5 = bor' ∧ rB.get .x10 = sgSlotAddr (57 + idx + 1) ∧
      rB.get .x11 = BitVec.ofNat 32 (cnt - 1) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x15 → r ≠ .x10 → r ≠ .x11 → rB.get r = rA.get r) := by
    simp only [p1OddBodyB, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
      hA5, hA8, hA15, hA13, hA9, hA10, hA11, hbor', houtW, h0i, h4i, ha0, ha4, hbd.1, hbd.2.1,
      hbd.2.2, and_self, ↓reduceDIte, hupd, hsub, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r h5n h15 h10n h11n => ?_⟩
    rw [RegFile.get_set_of_ne _ (Ne.symm h11n), RegFile.get_set_of_ne _ (Ne.symm h10n),
      RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h15),
      RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h5n)]
  obtain ⟨rB, LB, hexB, hB5, hB10, hB11, hpB⟩ := hrunB
  have hctA := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.1 hexA)
    rfl (by rw [show 0x74a + instrsBytes p1OddBodyA = 0x75c by decide]) rfl
  have hctB := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.1 hexB)
    rfl (by rw [show 0x75c + instrsBytes p1OddBodyB = 0x76a by decide]) rfl
  have hlkA := execPureBlock_leak_spec (by decide) hp.1 hexA
  have hlkB := execPureBlock_leak_spec (by decide) hp.2.1 hexB
  have hfd := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.1).1
  have hne : (rB.get .x11 != rB.get .x0) = decide (cnt ≠ 1) := by
    rw [hB11, RegFile.get_x0]
    by_cases h1 : cnt = 1
    · subst h1; decide
    · simp only [h1, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cnt - 1 < 2 ^ 32)] at this
      omega
  have hbr := ct_step_branch (d := ⟨rB, mkXyzzKgMem (stackSet st ⟨57 + idx, hdst⟩ outW), {}⟩)
    (tgt := 0x748) (taken := decide (cnt ≠ 1)) (by decide) (by decide) (by decide) hfd
    (Or.inr (Or.inl ⟨.x11, .x0, -34, rfl, hne, by decide⟩))
  have hbr' : CtReach ⟨⟨rB, mkXyzzKgMem (stackSet st ⟨57 + idx, hdst⟩ outW), {}⟩, Int64.ofNat 0x76a⟩
      ⟨⟨rB, mkXyzzKgMem (stackSet st ⟨57 + idx, hdst⟩ outW), {}⟩,
        Int64.ofNat (if decide (cnt ≠ 1) then 0x748 else 0x76c)⟩
      [.fetch 0x76a#32 2, .branch (decide (cnt ≠ 1))] :=
    ctReach_cast hbr rfl (by cases decide (cnt ≠ 1) <;> rfl) rfl
  have hbrP : checkLeakValidPure [.fetch 0x76a#32 2, .branch (decide (cnt ≠ 1))] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.1 (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  have houtEq : outW = if isEven then (nW - borW) - kW else kW := by
    rw [← houtW, bv32_cmux_mask, ← hdiff, ← ht]
  rw [houtEq] at hctB hbr'
  refine ⟨rB, (LA ++ LB) ++ [.fetch 0x76a#32 2, .branch (decide (cnt ≠ 1))],
    by rw [hpB .x12 (by decide) (by decide) (by decide) (by decide), hA12],
    hB10, by rw [hB5, ← hbor', ← hb2, ← ht, ← hb1], hB11,
    fun r hr => by
      rcases hr with rfl | rfl <;>
        rw [hpB _ (by decide) (by decide) (by decide) (by decide),
          hpA _ (by decide) (by decide) (by decide) (by decide)],
    ?_, ?_, (hctA.trans hctB).trans hbr'⟩
  · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hbrP]; rfl
  · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, fetchPcsOfLeak, p1OddBodyPcs,
      List.append_assoc]

private theorem p1_odd_loop_exec (cnt : Nat) {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {idx : Nat} {borW : BitVec 32} {isEven : Bool} {kRem : List (BitVec 32)}
    (hcnt1 : 1 ≤ cnt) (hsum : idx + cnt = 8) (hkLen : kRem.length = cnt) (hbor : borW.toNat ≤ 1)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x74a)
    (h12 : regs.get .x12 = 0x0adc#32 + BitVec.ofNat 32 (4 * idx))
    (h10 : regs.get .x10 = sgSlotAddr (57 + idx))
    (h13 : regs.get .x13 = kRem.head (by intro h; rw [h] at hkLen; simp at hkLen; omega))
    (h5 : regs.get .x5 = borW)
    (h9 : regs.get .x9 = if isEven then BitVec.allOnes 32 else 0#32)
    (h11 : regs.get .x11 = BitVec.ofNat 32 cnt)
    (hf0 : (sh₀.fifos.get 0).entries = kRem.tail) :
    ∃ c₁ sh₁ regs₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = 15 * cnt - 1 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops
          (p1OddBodyPcs ++ repeatPcs (cnt - 1) ([0x748#32] ++ p1OddBodyPcs))) ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x76c ∧
      regs₁.get .x10 = sgSlotAddr 65 ∧
      regs₁.get .x2 = regs.get .x2 ∧
      (regs₁.get .x5).toNat ≤ 1 ∧
      (∀ s : Fin 65, ¬ (57 + idx ≤ s.val ∧ s.val < 65) → st₁ s = st s) ∧
      (if isEven then
        (evalWords32 (stackSlice st₁ (57 + idx) cnt (by omega)) : Int) -
          (2 ^ (32 * cnt) : Int) * ((regs₁.get .x5).toNat : Int) =
          (evalWords32 (rodataConstNWords.drop idx) : Int) -
          (evalWords32 kRem : Int) - (borW.toNat : Int)
       else evalWords32 (stackSlice st₁ (57 + idx) cnt (by omega)) = evalWords32 kRem) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  induction cnt generalizing c₀ sh₀ regs st idx borW kRem with
  | zero => omega
  | succ k ih =>
    cases kRem with
    | nil => simp at hkLen
    | cons kw rest =>
      simp only [List.head_cons, List.tail_cons] at h13 hf0
      simp only [List.length_cons] at hkLen
      obtain ⟨r1, L1, h1_12, h1_10, h1_5, h1_11, h1_pres, hL1p, hL1pcs, hct1⟩ :=
        p1_odd_step_ct (regs := regs) (st := st) (idx := idx) (cnt := k + 1)
          (kW := kw) (borW := borW) (isEven := isEven) (by omega) (by omega) (by omega)
          h12 h10 h13 h5 h9 h11
      have hborStep := bv32_sub_borrow_step
        (rodataConstNWords[idx]'(by rw [rodataConstNWords_length]; omega)) kw borW hbor
      dsimp only at hborStep
      let nW := rodataConstNWords[idx]'(by rw [rodataConstNWords_length]; omega)
      let outW := if isEven then (nW - borW) - kw else kw
      let st' := stackSet st ⟨57 + idx, by omega⟩ outW
      have hdropN : rodataConstNWords.drop idx = nW :: rodataConstNWords.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [rodataConstNWords_length]; omega)]
      cases k with
      | zero =>
        have hct1' : CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x74a⟩
            ⟨⟨r1, mkXyzzKgMem st', {}⟩, Int64.ofNat 0x76c⟩ L1 :=
          ctReach_cast hct1 rfl (by
            have hf : decide ((0 : Nat) + 1 ≠ 1) = false := by decide
            rw [hf]; rfl) rfl
        obtain ⟨c1, sh1, hEx1, hrel1, hfif1⟩ := xyzzExec_of_ctReach hrel₀ hct1' hL1p
          (by decide) (by decide)
        have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrestNil
        have hdropEnd : rodataConstNWords.drop (idx + 1) = [] :=
          List.drop_eq_nil_of_le (by rw [rodataConstNWords_length]; omega)
        refine ⟨c1, sh1, r1, st', [], fun clks hcl => ?_, hrel1,
          by rw [h1_10]; exact congrArg sgSlotAddr (by omega),
          h1_pres .x2 (Or.inl rfl), h1_5 ▸ hborStep.1,
          fun s hs => stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) outW,
          ?_, by rw [hfif1, hf0], fun fid _ => by rw [hfif1]⟩
        · have hpcs : p1OddBodyPcs ++ repeatPcs 0 ([0x748#32] ++ p1OddBodyPcs) = p1OddBodyPcs := by
            simp [repeatPcs]
          rw [hpcs, ← hL1pcs]
          exact hEx1 clks (by rw [hL1pcs, show p1OddBodyPcs.length = 14 by decide]; omega)
        · have hss : stackSlice st' (57 + idx) 1 (by omega) = [outW] := by
            apply List.ext_getElem (by simp [stackSlice_length])
            intro i hi _; rw [stackSlice_length] at hi
            have hi0 : i = 0 := by omega
            subst hi0
            rw [stackSlice_getElem _ _ _ _ (by omega)]
            simp only [List.getElem_cons_zero, st']
            have hfin : (⟨57 + idx + 0, by omega⟩ : Fin 65) = ⟨57 + idx, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]; exact stackSet_same st _ outW
          rw [hss, hdropN, hdropEnd, h1_5]
          cases isEven <;> simp only [Bool.false_eq_true, ↓reduceIte, outW, evalWords32_cons,
            evalWords32_nil, Nat.mul_zero, Nat.add_zero]
          exact hborStep.2
      | succ k' =>
        have hct1' : CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x74a⟩
            ⟨⟨r1, mkXyzzKgMem st', {}⟩, Int64.ofNat 0x748⟩ L1 :=
          ctReach_cast hct1 rfl (by
            have ht : decide (k' + 2 ≠ 1) = true := decide_eq_true (by omega)
            rw [ht]; rfl) rfl
        obtain ⟨c1, sh1, hEx1, hrel1, hfif1⟩ := xyzzExec_of_ctReach hrel₀ hct1' hL1p
          (by decide) (by decide)
        cases rest with
        | nil => simp at hkLen
        | cons kw2 rest2 =>
          obtain ⟨hv748, d748, hdec748, hsz748, hop748, hwf748⟩ :=
            bioIoOp_of_check p1p_io_checks.2.2
          let sh2' := { sh1 with fifos := sh1.fifos.set 0 (sh1.fifos.get 0).pop.2 }
          let c2' := { writeScratchReg c1 .x13 kw2 with pc := 0x74a#32 }
          have hPopAny : ∀ clk : BitVec 30,
              XyzzExec c1 sh1 [clk] c2' sh2' [.fifoPop 0 kw2] [0x748#32] := fun clk => by
            have h := xyzz_step_add_fifoPop (fid := 0) (rd := .x13) (rs1 := .x0)
              (v := kw2) (rest := rest2) clk hrel1 hv748 hdec748 hwf748 hop748
              (by decide) (by decide) (by decide) (by rw [hfif1, hf0]) (by rw [hsz748]; decide)
            rw [hsz748, RegFile.get_x0, BitVec.zero_add] at h
            exact h.1
          have hrel2' : XyzzRel c2' sh2' (r1.set .x13 kw2) st' 0x74a := by
            have h := xyzz_step_add_fifoPop (fid := 0) (rd := .x13) (rs1 := .x0)
              (v := kw2) (rest := rest2) 0#30 hrel1 hv748 hdec748 hwf748 hop748
              (by decide) (by decide) (by decide) (by rw [hfif1, hf0]) (by rw [hsz748]; decide)
            rw [hsz748, RegFile.get_x0, BitVec.zero_add] at h
            exact h.2
          have hf0_2' : (sh2'.fifos.get 0).entries = rest2 := by
            dsimp only [sh2']; rw [Vec4.get_set_same]; simp [BioFifo.pop, hfif1, hf0]
          have hfo_2' : ∀ fid : FifoId, fid ≠ 0 → sh2'.fifos.get fid = sh₀.fifos.get fid := by
            intro fid hne; dsimp only [sh2']; rw [Vec4.get_set_of_ne _ hne.symm, hfif1]
          obtain ⟨c3, sh3, r3, st1, opsR, hExR, hrel3, h3_10, h3_sp, h3_bor, hst1_pres,
            hmathR, hf0_3, hfo_3⟩ :=
            ih (c₀ := c2') (sh₀ := sh2') (regs := r1.set .x13 kw2) (st := st')
              (idx := idx + 1) (borW := r1.get .x5) (kRem := kw2 :: rest2)
              (by omega) (by omega) (by simp only [List.length_cons] at hkLen ⊢; omega)
              (h1_5 ▸ hborStep.1) hrel2'
              (by rw [RegFile.get_set_of_ne _ (by decide), h1_12])
              (by rw [RegFile.get_set_of_ne _ (by decide),
                h1_10]; exact congrArg sgSlotAddr (by omega))
              (by simp [RegFile.get_set_same])
              (by rw [RegFile.get_set_of_ne _ (by decide)])
              (by rw [RegFile.get_set_of_ne _ (by decide), h1_pres .x9 (Or.inr rfl), h9])
              (by rw [RegFile.get_set_of_ne _ (by decide), h1_11]; rfl)
              hf0_2'
          refine ⟨c3, sh3, r3, st1, ([.fifoPop 0 kw2]) ++ opsR, fun clks hcl => ?_, hrel3,
            h3_10, by rw [h3_sp, RegFile.get_set_of_ne _ (by decide), h1_pres .x2 (Or.inl rfl)],
            h3_bor,
            fun s hs => by
              rw [hst1_pres s (by omega)]
              exact stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) outW,
            ?_, hf0_3, fun fid hne => by rw [hfo_3 fid hne, hfo_2' fid hne]⟩
          · have hsplit : clks = clks.take 14 ++ [clks.getD 14 0#30] ++ clks.drop 15 := by
              have hlen14 : 14 < clks.length := by omega
              have h1 : clks.take 14 ++ [clks.getD 14 0#30] = clks.take 15 := by
                rw [List.take_succ_eq_append_getElem hlen14]
                simp [List.getD_eq_getElem?_getD, hlen14]
              rw [h1, List.take_append_drop]
            have hE1 := hEx1 (clks.take 14) (by
              rw [List.length_take, hL1pcs, show p1OddBodyPcs.length = 14 by decide]; omega)
            rw [hL1pcs] at hE1
            have hE2 := hPopAny (clks.getD 14 0#30)
            have hE3 := hExR (clks.drop 15) (by simp only [List.length_drop]; omega)
            have hT := (hE1.trans hE2).trans hE3
            rw [← hsplit, List.nil_append] at hT
            have hpcsEq : (p1OddBodyPcs ++ [0x748#32]) ++
                (p1OddBodyPcs ++ repeatPcs (k' + 1 - 1) ([0x748#32] ++ p1OddBodyPcs)) =
                p1OddBodyPcs ++ repeatPcs (k' + 1) ([0x748#32] ++ p1OddBodyPcs) := by
              have hk : k' + 1 - 1 = k' := by omega
              rw [hk]; simp [repeatPcs, List.append_assoc]
            have hsub : k' + 2 - 1 = k' + 1 := by omega
            rw [hsub]
            rwa [hpcsEq] at hT
          · have hst1_w : st1 ⟨57 + idx, by omega⟩ = outW := by
              rw [hst1_pres ⟨57 + idx, by omega⟩ (by dsimp only; omega)]
              exact stackSet_same st _ outW
            have hss : stackSlice st1 (57 + idx) (k' + 2) (by omega) =
                outW :: stackSlice st1 (57 + (idx + 1)) (k' + 1) (by omega) := by
              apply List.ext_getElem (by simp [stackSlice_length])
              intro i hi _
              rw [stackSlice_length] at hi
              rw [stackSlice_getElem _ _ _ _ hi]
              cases i with
              | zero =>
                simp only [List.getElem_cons_zero]
                have hfin : (⟨57 + idx + 0, by omega⟩ : Fin 65) = ⟨57 + idx, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hfin]; exact hst1_w
              | succ j =>
                simp only [List.getElem_cons_succ,
                  stackSlice_getElem _ _ _ _ (by omega : j < k' + 1)]
                exact congrArg st1 (Fin.ext (by dsimp only; omega))
            rw [hss, hdropN, evalWords32_cons, evalWords32_cons, evalWords32_cons]
            cases isEven
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmathR ⊢
              simp only [outW, Bool.false_eq_true, ↓reduceIte, hmathR]
            · simp only [↓reduceIte] at hmathR ⊢
              simp only [outW, ↓reduceIte, Int.natCast_add, Int.natCast_mul]
              have h232 : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
              rw [h232]
              have hpow : (2 ^ (32 * (k' + 2)) : Int) =
                  (2 ^ 32 : Int) * (2 ^ (32 * (k' + 1)) : Int) := by
                rw [show 32 * (k' + 2) = 32 + 32 * (k' + 1) by omega, Int.pow_add]
              rw [h1_5] at hmathR
              have hsc := congrArg ((2 ^ 32 : Int) * ·) hmathR
              rw [hpow]
              have hstep2 := hborStep.2
              clear hct1 hct1' hEx1 hPopAny hrel2' hExR hrel3 hst1_pres hss hdropN hst1_w
              grind

private theorem p1_shr_combine_alg (lo hi cMod pM pH pN : Nat)
    (h1 : pM = 2 * pH) (h2 : pN = pM * 2 ^ 31) :
    (lo / 2 + (hi % 2) * pH) + pM * (hi / 2 + cMod * 2 ^ 31) =
      (lo + pM * hi) / 2 + cMod * pN := by
  have hdiv : (lo + pM * hi) / 2 = lo / 2 + pH * hi := by
    rw [h1, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
  have hhi : hi = 2 * (hi / 2) + hi % 2 := by omega
  have hph : pH * hi = pM * (hi / 2) + (hi % 2) * pH := by
    conv => lhs; rw [hhi]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm pH 2, ← h1, Nat.mul_comm pH]
  rw [hdiv, hph, Nat.mul_add, h2]
  have : pM * (cMod * 2 ^ 31) = cMod * (pM * 2 ^ 31) := by
    rw [Nat.mul_left_comm]
  omega

private theorem p1_shr_loop_ct (cnt : Nat) {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {carryIn : BitVec 32}
    (hcnt1 : 1 ≤ cnt) (hcnt8 : cnt ≤ 8)
    (h10 : regs.get .x10 = sgSlotAddr (57 + cnt - 1))
    (h14 : regs.get .x14 = carryIn) (h11 : regs.get .x11 = BitVec.ofNat 32 cnt) :
    ∃ regs₁ st₁ L,
      regs₁.get .x2 = regs.get .x2 ∧
      (∀ s : Fin 65, ¬ (57 ≤ s.val ∧ s.val < 57 + cnt) → st₁ s = st s) ∧
      evalWords32 (stackSlice st₁ 57 cnt (by omega)) =
        evalWords32 (stackSlice st 57 cnt (by omega)) / 2 +
        (carryIn.toNat % 2) * 2 ^ (32 * cnt - 1) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = repeatPcs cnt p1ShrIterPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x772⟩
        ⟨⟨regs₁, mkXyzzKgMem st₁, {}⟩, Int64.ofNat 0x786⟩ L := by
  induction cnt generalizing regs st carryIn with
  | zero => omega
  | succ k ih =>
    have hc := p1p_checks_2
    have hp := p1p_pcs_pure_2
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have hm4 : (-4 : Int64).toBitVec.setWidth 32 = -4#32 := by decide
    have hdst : 57 + k < 65 := by omega
    have h10' : regs.get .x10 = sgSlotAddr (57 + k) := by
      rw [h10]; exact congrArg sgSlotAddr (by omega)
    have hbd := sgSlotAddr_bounds hdst
    have ha0 : sgSlotAddr (57 + k) + 0#32 = sgSlotAddr (57 + k) := BitVec.add_zero _
    have ham4 : sgSlotAddr (57 + k) + (-4#32) = sgSlotAddr (57 + k - 1) := by
      have h1 : sgSlotAddr (57 + k - 1) + 4#32 = sgSlotAddr (57 + k) := by
        rw [sgSlotAddr_add4]; exact congrArg sgSlotAddr (by omega)
      rw [← h1, BitVec.add_assoc, show (4#32 : BitVec 32) + (-4#32) = 0#32 by decide,
        BitVec.add_zero]
    have hsub1 : BitVec.ofNat 32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 k :=
      bv32_sub1_nat k
    obtain ⟨w, hw⟩ : ∃ v, st ⟨57 + k, hdst⟩ = v := ⟨_, rfl⟩
    have hstW : ∀ h, st ⟨((sgSlotAddr (57 + k)).toNat - 0x0efc) / 4, h⟩ = w := fun h => by
      rw [sgSlotAddr_fin hdst h]; exact hw
    obtain ⟨shC, hshC⟩ : ∃ v, carryIn <<< 31 = v := ⟨_, rfl⟩
    obtain ⟨shW, hshW⟩ : ∃ v, w.ushiftRight 1 = v := ⟨_, rfl⟩
    obtain ⟨outW, houtW⟩ : ∃ v, shW ||| shC = v := ⟨_, rfl⟩
    have hrunA : ∃ rA LA, execPureBlock regs st 0x772 p1ShrBodyA = some (rA, st, LA) ∧
        rA.get .x13 = w ∧ rA.get .x15 = outW ∧
        (∀ r : Reg, r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → rA.get r = regs.get r) := by
      simp only [p1ShrBodyA, execPureBlock, execPureOp, RegFile.get_set_same, RegFile.get_set_of_ne,
        h10', h14, h0i, ha0, hbd.1, hbd.2.1, hbd.2.2, and_self, ↓reduceDIte, hstW, hshC, hshW,
        houtW, ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r h13 h14n h15 => ?_⟩
      rw [RegFile.get_set_of_ne _ (Ne.symm h15), RegFile.get_set_of_ne _ (Ne.symm h15),
        RegFile.get_set_of_ne _ (Ne.symm h14n), RegFile.get_set_of_ne _ (Ne.symm h13)]
    obtain ⟨rA, LA, hexA, hA13, hA15, hpA⟩ := hrunA
    have hA10 : rA.get .x10 = sgSlotAddr (57 + k) := by
      rw [hpA .x10 (by decide) (by decide) (by decide), h10']
    have hA11 : rA.get .x11 = BitVec.ofNat 32 (k + 1) := by
      rw [hpA .x11 (by decide) (by decide) (by decide), h11]
    let st' := stackSet st ⟨57 + k, hdst⟩ outW
    have hupd : ∀ h, stackSet st ⟨((sgSlotAddr (57 + k)).toNat - 0x0efc) / 4, h⟩ outW = st' :=
      fun h => by dsimp only [st']; rw [sgSlotAddr_fin hdst h]
    have hrunB : ∃ rB LB, execPureBlock rA st 0x77c p1ShrBodyB = some (rB, st', LB) ∧
        rB.get .x14 = w ∧ rB.get .x10 = sgSlotAddr (57 + k - 1) ∧
        rB.get .x11 = BitVec.ofNat 32 k ∧
        (∀ r : Reg, r ≠ .x14 → r ≠ .x10 → r ≠ .x11 → rB.get r = rA.get r) := by
      simp only [p1ShrBodyB, execPureBlock, execPureOp, RegFile.get_set_of_ne, RegFile.get_x0,
        BitVec.zero_add, hA15, hA13, hA10, hA11, h0i, ha0, hbd.1, hbd.2.1, hbd.2.2, and_self,
        ↓reduceDIte, hupd, hm4, ham4, hsub1, ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r h14n h10n h11n => ?_⟩
      rw [RegFile.get_set_of_ne _ (Ne.symm h11n), RegFile.get_set_of_ne _ (Ne.symm h10n),
        RegFile.get_set_of_ne _ (Ne.symm h14n)]
    obtain ⟨rB, LB, hexB, hB14, hB10, hB11, hpB⟩ := hrunB
    have hctA := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.1 hexA)
      rfl (by rw [show 0x772 + instrsBytes p1ShrBodyA = 0x77c by decide]) rfl
    have hctB := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc.2.2.2.2.2.1 hexB)
      rfl (by rw [show 0x77c + instrsBytes p1ShrBodyB = 0x784 by decide]) rfl
    have hlkA := execPureBlock_leak_spec (by decide) hp.2.2.2.2.1 hexA
    have hlkB := execPureBlock_leak_spec (by decide) hp.2.2.2.2.2.1 hexB
    have hfd := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2.2.2.1).1
    have houtN : outW.toNat = w.toNat / 2 + (carryIn.toNat % 2) * 2 ^ 31 := by
      have ha : shW.toNat = w.toNat / 2 := by
        rw [← hshW]; change w.toNat >>> 1 = w.toNat / 2; rw [Nat.shiftRight_eq_div_pow]
      have hb : shC.toNat = (carryIn.toNat % 2) * 2 ^ 31 := by
        rw [← hshC, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have : 2 ^ 32 = 2 ^ 31 * 2 := by decide
        rw [this, Nat.mul_comm carryIn.toNat, Nat.mul_mod_mul_left, Nat.mul_comm]
      have hand : (shW &&& shC) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        have hwlt := w.isLt
        have hdisj : shW.toNat &&& shC.toNat = 0 := by
          rw [ha, hb]
          by_cases hodd : carryIn.toNat % 2 = 0
          · simp [hodd]
          · have h1 : carryIn.toNat % 2 = 1 := by omega
            rw [h1, Nat.one_mul]
            apply Nat.eq_of_testBit_eq
            intro b
            simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
            by_cases hb31 : b = 31
            · subst hb31
              have : (w.toNat / 2).testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
              simp [this]
            · simp [Ne.symm hb31]
        simpa [BitVec.toNat_and] using hdisj
      have hor := BitVec.add_eq_or_of_and_eq_zero _ _ hand
      rw [← houtW, ← hor, BitVec.toNat_add, ha, hb]
      have hwlt := w.isLt
      exact Nat.mod_eq_of_lt (by omega)
    have hBsp : rB.get .x2 = regs.get .x2 := by
      rw [hpB .x2 (by decide) (by decide) (by decide), hpA .x2 (by decide) (by decide) (by decide)]
    cases k with
    | zero =>
      have hneF : (rB.get .x11 != rB.get .x0) = false := by rw [hB11, RegFile.get_x0]; decide
      have hctBr : CtReach ⟨⟨rB, mkXyzzKgMem st', {}⟩, Int64.ofNat 0x784⟩
          ⟨⟨rB, mkXyzzKgMem st', {}⟩, Int64.ofNat 0x786⟩ [.fetch 0x784#32 2, .branch false] :=
        ctReach_cast
          (ct_step_branch (d := ⟨rB, mkXyzzKgMem st', {}⟩) (tgt := 0x772) (taken := false)
            (by decide) (by decide) (by decide) hfd
            (Or.inr (Or.inl ⟨.x11, .x0, -18, rfl, hneF, by decide⟩)))
          rfl rfl rfl
      have hBrP : checkLeakValidPure [.fetch 0x784#32 2, .branch false] = true :=
        checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2.2.1 (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> first | decide | trivial)
      refine ⟨rB, st', (LA ++ LB) ++ [.fetch 0x784#32 2, .branch false], hBsp,
        fun s hs => stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) outW,
        ?_, ?_, ?_, (hctA.trans hctB).trans hctBr⟩
      · have hss1 : stackSlice st' 57 1 (by decide) = [outW] := by
          apply List.ext_getElem (by simp [stackSlice_length])
          intro i hi _
          rw [stackSlice_length] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          rw [stackSlice_getElem _ _ _ _ (by omega)]
          dsimp only [st']
          exact stackSet_same st _ outW
        have hss0 : stackSlice st 57 1 (by decide) = [w] := by
          apply List.ext_getElem (by simp [stackSlice_length])
          intro i hi _
          rw [stackSlice_length] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          rw [stackSlice_getElem _ _ _ _ (by omega)]
          exact hw
        rw [hss1, hss0]
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        exact houtN
      · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hBrP]; rfl
      · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, fetchPcsOfLeak, repeatPcs,
          p1ShrIterPcs, List.append_assoc, List.append_nil]
    | succ k' =>
      have hneT : (rB.get .x11 != rB.get .x0) = true := by
        rw [hB11, RegFile.get_x0, bne_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 32)] at this
        omega
      have hctBr : CtReach ⟨⟨rB, mkXyzzKgMem st', {}⟩, Int64.ofNat 0x784⟩
          ⟨⟨rB, mkXyzzKgMem st', {}⟩, Int64.ofNat 0x772⟩ [.fetch 0x784#32 2, .branch true] :=
        ctReach_cast
          (ct_step_branch (d := ⟨rB, mkXyzzKgMem st', {}⟩) (tgt := 0x772) (taken := true)
            (by decide) (by decide) (by decide) hfd
            (Or.inr (Or.inl ⟨.x11, .x0, -18, rfl, hneT, by decide⟩)))
          rfl rfl rfl
      have hBrP : checkLeakValidPure [.fetch 0x784#32 2, .branch true] = true :=
        checkLeakValidPure_of_fetch_mem hp.2.2.2.2.2.2.1 (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> first | decide | trivial)
      obtain ⟨r2, st1, L2, h2_sp, hst1_pres, hmath2, hL2p, hL2pcs, hct2⟩ :=
        ih (regs := rB) (st := st') (carryIn := w) (by omega) (by omega) hB10 hB14 hB11
      have hss_st' : stackSlice st' 57 (k' + 1) (by omega) = stackSlice st 57 (k' + 1) (by omega) :=
        stackSlice_congr_eq (by omega) (fun i hi =>
          stackSet_ne st
            (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) outW)
      rw [hss_st'] at hmath2
      have hsplit_st : stackSlice st 57 (k' + 2) (by omega) =
          stackSlice st 57 (k' + 1) (by omega) ++ [w] := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro i hi _; rw [stackSlice_length] at hi; rw [stackSlice_getElem _ _ _ _ hi]
        by_cases hlt : i < k' + 1
        · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hlt),
            stackSlice_getElem _ _ _ _ hlt]
        · have hiEq : i = k' + 1 := by omega
          subst hiEq
          rw [List.getElem_append_right (by rw [stackSlice_length]; exact Nat.le_refl _)]
          simp only [stackSlice_length, Nat.sub_self, List.getElem_cons_zero]
          exact hw
      have hsplit_st1 : stackSlice st1 57 (k' + 2) (by omega) =
          stackSlice st1 57 (k' + 1) (by omega) ++ [outW] := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro i hi _; rw [stackSlice_length] at hi; rw [stackSlice_getElem _ _ _ _ hi]
        by_cases hlt : i < k' + 1
        · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hlt),
            stackSlice_getElem _ _ _ _ hlt]
        · have hiEq : i = k' + 1 := by omega
          subst hiEq
          rw [List.getElem_append_right (by rw [stackSlice_length]; exact Nat.le_refl _)]
          simp only [stackSlice_length, Nat.sub_self, List.getElem_cons_zero]
          rw [hst1_pres ⟨57 + (k' + 1), by omega⟩ (by dsimp only; omega)]
          exact stackSet_same st _ outW
      refine ⟨r2, st1, ((LA ++ LB) ++ [.fetch 0x784#32 2, .branch true]) ++ L2,
        h2_sp.trans hBsp,
        fun s hs => by
          rw [hst1_pres s (by omega)]
          exact stackSet_ne st (fun heq => hs (by rw [heq]; dsimp only; omega)) outW,
        ?_, ?_, ?_, ((hctA.trans hctB).trans hctBr).trans hct2⟩
      · rw [hsplit_st1, hsplit_st, evalWords32_append, evalWords32_append,
          stackSlice_length, stackSlice_length]
        simp only [evalWords32_cons, evalWords32_nil, Nat.mul_zero, Nat.add_zero]
        rw [hmath2, houtN]
        have hpowA : 2 ^ (32 * (k' + 1)) = 2 * 2 ^ (32 * (k' + 1) - 1) := by
          conv => lhs; rw [show 32 * (k' + 1) = (32 * (k' + 1) - 1) + 1 by omega]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hpowB : 2 ^ (32 * (k' + 2) - 1) = 2 ^ (32 * (k' + 1)) * 2 ^ 31 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        exact p1_shr_combine_alg (evalWords32 (stackSlice st 57 (k' + 1) (by omega)))
          w.toNat (carryIn.toNat % 2) (2 ^ (32 * (k' + 1))) (2 ^ (32 * (k' + 1) - 1))
          (2 ^ (32 * (k' + 2) - 1)) hpowA hpowB
      · simp only [checkLeakValidPure_append, hlkA.1, hlkB.1, hBrP, hL2p]; rfl
      · simp only [fetchPcsOfLeak_append, hlkA.2.1, hlkB.2.1, hL2pcs, fetchPcsOfLeak, repeatPcs,
          p1ShrIterPcs, List.append_assoc]

/-! ## 3. Complete Phase-1 Prologue (`0x0..0x6` & `0x728..0x78a`, 209 Steps) -/

/-- Exact `XyzzExec` specification for `_start` + `main` Phase-1 prologue (`0x0 -> 0x78a`,
209 steps): pops 8-word secret scalar `k` (`1 ≤ k < n256`) from `FIFO0`, samples `startClk` at
step index `4` (`clks.getD 4 0#30`) into `FIFO3`, computes `B = combBits 256 (oddAdjustN256 k)`
into `st[57..64]`, sets `sp = 0x0efc` and `st[56] = 31`, leaving `FIFO0/1/2 = []`. -/
theorem phase1_prologue_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {kWords : List (BitVec 32)} {clks : List (BitVec 30)}
    (hkLen : kWords.length = 8)
    (hk1 : 1 ≤ evalWords32 kWords) (hkLt : evalWords32 kWords < n256)
    (hcl : clks.length = 209)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none) (hPc : c₀.pc = 0#32)
    (hLoad : XyzzKgImemLoaded sh₀.imems)
    (hF0 : (sh₀.fifos.get 0).entries = kWords)
    (hF1 : (sh₀.fifos.get 1).entries = [])
    (hF2 : (sh₀.fifos.get 2).entries = [])
    (hF3 : (sh₀.fifos.get 3).entries = []) :
    ∃ c₁ sh₁ regs₁ st₁ ops,
      XyzzExec c₀ sh₀ clks c₁ sh₁ ops p1ProloguePcs ∧
      XyzzRel c₁ sh₁ regs₁ st₁ 0x78a ∧
      regs₁.get .x2 = 0x0efc#32 ∧
      st₁ ⟨56, by decide⟩ = BitVec.ofNat 32 31 ∧
      evalStack8 st₁ 57 (by decide) = combBits 256 (oddAdjustN256 (evalWords32 kWords)) ∧
      (sh₁.fifos.get 0).entries = [] ∧
      (sh₁.fifos.get 1).entries = [] ∧
      (sh₁.fifos.get 2).entries = [] ∧
      (sh₁.fifos.get 3).entries = [0#2 ++ clks.getD 4 0#30] := by
  have hc1 := p1p_checks_1
  have hc2 := p1p_checks_2
  have hp1 := p1p_pcs_pure_1
  have hp2 := p1p_pcs_pure_2
  cases kWords with
  | nil => simp at hkLen
  | cons k0 kRest =>
    let regs₀ : RegFile 32 :=
      ((c₀.regs.toRegFile).set .x26 c₀.gpioMask).set .x27 c₀.eventMask
    let st₀ : Fin 65 → BitVec 32 := fun i =>
      (readBioWords 0 sh₀ 0x0efc#32 65)[i.val]'(by rw [readBioWords_length]; exact i.isLt)
    have hrel₀ : XyzzRel c₀ sh₀ regs₀ st₀ 0 := by
      refine ⟨hLoad, hNotTrapped, hNoPending, hPc, by decide, by decide, fun r hr => ?_, ?_, ?_, ?_⟩
      · have hne26 : r ≠ .x26 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        have hne27 : r ≠ .x27 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        dsimp only [regs₀]
        rw [RegFile.get_set_of_ne _ (Ne.symm hne27), RegFile.get_set_of_ne _ (Ne.symm hne26),
          BioRegs.toRegFile_get_lt16 _ hr]
      · dsimp only [regs₀]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      · dsimp only [regs₀]; rw [RegFile.get_set_same _ (by decide)]
      · apply List.ext_getElem (by rw [readBioWords_length, List.length_ofFn])
        intro i hi _; rw [readBioWords_length] at hi; simp only [List.getElem_ofFn, st₀]
    -- `0x0..0x72c`: `lui x2, 1; c.j 0x728; addi x2, x2, -260` (3 pure steps)
    have h1l : (1 : Int64).toBitVec.setWidth 32 <<< 12 = 0x1000#32 := by
      have h : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
      rw [h]; decide
    have hm260 : (-260 : Int64).toBitVec.setWidth 32 = -260#32 := by decide
    have hsp0 : (0x1000#32 : BitVec 32) + (-260#32) = 0x0efc#32 := by decide
    have hrun0 : ∃ r0 L0, execPureBlock regs₀ st₀ 0 [(4, ⟨.LUI .x2 (.int64 1)⟩)] = some (r0, st₀,
      L0) ∧
        r0.get .x2 = 0x1000#32 := by
      simp only [execPureBlock, execPureOp, h1l]
      exact ⟨_, _, rfl, by simp [RegFile.get_set_same]⟩
    obtain ⟨r0, L0, hex0, h0_sp⟩ := hrun0
    have hct0 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.1 hex0) rfl rfl rfl
    have hfd4 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.1).1
    have hctJ0 : CtReach ⟨⟨r0, mkXyzzKgMem st₀, {}⟩, Int64.ofNat 4⟩
        ⟨⟨r0, mkXyzzKgMem st₀, {}⟩, Int64.ofNat 0x728⟩ [.fetch 4#32 2, .jump] :=
      ctReach_cast (ct_step_jal (d := ⟨r0, mkXyzzKgMem st₀, {}⟩) (tgt := 0x728)
        (by decide) (by decide) (by decide) hfd4 (by decide))
        rfl (by simp [RegFile.set_x0]) rfl
    have hrun28 : ∃ r1 L1, execPureBlock r0 st₀ 0x728 [(4, ⟨.ADDI .x2 .x2 (.int64 (-260))⟩)] =
        some (r1, st₀, L1) ∧ r1.get .x2 = 0x0efc#32 := by
      simp only [execPureBlock, execPureOp, h0_sp, hm260, hsp0]
      exact ⟨_, _, rfl, by simp [RegFile.get_set_same]⟩
    obtain ⟨r1, L1, hex1, h1_sp⟩ := hrun28
    have hct1 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.2.2.1 hex1) rfl rfl rfl
    have hL01p : checkLeakValidPure ((L0 ++ [.fetch 4#32 2, .jump]) ++ L1) = true := by
      have h0p := (execPureBlock_leak_spec (by decide) (by simpa [blockPcs] using hp1.1) hex0).1
      have h1p := (execPureBlock_leak_spec (by decide) (by simpa [blockPcs] using hp1.2.2.1) hex1).1
      have hjp : checkLeakValidPure [.fetch 4#32 2, .jump] = true :=
        checkLeakValidPure_of_fetch_mem hp1.2.1 (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> first | decide | trivial)
      simp only [checkLeakValidPure_append, h0p, hjp, h1p]; rfl
    have hL01pcs : fetchPcsOfLeak ((L0 ++ [.fetch 4#32 2, .jump]) ++ L1) =
        [0x0#32, 0x4#32, 0x728#32] := by
      have h0l := (execPureBlock_leak_spec (by decide) (by simpa [blockPcs] using hp1.1) hex0).2.1
      have h1l :=
        (execPureBlock_leak_spec (by decide) (by simpa [blockPcs] using hp1.2.2.1) hex1).2.1
      simp only [fetchPcsOfLeak_append, h0l, h1l, fetchPcsOfLeak, blockPcs, List.map_cons,
        List.map_nil, List.append_assoc]; rfl
    obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzzExec_of_ctReach hrel₀
      ((hct0.trans hctJ0).trans hct1) hL01p (by decide) (by decide)
    -- `0x72c`: `c.mv x13, x16` (pop `k0` from FIFO0)
    obtain ⟨hv72c, d72c, hdec72c, hsz72c, hop72c, hwf72c⟩ := bioIoOp_of_check p1p_io_checks.1
    let shB := { shA with fifos := shA.fifos.set 0 (shA.fifos.get 0).pop.2 }
    let cB := { writeScratchReg cA .x13 k0 with pc := 0x72e#32 }
    have hPopB : ∀ clk, XyzzExec cA shA [clk] cB shB [.fifoPop 0 k0] [0x72c#32] := fun clk => by
      have h := xyzz_step_add_fifoPop (fid := 0) (rd := .x13) (rs1 := .x0) (v := k0) (rest := kRest)
        clk hrelA hv72c hdec72c hwf72c hop72c (by decide) (by decide) (by decide)
        (by rw [hfifA, hF0]) (by rw [hsz72c]; decide)
      rw [hsz72c, RegFile.get_x0, BitVec.zero_add] at h; exact h.1
    have hrelB : XyzzRel cB shB (r1.set .x13 k0) st₀ 0x72e := by
      have h := xyzz_step_add_fifoPop (fid := 0) (rd := .x13) (rs1 := .x0) (v := k0) (rest := kRest)
        0#30 hrelA hv72c hdec72c hwf72c hop72c (by decide) (by decide) (by decide)
        (by rw [hfifA, hF0]) (by rw [hsz72c]; decide)
      rw [hsz72c, RegFile.get_x0, BitVec.zero_add] at h; exact h.2
    -- `0x72e`: `c.mv x19, x31` (read `startClk` -> push to FIFO3)
    obtain ⟨hv72e, d72e, hdec72e, hsz72e, hop72e, hwf72e⟩ := bioIoOp_of_check p1p_io_checks.2.1
    have hF3B : (shB.fifos.get 3).entries = [] := by
      dsimp only [shB]; rw [Vec4.get_set_of_ne _ (by decide), hfifA, hF3]
    have hF3W : (shB.fifos.get 3).writable = true := by
      unfold BioFifo.writable; rw [hF3B]; decide
    have hclk4 := xyzz_step_clkPushFifo3 (clks.getD 4 0#30) hrelB hv72e hdec72e hwf72e hop72e hF3W
      (by rw [hsz72e]; decide)
    rw [hsz72e] at hclk4
    -- `0x730..0x74a`: odd-adjust setup
    let isEven : Bool := decide (k0.toNat % 2 = 0)
    have hmask : ((k0 &&& 1#32) + (-1 : Int64).toBitVec.setWidth 32) =
        if isEven then BitVec.allOnes 32 else 0#32 := by
      have hbit : k0 &&& 1#32 = if isEven then 0#32 else 1#32 := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (k0 &&& 1#32).toNat = k0.toNat &&& 1 := by simp [BitVec.toNat_and]
        rw [h1, Nat.and_one_is_mod]
        by_cases he : k0.toNat % 2 = 0 <;> simp [isEven, he]
        omega
      rw [hbit]
      cases isEven <;> decide
    have h12val : ((1 : Int64).toBitVec.setWidth 32 <<< 12) +
        (-0x524 : Int64).toBitVec.setWidth 32 = 0x0adc#32 + BitVec.ofNat 32 (4 * 0) := by
      have hb : (-0x524 : Int64).toBitVec.setWidth 32 = -0x524#32 := by decide
      rw [h1l, hb]; decide
    have he4 : (0xe4 : Int64).toBitVec.setWidth 32 = 0xe4#32 := by decide
    have ha57 : (0x0efc#32 : BitVec 32) + 0xe4#32 = sgSlotAddr 57 := by decide
    have h0i : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h1i : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    have h8i : (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 := by decide
    have hrunS1 : ∃ rS1 LS1, execPureBlock (r1.set .x13 k0) st₀ 0x730 p1OddSetupA =
        some (rS1, st₀, LS1) ∧
        rS1.get .x9 = (if isEven then BitVec.allOnes 32 else 0#32) ∧
        rS1.get .x12 = 0x0adc#32 + BitVec.ofNat 32 (4 * 0) ∧
        (∀ r : Reg, r ≠ .x14 → r ≠ .x9 → r ≠ .x12 → rS1.get r = (r1.set .x13 k0).get r) := by
      simp only [p1OddSetupA, execPureBlock, execPureOp, RegFile.get_set_same, h1i, hmask,
        ne_eq, reduceCtorEq, not_false_eq_true]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r h14 h9 h12n => ?_⟩
      rw [RegFile.get_set_of_ne _ (Ne.symm h12n), RegFile.get_set_of_ne _ (Ne.symm h12n),
        RegFile.get_set_of_ne _ (Ne.symm h9), RegFile.get_set_of_ne _ (Ne.symm h14)]
    obtain ⟨rS1, LS1, hexS1, hS1_9, hS1_12, hpS1⟩ := hrunS1
    have hS1_sp : rS1.get .x2 = 0x0efc#32 := by
      rw [hpS1 .x2 (by decide) (by decide) (by decide), RegFile.get_set_of_ne _ (by decide), h1_sp]
    have hrunS2 : ∃ rS2 LS2, execPureBlock rS1 st₀ 0x740 p1OddSetupB = some (rS2, st₀, LS2) ∧
        rS2.get .x10 = sgSlotAddr 57 ∧ rS2.get .x5 = 0#32 ∧ rS2.get .x11 = BitVec.ofNat 32 8 ∧
        (∀ r : Reg, r ≠ .x10 → r ≠ .x5 → r ≠ .x11 → rS2.get r = rS1.get r) := by
      simp only [p1OddSetupB, execPureBlock, execPureOp, RegFile.get_x0,
        BitVec.zero_add, hS1_sp, he4, ha57, h0i, h8i]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r h10n h5n h11n => ?_⟩
      rw [RegFile.get_set_of_ne _ (Ne.symm h11n), RegFile.get_set_of_ne _ (Ne.symm h5n),
        RegFile.get_set_of_ne _ (Ne.symm h10n)]
    obtain ⟨rS2, LS2, hexS2, hS2_10, hS2_5, hS2_11, hpS2⟩ := hrunS2
    have hctS1 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.2.2.2.1 hexS1)
      rfl (by rw [show 0x730 + instrsBytes p1OddSetupA = 0x740 by decide]) rfl
    have hctS2 := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc1.2.2.2.2.1 hexS2)
      rfl (by rw [show 0x740 + instrsBytes p1OddSetupB = 0x746 by decide]) rfl
    have hfd46 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc1.2.2.2.2.2).1
    have hctJ46 : CtReach ⟨⟨rS2, mkXyzzKgMem st₀, {}⟩, Int64.ofNat 0x746⟩
        ⟨⟨rS2, mkXyzzKgMem st₀, {}⟩, Int64.ofNat 0x74a⟩ [.fetch 0x746#32 2, .jump] :=
      ctReach_cast (ct_step_jal (d := ⟨rS2, mkXyzzKgMem st₀, {}⟩) (tgt := 0x74a)
        (by decide) (by decide) (by decide) hfd46 (by decide))
        rfl (by simp [RegFile.set_x0]) rfl
    have hlkS1 := execPureBlock_leak_spec (by decide) hp1.2.2.2.1 hexS1
    have hlkS2 := execPureBlock_leak_spec (by decide) hp1.2.2.2.2.1 hexS2
    have hJ46p : checkLeakValidPure [.fetch 0x746#32 2, .jump] = true :=
      checkLeakValidPure_of_fetch_mem hp1.2.2.2.2.2 (by
        intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    have hLS_p : checkLeakValidPure ((LS1 ++ LS2) ++ [.fetch 0x746#32 2, .jump]) = true := by
      simp only [checkLeakValidPure_append, hlkS1.1, hlkS2.1, hJ46p]; rfl
    have hLS_pcs : fetchPcsOfLeak ((LS1 ++ LS2) ++ [.fetch 0x746#32 2, .jump]) =
        (blockPcs 0x730 p1OddSetupA).map (BitVec.ofNat 32) ++
        (blockPcs 0x740 p1OddSetupB).map (BitVec.ofNat 32) ++ [0x746#32] := by
      simp only [fetchPcsOfLeak_append, hlkS1.2.1, hlkS2.2.1, fetchPcsOfLeak, List.append_assoc]
    obtain ⟨cS, shS, hExS, hrelS, hfifS⟩ :=
      xyzzExec_of_ctReach hclk4.2 ((hctS1.trans hctS2).trans hctJ46) hLS_p (by decide) (by decide)
    have hf0S : (shS.fifos.get 0).entries = kRest := by
      rw [hfifS]; dsimp only [shB]
      rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_same]
      simp [BioFifo.pop, hfifA, hF0]
    obtain ⟨cO, shO, rOdd, stOdd, opsO, hExO, hrelO, hOdd10, hOddSp, hOddBor, _, hOddMath,
      hf0O, hfoO⟩ :=
      p1_odd_loop_exec 8 (c₀ := cS) (sh₀ := shS) (regs := rS2) (st := st₀) (idx := 0)
        (borW := 0#32) (isEven := isEven) (kRem := k0 :: kRest) (by decide) (by decide) hkLen
        (by decide) hrelS
        (by rw [hpS2 .x12 (by decide) (by decide) (by decide), hS1_12])
        hS2_10
        (by rw [hpS2 .x13 (by decide) (by decide) (by decide),
          hpS1 .x13 (by decide) (by decide) (by decide), RegFile.get_set_same _ (by decide)]; rfl)
        hS2_5 (by rw [hpS2 .x9 (by decide) (by decide) (by decide), hS1_9]) hS2_11 hf0S
    -- `0x76c..0x78a`: right-shift + set `j = 31`
    have hm4 : (-4 : Int64).toBitVec.setWidth 32 = -4#32 := by decide
    have ha64 : sgSlotAddr 65 + (-4#32) = sgSlotAddr 64 := by decide
    have hrunShPre : ∃ rP LP, execPureBlock rOdd stOdd 0x76c p1ShrPreSpecs = some (rP, stOdd, LP) ∧
        rP.get .x10 = sgSlotAddr 64 ∧ rP.get .x14 = 1#32 ∧ rP.get .x11 = BitVec.ofNat 32 8 ∧
        rP.get .x2 = 0x0efc#32 := by
      have hspOdd : rOdd.get .x2 = 0x0efc#32 := by
        rw [hOddSp, hpS2 .x2 (by decide) (by decide) (by decide), hS1_sp]
      simp only [p1ShrPreSpecs, execPureBlock, execPureOp, RegFile.get_x0,
        BitVec.zero_add, hOdd10, hm4, ha64, h1i, h8i]
      exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_of_ne, RegFile.get_set_same], by simp [RegFile.get_set_same],
        by simp [RegFile.get_set_of_ne, hspOdd]⟩
    obtain ⟨rP, LP, hexP, hP10, hP14, hP11, hPsp⟩ := hrunShPre
    have hctP := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.2.2.2.1 hexP)
      rfl (by rw [show 0x76c + instrsBytes p1ShrPreSpecs = 0x772 by decide]) rfl
    have hlkP := execPureBlock_leak_spec (by decide) hp2.2.2.2.1 hexP
    obtain ⟨rSh, stSh, LSh, hShSp, _, hShMath, hLShp, hLShpcs, hctSh⟩ :=
      p1_shr_loop_ct 8 (regs := rP) (st := stOdd) (carryIn := 1#32) (by decide) (by decide)
        hP10 hP14 hP11
    have h31i : (31 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 31 := by decide
    have he0i : (0xe0 : Int64).toBitVec.setWidth 32 = 0xe0#32 := by decide
    have ha56 : (0x0efc#32 : BitVec 32) + 0xe0#32 = sgSlotAddr 56 := by decide
    have hb56 := sgSlotAddr_bounds (i := 56) (by decide)
    let st₁ := stackSet stSh ⟨56, by decide⟩ (BitVec.ofNat 32 31)
    have hupd56 : ∀ h, stackSet stSh ⟨((sgSlotAddr 56).toNat - 0x0efc) / 4,
      h⟩ (BitVec.ofNat 32 31) =
        st₁ := fun h => by dsimp only [st₁]; rw [sgSlotAddr_fin (by decide) h]
    have hShSp' : rSh.get .x2 = 0x0efc#32 := hShSp.trans hPsp
    have hrunJ : ∃ regs₁ LJ, execPureBlock rSh stSh 0x786 p1SetJSpecs = some (regs₁, st₁, LJ) ∧
        regs₁.get .x2 = 0x0efc#32 := by
      simp only [p1SetJSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
        RegFile.get_set_of_ne,
        RegFile.get_x0, BitVec.zero_add, h31i, hShSp', he0i, ha56, hb56.1, hb56.2.1, hb56.2.2,
        and_self, ↓reduceDIte, hupd56, ne_eq, reduceCtorEq, not_false_eq_true]
      exact ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, hShSp']⟩
    obtain ⟨regs₁, LJ, hexJ, hJsp⟩ := hrunJ
    have hctJ := ctReach_cast
      (ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide) hc2.2.2.2.2.2.2.2 hexJ)
      rfl (by rw [show 0x786 + instrsBytes p1SetJSpecs = 0x78a by decide]) rfl
    have hlkJ := execPureBlock_leak_spec (by decide) hp2.2.2.2.2.2.2.2 hexJ
    have hLPost_p : checkLeakValidPure ((LP ++ LSh) ++ LJ) = true := by
      simp only [checkLeakValidPure_append, hlkP.1, hLShp, hlkJ.1]; rfl
    have hLPost_pcs : fetchPcsOfLeak ((LP ++ LSh) ++ LJ) =
        (blockPcs 0x76c p1ShrPreSpecs).map (BitVec.ofNat 32) ++
        repeatPcs 8 p1ShrIterPcs ++
        (blockPcs 0x786 p1SetJSpecs).map (BitVec.ofNat 32) := by
      simp only [fetchPcsOfLeak_append, hlkP.2.1, hLShpcs, hlkJ.2.1, List.append_assoc]
    obtain ⟨c₁, sh₁, hExPost, hrel₁, hfif₁⟩ :=
      xyzzExec_of_ctReach hrelO ((hctP.trans hctSh).trans hctJ) hLPost_p (by decide) (by decide)
    -- Verify `evalStack8 st₁ 57 = combBits 256 (oddAdjustN256 (evalWords32 (k0 :: kRest)))`
    have hOddVal : evalWords32 (stackSlice stOdd 57 8 (by decide)) =
        oddAdjustN256 (evalWords32 (k0 :: kRest)) := by
      unfold oddAdjustN256
      have hpar : evalWords32 (k0 :: kRest) % 2 = k0.toNat % 2 := by
        rw [evalWords32_cons]; omega
      cases hEv : isEven
      · simp only [hEv, Bool.false_eq_true, ↓reduceIte] at hOddMath
        have hodd : evalWords32 (k0 :: kRest) % 2 = 1 := by
          simp only [isEven, decide_eq_false_iff_not] at hEv; omega
        simp only [hodd, ↓reduceIte]; exact hOddMath
      · simp only [hEv, ↓reduceIte] at hOddMath
        have heven : evalWords32 (k0 :: kRest) % 2 = 0 := by
          simp only [isEven, decide_eq_true_eq] at hEv; omega
        have hnotOdd : ¬ (evalWords32 (k0 :: kRest) % 2 = 1) := by omega
        simp only [hnotOdd, ↓reduceIte]
        rw [List.drop_zero, rodataConstNWords_val, show (0#32 : BitVec 32).toNat = 0 by decide,
          Int.natCast_zero, Int.sub_zero] at hOddMath
        have hss0 : stackSlice stOdd (57 + 0) 8 (by decide) = stackSlice stOdd 57 8 (by decide) :=
          stackSlice_congr_base (by decide) (by decide) rfl
        rw [hss0] at hOddMath
        have hlt256 : (evalWords32 (stackSlice stOdd 57 8 (by decide)) : Int) < (2 ^ 256 : Int) :=
          by
          have h := evalWords32_lt_pow (stackSlice stOdd 57 8 (by decide))
          rw [stackSlice_length] at h; exact_mod_cast h
        have hkLtI : (evalWords32 (k0 :: kRest) : Int) < (n256 : Int) := by exact_mod_cast hkLt
        have hnLtI : (n256 : Int) < (2 ^ 256 : Int) := by exact_mod_cast n256_lt_pow256
        have hbor0 : (rOdd.get .x5).toNat = 0 := by omega
        rw [hbor0] at hOddMath
        omega
    have hBval : evalStack8 st₁ 57 (by decide) =
        combBits 256 (oddAdjustN256 (evalWords32 (k0 :: kRest))) := by
      have hss : stackSlice st₁ 57 8 (by decide) = stackSlice stSh 57 8 (by decide) :=
        stackSlice_congr_eq (by decide) (fun i _ =>
          stackSet_ne stSh
            (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega) _)
      unfold evalStack8 combBits
      rw [hss, hShMath, hOddVal]
      simp
    -- Stitch the 6 segments over `clks` (lengths 3 + 1 + 1 + 8 + 119 + 77 = 209)
    have hE1 := hExA (clks.take 3) (by rw [List.length_take, hL01pcs]; simp; omega)
    rw [hL01pcs] at hE1
    have hE2 := hPopB (clks.getD 3 0#30)
    have hE3 := hclk4.1
    have hE4 := hExS ((clks.drop 5).take 8) (by
      rw [List.length_take, List.length_drop, hLS_pcs]
      simp only [List.length_append, List.length_map, blockPcs_length, List.length_cons,
        List.length_nil, p1OddSetupA, p1OddSetupB]
      omega)
    rw [hLS_pcs] at hE4
    have hE5 := hExO ((clks.drop 13).take 119) (by rw [List.length_take, List.length_drop]; omega)
    have hE6 := hExPost (clks.drop 132) (by
      rw [List.length_drop, hLPost_pcs]
      have hlp : ((blockPcs 0x76c p1ShrPreSpecs).map (BitVec.ofNat 32) ++
          repeatPcs 8 p1ShrIterPcs ++ (blockPcs 0x786 p1SetJSpecs).map (BitVec.ofNat 32)).length =
          77 := by
        have h1 : p1ShrIterPcs.length = 9 := by decide
        simp only [List.length_append, List.length_map, blockPcs_length, repeatPcs_length, h1,
          List.length_cons, List.length_nil, p1ShrPreSpecs, p1SetJSpecs]
      rw [hlp]; omega)
    rw [hLPost_pcs] at hE6
    have hAll := ((((hE1.trans hE2).trans hE3).trans hE4).trans hE5).trans hE6
    have hClksEq : ((((clks.take 3 ++ [clks.getD 3 0#30]) ++ [clks.getD 4 0#30]) ++
        (clks.drop 5).take 8) ++ (clks.drop 13).take 119) ++ clks.drop 132 = clks := by
      have h1 : clks.take 3 ++ [clks.getD 3 0#30] = clks.take 4 := by
        rw [List.take_succ_eq_append_getElem (by omega : 3 < clks.length)]
        simp [List.getD_eq_getElem?_getD, show 3 < clks.length by omega]
      have h2 : clks.take 4 ++ [clks.getD 4 0#30] = clks.take 5 := by
        rw [List.take_succ_eq_append_getElem (by omega : 4 < clks.length)]
        simp [List.getD_eq_getElem?_getD, show 4 < clks.length by omega]
      have h3 : clks.take 5 ++ (clks.drop 5).take 8 = clks.take 13 := by
        rw [← List.take_add]
      have h4 : clks.take 13 ++ (clks.drop 13).take 119 = clks.take 132 := by
        rw [← List.take_add]
      rw [h1, h2, h3, h4, List.take_append_drop]
    have hPcsEq : ((((([0x0#32, 0x4#32, 0x728#32] ++ [0x72c#32]) ++ [0x72e#32]) ++
        ((blockPcs 0x730 p1OddSetupA).map (BitVec.ofNat 32) ++
          (blockPcs 0x740 p1OddSetupB).map (BitVec.ofNat 32) ++ [0x746#32])) ++
        (p1OddBodyPcs ++ repeatPcs (8 - 1) ([0x748#32] ++ p1OddBodyPcs))) ++
        ((blockPcs 0x76c p1ShrPreSpecs).map (BitVec.ofNat 32) ++
          repeatPcs 8 p1ShrIterPcs ++ (blockPcs 0x786 p1SetJSpecs).map (BitVec.ofNat 32))) =
        p1ProloguePcs := by
      simp [p1ProloguePcs, List.append_assoc]
    rw [hClksEq, hPcsEq] at hAll
    refine ⟨c₁, sh₁, regs₁, st₁, _, hAll, hrel₁, hJsp, stackSet_same stSh _ _, hBval,
      by rw [hfif₁, hf0O],
      by rw [hfif₁, hfoO 1 (by decide), hfifS]; dsimp only [shB]
         rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hfifA, hF1],
      by rw [hfif₁, hfoO 2 (by decide), hfifS]; dsimp only [shB]
         rw [Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide), hfifA, hF2],
      ?_⟩
    rw [hfif₁, hfoO 3 (by decide), hfifS]
    dsimp only
    rw [Vec4.get_set_same]
    simp [BioFifo.push, hF3W, hF3B]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
