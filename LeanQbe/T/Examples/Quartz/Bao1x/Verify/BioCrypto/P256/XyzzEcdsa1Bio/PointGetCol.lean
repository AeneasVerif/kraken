/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMulMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.RodataCert
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Signed `2×4` Comb Column Lookup `get_col` (`P256.XyzzEcdsa1Bio.PointGetCol`)

Exact `XyzzRun` contract (`52` steps) and signed-comb scalar bridge for `get_col` (`0x0008..0x0052`)
in `p256_1core_xyzz_ecdsa`:
1. Extracts the 4 tooth bits at column `j < 32` (`isHi ∈ {false, true}`) from `B[0..7]` at
   `244..275(sp)` (`sp = 0x0eec`).
2. Returns `a4 = &tbl_2x4_{lo,hi}[idx]` (exact `.rodata` pointer in `[0x0adc, 0x0edc)`),
   `a5 = neg ∈ {0, 1}`, and `a3 = skip_yz = (!isHi && j == 0)`.
3. Proves the exact algebraic identity connecting `(isHi, idx, neg)` to `combSliceHi` /
   `combSliceLo` and `roTbl2x4_cert` (`affZMul` on NIST P-256).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Bit-Extraction & Signed `2×4` Comb Column Scalar Bridge -/

/-- Extract bit `(32 * w + j)` of an 8-word little-endian array directly from word `w`. -/
theorem natBit_xyzzWordsVal {ws : List (BitVec 32)} {w j : Nat}
    (hw : w < ws.length) (hj : j < 32) :
    natBit (xyzzWordsVal ws) (32 * w + j) = ((ws[w]'hw).toNat / 2 ^ j) % 2 := by
  induction ws generalizing w with
  | nil => cases hw
  | cons x rest ih =>
    cases w with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, xyzzWordsVal, natBit]
      have hdiv : (x.toNat + 2 ^ 32 * xyzzWordsVal rest) / 2 ^ j =
          x.toNat / 2 ^ j + 2 ^ (32 - j) * xyzzWordsVal rest := by
        have hp : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hp, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      rw [hdiv, show 2 ^ (32 - j) = 2 * 2 ^ (31 - j) by
        rw [← Nat.pow_succ']; congr 1; omega, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    | succ k =>
      simp only [List.getElem_cons_succ, xyzzWordsVal, natBit]
      have hpow : 2 ^ (32 * (k + 1) + j) = 2 ^ 32 * 2 ^ (32 * k + j) := by
        rw [show 32 * (k + 1) + j = 32 + (32 * k + j) by omega, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 32),
        Nat.div_eq_of_lt x.isLt, Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hw)

/-- Exact 4-bit column value `d3*8 + d2*4 + d1*2 + d0` extracted by `get_col`. -/
noncomputable def getColRaw (bVal : Nat) (isHi : Bool) (j : Nat) : Nat :=
  let base := if isHi then 32 else 0
  8 * natBit bVal (base + j + 192) + 4 * natBit bVal (base + j + 128) +
  2 * natBit bVal (base + j + 64) + natBit bVal (base + j)

noncomputable def getColNeg (bVal : Nat) (isHi : Bool) (j : Nat) : Bool :=
  getColRaw bVal isHi j < 8

noncomputable def getColIdx (bVal : Nat) (isHi : Bool) (j : Nat) : Nat :=
  let c := getColRaw bVal isHi j
  if c < 8 then 7 - c else c - 8

theorem getColRaw_lt (bVal : Nat) (isHi : Bool) (j : Nat) : getColRaw bVal isHi j < 16 := by
  unfold getColRaw natBit; dsimp only; omega

theorem getColIdx_lt (bVal : Nat) (isHi : Bool) (j : Nat) : getColIdx bVal isHi j < 8 := by
  have h := getColRaw_lt bVal isHi j; unfold getColIdx; dsimp only; split <;> omega

/-- Exact signed-scalar identity: `(±1) * comb2x4EntrySignedScalar isHi idx = combSlice{Hi,Lo}`. -/
theorem getCol_signed_scalar (bVal : Nat) (isHi : Bool) (j : Nat) :
    let neg := getColNeg bVal isHi j
    let idx := getColIdx bVal isHi j
    (if neg then -comb2x4EntrySignedScalar isHi idx else comb2x4EntrySignedScalar isHi idx) =
      if isHi then combSliceHi bVal 0 32 j else combSliceLo bVal 0 32 j := by
  dsimp only [getColNeg, getColIdx, getColRaw, comb2x4EntrySignedScalar, combSliceHi, combSliceLo,
    combTooth4, signedBit]
  cases isHi
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Int.pow_zero, Int.mul_one]
    have h0 : natBit bVal j = 0 ∨ natBit bVal j = 1 := by unfold natBit; omega
    have h1 : natBit bVal (j + 64) = 0 ∨ natBit bVal (j + 64) = 1 := by unfold natBit; omega
    have h2 : natBit bVal (j + 128) = 0 ∨ natBit bVal (j + 128) = 1 := by unfold natBit; omega
    have h3 : natBit bVal (j + 192) = 0 ∨ natBit bVal (j + 192) = 1 := by unfold natBit; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [h0, h1, h2, h3] <;> omega
  · simp only [↓reduceIte, Nat.zero_add]
    have h0 : natBit bVal (32 + j) = 0 ∨ natBit bVal (32 + j) = 1 := by unfold natBit; omega
    have h1 : natBit bVal (32 + j + 64) = 0 ∨ natBit bVal (32 + j + 64) = 1 := by
      unfold natBit; omega
    have h2 : natBit bVal (32 + j + 128) = 0 ∨ natBit bVal (32 + j + 128) = 1 := by
      unfold natBit; omega
    have h3 : natBit bVal (32 + j + 192) = 0 ∨ natBit bVal (32 + j + 192) = 1 := by
      unfold natBit; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      (simp only [h0, h1, h2, h3]; decide)

/-! ## 2. `get_col` (`0x0008..0x0052`, `52` steps) Exact `XyzzRun` Contract -/

noncomputable def getColInitSteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x11 .x2 0xe0#32), (2, .addi .x13 .x0 0#32), (4, .slli .x14 .x10 2)
  , (2, .addi .x12 .x2 0x10c#32), (2, .add .x12 .x12 .x14), (2, .addi .x8 .x0 4#32) ]

noncomputable def getColBodySteps : List (Nat × XyzzFastOp) :=
  [ (2, .lw .x15 .x12 0#32), (4, .srl .x15 .x15 .x11), (2, .andi .x15 .x15 1#32)
  , (2, .slli .x13 .x13 1), (2, .or_ .x13 .x13 .x15)
  , (2, .addi .x12 .x12 0xfffffff8#32), (2, .addi .x8 .x8 0xffffffff#32) ]

noncomputable def getColTailSteps : List (Nat × XyzzFastOp) :=
  [ (4, .srli .x15 .x13 3), (4, .xori .x15 .x15 1#32), (4, .sub .x8 .x0 .x15)
  , (2, .xor_ .x13 .x13 .x8), (2, .andi .x13 .x13 7#32), (2, .slli .x13 .x13 6)
  , (4, .slli .x14 .x10 9), (4, .lui .x12 1#32), (4, .addi .x12 .x12 0xfffffadc#32)
  , (2, .add .x14 .x14 .x12), (2, .add .x14 .x14 .x13)
  , (4, .or_ .x13 .x10 .x11), (4, .sltiu .x13 .x13 1#32) ]

private theorem getColInit_chk : checkXyzzBlock 0x0008 getColInitSteps = true := by decide +kernel
private theorem getColBody_chk : checkXyzzBlock 0x0016 getColBodySteps = true := by decide +kernel
private theorem getCol_bne_chk :
    checkXyzzStep 0x0026 2 (.bne .x8 .x0 0xfffffff0#32) = true := by decide +kernel
private theorem getColTail_chk : checkXyzzBlock 0x0028 getColTailSteps = true := by decide +kernel
private theorem getCol_ret_chk :
    checkXyzzStep 0x0052 2 (.jalr .x0 .x1 0#32) = true := by decide +kernel

noncomputable def getColPcs : List (BitVec 32) :=
  blockPcs 0x0008 getColInitSteps ++
  (List.range 4).flatMap (fun _ => blockPcs 0x0016 getColBodySteps ++ [0x0026#32]) ++
  blockPcs 0x0028 getColTailSteps ++ [0x0052#32]

noncomputable def getColIterObs (isHi : Bool) (i : Nat) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let addr : BitVec 32 := BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * i)
  [ { pc := 0x0016#32
      memClass := classifyXyzzMemAccess (some (false, addr, 4))
      status := some .stepped }
  , ns 0x0018#32, ns 0x001c#32, ns 0x001e#32, ns 0x0020#32, ns 0x0022#32, ns 0x0024#32
  , ns 0x0026#32 ]

noncomputable def getColObs (isHi : Bool) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  [ { pc := 0x0008#32
      memClass := classifyXyzzMemAccess (some (false, 0x0fcc#32, 4))
      status := some .stepped }
  , ns 0x000a#32, ns 0x000c#32, ns 0x0010#32, ns 0x0012#32, ns 0x0014#32 ] ++
  (List.range 4).flatMap (getColIterObs isHi) ++
  (blockPcs 0x0028 getColTailSteps).map ns ++ [ns 0x0052#32]

private theorem bv32_bit_extract (w : BitVec 32) {j : Nat} (hj : j < 32) :
    (w >>> ((BitVec.ofNat 32 j).toNat % 32)) &&& 1#32 =
      BitVec.ofNat 32 ((w.toNat / 2 ^ j) % 2) := by
  have hjMod : (BitVec.ofNat 32 j).toNat % 32 = j := by
    simp only [BitVec.toNat_ofNat]; omega
  rw [hjMod]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.and_one_is_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 < 2 ^ 32))]

private theorem bv32_shift_or_bit {acc bit : Nat} (hacc : acc < 8) (hbit : bit < 2) :
    (BitVec.ofNat 32 acc <<< 1) ||| BitVec.ofNat 32 bit = BitVec.ofNat 32 (2 * acc + bit) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : bit < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : 2 * acc + bit < 2 ^ 32)]
  have hsh : (acc <<< 1) % 2 ^ 32 = 2 * acc := by
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [hsh]
  rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl
  · simp
  · rw [Nat.or_comm]
    have hdisj : ∀ n : Nat, 1 ||| (2 * n) = 2 * n + 1 := by
      intro n; apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ m =>
        rw [Nat.testBit_or]
        have h1m : Nat.testBit 1 (m + 1) = false := by simp [Nat.testBit_succ]
        rw [h1m, Bool.false_or]
        simp [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
    exact hdisj acc

private theorem getCol_tail_calc (c : Nat) (hc : c < 16) (isHi : Bool) (j : Nat) (hj : j < 32) :
    let a13 := BitVec.ofNat 32 c
    let a10 : BitVec 32 := if isHi then 1#32 else 0#32
    let a11 := BitVec.ofNat 32 j
    let a15 := (a13 >>> 3) ^^^ 1#32
    let s0 := 0#32 - a15
    let idxSh := ((a13 ^^^ s0) &&& 7#32) <<< 6
    let ptr := ((a10 <<< 9) + ((1#32 <<< 12) + 0xfffffadc#32)) + idxSh
    let skip : BitVec 32 := if (a10 ||| a11) < 1#32 then 1#32 else 0#32
    a15 = (if c < 8 then 1#32 else 0#32) ∧
    ptr = BitVec.ofNat 32 (0x0adc + (if isHi then 512 else 0) + 64 * (if c < 8 then 7 - c else c -
      8)) ∧
    skip = (if !isHi && j == 0 then 1#32 else 0#32) := by
  have hcCases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
      c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 := by omega
  have hskip : (if ((if isHi then (1#32 : BitVec 32) else 0#32) ||| BitVec.ofNat 32 j) < 1#32
      then (1#32 : BitVec 32) else 0#32) = (if !isHi && j == 0 then 1#32 else 0#32) := by
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_or, Bool.not_false, Bool.true_and]
      cases j with
      | zero => decide
      | succ k =>
        have hlt : ¬ (BitVec.ofNat 32 (k + 1) < 1#32) := by
          simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
        simp [hlt]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_and]
      have hge1 : 1 ≤ ((1#32 : BitVec 32) ||| BitVec.ofNat 32 j).toNat := by
        have hlsb : ((1#32 : BitVec 32) ||| BitVec.ofNat 32 j).getLsbD 0 = true := by
          simp
        have hmod : ((1#32 : BitVec 32) ||| BitVec.ofNat 32 j).toNat % 2 = 1 := by
          simp only [BitVec.getLsbD, Nat.testBit_zero] at hlsb
          have := decide_eq_true_eq.mp hlsb; exact this
        omega
      have hlt : ¬ ((1#32 : BitVec 32) ||| BitVec.ofNat 32 j < 1#32) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega
      simp [hlt]
  refine ⟨?_, ?_, hskip⟩
  · rcases hcCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · cases isHi <;>
      (rcases hcCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem getCol_iter_step {fs : XyzzFastState} {isHi : Bool} {j i acc : Nat}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0016#32)
    (hr10 : fs.getR .x10 = if isHi then 1#32 else 0#32)
    (hr11 : fs.getR .x11 = BitVec.ofNat 32 j)
    (hr12 : fs.getR .x12 = BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * i))
    (hr13 : fs.getR .x13 = BitVec.ofNat 32 acc)
    (hr8 : fs.getR .x8 = BitVec.ofNat 32 (4 - i))
    (hj : j < 32) (hi : i < 4) (hacc : acc < 8) (hclks : clks.length = 8) :
    let wIdx := 1022 + (if isHi then 1 else 0) - 2 * i
    let bit := ((fs.mem (BitVec.ofNat 10 wIdx)).toNat / 2 ^ j) % 2
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x0016 getColBodySteps ++ [0x0026#32]) (getColIterObs isHi i) fs clks fs' ∧
      fs'.pc = (if i < 3 then 0x0016#32 else 0x0028#32) ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = (if isHi then 1#32 else 0#32) ∧
      fs'.getR .x11 = BitVec.ofNat 32 j ∧
      fs'.getR .x12 = BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * (i + 1)) ∧
      fs'.getR .x13 = BitVec.ofNat 32 (2 * acc + bit) ∧
      fs'.getR .x8 = BitVec.ofNat 32 (3 - i) ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  intro wIdx bit
  let addr : BitVec 32 := BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * i)
  have hEx : addr.toNat < 0x1000 ∧ addr.extractLsb' 0 2 = 0#2 ∧
      addr.extractLsb' 2 10 = BitVec.ofNat 10 wIdx := by
    cases isHi <;>
      (rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide)
  have hSub8 : addr + 0xfffffff8#32 =
      BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * (i + 1)) := by
    cases isHi <;>
      (rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide)
  have hSub1 : BitVec.ofNat 32 (4 - i) + 0xffffffff#32 = BitVec.ofNat 32 (3 - i) := by
    rw [show 4 - i = (3 - i) + 1 by omega, bv32_sub1_ofNat]
  let cB := clks.take 7; let cBr := clks[7]'(by omega)
  have hSplit : clks = cB ++ [cBr] := by
    have h := (List.take_append_drop 7 clks).symm
    rwa [xyzz_drop_split1 clks 7 (by omega), List.drop_eq_nil_of_le (by omega),
      List.append_nil] at h
  have hB := xyzzRun_block_anyClks 0x0016 getColBodySteps cB fs hpc
    (by simp [cB, getColBodySteps, hclks]) rfl getColBody_chk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr12
      simp only [blockReady0, blockReady, getColBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hr12,
        BitVec.add_zero]
      exact ⟨⟨hEx.1, hEx.2.1⟩, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  let fs1 := execXyzzBlock0 getColBodySteps fs
  have hpc1 : fs1.pc = 0x0026#32 := execXyzzBlock0_pc getColBodySteps 0x0016 fs hpc (by decide) rfl
  have hBr := xyzzRun_step1 0x0026 2 (.bne .x8 .x0 0xfffffff0#32) cBr fs1 hpc1 getCol_bne_chk
    (fun _ _ _ h => by cases h) trivial
  let fs2 := execXyzzOp cBr (.bne .x8 .x0 0xfffffff0#32) 2 fs1
  have hfull := hB.trans hBr; rw [← hSplit] at hfull
  have hbitEq : (fs.mem (BitVec.ofNat 10 wIdx) >>> ((BitVec.ofNat 32 j).toNat % 32)) &&& 1#32 =
      BitVec.ofNat 32 bit := bv32_bit_extract (fs.mem (BitVec.ofNat 10 wIdx)) hj
  have horEq : (BitVec.ofNat 32 acc <<< 1) ||| BitVec.ofNat 32 bit =
      BitVec.ofNat 32 (2 * acc + bit) := bv32_shift_or_bit hacc (Nat.mod_lt _ (by decide))
  have h1st : fs1.getR .x1 = fs.getR .x1 ∧ fs1.getR .x2 = fs.getR .x2 ∧
      fs1.getR .x10 = (if isHi then 1#32 else 0#32) ∧ fs1.getR .x11 = BitVec.ofNat 32 j ∧
      fs1.getR .x12 = BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * (i + 1)) ∧
      fs1.getR .x13 = BitVec.ofNat 32 (2 * acc + bit) ∧
      fs1.getR .x8 = BitVec.ofNat 32 (3 - i) ∧ FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr10 hr11 hr12 hr13 hr8
    dsimp only [addr] at hEx hSub8
    dsimp only at hpc hbitEq; subst pc0
    simp only [fs1, execXyzzBlock0, execXyzzBlock, getColBodySteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hr10, hr11, hr12, hr13, hr8, BitVec.add_zero,
      hEx.2.2, hbitEq, horEq, hSub8, hSub1, FifosEq]
    repeat (first | constructor | rfl | trivial)
  have hfs2Eq : fs2 = { fs1 with pc := if i < 3 then 0x0016#32 else 0x0028#32 } := by
    dsimp only [fs2, execXyzzOp]; rw [hpc1, h1st.2.2.2.2.2.2.1, show fs1.getR .x0 = 0#32 from rfl]
    have hbrT : (0x0026#32 + 0xfffffff0#32 : BitVec 32) &&& ~~~1#32 = 0x0016#32 := by decide
    have hbrF : (0x0026#32 + 2#32 : BitVec 32) &&& ~~~1#32 = 0x0028#32 := by decide
    rw [hbrT, hbrF]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      (simp only [show (BitVec.ofNat 32 3 != 0#32) = true by decide,
        show (BitVec.ofNat 32 2 != 0#32) = true by decide,
        show (BitVec.ofNat 32 1 != 0#32) = true by decide,
        show (BitVec.ofNat 32 0 != 0#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte]; congr 1)
  refine ⟨fs2, ?_, ?_⟩
  · have hObs : blockObs0 0x0016 getColBodySteps fs ++
        [fastOpObs (BitVec.ofNat 32 0x0026) (.bne .x8 .x0 0xfffffff0#32) fs1] =
        getColIterObs isHi i := by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hr12
      simp only [blockObs0, blockObs, getColBodySteps, List.length_cons, List.length_nil,
        List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hr12,
        BitVec.add_zero, List.cons_append, List.nil_append, getColIterObs]
    rwa [← hObs]
  · rw [hfs2Eq]; exact ⟨rfl, h1st⟩

/-- **Exact `get_col` (`0x0008..0x0052`, `52` steps) Contract:**
Extracts `(x2_ptr, neg, skip_yz)` for column `(isHi, j)` from `B[0..7]` at `244..275(sp)`
(`sp = 0x0eec`), preserving all FIFOs and memory. -/
theorem xyzz_get_col_spec {fs : XyzzFastState} {isHi : Bool} {j : Nat} {ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0008#32)
    (hsp : fs.getR .x2 = 0x0eec#32)
    (ha0 : fs.getR .x10 = if isHi then 1#32 else 0#32)
    (hra : fs.getR .x1 = ra)
    (hjMem : fs.mem 1011#10 = BitVec.ofNat 32 j) (hj : j < 32)
    (hret : ValidRetPc ra) (hclks : clks.length = 52) :
    let bVal := xyzzWordsVal (fsReadWords fs 1016 8)
    let neg := getColNeg bVal isHi j
    let idx := getColIdx bVal isHi j
    ∃ fs' : XyzzFastState,
      XyzzRun getColPcs (getColObs isHi) fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.getR .x14 = BitVec.ofNat 32 (0x0adc + (if isHi then 512 else 0) + 64 * idx) ∧
      fs'.getR .x15 = (if neg then 1#32 else 0#32) ∧
      fs'.getR .x13 = (if !isHi && j == 0 then 1#32 else 0#32) ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  intro bVal neg idx
  let cI := clks.take 6
  let cL := (clks.drop 6).take 32
  let cT := (clks.drop 38).take 13
  let cR := clks[51]'(by omega)
  have hSplit : clks = cI ++ cL ++ cT ++ [cR] := by
    calc clks = cI ++ clks.drop 6 := (List.take_append_drop 6 clks).symm
      _ = cI ++ cL ++ clks.drop 38 := by rw [xyzz_drop_cut clks 6 32]; simp [cL]
      _ = cI ++ cL ++ cT ++ clks.drop 51 := by rw [xyzz_drop_cut clks 38 13]; simp [cT]
      _ = _ := by
          rw [xyzz_drop_split1 clks 51 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hInit := xyzzRun_block_anyClks 0x0008 getColInitSteps cI fs hpc
    (by simp [cI, getColInitSteps, hclks]) rfl getColInit_chk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, getColInitSteps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp]
      exact ⟨by decide, trivial, trivial, trivial, trivial, trivial, trivial⟩)
  let fs1 := execXyzzBlock0 getColInitSteps fs
  have hpc1 : fs1.pc = 0x0016#32 := execXyzzBlock0_pc getColInitSteps 0x0008 fs hpc (by decide) rfl
  have h1st : fs1.getR .x1 = ra ∧ fs1.getR .x2 = 0x0eec#32 ∧
      fs1.getR .x10 = (if isHi then 1#32 else 0#32) ∧ fs1.getR .x11 = BitVec.ofNat 32 j ∧
      fs1.getR .x12 = BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * 0) ∧
      fs1.getR .x13 = BitVec.ofNat 32 0 ∧ fs1.getR .x8 = BitVec.ofNat 32 (4 - 0) ∧
      FifosEq fs1 fs ∧ fs1.mem = fs.mem := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp ha0 hra
    dsimp only at hpc hjMem; subst pc0
    have hex : (0x0eec#32 + 0xe0#32 : BitVec 32).extractLsb' 2 10 = 1011#10 := by decide
    have hptr : (0x0eec#32 + 0x10c#32 : BitVec 32) + ((if isHi then 1#32 else 0#32) <<< 2) =
        BitVec.ofNat 32 (0x0ff8 + (if isHi then 4 else 0) - 8 * 0) := by cases isHi <;> decide
    simp only [fs1, execXyzzBlock0, execXyzzBlock, getColInitSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hsp, ha0, hra, hex, hjMem, hptr, BitVec.zero_add,
      FifosEq]
    repeat (first | constructor | rfl | trivial)
  let c0 := (cL.drop 0).take 8; let c1 := (cL.drop 8).take 8
  let c2 := (cL.drop 16).take 8; let c3 := (cL.drop 24).take 8
  have hLLen : cL.length = 4 * 8 := by simp [cL, hclks]
  have hLFlat : c0 ++ c1 ++ c2 ++ c3 = cL := by
    have h := flatMap_chunks_eq 4 8 cL hLLen
    simpa [List.range_succ, c0, c1, c2, c3, List.append_assoc] using h
  let base := if isHi then 32 else 0
  let d3 := natBit bVal (base + j + 192); let d2 := natBit bVal (base + j + 128)
  let d1 := natBit bVal (base + j + 64); let d0 := natBit bVal (base + j)
  have hdBit : ∀ r < 4,
      ((fs.mem (BitVec.ofNat 10 (1022 + (if isHi then 1 else 0) - 2 * r))).toNat / 2 ^ j) % 2 =
        natBit bVal (base + j + 64 * (3 - r)) := by
    intro r hr
    let w := 6 + (if isHi then 1 else 0) - 2 * r
    have hw : w < 8 := by cases isHi <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hmem : fs.mem (BitVec.ofNat 10 (1022 + (if isHi then 1 else 0) - 2 * r)) =
        (fsReadWords fs 1016 8)[w]'(by rw [fsReadWords_length]; exact hw) := by
      rw [fsReadWords_getElem fs 1016 8 w hw]
      congr 2; cases isHi <;> simp only [w, Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hmem, ← natBit_xyzzWordsVal (ws := fsReadWords fs 1016 8)
      (by rw [fsReadWords_length]; exact hw) hj]
    congr 1; dsimp only [w, base]
    cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hbitLt : ∀ x, natBit bVal x < 2 := fun x => Nat.mod_lt _ (by decide)
  obtain ⟨fsL1, hR0, hL1pc, hL1r1, hL1r2, hL1r10, hL1r11, hL1r12, hL1r13, hL1r8, hL1f, hL1m⟩ :=
    getCol_iter_step (i := 0) (acc := 0) (clks := c0) hpc1 h1st.2.2.1 h1st.2.2.2.1
      h1st.2.2.2.2.1 h1st.2.2.2.2.2.1 h1st.2.2.2.2.2.2.1 hj (by decide) (by decide)
      (chunk_length (i := 0) hLLen (by decide))
  rw [h1st.2.2.2.2.2.2.2.2, hdBit 0 (by decide)] at hL1r13
  obtain ⟨fsL2, hR1, hL2pc, hL2r1, hL2r2, hL2r10, hL2r11, hL2r12, hL2r13, hL2r8, hL2f, hL2m⟩ :=
    getCol_iter_step (i := 1) (acc := d3) (clks := c1) (by simpa using hL1pc) hL1r10 hL1r11
      hL1r12 (by simpa [d3] using hL1r13) hL1r8 hj (by decide)
      (by dsimp only [d3]; have := hbitLt (base + j + 192); omega)
      (chunk_length (i := 1) hLLen (by decide))
  rw [hL1m, h1st.2.2.2.2.2.2.2.2, hdBit 1 (by decide)] at hL2r13
  obtain ⟨fsL3, hR2, hL3pc, hL3r1, hL3r2, hL3r10, hL3r11, hL3r12, hL3r13, hL3r8, hL3f, hL3m⟩ :=
    getCol_iter_step (i := 2) (acc := 2 * d3 + d2) (clks := c2) (by simpa using hL2pc) hL2r10 hL2r11
      hL2r12 (by simpa [d2] using hL2r13) hL2r8 hj (by decide)
      (by dsimp only [d3, d2]; have := hbitLt (base + j + 192); have :=
        hbitLt (base + j + 128); omega)
      (chunk_length (i := 2) hLLen (by decide))
  rw [hL2m, hL1m, h1st.2.2.2.2.2.2.2.2, hdBit 2 (by decide)] at hL3r13
  obtain ⟨fsL4, hR3, hL4pc, hL4r1, hL4r2, hL4r10, hL4r11, _, hL4r13, _, hL4f, hL4m⟩ :=
    getCol_iter_step (i := 3) (acc := 2 * (2 * d3 + d2) + d1) (clks := c3) (by simpa using hL3pc)
      hL3r10 hL3r11 hL3r12 (by simpa [d1] using hL3r13) hL3r8 hj (by decide)
      (by dsimp only [d3, d2, d1]; have := hbitLt (base + j + 192); have :=
        hbitLt (base + j + 128); have := hbitLt (base + j + 64); omega)
      (chunk_length (i := 3) hLLen (by decide))
  rw [hL3m, hL2m, hL1m, h1st.2.2.2.2.2.2.2.2, hdBit 3 (by decide)] at hL4r13
  have hRawEq : 2 * (2 * (2 * d3 + d2) + d1) + d0 = getColRaw bVal isHi j := by
    unfold getColRaw; dsimp only [d3, d2, d1, d0, base]; omega
  rw [show 64 * (3 - 3) = 0 from rfl, Nat.add_zero] at hL4r13
  have hL4r13' : fsL4.getR .x13 = BitVec.ofNat 32 (getColRaw bVal isHi j) := by
    rw [← hRawEq]; exact hL4r13
  have hL4pc' : fsL4.pc = 0x0028#32 := by simpa using hL4pc
  have hTail := xyzzRun_block_anyClks 0x0028 getColTailSteps cT fsL4 hL4pc'
    (by simp [cT, getColTailSteps, hclks]) rfl getColTail_chk
    (by simp [blockReady0, blockReady, getColTailSteps, fastOpReady])
  let fsT := execXyzzBlock0 getColTailSteps fsL4
  have hpcT : fsT.pc = 0x0052#32 :=
    execXyzzBlock0_pc getColTailSteps 0x0028 fsL4 hL4pc' (by decide) rfl
  have hL4r1' : fsL4.getR .x1 = ra := hL4r1.trans (hL3r1.trans (hL2r1.trans (hL1r1.trans h1st.1)))
  have hL4r2' : fsL4.getR .x2 = 0x0eec#32 :=
    hL4r2.trans (hL3r2.trans (hL2r2.trans (hL1r2.trans h1st.2.1)))
  have hL4m' : fsL4.mem = fs.mem :=
    hL4m.trans (hL3m.trans (hL2m.trans (hL1m.trans h1st.2.2.2.2.2.2.2.2)))
  have hL4f' : FifosEq fsL4 fs :=
    ⟨hL4f.1.trans (hL3f.1.trans (hL2f.1.trans (hL1f.1.trans h1st.2.2.2.2.2.2.2.1.1))),
     hL4f.2.1.trans (hL3f.2.1.trans (hL2f.2.1.trans (hL1f.2.1.trans h1st.2.2.2.2.2.2.2.1.2.1))),
     hL4f.2.2.1.trans (hL3f.2.2.1.trans (hL2f.2.2.1.trans
       (hL1f.2.2.1.trans h1st.2.2.2.2.2.2.2.1.2.2.1))),
     hL4f.2.2.2.trans (hL3f.2.2.2.trans (hL2f.2.2.2.trans
       (hL1f.2.2.2.trans h1st.2.2.2.2.2.2.2.1.2.2.2)))⟩
  have hTcalc := getCol_tail_calc (getColRaw bVal isHi j) (getColRaw_lt bVal isHi j) isHi j hj
  dsimp only at hTcalc
  have hTst : fsT.getR .x1 = ra ∧ fsT.getR .x2 = 0x0eec#32 ∧
      fsT.getR .x14 = BitVec.ofNat 32 (0x0adc + (if isHi then 512 else 0) + 64 * idx) ∧
      fsT.getR .x15 = (if neg then 1#32 else 0#32) ∧
      fsT.getR .x13 = (if !isHi && j == 0 then 1#32 else 0#32) ∧
      FifosEq fsT fsL4 ∧ fsT.mem = fsL4.mem := by
    rcases fsL4 with ⟨pc4, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hL4r1' hL4r2' hL4r10 hL4r11 hL4r13'
    dsimp only at hL4pc'; subst pc4
    simp only [fsT, execXyzzBlock0, execXyzzBlock, getColTailSteps, List.length_cons,
      List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
      SReg.toReg, BioRegs.get, BioRegs.set, hL4r1', hL4r2', hL4r10, hL4r11, hL4r13', FifosEq]
    exact ⟨trivial, trivial, by simpa [idx, getColIdx] using hTcalc.2.1,
      by simpa [neg, getColNeg] using hTcalc.1, hTcalc.2.2, ⟨trivial, trivial, trivial, trivial⟩,
      trivial⟩
  have hRet := xyzzRun_ret_eq (clk := cR) hpcT hTst.1 hret.1 hret.2.1 hret.2.2 getCol_ret_chk
  have hLoopRun := ((hR0.trans hR1).trans hR2).trans hR3
  rw [hLFlat] at hLoopRun
  have hfull := ((hInit.trans hLoopRun).trans hTail).trans hRet
  rw [← hSplit] at hfull
  refine ⟨{ fsT with pc := ra }, ?_, rfl, hTst.1, hTst.2.1, hTst.2.2.1, hTst.2.2.2.1,
    hTst.2.2.2.2.1,
    ⟨hTst.2.2.2.2.2.1.1.trans hL4f'.1, hTst.2.2.2.2.2.1.2.1.trans hL4f'.2.1,
     hTst.2.2.2.2.2.1.2.2.1.trans hL4f'.2.2.1, hTst.2.2.2.2.2.1.2.2.2.trans hL4f'.2.2.2⟩,
    hTst.2.2.2.2.2.2.trans hL4m'⟩
  have hInitObs : blockObs0 0x0008 getColInitSteps fs =
      [ { pc := 0x0008#32, memClass := classifyXyzzMemAccess (some (false, 0x0fcc#32, 4)),
          status := some .stepped }
      , { pc := 0x000a#32, memClass := .none, status := some .stepped }
      , { pc := 0x000c#32, memClass := .none, status := some .stepped }
      , { pc := 0x0010#32, memClass := .none, status := some .stepped }
      , { pc := 0x0012#32, memClass := .none, status := some .stepped }
      , { pc := 0x0014#32, memClass := .none, status := some .stepped } ] := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, getColInitSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp]
    rfl
  have hTailObs : blockObs0 0x0028 getColTailSteps fsL4 =
      (blockPcs 0x0028 getColTailSteps).map fun pc =>
        { pc := pc, memClass := .none, status := some .stepped } := by
    simp only [blockObs0, blockObs, blockPcs, getColTailSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, List.map_cons, List.map_nil]
  simpa only [getColPcs, getColObs, hInitObs, hTailObs, List.range_succ, List.range_zero,
    List.flatMap_append, List.flatMap_singleton, List.flatMap_nil, List.nil_append,
    List.append_assoc] using hfull

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
