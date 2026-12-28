/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrFeMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.TablesCert
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Signed 2×4 Comb Column Lookup (`get_col`, `0x8..0x54`)

Exact 52-step constant-time `XyzzExec` specification for `get_col(a0 = isHi)`:
reads `j` at `224(sp)` (`st[56]`) and `B[0..7]` at `228..259(sp)` (`st[57..64]`), returning:
- `a4` = `(MemSrc.rodata (tbl2x4WordOff isHi idx) _).baseAddr` (`tbl_2x4_{lo/hi} + 64 * idx`)
- `a5` = `if neg then 1#32 else 0#32`
- `a3` = `if !isHi && j == 0 then 1#32 else 0#32` (`skip_yz`)
while preserving `st`, `sp`, `ra`, `t0`, `a0`, and all FIFOs.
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

/-! ## 1. Bit-Extraction Arithmetic Connecting `st[57..64]` to `combColBits` -/

private theorem evalWords32_bit_eq : ∀ (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length)
    {j : Nat} (_hj : j < 32),
    ((ws[k]'hk >>> j) &&& 1#32).toNat = (evalWords32 ws >>> (32 * k + j)) % 2
  | w :: rest, 0, _, j, hj => by
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add, evalWords32_cons,
      BitVec.toNat_and, BitVec.toNat_ushiftRight, h1, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
    have h32 : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ∣ 2 ^ (32 - j) :=
      ⟨2 ^ (32 - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
    rw [h32, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    obtain ⟨q, hq⟩ := Nat.dvd_mul_right_of_dvd h2 (evalWords32 rest)
    rw [hq, Nat.add_mul_mod_self_left]
  | w :: rest, k + 1, hk, j, hj => by
    simp only [List.getElem_cons_succ, evalWords32_cons]
    have hpow : 32 * (k + 1) + j = 32 + (32 * k + j) := by omega
    rw [hpow, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt w.isLt, Nat.zero_add,
      ← Nat.shiftRight_eq_div_pow]
    exact evalWords32_bit_eq rest k (by simp at hk; omega) hj

/-- Bit `j < 32` of word `k < 8` in an 8-word stack integer `B = evalStack8 st 57 _` equals
bit `32 * k + j` of `B`. -/
theorem evalStack8_bit_eq (st : Fin 65 → BitVec 32) (k : Fin 8) {j : Nat} (hj : j < 32) :
    ((st ⟨57 + k.val, by omega⟩ >>> j) &&& 1#32).toNat =
      (evalStack8 st 57 (by omega) >>> (32 * k.val + j)) % 2 := by
  have hklt : k.val < (stackSlice st 57 8 (by omega)).length := by
    rw [stackSlice_length]; exact k.isLt
  have hget : (stackSlice st 57 8 (by omega))[k.val]'hklt = st ⟨57 + k.val, by omega⟩ := by
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [← hget]
  exact evalWords32_bit_eq (stackSlice st 57 8 (by omega)) k.val hklt hj

/-- Post-loop bit-twiddling in `get_col` computes exact `(neg, tbl2x4WordOff isHi idx)` for all
16 4-bit column values `bits < 16`. -/
private theorem getCol_post_arith (isHi : Bool) {bits : Nat} (hbits : bits < 16) :
    let a3 := BitVec.ofNat 32 bits
    let a0 := if isHi then 1#32 else 0#32
    let a5 := (a3 >>> 3) ^^^ 1#32
    let s0 := 0#32 - a5
    let a3' := ((a3 ^^^ s0) &&& 7#32) <<< 6
    let a4 := (a0 <<< 9) + (BitVec.ofNat 32 (1 <<< 12) + (-1284 : Int64).toBitVec.setWidth 32) + a3'
    a5 = (if combColNeg bits then 1#32 else 0#32) ∧
    a4 = (MemSrc.rodata (tbl2x4WordOff isHi (combColIdx bits)) (by
      unfold tbl2x4WordOff; have := (combColIdx bits).isLt
      cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)).baseAddr := by
  have hbase : BitVec.ofNat 32 (1 <<< 12) + (-1284 : Int64).toBitVec.setWidth 32 = 0x0afc#32 := by
    decide
  dsimp only [MemSrc.baseAddr]
  rw [hbase]
  have h16 : bits = 0 ∨ bits = 1 ∨ bits = 2 ∨ bits = 3 ∨ bits = 4 ∨ bits = 5 ∨ bits = 6 ∨
      bits = 7 ∨ bits = 8 ∨ bits = 9 ∨ bits = 10 ∨ bits = 11 ∨ bits = 12 ∨ bits = 13 ∨
      bits = 14 ∨ bits = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases isHi <;> decide

/-- `MemSrc.eval` of `tbl_2x4` X-word entry equals `evalWords32 (tbl2x4XWords isHi idx)`. -/
theorem memSrc_eval_tbl2x4X (st : Fin 65 → BitVec 32) (isHi : Bool) (idx : Fin 8)
    (h : tbl2x4WordOff isHi idx + 8 ≤ 264) :
    (MemSrc.rodata (tbl2x4WordOff isHi idx) h).eval st =
      evalWords32 (tbl2x4XWords isHi idx) := by
  rw [MemSrc.eval_eq_8]
  congr 1
  have hlen : (tbl2x4XWords isHi idx).length = 8 := tbl2x4XWords_length isHi idx
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.length_cons, List.length_nil] at hi1
  match i, hi1 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [MemSrc.word, tbl2x4XWords]

/-- `MemSrc.eval` of `tbl_2x4` Y-word entry equals `evalWords32 (tbl2x4YWords isHi idx)`. -/
theorem memSrc_eval_tbl2x4Y (st : Fin 65 → BitVec 32) (isHi : Bool) (idx : Fin 8)
    (h : tbl2x4WordOff isHi idx + 8 + 8 ≤ 264) :
    (MemSrc.rodata (tbl2x4WordOff isHi idx + 8) h).eval st =
      evalWords32 (tbl2x4YWords isHi idx) := by
  rw [MemSrc.eval_eq_8]
  congr 1
  have hlen : (tbl2x4YWords isHi idx).length = 8 := tbl2x4YWords_length isHi idx
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.length_cons, List.length_nil] at hi1
  match i, hi1 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp [MemSrc.word, tbl2x4YWords, Nat.add_assoc]

/-! ## 2. Instruction Specs & Static Checks for `get_col` (`0x8..0x54`) -/

noncomputable def getColPreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x11 { base := .x2, offset := .int64 224 }⟩)
  , (2, ⟨.ADDI .x13 .x0 (.int64 0)⟩)
  , (4, ⟨.SLLI .x14 .x10 2⟩)
  , (2, ⟨.ADDI .x12 .x2 (.int64 252)⟩)
  , (2, ⟨.ADD .x12 .x12 .x14⟩)
  , (2, ⟨.ADDI .x8 .x0 (.int64 4)⟩) ]

noncomputable def getColLoopSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x15 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.SRL .x15 .x15 .x11⟩)
  , (2, ⟨.ANDI .x15 .x15 (.int64 1)⟩)
  , (2, ⟨.SLLI .x13 .x13 1⟩)
  , (2, ⟨.OR .x13 .x13 .x15⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 (-8))⟩)
  , (2, ⟨.ADDI .x8 .x8 (.int64 (-1))⟩) ]

noncomputable def getColPostSpecs : List (Nat × Instr) :=
  [ (4, ⟨.SRLI .x15 .x13 3⟩)
  , (4, ⟨.XORI .x15 .x15 (.int64 1)⟩)
  , (4, ⟨.SUB .x8 .x0 .x15⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.ANDI .x13 .x13 (.int64 7)⟩)
  , (2, ⟨.SLLI .x13 .x13 6⟩)
  , (4, ⟨.SLLI .x14 .x10 9⟩)
  , (4, ⟨.LUI .x12 (.int64 1)⟩)
  , (4, ⟨.ADDI .x12 .x12 (.int64 (-1284))⟩)
  , (2, ⟨.ADD .x14 .x14 .x12⟩)
  , (2, ⟨.ADD .x14 .x14 .x13⟩)
  , (4, ⟨.OR .x13 .x10 .x11⟩)
  , (4, ⟨.SLTIU .x13 .x13 (.int64 1)⟩) ]

private theorem getCol_checks :
    checkHalfSpecs 0x8 getColPreSpecs = true ∧
    checkHalfSpecs 0x16 getColLoopSpecs = true ∧
    checkHalfSpecs 0x26 [(2, ⟨.BNE .x8 .x0 (.int64 (-16))⟩)] = true ∧
    checkHalfSpecs 0x28 getColPostSpecs = true ∧
    checkHalfSpecs 0x52 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

private theorem getCol_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x8 getColPreSpecs) = true ∧
    checkPcsValidPureFast (blockPcs 0x16 getColLoopSpecs) = true ∧
    checkPcsValidPureFast [0x26] = true ∧
    checkPcsValidPureFast (blockPcs 0x28 getColPostSpecs) = true ∧
    checkPcsValidPureFast [0x52] = true := by decide +kernel

/-- Exact secret-independent PC trace of `get_col` (`0x8..0x54`, 52 steps). -/
noncomputable def getColPcs : List (BitVec 32) :=
  let lp := (blockPcs 0x16 getColLoopSpecs).map (BitVec.ofNat 32) ++ [0x26#32]
  (blockPcs 0x8 getColPreSpecs).map (BitVec.ofNat 32) ++
  lp ++ lp ++ lp ++ lp ++
  (blockPcs 0x28 getColPostSpecs).map (BitVec.ofNat 32) ++ [0x52#32]

theorem getColPcs_length : getColPcs.length = 52 := by decide

/-! ## 3. Single Loop Step & Full `get_col` Execution Theorem -/

private theorem getCol_iter_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {csrs : CsrFile 32} {slot j cnt : Nat} (hslot : slot < 65) (hj : j < 32)
    (hcnt : 1 ≤ cnt) (hcntLt : cnt ≤ 4)
    (h11 : regs.get .x11 = BitVec.ofNat 32 j)
    (h12 : regs.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * slot))
    (h8 : regs.get .x8 = BitVec.ofNat 32 cnt) :
    let bit := (st ⟨slot, hslot⟩ >>> j) &&& 1#32
    let acc' := (regs.get .x13 <<< 1) ||| bit
    let cont := decide (cnt ≠ 1)
    let tgt := if cont then 0x16 else 0x28
    ∃ regs₁ L,
      regs₁.get .x13 = acc' ∧
      regs₁.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * slot) + (-8 : Int64).toBitVec.setWidth 32 ∧
      regs₁.get .x8 = BitVec.ofNat 32 (cnt - 1) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 ∨ r = .x11 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = (blockPcs 0x16 getColLoopSpecs).map (BitVec.ofNat 32) ++ [0x26#32] ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x16⟩
        ⟨⟨regs₁, mkXyzzKgMem st, csrs⟩, Int64.ofNat tgt⟩ L := by
  have hc := getCol_checks
  have hp := getCol_pcs_pure
  have hbytes : instrsBytes getColLoopSpecs = 0x10 := by decide
  have hsub1 : BitVec.ofNat 32 cnt + 4294967295#32 = BitVec.ofNat 32 (cnt - 1) := by
    have : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hand1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
  have hrun : ∃ regs₁ Lb,
      execPureBlock regs st 0x16 getColLoopSpecs = some (regs₁, st, Lb) ∧
      regs₁.get .x13 = ((regs.get .x13 <<< 1) ||| ((st ⟨slot, hslot⟩ >>> j) &&& 1#32)) ∧
      regs₁.get .x12 =
        0x0efc#32 + BitVec.ofNat 32 (4 * slot) + (-8 : Int64).toBitVec.setWidth 32 ∧
      regs₁.get .x8 = BitVec.ofNat 32 (cnt - 1) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 ∨ r = .x11 → regs₁.get r = regs.get r) :=
        by
    have hbd := stackAddr_bounds slot 0 0 rfl (by omega)
    have hidx := stackAddr_idx slot 0 0 rfl (by omega)
    have hsr : ∀ x : BitVec 32,
        (x.ushiftRight ((BitVec.ofNat 32 j).toNat % 32)) = x >>> j := by
      intro x
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32),
        Nat.mod_eq_of_lt hj]
      rfl
    obtain ⟨w, hw⟩ : ∃ v, st ⟨slot, hslot⟩ = v := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ v, ((w >>> j) &&& 1#32) = v := ⟨_, rfl⟩
    obtain ⟨acc1, hacc1⟩ : ∃ v, ((regs.get .x13 <<< 1) ||| b) = v := ⟨_, rfl⟩
    obtain ⟨p12, hp12⟩ : ∃ v,
        (0x0efc#32 + BitVec.ofNat 32 (4 * slot) + (-8 : Int64).toBitVec.setWidth 32) = v := ⟨_, rfl⟩
    have hsub1' : BitVec.ofNat 32 cnt + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 (cnt - 1) := by
      have hm1 : (-1 : Int64).toBitVec.setWidth 32 = 4294967295#32 := by decide
      rw [hm1]; exact hsub1
    simp only [getColLoopSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, h11, h12, h8, hbd, hidx, hand1, hsr, hw, hb, hacc1, hp12, hsub1',
      ne_eq, reduceCtorEq, not_false_eq_true, and_self, Nat.reduceLT, ↓reduceIte, ↓reduceDIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same, ← hacc1, ← hb, ← hw],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same, ← hp12],
      by simp [RegFile.get_set_same], fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨regs₁, Lb, hexB, h13', h12', h8', hpres⟩ := hrun
  have hleakB := execPureBlock_leak_spec (by rw [hbytes]; decide) hp.2.1 hexB
  have hctB := ctReach_cast
    (ctReach_of_execPureBlock (csrs := csrs) (by decide) (by rw [hbytes]; decide) hc.2.1 hexB)
    rfl (by rw [show 0x16 + instrsBytes getColLoopSpecs = 0x26 by rw [hbytes]]) rfl
  have hfd26 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.1).1
  have htaken : decide (regs₁.get .x8 ≠ regs₁.get .x0) = decide (cnt ≠ 1) := by
    rw [h8', RegFile.get_x0]
    have : cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hbr := ct_step_branch (d := ⟨regs₁, mkXyzzKgMem st, csrs⟩) (tgt := 0x16)
    (taken := decide (cnt ≠ 1)) (by decide) (by decide) (by decide) hfd26
    (Or.inr (Or.inl ⟨.x8, .x0, -16, rfl, htaken, by decide⟩))
  have hbr' : CtReach ⟨⟨regs₁, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x26⟩
      ⟨⟨regs₁, mkXyzzKgMem st, csrs⟩, Int64.ofNat (if decide (cnt ≠ 1) then 0x16 else 0x28)⟩
      [.fetch 0x26#32 2, .branch (decide (cnt ≠ 1))] :=
    ctReach_cast hbr rfl (by cases decide (cnt ≠ 1) <;> rfl) rfl
  have hbrP : checkLeakValidPure [.fetch 0x26#32 2, .branch (decide (cnt ≠ 1))] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.1 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  refine ⟨regs₁, Lb ++ [.fetch 0x26#32 2, .branch (decide (cnt ≠ 1))], h13', h12', h8', hpres, ?_,
    ?_, hctB.trans hbr'⟩
  · rw [checkLeakValidPure_append, hleakB.1, hbrP]; rfl
  · rw [fetchPcsOfLeak_append, hleakB.2.1]; rfl

private theorem pack4bits_eq (a b c d : BitVec 32)
    (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1) (hc : c.toNat ≤ 1) (hd : d.toNat ≤ 1) :
    ((((((0#32 <<< 1 ||| a) <<< 1) ||| b) <<< 1) ||| c) <<< 1 ||| d) =
      BitVec.ofNat 32 (8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat) := by
  have hbit : ∀ x : BitVec 32, x.toNat ≤ 1 → x = 0#32 ∨ x = 1#32 := fun x hx => by
    rcases (by omega : x.toNat = 0 ∨ x.toNat = 1) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  rcases hbit a ha with rfl | rfl <;> rcases hbit b hb with rfl | rfl <;>
    rcases hbit c hc with rfl | rfl <;> rcases hbit d hd with rfl | rfl <;> decide

private theorem getCol_pre_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi : Bool} {j : Nat}
    (hsp : regs.get .x2 = 0x0efc#32)
    (ha0 : regs.get .x10 = if isHi then 1#32 else 0#32)
    (hjSt : st ⟨56, by omega⟩ = BitVec.ofNat 32 j) :
    let oSlot : Nat := if isHi then 1 else 0
    ∃ r0 L0,
      r0.get .x11 = BitVec.ofNat 32 j ∧
      r0.get .x13 = 0#32 ∧
      r0.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (63 + oSlot)) ∧
      r0.get .x8 = 4#32 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → r0.get r = regs.get r) ∧
      checkLeakValidPure L0 = true ∧
      fetchPcsOfLeak L0 = (blockPcs 0x8 getColPreSpecs).map (BitVec.ofNat 32) ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x8⟩
        ⟨⟨r0, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x16⟩ L0 := by
  dsimp only
  have hc := getCol_checks
  have hp := getCol_pcs_pure
  let oSlot : Nat := if isHi then 1 else 0
  have hpreBytes : instrsBytes getColPreSpecs = 0xe := by decide
  have hrunPre : ∃ r0 L0,
      execPureBlock regs st 0x8 getColPreSpecs = some (r0, st, L0) ∧
      r0.get .x11 = BitVec.ofNat 32 j ∧
      r0.get .x13 = 0#32 ∧
      r0.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * (63 + oSlot)) ∧
      r0.get .x8 = 4#32 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → r0.get r = regs.get r) := by
    have hsp224 : 3836 ≤ (0x0efc#32 + (224 : Int64).toBitVec.setWidth 32).toNat ∧
        (0x0efc#32 + (224 : Int64).toBitVec.setWidth 32).toNat < 4096 ∧
        (0x0efc#32 + (224 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 := by decide
    have hidx56 : ((0x0efc#32 + (224 : Int64).toBitVec.setWidth 32).toNat - 3836) / 4 = 56 := by
      decide
    have h252 : (252 : Int64).toBitVec.setWidth 32 = 252#32 := by decide
    have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
    have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
    have ha2eq : 0x0efc#32 + 252#32 +
        ((if isHi then (1#32 : BitVec 32) else 0#32) <<< 2) =
        0x0efc#32 + BitVec.ofNat 32 (4 * (63 + oSlot)) := by
      cases isHi <;> decide
    simp only [getColPreSpecs, execPureBlock, execPureOp, RegFile.get_set_same,
      RegFile.get_set_of_ne, RegFile.get_x0, BitVec.zero_add, hsp, ha0, hsp224, hidx56, hjSt,
      h252, h0, h4, ha2eq, ne_eq, reduceCtorEq, not_false_eq_true, and_self,
      Nat.reduceLT, ↓reduceIte, ↓reduceDIte]
    refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
      by simp [RegFile.get_set_same], fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨r0, L0, hex0, h0_11, h0_13, h0_12, h0_8, hp0⟩ := hrunPre
  have hleak0 := execPureBlock_leak_spec (by rw [hpreBytes]; decide) hp.1 hex0
  have hct0 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hpreBytes]; decide) hc.1 hex0)
    rfl (by rw [show 0x8 + instrsBytes getColPreSpecs = 0x16 by rw [hpreBytes]]) rfl
  exact ⟨r0, L0, h0_11, h0_13, h0_12, h0_8, hp0, hleak0.1, hleak0.2.1, hct0⟩

private theorem stackAddr_sub8 (s : Nat) (hs1 : 2 ≤ s) (_hs2 : s < 65) :
    0x0efc#32 + BitVec.ofNat 32 (4 * s) + (-8 : Int64).toBitVec.setWidth 32 =
      0x0efc#32 + BitVec.ofNat 32 (4 * (s - 2)) := by
  have h8 : (-8 : Int64).toBitVec.setWidth 32 = -8#32 := by decide
  have h0 : (BitVec.ofNat 32 8) + (-8#32) = 0#32 := by decide
  have hs : 4 * s = 4 * (s - 2) + 8 := by omega
  rw [h8, BitVec.add_assoc, hs, BitVec.ofNat_add, BitVec.add_assoc, h0, BitVec.add_zero]

private theorem combColBits_from_oSlot (B : Nat) (isHi : Bool) (j : Nat) :
    let oSlot : Nat := if isHi then 1 else 0
    8 * ((B >>> (32 * (6 + oSlot) + j)) % 2) + 4 * ((B >>> (32 * (4 + oSlot) + j)) % 2) +
    2 * ((B >>> (32 * (2 + oSlot) + j)) % 2) + ((B >>> (32 * (0 + oSlot) + j)) % 2) =
      combColBits B isHi j := by
  cases isHi <;> rfl

private theorem getCol_pre_loop_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi : Bool} {j : Nat} (hj : j < 32)
    (hsp : regs.get .x2 = 0x0efc#32)
    (ha0 : regs.get .x10 = if isHi then 1#32 else 0#32)
    (hjSt : st ⟨56, by omega⟩ = BitVec.ofNat 32 j) :
    let B := evalStack8 st 57 (by omega)
    let bits := combColBits B isHi j
    let lp := (blockPcs 0x16 getColLoopSpecs).map (BitVec.ofNat 32) ++ [0x26#32]
    ∃ r4 L,
      r4.get .x13 = BitVec.ofNat 32 bits ∧
      r4.get .x10 = (if isHi then 1#32 else 0#32) ∧
      r4.get .x11 = BitVec.ofNat 32 j ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → r4.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L =
        (blockPcs 0x8 getColPreSpecs).map (BitVec.ofNat 32) ++ lp ++ lp ++ lp ++ lp ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x8⟩
        ⟨⟨r4, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x28⟩ L := by
  dsimp only
  let oSlot : Nat := if isHi then 1 else 0
  have hoLe : oSlot ≤ 1 := by dsimp only [oSlot]; split <;> omega
  obtain ⟨r0, L0, h0_11, h0_13, h0_12, h0_8, hp0, hL0p, hL0pcs, hct0⟩ :=
    getCol_pre_ct hsp ha0 hjSt
  obtain ⟨r1, L1, h1_13, h1_12, h1_8, hp1, hL1p, hL1pcs, hct1⟩ :=
    getCol_iter_ct (st := st) (csrs := {}) (slot := 63 + oSlot) (j := j) (cnt := 4)
      (by omega) hj (by decide) (by decide) h0_11 h0_12 h0_8
  rw [stackAddr_sub8 (63 + oSlot) (by omega) (by omega)] at h1_12
  obtain ⟨r2, L2, h2_13, h2_12, h2_8, hp2, hL2p, hL2pcs, hct2⟩ :=
    getCol_iter_ct (st := st) (csrs := {}) (slot := 61 + oSlot) (j := j) (cnt := 3)
      (by omega) hj (by decide) (by decide)
      (by rw [hp1 .x11 (by simp), h0_11])
      (by simpa [show 63 + oSlot - 2 = 61 + oSlot by omega] using h1_12) h1_8
  rw [stackAddr_sub8 (61 + oSlot) (by omega) (by omega)] at h2_12
  obtain ⟨r3, L3, h3_13, h3_12, h3_8, hp3, hL3p, hL3pcs, hct3⟩ :=
    getCol_iter_ct (st := st) (csrs := {}) (slot := 59 + oSlot) (j := j) (cnt := 2)
      (by omega) hj (by decide) (by decide)
      (by rw [hp2 .x11 (by simp), hp1 .x11 (by simp), h0_11])
      (by simpa [show 61 + oSlot - 2 = 59 + oSlot by omega] using h2_12) h2_8
  rw [stackAddr_sub8 (59 + oSlot) (by omega) (by omega)] at h3_12
  obtain ⟨r4, L4, h4_13, _, _, hp4, hL4p, hL4pcs, hct4⟩ :=
    getCol_iter_ct (st := st) (csrs := {}) (slot := 57 + oSlot) (j := j) (cnt := 1)
      (by omega) hj (by decide) (by decide)
      (by rw [hp3 .x11 (by simp), hp2 .x11 (by simp), hp1 .x11 (by simp), h0_11])
      (by simpa [show 59 + oSlot - 2 = 57 + oSlot by omega] using h3_12) h3_8
  have hr4_13 : r4.get .x13 = BitVec.ofNat 32 (combColBits (evalStack8 st 57 (by omega)) isHi j) :=
    by
    have hb3 := evalStack8_bit_eq st ⟨6 + oSlot, by omega⟩ hj
    have hb2 := evalStack8_bit_eq st ⟨4 + oSlot, by omega⟩ hj
    have hb1 := evalStack8_bit_eq st ⟨2 + oSlot, by omega⟩ hj
    have hb0 := evalStack8_bit_eq st ⟨0 + oSlot, by omega⟩ hj
    have h57_6 : (⟨57 + (6 + oSlot), by omega⟩ : Fin 65) = ⟨63 + oSlot, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h57_4 : (⟨57 + (4 + oSlot), by omega⟩ : Fin 65) = ⟨61 + oSlot, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h57_2 : (⟨57 + (2 + oSlot), by omega⟩ : Fin 65) = ⟨59 + oSlot, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h57_0 : (⟨57 + (0 + oSlot), by omega⟩ : Fin 65) = ⟨57 + oSlot, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h57_6] at hb3; rw [h57_4] at hb2; rw [h57_2] at hb1; rw [h57_0] at hb0
    obtain ⟨v3, hv3⟩ : ∃ v, (st ⟨63 + oSlot, by omega⟩ >>> j &&& 1#32) = v := ⟨_, rfl⟩
    obtain ⟨v2, hv2⟩ : ∃ v, (st ⟨61 + oSlot, by omega⟩ >>> j &&& 1#32) = v := ⟨_, rfl⟩
    obtain ⟨v1, hv1⟩ : ∃ v, (st ⟨59 + oSlot, by omega⟩ >>> j &&& 1#32) = v := ⟨_, rfl⟩
    obtain ⟨v0, hv0⟩ : ∃ v, (st ⟨57 + oSlot, by omega⟩ >>> j &&& 1#32) = v := ⟨_, rfl⟩
    rw [hv3] at hb3; rw [hv2] at hb2; rw [hv1] at hb1; rw [hv0] at hb0
    rw [h4_13, h3_13, h2_13, h1_13, h0_13, hv3, hv2, hv1, hv0]
    have hvle : ∀ v : BitVec 32, ∀ n : Nat, v.toNat = n % 2 → v.toNat ≤ 1 := fun _ n h => by
      have := Nat.mod_lt n (by decide : 0 < 2); omega
    rw [pack4bits_eq v3 v2 v1 v0 (hvle _ _ hb3) (hvle _ _ hb2) (hvle _ _ hb1) (hvle _ _ hb0)]
    congr 1
    rw [hb3, hb2, hb1, hb0]
    exact combColBits_from_oSlot (evalStack8 st 57 (by omega)) isHi j
  have hpAll : ∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → r4.get r = regs.get r := by
    intro r hr
    rw [hp4 r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
      hp3 r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
      hp2 r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
      hp1 r (by rcases hr with rfl | rfl | rfl | rfl <;> simp), hp0 r hr]
  refine ⟨r4, (((L0 ++ L1) ++ L2) ++ L3) ++ L4, hr4_13,
    by rw [hpAll .x10 (by simp), ha0],
    by rw [hp4 .x11 (by simp), hp3 .x11 (by simp), hp2 .x11 (by simp), hp1 .x11 (by simp), h0_11],
    hpAll, ?_, ?_, (((hct0.trans hct1).trans hct2).trans hct3).trans hct4⟩
  · simp only [checkLeakValidPure_append, hL0p, hL1p, hL2p, hL3p, hL4p]; rfl
  · simp only [fetchPcsOfLeak_append, hL0pcs, hL1pcs, hL2pcs, hL3pcs, hL4pcs, List.append_assoc]

private theorem getCol_post_ret_ct {r4 : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi : Bool} {bits j raPc : Nat}
    (hbits : bits < 16) (hj : j < 32) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hr4_13 : r4.get .x13 = BitVec.ofNat 32 bits)
    (hr4_10 : r4.get .x10 = if isHi then 1#32 else 0#32)
    (hr4_11 : r4.get .x11 = BitVec.ofNat 32 j)
    (hra : r4.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ r5 L,
      r5.get .x14 = (MemSrc.rodata (tbl2x4WordOff isHi (combColIdx bits)) (by
        unfold tbl2x4WordOff; have := (combColIdx bits).isLt
        cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)).baseAddr ∧
      r5.get .x15 = (if combColNeg bits then 1#32 else 0#32) ∧
      r5.get .x13 = (if !isHi && decide (j = 0) then 1#32 else 0#32) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → r5.get r = r4.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = (blockPcs 0x28 getColPostSpecs).map (BitVec.ofNat 32) ++ [0x52#32] ∧
      CtReach ⟨⟨r4, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x28⟩
        ⟨⟨r5, mkXyzzKgMem st, {}⟩, Int64.ofNat raPc⟩ L := by
  have hc := getCol_checks
  have hp := getCol_pcs_pure
  have hpostBytes : instrsBytes getColPostSpecs = 0x2a := by decide
  have hpa := getCol_post_arith isHi hbits
  have hskip : (if BitVec.ult ((if isHi then (1#32 : BitVec 32) else 0#32) ||| BitVec.ofNat 32 j)
      ((1 : Int64).toBitVec.setWidth 32) then (1#32 : BitVec 32) else 0#32) =
      if !isHi && decide (j = 0) then 1#32 else 0#32 := by
    have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    rw [h1]
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, BitVec.zero_or]
      by_cases hj0 : j = 0
      · subst hj0; decide
      · simp only [hj0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hult : BitVec.ult (BitVec.ofNat 32 j) 1#32 = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)]
          exact decide_eq_false (by omega)
        simp [hult]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
      have hge : 1 ≤ ((1#32 : BitVec 32) ||| BitVec.ofNat 32 j).toNat := by
        have hmod : (((1#32 : BitVec 32) ||| BitVec.ofNat 32 j).toNat) % 2 = 1 := by
          simp [BitVec.toNat_or, Nat.or_mod_two_eq_one]
        omega
      have hult : BitVec.ult ((1#32 : BitVec 32) ||| BitVec.ofNat 32 j) 1#32 = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat]
        exact decide_eq_false (by omega)
      simp [hult]
  have hrunPost : ∃ r5 L5,
      execPureBlock r4 st 0x28 getColPostSpecs = some (r5, st, L5) ∧
      r5.get .x14 = (MemSrc.rodata (tbl2x4WordOff isHi (combColIdx bits)) (by
        unfold tbl2x4WordOff; have := (combColIdx bits).isLt
        cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)).baseAddr ∧
      r5.get .x15 = (if combColNeg bits then 1#32 else 0#32) ∧
      r5.get .x13 = (if !isHi && decide (j = 0) then 1#32 else 0#32) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → r5.get r = r4.get r) := by
    have h1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
    have h7 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have hlui : ((1 : Int64).toBitVec.setWidth 32) <<< 12 = BitVec.ofNat 32 (1 <<< 12) := by decide
    obtain ⟨v15, hv15⟩ : ∃ v, ((BitVec.ofNat 32 bits).ushiftRight 3 ^^^ 1#32) = v := ⟨_, rfl⟩
    obtain ⟨v8, hv8⟩ : ∃ v, (0#32 - v15) = v := ⟨_, rfl⟩
    obtain ⟨v13a, hv13a⟩ : ∃ v, (((BitVec.ofNat 32 bits ^^^ v8) &&& 7#32) <<< 6) = v := ⟨_, rfl⟩
    obtain ⟨v14a, hv14a⟩ : ∃ v, ((if isHi then (1#32 : BitVec 32) else 0#32) <<< 9) = v := ⟨_, rfl⟩
    obtain ⟨v12, hv12⟩ : ∃ v,
        (BitVec.ofNat 32 (1 <<< 12) + (-1284 : Int64).toBitVec.setWidth 32) = v := ⟨_, rfl⟩
    obtain ⟨v14, hv14⟩ : ∃ v, ((v14a + v12) + v13a) = v := ⟨_, rfl⟩
    obtain ⟨v13, hv13⟩ : ∃ v,
        (if BitVec.ult ((if isHi then (1#32 : BitVec 32) else 0#32) ||| BitVec.ofNat 32 j)
          ((1 : Int64).toBitVec.setWidth 32) then (1#32 : BitVec 32) else 0#32) = v := ⟨_, rfl⟩
    let pA : List (Nat × Instr) := getColPostSpecs.take 6
    let pB : List (Nat × Instr) := getColPostSpecs.drop 6
    have hpSplit : getColPostSpecs = pA ++ pB := (List.take_append_drop 6 getColPostSpecs).symm
    have hrunA : ∃ rA LA, execPureBlock r4 st 0x28 pA = some (rA, st, LA) ∧
        rA.get .x15 = v15 ∧ rA.get .x13 = v13a ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 ∨ r = .x11 → rA.get r = r4.get r) := by
      simp only [pA, getColPostSpecs, List.take, execPureBlock, execPureOp, RegFile.get_set_same,
        RegFile.get_set_of_ne, RegFile.get_x0, hr4_13, h1, h7, hv15, hv8, hv13a,
        ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_same], fun r hr => ?_⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
    obtain ⟨rA, LA, hexA, hA15, hA13, hpA⟩ := hrunA
    have hA10 : rA.get .x10 = if isHi then 1#32 else 0#32 := by rw [hpA .x10 (by simp), hr4_10]
    have hA11 : rA.get .x11 = BitVec.ofNat 32 j := by rw [hpA .x11 (by simp), hr4_11]
    have hrunB : ∃ rB LB, execPureBlock rA st (0x28 + instrsBytes pA) pB = some (rB, st, LB) ∧
        rB.get .x14 = v14 ∧ rB.get .x15 = v15 ∧ rB.get .x13 = v13 ∧
        (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → rB.get r = rA.get r) := by
      simp only [pB, getColPostSpecs, List.drop, execPureBlock, execPureOp, RegFile.get_set_same,
        RegFile.get_set_of_ne, hA10, hA11, hA13, hlui, hv14a, hv12, hv14, hv13,
        ne_eq, reduceCtorEq, not_false_eq_true, Nat.reduceLT, ↓reduceIte]
      refine ⟨_, _, rfl, by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
        by simp [RegFile.get_set_of_ne, hA15], by simp [RegFile.get_set_same], fun r hr => ?_⟩
      rcases hr with rfl | rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
    obtain ⟨rB, LB, hexB, hB14, hB15, hB13, hpB⟩ := hrunB
    refine ⟨rB, LA ++ LB, ?_, ?_, ?_, ?_, fun r hr => ?_⟩
    · rw [hpSplit]; exact execPureBlock_append _ _ _ _ _ _ _ _ _ _ _ hexA hexB
    · rw [hB14, ← hv14, ← hv14a, ← hv12, ← hv13a, ← hv8, ← hv15]; exact hpa.2
    · rw [hB15, ← hv15]; exact hpa.1
    · rw [hB13, ← hv13]; exact hskip
    · rw [hpB r hr, hpA r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)]
  obtain ⟨r5, L5, hex5, h5_14, h5_15, h5_13, hp5⟩ := hrunPost
  have hleak5 := execPureBlock_leak_spec (by rw [hpostBytes]; decide) hp.2.2.2.1 hex5
  have hct5 := ctReach_cast
    (ctReach_of_execPureBlock (csrs := {}) (by decide) (by rw [hpostBytes]; decide) hc.2.2.2.1 hex5)
    rfl (by rw [show 0x28 + instrsBytes getColPostSpecs = 0x52 by rw [hpostBytes]]) rfl
  have hfd52 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) hc.2.2.2.2).1
  have hra5 : r5.get .x1 = BitVec.ofNat 32 raPc := by rw [hp5 .x1 (by simp), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d := ⟨r5, mkXyzzKgMem st, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      hfd52 hra5)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hRetP : checkLeakValidPure [.fetch 0x52#32 2, .jalr (BitVec.ofNat 32 raPc)] = true :=
    checkLeakValidPure_of_fetch_mem hp.2.2.2.2 (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial)
  refine ⟨r5, L5 ++ [.fetch 0x52#32 2, .jalr (BitVec.ofNat 32 raPc)], h5_14, h5_15, h5_13, hp5, ?_,
    ?_, hct5.trans hctRet⟩
  · rw [checkLeakValidPure_append, hleak5.1, hRetP]; rfl
  · rw [fetchPcsOfLeak_append, hleak5.2.1]; rfl

/-- Full `XyzzExec` spec for `get_col(a0 = isHi)` (`0x8..0x54`, 52 steps, 0 FIFO I/O, 100% CT). -/
theorem getCol_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {isHi : Bool} {j raPc : Nat}
    (hj : j < 32) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x8)
    (hsp : regs.get .x2 = 0x0efc#32)
    (ha0 : regs.get .x10 = if isHi then 1#32 else 0#32)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hjSt : st ⟨56, by omega⟩ = BitVec.ofNat 32 j) :
    let B := evalStack8 st 57 (by omega)
    let bits := combColBits B isHi j
    let idx := combColIdx bits
    let neg := combColNeg bits
    ∃ c₁ sh₁ regs₁,
      (∀ clks : List (BitVec 30), clks.length = 52 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] getColPcs) ∧
      XyzzRel c₁ sh₁ regs₁ st raPc ∧
      regs₁.get .x14 = (MemSrc.rodata (tbl2x4WordOff isHi idx) (by
        unfold tbl2x4WordOff; have := idx.isLt
        cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)).baseAddr ∧
      regs₁.get .x15 = (if neg then 1#32 else 0#32) ∧
      regs₁.get .x13 = (if !isHi && decide (j = 0) then 1#32 else 0#32) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x5 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      sh₁.fifos = sh₀.fifos := by
  dsimp only
  obtain ⟨r4, LA, h4_13, h4_10, h4_11, hpA, hLAp, hLApcs, hctA⟩ :=
    getCol_pre_loop_ct hj hsp ha0 hjSt
  have hbitsLt : combColBits (evalStack8 st 57 (by omega)) isHi j < 16 := by
    dsimp only [combColBits]; omega
  obtain ⟨r5, LB, h5_14, h5_15, h5_13, hpB, hLBp, hLBpcs, hctB⟩ :=
    getCol_post_ret_ct hbitsLt hj hraLt hraEv h4_13 h4_10 h4_11 (by rw [hpA .x1 (by simp), hra])
  have hLp : checkLeakValidPure (LA ++ LB) = true := by
    rw [checkLeakValidPure_append, hLAp, hLBp]; rfl
  have hPcs : fetchPcsOfLeak (LA ++ LB) = getColPcs := by
    rw [fetchPcsOfLeak_append, hLApcs, hLBpcs]
    simp only [getColPcs, List.append_assoc]
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel₀ (hctA.trans hctB) hLp hraLt hraEv
  refine ⟨c₁, sh₁, r5, fun clks hcl => ?_, hrel₁, h5_14, h5_15, h5_13,
    fun r hr => (hpB r hr).trans (hpA r hr), hfif₁⟩
  rw [← hPcs]
  exact hEx clks (by rw [hPcs, getColPcs_length]; exact hcl)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
